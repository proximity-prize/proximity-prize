import ProximityPrize.SubmissionBinaryLower.Binary6407UniformBank
import ProximityPrize.SubmissionBinaryLower.UniformEscape6407
set_option Elab.async false

-- merged module AffineNative6407
section Merged_AffineNative6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407UniformExclusion
open B6401Params B6407Table4Common B6407GridProfile B6407GridRouting B6402LinearCertificate

set_option autoImplicit false
set_option maxHeartbeats 600000

def affineTarget (b : Branch) : Row :=
  ⟨[(2,3145728/1048575),(arity b-1,-1)],-2359264/1048575⟩

def AffineBank : Prop :=
  ∀ b : Branch, NonP0 b → ∃ w : Weights, certifies (arity b) (base b) w (affineTarget b) true=true

/-- The native affine bound, written without natural-number subtraction. -/
theorem affine_add (bank : AffineBank) (D : KerD45Data) :
    11009984+3*D.n2<2*D.W_F+3*N := by
  have n2 : D.n2≤N := by have := D.n_sum_eq_N; omega
  by_cases small : D.W_F≤5504992
  · rcases routes D small with escape | ⟨S,hP⟩ | ⟨b,other,point⟩
    · have h := B6407UniformEscape.escape_affine D escape
      have w : wY=1048575 := rfl
      have n : N=2097152 := rfl
      omega
    · have h := (B6407ExactP0Weight.weight S hP).1
      have w : wY=1048575 := rfl
      have n : N=2097152 := rfl
      omega
    · obtain ⟨arityOk,x,nn,_,_,two,_,_,last,ub,eq⟩ := point
      obtain ⟨w,proof⟩ := bank b other
      have strict := B6402LinearCertificate.sound (base b) w (affineTarget b) true proof x nn
        (base_valid (D:=D) x ub eq)
      change lhs (affineTarget b) x < (affineTarget b).bound at strict
      rw [B6402PriceRows.row_lhs] at strict
      have a : 2<arity b := by omega
      have z : arity b-1<arity b := by omega
      change ((if h : 2<arity b then (3145728:ℚ)/1048575*x ⟨2,h⟩ else 0)+
        ((if h : arity b-1<arity b then -1*x ⟨arity b-1,h⟩ else 0)+0))< -2359264/1048575 at strict
      rw [dite_eq_left a,dite_eq_left z,two,last] at strict
      have result : (11009984:ℚ)+3*D.n2<2*(D.W_F:ℚ)+3*N := by
        norm_num [N,wY] at strict ⊢
        linarith only [strict]
      exact_mod_cast result
  · omega

theorem affine_weight (bank : AffineBank) (D : KerD45Data) :
    11009984 < 2*D.W_F+3*(N-D.n2) := by
  have h := affine_add bank D
  have := D.n_sum_eq_N
  omega

end ProximityPrize.SubmissionBinaryLower.B6407UniformExclusion

end Merged_AffineNative6407

-- merged module Binary6407AffineDuals
section Merged_Binary6407AffineDuals
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower B6402LinearCertificate B6407GridRouting
namespace ProximityPrize.SubmissionBinaryLower.B6407UniformExclusion
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
attribute [local irreducible] certifies base affineTarget
def affine_dual0 : Weights := [(10,(4/3)),(11,(349528/1048575))]
def affine_dual1 : Weights := [(0,(669064648563621888/317953234041072025)),(1,(334532324281810944/317953234041072025)),(4,(669064648563621888/317953234041072025)),(5,(150687071900166553/317953234041072025)),(10,(167266162140905472/317953234041072025)),(11,(1048576/349525))]
def affine_dual2 : Weights := [(26,(54975304564736/19240947548625)),(29,(27487652282368/6413649182875)),(32,(27487652282368/19240947548625)),(33,(48103391494144/19240947548625)),(38,(5747453722624/583059016625))]
def affine_dual3 : Weights := [(13,(1048576/5242875)),(17,(4194304/5242875)),(29,(1048576/1048575)),(32,(4194304/5242875))]
def affine_dual4 : Weights := [(14,(1/4)),(33,(1/4)),(34,(349529/1398100)),(36,2)]
def affine_dual5 : Weights := [(14,(2839499242387/21987600632250)),(15,(8890238904299/120931803477375)),(17,(3096398475949/9674544278190)),(24,(2839499242387/21987600632250)),(29,(2839499242387/48372721390950)),(31,(2839499242387/48372721390950)),(32,(4794478666101/8062120231825)),(34,(2839499242387/4397520126450))]
def affine_dual6 : Weights := [(17,(46591843630999/30786406317975)),(29,(14980969004951/30786406317975)),(30,(3243543101482/6157281263595)),(31,(14980969004951/30786406317975)),(37,(6487086202964/6157281263595))]
def affine_dual7 : Weights := [(17,(46591843630999/30786406317975)),(29,(14980969004951/30786406317975)),(30,(3243543101482/6157281263595)),(31,(14980969004951/30786406317975)),(35,(6487086202964/6157281263595))]
def affine_dual8 : Weights := [(13,(124937067802/249895917375)),(17,(870450724849/366514012150)),(27,(4194304/1048575)),(29,(1048576/1048575)),(32,(1374549966818/2748855091125)),(33,(137422700549/366514012150))]
def affine_dual9 : Weights := [(17,(3145728/1747625)),(26,(1048576/5242875)),(27,(4194304/1048575)),(29,(1048576/1048575)),(32,(4194304/5242875))]
def affine_dual10 : Weights := [(14,(1419651316781/10992620669250)),(15,(4444300256137/60459413680875)),(17,(1526651158286/4030627578725)),(24,(1419651316781/10992620669250)),(27,(2839302633562/12091882736175)),(29,(1419651316781/24183765472350)),(31,(1419651316781/24183765472350)),(32,(2396988110663/4030627578725)),(34,(1419651316781/2198524133850))]
def affine_dual11 : Weights := [(17,2),(27,(14980821548951/7696463954025)),(29,(14980821548951/30785855816100)),(30,(39554108941/75087453210)),(31,(14980821548951/30785855816100)),(37,(39554108941/37543726605))]
def affine_dual12 : Weights := [(17,2),(27,(14980821548951/7696463954025)),(29,(14980821548951/30785855816100)),(30,(39554108941/75087453210)),(31,(14980821548951/30785855816100)),(35,(39554108941/37543726605))]
def affine_dual13 : Weights := [(28,(11049965191252/2638765621305)),(31,(40407037640494/13193828106525)),(32,(5772433948642/2638765621305)),(34,(11544867897284/13193828106525)),(37,(12919354949542/1465980900725))]
def affine_dual14 : Weights := [(17,(4194304/5242875)),(26,(1048576/5242875)),(28,(1048576/1048575)),(31,(4194304/5242875))]
def affine_dual15 : Weights := [(14,(1/4)),(32,(1/4)),(33,(349529/1398100)),(35,2)]
def affine_dual16 : Weights := [(14,(2839499242387/21987600632250)),(15,(8890238904299/120931803477375)),(17,(3096398475949/9674544278190)),(24,(2839499242387/21987600632250)),(28,(2839499242387/48372721390950)),(30,(2839499242387/48372721390950)),(31,(4794478666101/8062120231825)),(33,(2839499242387/4397520126450))]
def affine_dual17 : Weights := [(17,(46591843630999/30786406317975)),(28,(14980969004951/30786406317975)),(29,(3243543101482/6157281263595)),(30,(14980969004951/30786406317975)),(36,(6487086202964/6157281263595))]
def affine_dual18 : Weights := [(17,(46591843630999/30786406317975)),(28,(14980969004951/30786406317975)),(29,(3243543101482/6157281263595)),(30,(14980969004951/30786406317975)),(34,(6487086202964/6157281263595))]
def affine_dual19 : Weights := [(14,(1/4)),(35,(1/4)),(36,(349529/1398100)),(38,2)]
def affine_dual20 : Weights := [(14,(335359980317/2473993174950)),(17,(7383626127871/9895972699800)),(31,(335359980317/2473993174950)),(32,(335359980317/1979194539960)),(33,(3733026819521/2473993174950)),(35,(1341439921268/1236996587475))]
def affine_dual21 : Weights := [(13,(983653992231121/9384938618074250)),(14,(753437100432348/4692469309037125)),(15,(693594835183181/14077407927111375)),(17,(180942670495238/563096317084455)),(29,(41857616690686/938493861807425)),(30,(20928808345343/375397544722970)),(31,(314143573045651/402211655060325)),(33,(5608920636551924/4692469309037125))]
def affine_dual22 : Weights := [(14,(1/5)),(17,(2/5)),(30,(1/5)),(34,(209716/349525)),(36,(8/5))]
def affine_dual23 : Weights := [(14,(1/5)),(17,(2/5)),(30,(1/5)),(32,(209716/349525)),(34,(8/5))]
def affine_dual24 : Weights := [(6,(1/1048575)),(11,(131072/209715)),(48,(917504/1048575)),(50,(262144/349525)),(61,(262144/209715)),(65,(262144/1048575)),(68,(262144/1048575)),(79,(524288/1048575)),(81,(1703936/1048575)),(83,(262144/209715)),(91,(1048576/1048575))]
def affine_dual25 : Weights := [(12,(2199050518393/4398105231300)),(27,(10995151923629/35184841850400)),(29,(8063174048737/11728280616800)),(44,(2199050518393/8796210462600)),(48,(2199050518393/8796210462600)),(49,(4194514/1099526307825)),(52,(2097257/1099526307825)),(62,(8063174048737/11728280616800)),(64,(2199050518393/8796210462600)),(68,(146605604907/586414030840)),(70,(733095137059/11728280616800)),(82,(18325432171979/11728280616800)),(84,(2199067296449/8796210462600))]
def affine_dual26 : Weights := [(12,(1649219207243/2198989701150)),(44,(1/4)),(48,(3848215199759/4397979402300)),(67,(1/4)),(68,(4947756187573/4397979402300)),(79,(549776785273/4397979402300)),(82,1)]
def affine_dual27 : Weights := [(25,(1374375903217/1099494850575)),(50,(3023603499083/2198989701150)),(52,(1374375903217/2198989701150)),(65,(1374375903217/2198989701150)),(67,(5222599491599/2198989701150)),(73,(1374375903217/1099494850575)),(80,(1374375903217/2198989701150)),(83,(1374375903217/2198989701150))]
def affine_dual28 : Weights := [(6,(1/1048575)),(11,(131072/209715)),(48,(917504/1048575)),(50,(262144/349525)),(61,(262144/209715)),(63,(262144/1048575)),(66,(262144/1048575)),(77,(524288/1048575)),(79,(1703936/1048575)),(81,(262144/209715)),(89,(1048576/1048575))]
def affine_dual29 : Weights := [(11,(8246282682038/15392817807675)),(44,(4123141341019/30785635615350)),(48,(16492565364076/15392817807675)),(50,(8154333053843/10261878538450)),(61,(4123141341019/30785635615350)),(62,(4123141341019/15392817807675)),(65,(2473786867877/2198973972525)),(74,(4123141341019/15392817807675)),(76,(4123141341019/15392817807675)),(84,(4123141341019/15392817807675))]
def affine_dual30 : Weights := [(25,(1374375903217/1099494850575)),(50,(3023603499083/2198989701150)),(52,(1374375903217/2198989701150)),(63,(1374375903217/2198989701150)),(65,(5222599491599/2198989701150)),(71,(1374375903217/1099494850575)),(78,(1374375903217/2198989701150)),(81,(1374375903217/2198989701150))]
def affine_dual31 : Weights := [(11,(262144/349525)),(48,(262144/285975)),(50,(1048574/1048575)),(52,(1048576/1048575)),(57,(2097152/1048575)),(61,(1048576/1048575)),(65,(524288/3145725)),(79,(524288/1048575)),(81,(3407872/3145725)),(83,(1048576/1048575)),(91,(524288/629145))]
def affine_dual32 : Weights := [(12,(1/2)),(27,(2748736077809/8795958804600)),(29,(3023610314767/4397979402300)),(44,(1/4)),(48,(1/4)),(62,(3023610314767/4397979402300)),(64,(1/4)),(68,(2199016963871/8795958804600)),(70,(549746376659/8795958804600)),(82,(13743684583559/8795958804600)),(84,(1/4))]
def affine_dual33 : Weights := [(27,(1/2)),(44,(1/4)),(48,(1/2)),(67,(1/4)),(68,(349526/349525)),(82,(3/2))]
def affine_dual34 : Weights := [(11,(262144/349525)),(48,(262144/285975)),(50,(1048574/1048575)),(52,(1048576/1048575)),(57,(2097152/1048575)),(61,(1048576/1048575)),(63,(524288/3145725)),(77,(524288/1048575)),(79,(3407872/3145725)),(81,(1048576/1048575)),(89,(524288/629145))]
def affine_dual35 : Weights := [(11,(4123012366294/7696111632825)),(44,(19377089416039/153922232656500)),(48,(3069234905403/2565370544275)),(50,(33945778913973/51307410885500)),(52,(662213158997/4664310080500)),(55,(662213158997/6996465120750)),(61,(662213158997/2798586048300)),(62,(2061506183147/7696111632825)),(65,(349526/349525)),(74,(2061506183147/7696111632825)),(76,(1007728722256/2565370544275)),(84,(2061506183147/7696111632825))]
def affine_dual36 : Weights := [(11,(39719/63550)),(48,(611671/699050)),(50,2),(57,(1747624/349525)),(61,(436906/349525)),(65,(87381/349525)),(68,(87382/349525)),(79,(174763/349525)),(81,(1135953/699050)),(83,(436906/349525)),(91,1)]
def affine_dual37 : Weights := [(11,(7/16)),(27,(9/16)),(29,(5/8)),(44,(1/4)),(48,(11/16)),(64,(1/4)),(68,(349529/1398100)),(82,(29/16)),(84,(1/4))]
def affine_dual38 : Weights := [(11,(39719/63550)),(48,(611671/699050)),(50,2),(57,(1747624/349525)),(61,(436906/349525)),(63,(87381/349525)),(66,(87382/349525)),(77,(174763/349525)),(79,(1135953/699050)),(81,(436906/349525)),(89,1)]
def affine_dual39 : Weights := [(0,(157131060124/2198785229025)),(11,(1177954999184/2198785229025)),(44,(438439659879/2931713638700)),(48,(876879319758/732928409675)),(50,(588977499592/732928409675)),(57,(94599183521/199889566275)),(61,(94599183521/799558265100)),(62,(588977499592/2198785229025)),(65,(349526/349525)),(74,(588977499592/2198785229025)),(76,(287901820166/732928409675)),(84,(588977499592/2198785229025))]
def affine_dual40 : Weights := [(6,(20148642176150027/272437670312039925)),(29,(19601597294706688/24767060937458175)),(50,(238297169662050304/272437670312039925)),(59,(4625006070857728/3632502270827199)),(60,(19601597294706688/24767060937458175)),(63,(39203194589413376/272437670312039925)),(77,(76421957182029824/90812556770679975)),(79,(254820764831186944/272437670312039925)),(81,(4625006070857728/3632502270827199)),(91,(18500024283430912/18162511354135995))]
def affine_dual41 : Weights := [(12,(2199050518393/4398105231300)),(27,(3665073011951/11728280616800)),(29,(4837917851687/7036968370080)),(44,(2199050518393/8796210462600)),(48,(2199050518393/8796210462600)),(52,(2097257/1099526307825)),(60,(4837917851687/7036968370080)),(62,(2199050518393/8796210462600)),(66,(146605604907/586414030840)),(80,(1340883643993/858166874400)),(82,(2199067296449/8796210462600))]
def affine_dual42 : Weights := [(12,(3848215199759/4397979402300)),(44,(1/4)),(48,(3848215199759/4397979402300)),(65,(1/4)),(66,(4947756187573/4397979402300)),(80,1)]
def affine_dual43 : Weights := [(11,(5/8)),(48,(7/8)),(50,(3/4)),(59,(5/4)),(61,(1/4)),(64,(349521/1398100)),(75,(1/2)),(77,(13/8)),(79,(5/4)),(89,1)]
def affine_dual44 : Weights := [(11,(4123141341019/6157127123070)),(27,(4123141341019/30785635615350)),(44,(4123141341019/30785635615350)),(48,(4123141341019/4397947945050)),(50,(8154333053843/10261878538450)),(59,(4123141341019/30785635615350)),(60,(4123141341019/15392817807675)),(63,(2473786867877/2198973972525)),(72,(4123141341019/15392817807675)),(77,(4123141341019/30785635615350)),(82,(4123141341019/15392817807675))]
def affine_dual45 : Weights := [(25,(1374375903217/1099494850575)),(50,(3023603499083/2198989701150)),(52,(1374375903217/2198989701150)),(61,(1374375903217/2198989701150)),(63,(5222599491599/2198989701150)),(69,(1374375903217/1099494850575)),(76,(1374375903217/2198989701150)),(79,(1374375903217/2198989701150))]
def affine_dual46 : Weights := [(6,(8795479343869/77297198037510)),(11,(2186987068206291/3607202575083800)),(48,(728995689402097/983782520477400)),(50,(103829455406644/122972815059675)),(52,(623706566291727/450900321885475)),(57,(21918962598579829/10821607725251400)),(63,(728995689402097/5410803862625700)),(77,(1765830575764811/1803601287541900)),(79,(9476943962227261/10821607725251400)),(81,(623706566291727/450900321885475)),(89,(21918962598579829/10821607725251400)),(91,(1765830575764811/1803601287541900))]
def affine_dual47 : Weights := [(12,(4397964722311/4397979402300)),(44,(1/4)),(48,(8795956707343/8795958804600)),(64,(1/4)),(65,(1/4)),(66,(6596996366171/8795958804600)),(77,(27262721/8795958804600)),(78,(1/4)),(80,1),(82,(1/4))]
def affine_dual48 : Weights := [(12,(1649219207243/2198989701150)),(44,(1/4)),(48,(3848215199759/4397979402300)),(65,(1/4)),(66,(4947756187573/4397979402300)),(77,(549776785273/4397979402300)),(80,1)]
def affine_dual49 : Weights := [(11,(262144/349525)),(48,(262144/285975)),(50,(2097152/3145725)),(52,(4194298/3145725)),(57,(2097152/1048575)),(61,(524288/3145725)),(75,(524288/1048575)),(77,(3407872/3145725)),(79,(1048576/1048575)),(87,(2097152/1048575)),(89,(524288/629145))]
def affine_dual50 : Weights := [(0,(2473490121484/7696375873725)),(11,(4123131903844/7696375873725)),(44,(4123131903844/38481879368625)),(48,(8246263807688/7696375873725)),(50,(29547741843044/38481879368625)),(52,(2061565951922/12827293122875)),(55,(4123131903844/38481879368625)),(60,(2061565951922/7696375873725)),(63,(49475359870/43979290707)),(72,(2061565951922/7696375873725)),(74,(2061565951922/7696375873725)),(82,(2061565951922/7696375873725)),(87,(4123131903844/7696375873725))]
def affine_dual51 : Weights := [(6,(1465832177879/21037753302610)),(48,(203048673084467/631132599078300)),(50,(472058891330203/631132599078300)),(52,(878156237499137/631132599078300)),(57,(2903478930743147/1262265198156600)),(63,(203048673084467/631132599078300)),(77,(22503585480489/21037753302610)),(79,(203048673084467/126226519815660)),(81,(878156237499137/631132599078300)),(89,(2903478930743147/1262265198156600)),(91,(22503585480489/21037753302610))]
def affine_dual52 : Weights := [(27,(4947725778959/8795958804600)),(29,(7/8)),(44,(1/4)),(48,(1/4)),(60,(481028866048/1099494850575)),(62,(1/4)),(66,(2199016963871/8795958804600)),(80,(15942674284709/8795958804600)),(82,(1/4))]
def affine_dual53 : Weights := [(6,(8795479343869/77297198037510)),(11,(2186987068206291/3607202575083800)),(48,(728995689402097/983782520477400)),(50,(103829455406644/122972815059675)),(52,(623706566291727/450900321885475)),(57,(21918962598579829/10821607725251400)),(61,(728995689402097/5410803862625700)),(75,(1765830575764811/1803601287541900)),(77,(9476943962227261/10821607725251400)),(79,(623706566291727/450900321885475)),(87,(21918962598579829/10821607725251400)),(89,(1765830575764811/1803601287541900))]
def affine_dual54 : Weights := [(11,(1030782975961/1539275174745)),(27,(1030782975961/7696375873725)),(44,(4123131903844/38481879368625)),(48,(1030782975961/1099482267675)),(50,(29547741843044/38481879368625)),(52,(2061565951922/12827293122875)),(55,(4123131903844/38481879368625)),(60,(2061565951922/7696375873725)),(63,(49475359870/43979290707)),(72,(2061565951922/7696375873725)),(77,(1030782975961/7696375873725)),(82,(2061565951922/7696375873725)),(87,(4123131903844/7696375873725))]
def affine_dual55 : Weights := [(6,(1/1048575)),(11,(131072/209715)),(48,(917504/1048575)),(50,(262144/349525)),(60,(262144/209715)),(64,(262144/1048575)),(67,(262144/1048575)),(78,(524288/1048575)),(80,(1703936/1048575)),(82,(262144/209715)),(92,(1048576/1048575))]
def affine_dual56 : Weights := [(12,(2199050518393/4398105231300)),(27,(10995151923629/35184841850400)),(29,(8063174048737/11728280616800)),(44,(2199050518393/8796210462600)),(48,(2199050518393/8796210462600)),(49,(4194514/1099526307825)),(52,(2097257/1099526307825)),(61,(8063174048737/11728280616800)),(63,(2199050518393/8796210462600)),(67,(146605604907/586414030840)),(69,(733095137059/11728280616800)),(81,(18325432171979/11728280616800)),(83,(2199067296449/8796210462600))]
def affine_dual57 : Weights := [(12,(1649219207243/2198989701150)),(44,(1/4)),(48,(3848215199759/4397979402300)),(66,(1/4)),(67,(4947756187573/4397979402300)),(78,(549776785273/4397979402300)),(81,1)]
def affine_dual58 : Weights := [(25,(1374375903217/1099494850575)),(50,(3023603499083/2198989701150)),(52,(1374375903217/2198989701150)),(64,(1374375903217/2198989701150)),(66,(5222599491599/2198989701150)),(72,(1374375903217/1099494850575)),(79,(1374375903217/2198989701150)),(82,(1374375903217/2198989701150))]
def affine_dual59 : Weights := [(6,(1/1048575)),(11,(131072/209715)),(48,(917504/1048575)),(50,(262144/349525)),(60,(262144/209715)),(62,(262144/1048575)),(65,(262144/1048575)),(76,(524288/1048575)),(78,(1703936/1048575)),(80,(262144/209715)),(90,(1048576/1048575))]
def affine_dual60 : Weights := [(11,(8246282682038/15392817807675)),(44,(4123141341019/30785635615350)),(48,(16492565364076/15392817807675)),(50,(8154333053843/10261878538450)),(60,(4123141341019/30785635615350)),(61,(4123141341019/15392817807675)),(64,(2473786867877/2198973972525)),(73,(4123141341019/15392817807675)),(75,(4123141341019/15392817807675)),(83,(4123141341019/15392817807675))]
def affine_dual61 : Weights := [(25,(1374375903217/1099494850575)),(50,(3023603499083/2198989701150)),(52,(1374375903217/2198989701150)),(62,(1374375903217/2198989701150)),(64,(5222599491599/2198989701150)),(70,(1374375903217/1099494850575)),(77,(1374375903217/2198989701150)),(80,(1374375903217/2198989701150))]
def affine_dual62 : Weights := [(6,(318075792013/2276899984755)),(29,(12582912/19783115)),(48,(4194304/19783115)),(50,(138656914866176/466764496874775)),(52,(108003328/98915575)),(55,(44040192/98915575)),(60,(22020096/19783115)),(61,(12582912/19783115)),(64,(4194304/19783115)),(78,(45088768/98915575)),(80,(27262976/19783115)),(82,(108003328/98915575)),(92,(45088768/98915575))]
def affine_dual63 : Weights := [(11,(5128696363341/11722911912800)),(27,(19782210418921/35168735738400)),(29,(2198060664449/3516873573840)),(44,(2198043886393/8792183934600)),(48,(24178331747819/35168735738400)),(52,(2097257/1099022991825)),(63,(2198060664449/8792183934600)),(67,(146538495339/586145595640)),(81,(63743423707901/35168735738400)),(83,(2198060664449/8792183934600))]
def affine_dual64 : Weights := [(27,(1/2)),(44,(1/4)),(48,(1/2)),(66,(1/4)),(67,(349526/349525)),(81,(3/2))]
def affine_dual65 : Weights := [(6,(77969593153669/494132477347707)),(11,(54313617457152/74868557173895)),(48,(66383310225408/74868557173895)),(50,(1731994078674944/4117770644564225)),(52,(4387326487691264/4117770644564225)),(55,(5123570912985088/12353311933692675)),(60,(2561785456492544/2470662386738535)),(62,(12069692768256/74868557173895)),(76,(77284747771904/132831311114975)),(78,(78453002993664/74868557173895)),(80,(4387326487691264/4117770644564225)),(90,(77284747771904/132831311114975))]
def affine_dual66 : Weights := [(11,(4123012366294/7696111632825)),(44,(19377089416039/153922232656500)),(48,(3069234905403/2565370544275)),(50,(33945778913973/51307410885500)),(52,(662213158997/4664310080500)),(55,(662213158997/6996465120750)),(60,(662213158997/2798586048300)),(61,(2061506183147/7696111632825)),(64,(349526/349525)),(73,(2061506183147/7696111632825)),(75,(1007728722256/2565370544275)),(83,(2061506183147/7696111632825))]
def affine_dual67 : Weights := [(29,(5/8)),(35,(3/8)),(44,(1/4)),(48,(1/4)),(61,(5/8)),(64,(1/4)),(66,(349529/1398100)),(80,(13/8)),(82,(1/4))]
def affine_dual68 : Weights := [(27,(9/16)),(29,(5/8)),(44,(1/4)),(48,(1/16)),(61,(5/8)),(63,(1/4)),(67,(349529/1398100)),(81,(29/16)),(83,(1/4))]
def affine_dual69 : Weights := [(11,(5/8)),(44,(1/4)),(48,(7/8)),(62,(1/4)),(64,(349529/1398100)),(78,(13/8)),(80,(1/4))]
def affine_dual70 : Weights := [(11,(1258892261908/2485876675425)),(25,(44367138401/225988788675)),(44,(256951246499/1657251116950)),(48,(2595376435577/2485876675425)),(50,(252972174101/382442565450)),(52,(44367138401/451977577350)),(61,(629446130954/2485876675425)),(62,(44367138401/451977577350)),(64,(2973922309993/2485876675425)),(70,(44367138401/225988788675)),(73,(629446130954/2485876675425)),(75,(141407608543/497175335085)),(77,(44367138401/225988788675)),(83,(629446130954/2485876675425))]
def affine_dual71 : Weights := [(6,(20148642176150027/272437670312039925)),(29,(19601597294706688/24767060937458175)),(50,(238297169662050304/272437670312039925)),(58,(4625006070857728/3632502270827199)),(59,(19601597294706688/24767060937458175)),(62,(39203194589413376/272437670312039925)),(76,(76421957182029824/90812556770679975)),(78,(254820764831186944/272437670312039925)),(80,(4625006070857728/3632502270827199)),(92,(18500024283430912/18162511354135995))]
def affine_dual72 : Weights := [(12,(1/2)),(27,(5/16)),(29,(11/16)),(44,(1/4)),(48,(1/4)),(59,(11/16)),(61,(1/4)),(65,(349529/1398100)),(79,(25/16)),(81,(1/4))]
def affine_dual73 : Weights := [(12,(3848215199759/4397979402300)),(44,(1/4)),(48,(3848215199759/4397979402300)),(64,(1/4)),(65,(4947756187573/4397979402300)),(79,1)]
def affine_dual74 : Weights := [(6,(1/1048575)),(11,(131072/209715)),(48,(917504/1048575)),(50,(262144/349525)),(58,(262144/209715)),(60,(262144/1048575)),(63,(262144/1048575)),(74,(524288/1048575)),(76,(1703936/1048575)),(78,(262144/209715)),(90,(1048576/1048575))]
def affine_dual75 : Weights := [(11,(4123141341019/6157127123070)),(27,(4123141341019/30785635615350)),(44,(4123141341019/30785635615350)),(48,(4123141341019/4397947945050)),(50,(8154333053843/10261878538450)),(58,(4123141341019/30785635615350)),(59,(4123141341019/15392817807675)),(62,(2473786867877/2198973972525)),(71,(4123141341019/15392817807675)),(76,(4123141341019/30785635615350)),(81,(4123141341019/15392817807675))]
def affine_dual76 : Weights := [(25,(1374375903217/1099494850575)),(50,(3023603499083/2198989701150)),(52,(1374375903217/2198989701150)),(60,(1374375903217/2198989701150)),(62,(5222599491599/2198989701150)),(68,(1374375903217/1099494850575)),(75,(1374375903217/2198989701150)),(78,(1374375903217/2198989701150))]
def affine_dual77 : Weights := [(6,(1310714/10136225)),(11,(3495363/20272450)),(48,(11184889/20272450)),(50,(26389241/101362250)),(52,(103284501/101362250)),(55,(1601049/3269750)),(62,(3844763/10136225)),(65,(26389241/101362250)),(76,(5894261/9214750)),(78,(3844763/2027245)),(80,(103284501/101362250)),(90,(1601049/653950)),(92,(5894261/9214750))]
def affine_dual78 : Weights := [(12,(4397964722311/4397979402300)),(44,(1/4)),(48,(8795956707343/8795958804600)),(63,(1/4)),(64,(1/4)),(65,(6596996366171/8795958804600)),(76,(27262721/8795958804600)),(77,(1/4)),(79,1),(81,(1/4))]
def affine_dual79 : Weights := [(6,(1310714/10136225)),(11,(3495363/20272450)),(48,(11184889/20272450)),(50,(26389241/101362250)),(52,(103284501/101362250)),(55,(1601049/3269750)),(60,(3844763/10136225)),(63,(26389241/101362250)),(74,(5894261/9214750)),(76,(3844763/2027245)),(78,(103284501/101362250)),(88,(1601049/653950)),(90,(5894261/9214750))]
def affine_dual80 : Weights := [(0,(2473490121484/7696375873725)),(11,(4123131903844/7696375873725)),(44,(4123131903844/38481879368625)),(48,(8246263807688/7696375873725)),(50,(29547741843044/38481879368625)),(52,(2061565951922/12827293122875)),(55,(4123131903844/38481879368625)),(59,(2061565951922/7696375873725)),(62,(49475359870/43979290707)),(71,(2061565951922/7696375873725)),(73,(2061565951922/7696375873725)),(81,(2061565951922/7696375873725)),(88,(4123131903844/7696375873725))]
def affine_dual81 : Weights := [(27,(4947725778959/8795958804600)),(29,(7/8)),(44,(1/4)),(48,(1/4)),(59,(481028866048/1099494850575)),(61,(1/4)),(65,(2199016963871/8795958804600)),(79,(15942674284709/8795958804600)),(81,(1/4))]
def affine_dual82 : Weights := [(6,(60678330028061/578346890031075)),(11,(5190580617216/6218783763775)),(29,(3460387078144/6218783763775)),(48,(1730193539072/1696031935575)),(50,(233234332844032/578346890031075)),(52,(29851888779264/38556459335405)),(55,(19901259186176/38556459335405)),(60,(3460387078144/18656351291325)),(74,(41987444473856/192782296677025)),(76,(22492516007936/18656351291325)),(78,(29851888779264/38556459335405)),(88,(19901259186176/7711291867081)),(90,(30955121115136/52576990002825))]
end ProximityPrize.SubmissionBinaryLower.B6407UniformExclusion

end Merged_Binary6407AffineDuals

-- merged module Binary6407AffineCases0
section Merged_Binary6407AffineCases0
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower B6402LinearCertificate B6407GridRouting
namespace ProximityPrize.SubmissionBinaryLower.B6407UniformExclusion
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
attribute [local irreducible] certifies base affineTarget
theorem affine_branch0 : ∃ w : Weights, certifies 10 (base (.inl .det)) w (affineTarget (.inl .det)) true=true := ⟨affine_dual0,by decide +kernel⟩
theorem affine_branch1 : ∃ w : Weights, certifies 10 (base (.inl .p0Zero)) w (affineTarget (.inl .p0Zero)) true=true := ⟨affine_dual1,by decide +kernel⟩
theorem affine_branch2 : ∃ w : Weights, certifies 21 (base (.inl (.b1c1 false false 0))) w (affineTarget (.inl (.b1c1 false false 0))) true=true := ⟨affine_dual2,by decide +kernel⟩
theorem affine_branch3 : ∃ w : Weights, certifies 21 (base (.inl (.b1c1 false false 1))) w (affineTarget (.inl (.b1c1 false false 1))) true=true := ⟨affine_dual3,by decide +kernel⟩
theorem affine_branch4 : ∃ w : Weights, certifies 21 (base (.inl (.b1c1 false false 2))) w (affineTarget (.inl (.b1c1 false false 2))) true=true := ⟨affine_dual4,by decide +kernel⟩
theorem affine_branch5 : ∃ w : Weights, certifies 21 (base (.inl (.b1c1 false false 3))) w (affineTarget (.inl (.b1c1 false false 3))) true=true := ⟨affine_dual5,by decide +kernel⟩
theorem affine_branch6 : ∃ w : Weights, certifies 21 (base (.inl (.b1c1 false false 4))) w (affineTarget (.inl (.b1c1 false false 4))) true=true := ⟨affine_dual6,by decide +kernel⟩
theorem affine_branch7 : ∃ w : Weights, certifies 21 (base (.inl (.b1c1 false false 5))) w (affineTarget (.inl (.b1c1 false false 5))) true=true := ⟨affine_dual7,by decide +kernel⟩
theorem affine_branch8 : ∃ w : Weights, certifies 21 (base (.inl (.b1c1 false true 0))) w (affineTarget (.inl (.b1c1 false true 0))) true=true := ⟨affine_dual8,by decide +kernel⟩
theorem affine_branch9 : ∃ w : Weights, certifies 21 (base (.inl (.b1c1 false true 1))) w (affineTarget (.inl (.b1c1 false true 1))) true=true := ⟨affine_dual9,by decide +kernel⟩
theorem affine_branch10 : ∃ w : Weights, certifies 21 (base (.inl (.b1c1 false true 2))) w (affineTarget (.inl (.b1c1 false true 2))) true=true := ⟨affine_dual4,by decide +kernel⟩
theorem affine_branch11 : ∃ w : Weights, certifies 21 (base (.inl (.b1c1 false true 3))) w (affineTarget (.inl (.b1c1 false true 3))) true=true := ⟨affine_dual10,by decide +kernel⟩
end ProximityPrize.SubmissionBinaryLower.B6407UniformExclusion

end Merged_Binary6407AffineCases0

-- merged module Binary6407AffineCases12
section Merged_Binary6407AffineCases12
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower B6402LinearCertificate B6407GridRouting
namespace ProximityPrize.SubmissionBinaryLower.B6407UniformExclusion
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
attribute [local irreducible] certifies base affineTarget
theorem affine_branch12 : ∃ w : Weights, certifies 21 (base (.inl (.b1c1 false true 4))) w (affineTarget (.inl (.b1c1 false true 4))) true=true := ⟨affine_dual11,by decide +kernel⟩
theorem affine_branch13 : ∃ w : Weights, certifies 21 (base (.inl (.b1c1 false true 5))) w (affineTarget (.inl (.b1c1 false true 5))) true=true := ⟨affine_dual12,by decide +kernel⟩
theorem affine_branch14 : ∃ w : Weights, certifies 21 (base (.inl (.b1c1 true false 0))) w (affineTarget (.inl (.b1c1 true false 0))) true=true := ⟨affine_dual13,by decide +kernel⟩
theorem affine_branch15 : ∃ w : Weights, certifies 21 (base (.inl (.b1c1 true false 1))) w (affineTarget (.inl (.b1c1 true false 1))) true=true := ⟨affine_dual14,by decide +kernel⟩
theorem affine_branch16 : ∃ w : Weights, certifies 21 (base (.inl (.b1c1 true false 2))) w (affineTarget (.inl (.b1c1 true false 2))) true=true := ⟨affine_dual15,by decide +kernel⟩
theorem affine_branch17 : ∃ w : Weights, certifies 21 (base (.inl (.b1c1 true false 3))) w (affineTarget (.inl (.b1c1 true false 3))) true=true := ⟨affine_dual16,by decide +kernel⟩
theorem affine_branch18 : ∃ w : Weights, certifies 21 (base (.inl (.b1c1 true false 4))) w (affineTarget (.inl (.b1c1 true false 4))) true=true := ⟨affine_dual17,by decide +kernel⟩
theorem affine_branch19 : ∃ w : Weights, certifies 21 (base (.inl (.b1c1 true false 5))) w (affineTarget (.inl (.b1c1 true false 5))) true=true := ⟨affine_dual18,by decide +kernel⟩
theorem affine_branch20 : ∃ w : Weights, certifies 21 (base (.inl (.b1c1 true true 0))) w (affineTarget (.inl (.b1c1 true true 0))) true=true := ⟨affine_dual19,by decide +kernel⟩
theorem affine_branch21 : ∃ w : Weights, certifies 21 (base (.inl (.b1c1 true true 1))) w (affineTarget (.inl (.b1c1 true true 1))) true=true := ⟨affine_dual20,by decide +kernel⟩
theorem affine_branch22 : ∃ w : Weights, certifies 21 (base (.inl (.b1c1 true true 2))) w (affineTarget (.inl (.b1c1 true true 2))) true=true := ⟨affine_dual15,by decide +kernel⟩
theorem affine_branch23 : ∃ w : Weights, certifies 21 (base (.inl (.b1c1 true true 3))) w (affineTarget (.inl (.b1c1 true true 3))) true=true := ⟨affine_dual21,by decide +kernel⟩
end ProximityPrize.SubmissionBinaryLower.B6407UniformExclusion

end Merged_Binary6407AffineCases12

-- merged module Binary6407AffineCases24
section Merged_Binary6407AffineCases24
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower B6402LinearCertificate B6407GridRouting
namespace ProximityPrize.SubmissionBinaryLower.B6407UniformExclusion
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
attribute [local irreducible] certifies base affineTarget
theorem affine_branch24 : ∃ w : Weights, certifies 21 (base (.inl (.b1c1 true true 4))) w (affineTarget (.inl (.b1c1 true true 4))) true=true := ⟨affine_dual22,by decide +kernel⟩
theorem affine_branch25 : ∃ w : Weights, certifies 21 (base (.inl (.b1c1 true true 5))) w (affineTarget (.inl (.b1c1 true true 5))) true=true := ⟨affine_dual23,by decide +kernel⟩
theorem affine_branch26 : ∃ w : Weights, certifies 49 (base (.inr ⟨false,false,0,0⟩)) w (affineTarget (.inr ⟨false,false,0,0⟩)) true=true := ⟨affine_dual24,by decide +kernel⟩
theorem affine_branch27 : ∃ w : Weights, certifies 49 (base (.inr ⟨false,false,0,1⟩)) w (affineTarget (.inr ⟨false,false,0,1⟩)) true=true := ⟨affine_dual25,by decide +kernel⟩
theorem affine_branch28 : ∃ w : Weights, certifies 49 (base (.inr ⟨false,false,0,2⟩)) w (affineTarget (.inr ⟨false,false,0,2⟩)) true=true := ⟨affine_dual26,by decide +kernel⟩
theorem affine_branch29 : ∃ w : Weights, certifies 49 (base (.inr ⟨false,false,0,3⟩)) w (affineTarget (.inr ⟨false,false,0,3⟩)) true=true := ⟨affine_dual27,by decide +kernel⟩
theorem affine_branch30 : ∃ w : Weights, certifies 49 (base (.inr ⟨false,false,0,4⟩)) w (affineTarget (.inr ⟨false,false,0,4⟩)) true=true := ⟨affine_dual28,by decide +kernel⟩
theorem affine_branch31 : ∃ w : Weights, certifies 49 (base (.inr ⟨false,false,0,5⟩)) w (affineTarget (.inr ⟨false,false,0,5⟩)) true=true := ⟨affine_dual29,by decide +kernel⟩
theorem affine_branch32 : ∃ w : Weights, certifies 49 (base (.inr ⟨false,false,0,6⟩)) w (affineTarget (.inr ⟨false,false,0,6⟩)) true=true := ⟨affine_dual30,by decide +kernel⟩
theorem affine_branch33 : ∃ w : Weights, certifies 49 (base (.inr ⟨false,false,1,0⟩)) w (affineTarget (.inr ⟨false,false,1,0⟩)) true=true := ⟨affine_dual31,by decide +kernel⟩
theorem affine_branch34 : ∃ w : Weights, certifies 49 (base (.inr ⟨false,false,1,1⟩)) w (affineTarget (.inr ⟨false,false,1,1⟩)) true=true := ⟨affine_dual32,by decide +kernel⟩
theorem affine_branch35 : ∃ w : Weights, certifies 49 (base (.inr ⟨false,false,1,2⟩)) w (affineTarget (.inr ⟨false,false,1,2⟩)) true=true := ⟨affine_dual33,by decide +kernel⟩
end ProximityPrize.SubmissionBinaryLower.B6407UniformExclusion

end Merged_Binary6407AffineCases24

-- merged module Binary6407AffineCases36
section Merged_Binary6407AffineCases36
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower B6402LinearCertificate B6407GridRouting
namespace ProximityPrize.SubmissionBinaryLower.B6407UniformExclusion
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
attribute [local irreducible] certifies base affineTarget
theorem affine_branch36 : ∃ w : Weights, certifies 49 (base (.inr ⟨false,false,1,3⟩)) w (affineTarget (.inr ⟨false,false,1,3⟩)) true=true := ⟨affine_dual27,by decide +kernel⟩
theorem affine_branch37 : ∃ w : Weights, certifies 49 (base (.inr ⟨false,false,1,4⟩)) w (affineTarget (.inr ⟨false,false,1,4⟩)) true=true := ⟨affine_dual34,by decide +kernel⟩
theorem affine_branch38 : ∃ w : Weights, certifies 49 (base (.inr ⟨false,false,1,5⟩)) w (affineTarget (.inr ⟨false,false,1,5⟩)) true=true := ⟨affine_dual35,by decide +kernel⟩
theorem affine_branch39 : ∃ w : Weights, certifies 49 (base (.inr ⟨false,false,1,6⟩)) w (affineTarget (.inr ⟨false,false,1,6⟩)) true=true := ⟨affine_dual30,by decide +kernel⟩
theorem affine_branch40 : ∃ w : Weights, certifies 49 (base (.inr ⟨false,false,2,0⟩)) w (affineTarget (.inr ⟨false,false,2,0⟩)) true=true := ⟨affine_dual36,by decide +kernel⟩
theorem affine_branch41 : ∃ w : Weights, certifies 49 (base (.inr ⟨false,false,2,1⟩)) w (affineTarget (.inr ⟨false,false,2,1⟩)) true=true := ⟨affine_dual37,by decide +kernel⟩
theorem affine_branch42 : ∃ w : Weights, certifies 49 (base (.inr ⟨false,false,2,2⟩)) w (affineTarget (.inr ⟨false,false,2,2⟩)) true=true := ⟨affine_dual26,by decide +kernel⟩
theorem affine_branch43 : ∃ w : Weights, certifies 49 (base (.inr ⟨false,false,2,3⟩)) w (affineTarget (.inr ⟨false,false,2,3⟩)) true=true := ⟨affine_dual27,by decide +kernel⟩
theorem affine_branch44 : ∃ w : Weights, certifies 49 (base (.inr ⟨false,false,2,4⟩)) w (affineTarget (.inr ⟨false,false,2,4⟩)) true=true := ⟨affine_dual38,by decide +kernel⟩
theorem affine_branch45 : ∃ w : Weights, certifies 49 (base (.inr ⟨false,false,2,5⟩)) w (affineTarget (.inr ⟨false,false,2,5⟩)) true=true := ⟨affine_dual39,by decide +kernel⟩
theorem affine_branch46 : ∃ w : Weights, certifies 49 (base (.inr ⟨false,false,2,6⟩)) w (affineTarget (.inr ⟨false,false,2,6⟩)) true=true := ⟨affine_dual30,by decide +kernel⟩
theorem affine_branch47 : ∃ w : Weights, certifies 49 (base (.inr ⟨false,true,0,0⟩)) w (affineTarget (.inr ⟨false,true,0,0⟩)) true=true := ⟨affine_dual40,by decide +kernel⟩
end ProximityPrize.SubmissionBinaryLower.B6407UniformExclusion

end Merged_Binary6407AffineCases36

-- merged module Binary6407AffineCases48
section Merged_Binary6407AffineCases48
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower B6402LinearCertificate B6407GridRouting
namespace ProximityPrize.SubmissionBinaryLower.B6407UniformExclusion
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
attribute [local irreducible] certifies base affineTarget
theorem affine_branch48 : ∃ w : Weights, certifies 49 (base (.inr ⟨false,true,0,1⟩)) w (affineTarget (.inr ⟨false,true,0,1⟩)) true=true := ⟨affine_dual41,by decide +kernel⟩
theorem affine_branch49 : ∃ w : Weights, certifies 49 (base (.inr ⟨false,true,0,2⟩)) w (affineTarget (.inr ⟨false,true,0,2⟩)) true=true := ⟨affine_dual42,by decide +kernel⟩
theorem affine_branch50 : ∃ w : Weights, certifies 49 (base (.inr ⟨false,true,0,3⟩)) w (affineTarget (.inr ⟨false,true,0,3⟩)) true=true := ⟨affine_dual30,by decide +kernel⟩
theorem affine_branch51 : ∃ w : Weights, certifies 49 (base (.inr ⟨false,true,0,4⟩)) w (affineTarget (.inr ⟨false,true,0,4⟩)) true=true := ⟨affine_dual43,by decide +kernel⟩
theorem affine_branch52 : ∃ w : Weights, certifies 49 (base (.inr ⟨false,true,0,5⟩)) w (affineTarget (.inr ⟨false,true,0,5⟩)) true=true := ⟨affine_dual44,by decide +kernel⟩
theorem affine_branch53 : ∃ w : Weights, certifies 49 (base (.inr ⟨false,true,0,6⟩)) w (affineTarget (.inr ⟨false,true,0,6⟩)) true=true := ⟨affine_dual45,by decide +kernel⟩
theorem affine_branch54 : ∃ w : Weights, certifies 49 (base (.inr ⟨false,true,1,0⟩)) w (affineTarget (.inr ⟨false,true,1,0⟩)) true=true := ⟨affine_dual46,by decide +kernel⟩
theorem affine_branch55 : ∃ w : Weights, certifies 49 (base (.inr ⟨false,true,1,1⟩)) w (affineTarget (.inr ⟨false,true,1,1⟩)) true=true := ⟨affine_dual47,by decide +kernel⟩
theorem affine_branch56 : ∃ w : Weights, certifies 49 (base (.inr ⟨false,true,1,2⟩)) w (affineTarget (.inr ⟨false,true,1,2⟩)) true=true := ⟨affine_dual48,by decide +kernel⟩
theorem affine_branch57 : ∃ w : Weights, certifies 49 (base (.inr ⟨false,true,1,3⟩)) w (affineTarget (.inr ⟨false,true,1,3⟩)) true=true := ⟨affine_dual30,by decide +kernel⟩
theorem affine_branch58 : ∃ w : Weights, certifies 49 (base (.inr ⟨false,true,1,4⟩)) w (affineTarget (.inr ⟨false,true,1,4⟩)) true=true := ⟨affine_dual49,by decide +kernel⟩
theorem affine_branch59 : ∃ w : Weights, certifies 49 (base (.inr ⟨false,true,1,5⟩)) w (affineTarget (.inr ⟨false,true,1,5⟩)) true=true := ⟨affine_dual50,by decide +kernel⟩
end ProximityPrize.SubmissionBinaryLower.B6407UniformExclusion

end Merged_Binary6407AffineCases48

-- merged module Binary6407AffineCases60
section Merged_Binary6407AffineCases60
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower B6402LinearCertificate B6407GridRouting
namespace ProximityPrize.SubmissionBinaryLower.B6407UniformExclusion
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
attribute [local irreducible] certifies base affineTarget
theorem affine_branch60 : ∃ w : Weights, certifies 49 (base (.inr ⟨false,true,1,6⟩)) w (affineTarget (.inr ⟨false,true,1,6⟩)) true=true := ⟨affine_dual45,by decide +kernel⟩
theorem affine_branch61 : ∃ w : Weights, certifies 49 (base (.inr ⟨false,true,2,0⟩)) w (affineTarget (.inr ⟨false,true,2,0⟩)) true=true := ⟨affine_dual51,by decide +kernel⟩
theorem affine_branch62 : ∃ w : Weights, certifies 49 (base (.inr ⟨false,true,2,1⟩)) w (affineTarget (.inr ⟨false,true,2,1⟩)) true=true := ⟨affine_dual52,by decide +kernel⟩
theorem affine_branch63 : ∃ w : Weights, certifies 49 (base (.inr ⟨false,true,2,2⟩)) w (affineTarget (.inr ⟨false,true,2,2⟩)) true=true := ⟨affine_dual48,by decide +kernel⟩
theorem affine_branch64 : ∃ w : Weights, certifies 49 (base (.inr ⟨false,true,2,3⟩)) w (affineTarget (.inr ⟨false,true,2,3⟩)) true=true := ⟨affine_dual30,by decide +kernel⟩
theorem affine_branch65 : ∃ w : Weights, certifies 49 (base (.inr ⟨false,true,2,4⟩)) w (affineTarget (.inr ⟨false,true,2,4⟩)) true=true := ⟨affine_dual53,by decide +kernel⟩
theorem affine_branch66 : ∃ w : Weights, certifies 49 (base (.inr ⟨false,true,2,5⟩)) w (affineTarget (.inr ⟨false,true,2,5⟩)) true=true := ⟨affine_dual54,by decide +kernel⟩
theorem affine_branch67 : ∃ w : Weights, certifies 49 (base (.inr ⟨false,true,2,6⟩)) w (affineTarget (.inr ⟨false,true,2,6⟩)) true=true := ⟨affine_dual45,by decide +kernel⟩
theorem affine_branch68 : ∃ w : Weights, certifies 49 (base (.inr ⟨true,false,0,0⟩)) w (affineTarget (.inr ⟨true,false,0,0⟩)) true=true := ⟨affine_dual55,by decide +kernel⟩
theorem affine_branch69 : ∃ w : Weights, certifies 49 (base (.inr ⟨true,false,0,1⟩)) w (affineTarget (.inr ⟨true,false,0,1⟩)) true=true := ⟨affine_dual56,by decide +kernel⟩
theorem affine_branch70 : ∃ w : Weights, certifies 49 (base (.inr ⟨true,false,0,2⟩)) w (affineTarget (.inr ⟨true,false,0,2⟩)) true=true := ⟨affine_dual57,by decide +kernel⟩
theorem affine_branch71 : ∃ w : Weights, certifies 49 (base (.inr ⟨true,false,0,3⟩)) w (affineTarget (.inr ⟨true,false,0,3⟩)) true=true := ⟨affine_dual58,by decide +kernel⟩
end ProximityPrize.SubmissionBinaryLower.B6407UniformExclusion

end Merged_Binary6407AffineCases60

-- merged module Binary6407AffineCases72
section Merged_Binary6407AffineCases72
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower B6402LinearCertificate B6407GridRouting
namespace ProximityPrize.SubmissionBinaryLower.B6407UniformExclusion
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
attribute [local irreducible] certifies base affineTarget
theorem affine_branch72 : ∃ w : Weights, certifies 49 (base (.inr ⟨true,false,0,4⟩)) w (affineTarget (.inr ⟨true,false,0,4⟩)) true=true := ⟨affine_dual59,by decide +kernel⟩
theorem affine_branch73 : ∃ w : Weights, certifies 49 (base (.inr ⟨true,false,0,5⟩)) w (affineTarget (.inr ⟨true,false,0,5⟩)) true=true := ⟨affine_dual60,by decide +kernel⟩
theorem affine_branch74 : ∃ w : Weights, certifies 49 (base (.inr ⟨true,false,0,6⟩)) w (affineTarget (.inr ⟨true,false,0,6⟩)) true=true := ⟨affine_dual61,by decide +kernel⟩
theorem affine_branch75 : ∃ w : Weights, certifies 49 (base (.inr ⟨true,false,1,0⟩)) w (affineTarget (.inr ⟨true,false,1,0⟩)) true=true := ⟨affine_dual62,by decide +kernel⟩
theorem affine_branch76 : ∃ w : Weights, certifies 49 (base (.inr ⟨true,false,1,1⟩)) w (affineTarget (.inr ⟨true,false,1,1⟩)) true=true := ⟨affine_dual63,by decide +kernel⟩
theorem affine_branch77 : ∃ w : Weights, certifies 49 (base (.inr ⟨true,false,1,2⟩)) w (affineTarget (.inr ⟨true,false,1,2⟩)) true=true := ⟨affine_dual64,by decide +kernel⟩
theorem affine_branch78 : ∃ w : Weights, certifies 49 (base (.inr ⟨true,false,1,3⟩)) w (affineTarget (.inr ⟨true,false,1,3⟩)) true=true := ⟨affine_dual58,by decide +kernel⟩
theorem affine_branch79 : ∃ w : Weights, certifies 49 (base (.inr ⟨true,false,1,4⟩)) w (affineTarget (.inr ⟨true,false,1,4⟩)) true=true := ⟨affine_dual65,by decide +kernel⟩
theorem affine_branch80 : ∃ w : Weights, certifies 49 (base (.inr ⟨true,false,1,5⟩)) w (affineTarget (.inr ⟨true,false,1,5⟩)) true=true := ⟨affine_dual66,by decide +kernel⟩
theorem affine_branch81 : ∃ w : Weights, certifies 49 (base (.inr ⟨true,false,1,6⟩)) w (affineTarget (.inr ⟨true,false,1,6⟩)) true=true := ⟨affine_dual61,by decide +kernel⟩
theorem affine_branch82 : ∃ w : Weights, certifies 49 (base (.inr ⟨true,false,2,0⟩)) w (affineTarget (.inr ⟨true,false,2,0⟩)) true=true := ⟨affine_dual67,by decide +kernel⟩
theorem affine_branch83 : ∃ w : Weights, certifies 49 (base (.inr ⟨true,false,2,1⟩)) w (affineTarget (.inr ⟨true,false,2,1⟩)) true=true := ⟨affine_dual68,by decide +kernel⟩
end ProximityPrize.SubmissionBinaryLower.B6407UniformExclusion

end Merged_Binary6407AffineCases72

-- merged module Binary6407AffineCases84
section Merged_Binary6407AffineCases84
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower B6402LinearCertificate B6407GridRouting
namespace ProximityPrize.SubmissionBinaryLower.B6407UniformExclusion
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
attribute [local irreducible] certifies base affineTarget
theorem affine_branch84 : ∃ w : Weights, certifies 49 (base (.inr ⟨true,false,2,2⟩)) w (affineTarget (.inr ⟨true,false,2,2⟩)) true=true := ⟨affine_dual57,by decide +kernel⟩
theorem affine_branch85 : ∃ w : Weights, certifies 49 (base (.inr ⟨true,false,2,3⟩)) w (affineTarget (.inr ⟨true,false,2,3⟩)) true=true := ⟨affine_dual58,by decide +kernel⟩
theorem affine_branch86 : ∃ w : Weights, certifies 49 (base (.inr ⟨true,false,2,4⟩)) w (affineTarget (.inr ⟨true,false,2,4⟩)) true=true := ⟨affine_dual69,by decide +kernel⟩
theorem affine_branch87 : ∃ w : Weights, certifies 49 (base (.inr ⟨true,false,2,5⟩)) w (affineTarget (.inr ⟨true,false,2,5⟩)) true=true := ⟨affine_dual70,by decide +kernel⟩
theorem affine_branch88 : ∃ w : Weights, certifies 49 (base (.inr ⟨true,false,2,6⟩)) w (affineTarget (.inr ⟨true,false,2,6⟩)) true=true := ⟨affine_dual61,by decide +kernel⟩
theorem affine_branch89 : ∃ w : Weights, certifies 49 (base (.inr ⟨true,true,0,0⟩)) w (affineTarget (.inr ⟨true,true,0,0⟩)) true=true := ⟨affine_dual71,by decide +kernel⟩
theorem affine_branch90 : ∃ w : Weights, certifies 49 (base (.inr ⟨true,true,0,1⟩)) w (affineTarget (.inr ⟨true,true,0,1⟩)) true=true := ⟨affine_dual72,by decide +kernel⟩
theorem affine_branch91 : ∃ w : Weights, certifies 49 (base (.inr ⟨true,true,0,2⟩)) w (affineTarget (.inr ⟨true,true,0,2⟩)) true=true := ⟨affine_dual73,by decide +kernel⟩
theorem affine_branch92 : ∃ w : Weights, certifies 49 (base (.inr ⟨true,true,0,3⟩)) w (affineTarget (.inr ⟨true,true,0,3⟩)) true=true := ⟨affine_dual61,by decide +kernel⟩
theorem affine_branch93 : ∃ w : Weights, certifies 49 (base (.inr ⟨true,true,0,4⟩)) w (affineTarget (.inr ⟨true,true,0,4⟩)) true=true := ⟨affine_dual74,by decide +kernel⟩
theorem affine_branch94 : ∃ w : Weights, certifies 49 (base (.inr ⟨true,true,0,5⟩)) w (affineTarget (.inr ⟨true,true,0,5⟩)) true=true := ⟨affine_dual75,by decide +kernel⟩
theorem affine_branch95 : ∃ w : Weights, certifies 49 (base (.inr ⟨true,true,0,6⟩)) w (affineTarget (.inr ⟨true,true,0,6⟩)) true=true := ⟨affine_dual76,by decide +kernel⟩
end ProximityPrize.SubmissionBinaryLower.B6407UniformExclusion

end Merged_Binary6407AffineCases84

-- merged module Binary6407AffineCases96
section Merged_Binary6407AffineCases96
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower B6402LinearCertificate B6407GridRouting
namespace ProximityPrize.SubmissionBinaryLower.B6407UniformExclusion
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
attribute [local irreducible] certifies base affineTarget
theorem affine_branch96 : ∃ w : Weights, certifies 49 (base (.inr ⟨true,true,1,0⟩)) w (affineTarget (.inr ⟨true,true,1,0⟩)) true=true := ⟨affine_dual77,by decide +kernel⟩
theorem affine_branch97 : ∃ w : Weights, certifies 49 (base (.inr ⟨true,true,1,1⟩)) w (affineTarget (.inr ⟨true,true,1,1⟩)) true=true := ⟨affine_dual78,by decide +kernel⟩
theorem affine_branch98 : ∃ w : Weights, certifies 49 (base (.inr ⟨true,true,1,2⟩)) w (affineTarget (.inr ⟨true,true,1,2⟩)) true=true := ⟨affine_dual73,by decide +kernel⟩
theorem affine_branch99 : ∃ w : Weights, certifies 49 (base (.inr ⟨true,true,1,3⟩)) w (affineTarget (.inr ⟨true,true,1,3⟩)) true=true := ⟨affine_dual61,by decide +kernel⟩
theorem affine_branch100 : ∃ w : Weights, certifies 49 (base (.inr ⟨true,true,1,4⟩)) w (affineTarget (.inr ⟨true,true,1,4⟩)) true=true := ⟨affine_dual79,by decide +kernel⟩
theorem affine_branch101 : ∃ w : Weights, certifies 49 (base (.inr ⟨true,true,1,5⟩)) w (affineTarget (.inr ⟨true,true,1,5⟩)) true=true := ⟨affine_dual80,by decide +kernel⟩
theorem affine_branch102 : ∃ w : Weights, certifies 49 (base (.inr ⟨true,true,1,6⟩)) w (affineTarget (.inr ⟨true,true,1,6⟩)) true=true := ⟨affine_dual76,by decide +kernel⟩
theorem affine_branch103 : ∃ w : Weights, certifies 49 (base (.inr ⟨true,true,2,0⟩)) w (affineTarget (.inr ⟨true,true,2,0⟩)) true=true := ⟨affine_dual77,by decide +kernel⟩
theorem affine_branch104 : ∃ w : Weights, certifies 49 (base (.inr ⟨true,true,2,1⟩)) w (affineTarget (.inr ⟨true,true,2,1⟩)) true=true := ⟨affine_dual81,by decide +kernel⟩
theorem affine_branch105 : ∃ w : Weights, certifies 49 (base (.inr ⟨true,true,2,2⟩)) w (affineTarget (.inr ⟨true,true,2,2⟩)) true=true := ⟨affine_dual73,by decide +kernel⟩
theorem affine_branch106 : ∃ w : Weights, certifies 49 (base (.inr ⟨true,true,2,3⟩)) w (affineTarget (.inr ⟨true,true,2,3⟩)) true=true := ⟨affine_dual61,by decide +kernel⟩
theorem affine_branch107 : ∃ w : Weights, certifies 49 (base (.inr ⟨true,true,2,4⟩)) w (affineTarget (.inr ⟨true,true,2,4⟩)) true=true := ⟨affine_dual82,by decide +kernel⟩
end ProximityPrize.SubmissionBinaryLower.B6407UniformExclusion

end Merged_Binary6407AffineCases96

-- merged module Binary6407AffineCases108
section Merged_Binary6407AffineCases108
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower B6402LinearCertificate B6407GridRouting
namespace ProximityPrize.SubmissionBinaryLower.B6407UniformExclusion
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
attribute [local irreducible] certifies base affineTarget
theorem affine_branch108 : ∃ w : Weights, certifies 49 (base (.inr ⟨true,true,2,5⟩)) w (affineTarget (.inr ⟨true,true,2,5⟩)) true=true := ⟨affine_dual80,by decide +kernel⟩
theorem affine_branch109 : ∃ w : Weights, certifies 49 (base (.inr ⟨true,true,2,6⟩)) w (affineTarget (.inr ⟨true,true,2,6⟩)) true=true := ⟨affine_dual76,by decide +kernel⟩
end ProximityPrize.SubmissionBinaryLower.B6407UniformExclusion

end Merged_Binary6407AffineCases108

-- merged module Binary6407AffineBank
section Merged_Binary6407AffineBank
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower B6402LinearCertificate B6407GridRouting
namespace ProximityPrize.SubmissionBinaryLower.B6407UniformExclusion
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
attribute [local irreducible] certifies base affineTarget
theorem affineBank : AffineBank := by
  intro br valid
  rcases br with a | b
  · cases a with
    | det => exact affine_branch0
    | p0Zero => exact affine_branch1
    | p0 _ _ _ _ => exact False.elim valid
    | b1c1 r v i =>
      change i<6 at valid
      cases r <;> cases v <;> interval_cases i
      · exact affine_branch2
      · exact affine_branch3
      · exact affine_branch4
      · exact affine_branch5
      · exact affine_branch6
      · exact affine_branch7
      · exact affine_branch8
      · exact affine_branch9
      · exact affine_branch10
      · exact affine_branch11
      · exact affine_branch12
      · exact affine_branch13
      · exact affine_branch14
      · exact affine_branch15
      · exact affine_branch16
      · exact affine_branch17
      · exact affine_branch18
      · exact affine_branch19
      · exact affine_branch20
      · exact affine_branch21
      · exact affine_branch22
      · exact affine_branch23
      · exact affine_branch24
      · exact affine_branch25
  · rcases b with ⟨r,v,q,o⟩
    change q<3 ∧ o<7 at valid
    obtain ⟨hq,ho⟩ := valid
    cases r <;> cases v <;> interval_cases q <;> interval_cases o
    · exact affine_branch26
    · exact affine_branch27
    · exact affine_branch28
    · exact affine_branch29
    · exact affine_branch30
    · exact affine_branch31
    · exact affine_branch32
    · exact affine_branch33
    · exact affine_branch34
    · exact affine_branch35
    · exact affine_branch36
    · exact affine_branch37
    · exact affine_branch38
    · exact affine_branch39
    · exact affine_branch40
    · exact affine_branch41
    · exact affine_branch42
    · exact affine_branch43
    · exact affine_branch44
    · exact affine_branch45
    · exact affine_branch46
    · exact affine_branch47
    · exact affine_branch48
    · exact affine_branch49
    · exact affine_branch50
    · exact affine_branch51
    · exact affine_branch52
    · exact affine_branch53
    · exact affine_branch54
    · exact affine_branch55
    · exact affine_branch56
    · exact affine_branch57
    · exact affine_branch58
    · exact affine_branch59
    · exact affine_branch60
    · exact affine_branch61
    · exact affine_branch62
    · exact affine_branch63
    · exact affine_branch64
    · exact affine_branch65
    · exact affine_branch66
    · exact affine_branch67
    · exact affine_branch68
    · exact affine_branch69
    · exact affine_branch70
    · exact affine_branch71
    · exact affine_branch72
    · exact affine_branch73
    · exact affine_branch74
    · exact affine_branch75
    · exact affine_branch76
    · exact affine_branch77
    · exact affine_branch78
    · exact affine_branch79
    · exact affine_branch80
    · exact affine_branch81
    · exact affine_branch82
    · exact affine_branch83
    · exact affine_branch84
    · exact affine_branch85
    · exact affine_branch86
    · exact affine_branch87
    · exact affine_branch88
    · exact affine_branch89
    · exact affine_branch90
    · exact affine_branch91
    · exact affine_branch92
    · exact affine_branch93
    · exact affine_branch94
    · exact affine_branch95
    · exact affine_branch96
    · exact affine_branch97
    · exact affine_branch98
    · exact affine_branch99
    · exact affine_branch100
    · exact affine_branch101
    · exact affine_branch102
    · exact affine_branch103
    · exact affine_branch104
    · exact affine_branch105
    · exact affine_branch106
    · exact affine_branch107
    · exact affine_branch108
    · exact affine_branch109
end ProximityPrize.SubmissionBinaryLower.B6407UniformExclusion

end Merged_Binary6407AffineBank
