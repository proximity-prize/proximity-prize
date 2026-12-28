import ProximityPrize.SubmissionBinaryLower.PriceBlock85x10
import ProximityPrize.SubmissionBinaryLower.PriceMix74
import ProximityPrize.SubmissionBinaryLower.PriceRows85
import ProximityPrize.SubmissionBinaryLower.Rates85AnyGAux70
import ProximityPrize.SubmissionBinaryLower.Rates85LLPrice69
import ProximityPrize.SubmissionBinaryLower.Rates85Ledger65_s6_big_01
import ProximityPrize.SubmissionBinaryLower.Rates85Ledger65_s6_range_01
import ProximityPrize.SubmissionBinaryLower.Rates85LocalJointG256Price72D
import ProximityPrize.SubmissionBinaryLower.Rates85LocalJointG256Price72E
import ProximityPrize.SubmissionBinaryLower.Rates85LongDueArc70
import ProximityPrize.SubmissionBinaryLower.Rates85ScoreJoin60
import ProximityPrize.SubmissionBinaryLower.Rates85StationaryE256Bound64
import ProximityPrize.SubmissionBinaryLower.Rates85TEdgeCost4x70
import ProximityPrize.SubmissionBinaryLower.Rates85TLongLow69
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
open ube.ubf

private abbrev T0 (g:ℤ) (z:Site74) (d:Line53):=d.total g z.db (2*z.dt+z.du) z.back z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr
theorem uAUA (z:Site74) (pay:∀ (d:Line53),ub6 .p 512 d → 0≤T0 512 z d):F943 z:=by
 have h:=pay ⟨14803956828292252,2199737959605672,-35195807353690752,8675854391027740,8922049285817636,-17597903676845376,-5714229980198796,0,822823355635462,13190346467295608,0,1103909624972048,-4251138356733406,0,166465000477489,324481758394654,435305513273248⟩ ⟨by decide,by decide,by decide,(uAYc (P:=512) (by decide))⟩
 dsimp only [F943,holds,coords,R943,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAgt (z:Site74) (pay:∀ (d:Line53),ub6 .p 1024 d → 0≤T0 1024 z d):F944 z:=by
 have h:=pay ⟨14803956828292252,2199737959605672,-35195807353690752,8675854391027740,8922049285817636,-17597903676845376,-5714229980198796,0,822823355635462,13190346467295608,0,1103909624972048,-4251138356733406,0,166465000477489,324481758394654,435305513273248⟩ ⟨by decide,by decide,by decide,(uAYc (P:=1024) (by decide))⟩
 dsimp only [F944,holds,coords,R944,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAUB (z:Site74) (pay:∀ (d:Line53),ub6 .p 2048 d → 0≤T0 2048 z d):F945 z:=by
 have h:=pay ⟨14803956828292252,2199737959605672,-35195807353690752,8675854391027740,8922049285817636,-17597903676845376,-5714229980198796,0,822823355635462,13190346467295608,0,1103909624972048,-4251138356733406,0,166465000477489,324481758394654,435305513273248⟩ ⟨by decide,by decide,by decide,(uAYc (P:=2048) (by decide))⟩
 dsimp only [F945,holds,coords,R945,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAUC (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 64 d C → 0≤T0 64 z d+C*z.mix):F946 z:=by
 have h:=pay ⟨40238834918133632,36755116199082240,-52259985089446144,11699148438212280,24490552836044200,-36189701274256480,-8420269020854536,0,1461076413078462,52259985089446144,536635443226304,781621189047008,-12983973540585944,0,1244574383026055,0,0⟩ (1334279334746954) ⟨by decide,by decide,by decide,uBRo⟩
 dsimp only [F946,holds,coords,R946,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1/2:ℚ)*h
theorem uAUD (z:Site74) (pay:∀ (d:Line53),ub6 .p 16 d → 0≤T0 16 z d):F947 z:=by
 have h:=pay ⟨17138279413758080,17138279413758080,-34966907842649888,8836134430600312,9516582896591376,-18352717327191688,-6563618171424280,0,1917646124325648,19567155240625296,0,0,-4374920401854298,0,222610341632581,488367496711020,336562757531819⟩ ⟨by decide,by decide,by decide,uBSf⟩
 dsimp only [F947,holds,coords,R947,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uyu (z:Site74) (pay:∀ (d:Line53),ub6 .g 512 d → 0≤T0 512 z d):F948 z:=by
 have h:=pay ⟨107527772848230400,0,-301280646565324800,66558962283745800,84081360998916600,-150640323282662400,-40968810564484600,0,2699205161424491,74777351141520384,0,21556275217216000,-44477084255235782,0,4328095883456650,0,3025407376533900⟩ ⟨by decide,by decide,by decide,uBR9⟩
 dsimp only [F948,holds,coords,R948,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAzG (z:Site74) (pay:∀ (d:Line53),ub6 .g 1024 d → 0≤T0 1024 z d):F949 z:=by
 have h:=pay ⟨2094931868703832064,2094931868703832064,-5898343508365637632,1294326688974542644,1654845065208276172,-2949171754182818816,-800605179729289420,0,54420533233798232,1353196581775112192,0,0,-874603765263881276,0,83740001551829165,0,59960417672951624⟩ ⟨by decide,by decide,by decide,uBRw⟩
 dsimp only [F949,holds,coords,R949,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1/2:ℚ)*h
theorem uAzH (z:Site74) (pay:∀ (d:Line53),ub6 .a 256 d → 0≤T0 256 z d):F950 z:=by
 have h:=pay ⟨1329487084979865600,0,-4414364780906764800,1113977813078096400,1093204577375286000,-900815666278742272,-215509271901769200,0,681286822934907713,0,0,438847652736758400,-1038604092518346338,327061025685265500,55260460553644500,0,54510170947544250⟩ ⟨by decide,by decide,by decide,uBQk⟩
 dsimp only [F950,holds,coords,R950,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uwz (z:Site74) (pay:∀ (d:Line53),ub6 .g 1024 d → 0≤T0 1024 z d):F951 z:=by
 have h:=pay ⟨1871996560201537536,0,-5251474460037371904,1157787829683142320,1467949400335543632,-2625737230018685952,-714208730518395216,0,47620012528588093,1223886272522319872,0,376870334908574208,-775581318963117776,0,73755347806292022,0,53465871993417936⟩ ⟨by decide,by decide,by decide,uBRv⟩
 dsimp only [F951,holds,coords,R951,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAUE (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .skip 32 d C → 0≤T0 32 z d+C*z.mix):F952 z:=by
 have h:=pay ⟨3297687331909360588969451136,3297687331909360588969451136,-5898310685107628602897352064,598910973725664814630120208,2350244368828149486818555824,-2949155342553814301448676032,-749657815183310835617470384,0,333228165618609309934891216,5898310685107628602897352064,80029327682241932560054272,117900348817588561360794240,-1104317287239461175327752672,0,86191401389950028096441960,2919884197939389348948247,83421336565093654988348899⟩ (0) ⟨by decide,by decide,by decide,uBRk⟩
 dsimp only [F952,holds,coords,R952,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAzI (z:Site74) (pay:∀ (d:Line53),ub6 .a 64 d → 0≤T0 64 z d):F953 z:=by
 have h:=pay ⟨6795913303973451082526313984,8308214524840706917287233120,-35455410786661863284835998720,6634832593518797804456265740,11092872799812133837961733620,-17727705393330931642417999360,-161080710454653278070048244,0,4924117959572970235033372064,2404351405836921871089366016,410076131230431323514022528,1011163982689661791286364032,-10218754482088914372123180448,2474389439277498446747376300,661905162591064770278192083,461720077843636391380657122,412398239879583074457896050⟩ ⟨by decide,by decide,by decide,uBQg⟩
 dsimp only [F953,holds,coords,R953,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1/2:ℚ)*h
theorem uAAx (z:Site74) (pay:∀ (d:Line53),ub6 .g 1024 d → 0≤T0 1024 z d):F954 z:=by
 have h:=pay ⟨157342055800228050187422318592,157342055800228050187422318592,-302225529968836953971723091968,-13062379834254186821135335824,242846172718786688900708041104,-229783792884532502079572705280,-13062379834254186821135335824,0,10577876933961377272133276743,-5614472067418659020800000,11667518102208095012941873152,17383253126266684910900391936,-131211549104811292095439555412,0,13129607050469806478058302328,8529079978857113355537686198,5900654049915956050569720834⟩ ⟨by decide,by decide,by decide,uBRg⟩
 dsimp only [F954,holds,coords,R954,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAzJ (z:Site74) (pay:∀ (d:Line53),ub6 .g 256 d → 0≤T0 256 z d):F955 z:=by
 have h:=pay ⟨615407334101410982655693035520,615407334101410982655693035520,-1018536755694036415753963545600,271170907690022412608420184072,467989777792644424963418173944,-739160685482666837571838358016,-177881106282646314142259892216,0,483417301470452965487436526556,1478321370965333675143676716032,5366300649314266319516547072,7987769357312614808935549952,-250858883624396042863132292334,0,23708667917746600846433715252,1005145856438149363665035781,17000974931566132376266924887⟩ ⟨by decide,by decide,by decide,uBRj⟩
 dsimp only [F955,holds,coords,R955,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAzK (z:Site74) (pay:∀ (d:Line53),ub6 .even 512 d → 0≤T0 512 z d):F956 z:=by
 have h:=pay ⟨2074048618527553685310542645760,2074048618527553685310542645760,-3639081642031861594372710356480,1034234694878738065663238484500,785306126137192731523116693740,-1819540821015930797186355178240,-1039813923648815619647304161260,4015593658414468750639674124824,255501858021392816807757501315,-56614021042290260517632000,0,-7903933418073126057217254515888,3056815698291699608052119810,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBRJ⟩⟩
 dsimp only [F956,holds,coords,R956,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uCL8 (z:Site74) (pay:∀ (d:Line53),ub6 .even 256 d → 0≤T0 256 z d):F957 z:=by
 have h:=pay ⟨23418515923334934294565847462400,23418515923334934294565847462400,-41025137383944410443035061248000,11669194350940958933959647304200,8843374341031246287557883319800,-20512568691972205221517530624000,-11749321572393975360606200158200,22270918116252854814343583001012,2882909425395613552122563011125,-314828639564355806689728000,0,-25161525221367743641658509197088,68777094879879064469827748100,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBRI⟩⟩
 dsimp only [F957,holds,coords,R957,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAzL (z:Site74) (pay:∀ (d:Line53),ub6 .even 1024 d → 0≤T0 1024 z d):F958 z:=by
 have h:=pay ⟨952612279248647440946842887993360,431402113313013471798620516782080,-754558641417450303237513907558400,215648588164588801282347571314680,161630732544136350336409382464520,-377279320708725151618756953779200,-215753525148424670516272945467400,1789992668366126252622495377675862,53754331154567493087433787457830,-25203805401791029333204352000,0,-3479568776602619827605372035910150,315607160068201779754127534305,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,uBRH⟩⟩
 dsimp only [F958,holds,coords,R958,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)*h
theorem uAgu (z:Site74) (pay:∀ (d:Line53),ub6 .a 256 d → 0≤T0 256 z d):F959 z:=by
 have h:=pay ⟨37509918576056273123144591870246400,37509918576056273123144591870246400,-242298112333844351493334001953336320,37509918576056273123144591870246400,83639137590865902623522409106421760,-121149056166922175746667000976668160,0,0,16667744711099026186152191033516045,-10112828540025129987189766113280,4181956879543295131176120455321088,6272935319314942696764180682981632,-73260772012460337741625578152404772,11558367163883244346779086023474962,5876637043933603481387340546799308,8260162920471966528181840975681920,1670363561590005912515032606721910⟩ ⟨by decide,by decide,by decide,uBQe⟩
 dsimp only [F959,holds,coords,R959,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAgv (z:Site74) (pay:∀ (d:Line53),ub6 .g 512 d → 0≤T0 512 z d):F960 z:=by
 have h:=pay ⟨6158175166527164904701601945538541568,0,-235676789234520096494447436333004107776,-2488442724890581216945764709466456696,120326837342150629464169482875968510584,-117838394617260048247223718166502053888,-8646617891417746121647366655004998264,0,334051747177041949322399329332628364340,380861074520472844839726187420256673792,5584010972536644167126105811048175616,8351667573750300651123201859838041728,-65171302114368609786737373650856048514,0,6562826903944971392215716642412581232,3927375259594416398332891687184303393,3015318746645052780319536891072534823⟩ ⟨by decide,by decide,by decide,uBRl⟩
 dsimp only [F960,holds,coords,R960,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAgw (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 64 d C → 0≤T0 64 z d+C*z.mix):F961 z:=by
 have h:=pay ⟨351421925962677513622203242999396598848,351421925962677513622203242999396598848,-504995637974850924960315395794441008448,85536851493377993244059939293229243468,228438679035900041090188639170128064692,-313975530529278034334248578463357308160,10051822236107772325841085279683152332,0,102336495606992044503218396440750646621,552466031801285847750278302913168525184,8443098114895627523117787107796363392,12297555949956674870628081222225137984,-204026596065463531211889619968017545830,52998871417132332735975898406987618316,11823989496632938320438924557281956357,0,2692606615122327343354908413491186068⟩ (8833145236188722122662649734497936386) ⟨by decide,by decide,by decide,uBRm⟩
 dsimp only [F961,holds,coords,R961,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAFh (z:Site74) (pay:∀ (d:Line53),ub6 .g 128 d → 0≤T0 128 z d):F962 z:=by
 have h:=pay ⟨303488856887373598110081999797379607785566208,303488856887373598110081999797379607785566208,-332994717973646031259673305333235958542496256,-14019345778968587444217415865550108300478104,180516704765791603074054068532168087571726232,-166497358986823015629836652666617979271248128,-14019345778968587444217415865550108300478104,0,33414598861862890066504135867614514935827532,349855210022944564488011194210868158975027712,8430246024649266614168944438816100216265728,12501671661553741967602809650744330434348608,-90455414318574207991056233351179523253837222,0,9088858995324990568400893223098608045661488,4021596139060876812319702542412646060424607,4670576657787957253388172536838572543324161⟩ ⟨by decide,by decide,by decide,uBRh⟩
 dsimp only [F962,holds,coords,R962,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
theorem uAzM (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .aux 256 d C → 0≤T0 256 z d+C*z.mix):F963 z:=by
 have h:=pay ⟨1274143165875716241897211328318789488698981726208,1274143165875716241897211328318789488698981726208,-4265196694009186284983336380302011823406233903104,656428261200798310581081821796721962334426317840,1476170085803794831910586368354283949368690633712,-2132598347004593142491668190151005911703116951552,-6423320897115200384140037985431215980367356912,0,297988373568568793144666034815220549097436543261,5269161013738823471952116864054944071459153255936,73487338245333981576322316518442636669416163840,132277208841601166837380169733196746004949094912,-1297500257561420015493455576377118000612155757080,201333377192061601663721145148560655875524220986,100134730036994817465331099099059557805747547540,141174735077675552266931344473663668688930731482,2471924035835413150601515722017928824769133466⟩ (30079321057193024698394900337448493593296744752) ⟨by decide,by decide,by decide,uBRi⟩
 dsimp only [F963,holds,coords,R963,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (1:ℚ)*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xp497k0:Rules53 .p 64 ⟨24457023,24387787,-31596487,6087181,18032100,-24119141,-6382109,0,2127470,35769100,584934,948075,-8229111,0,349460,367137,954997⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,um,U,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hv.1
  have B:=h.q.hc
  have C:=h.q.he.1
  have D:=h.q.hL
  have E:=h.q.hX
  have I:=h.limit
  have J:=h.q.hv.2
  have K:=h.bi
  have M:=h.q.hr
  have S:=h.pay.pos
  have f:=h.q.hi
  have YB:=h.q.he.2
  have YC:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨o,m,P,kz,YH,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨F,G,n,s⟩|⟨F,G,n,s,YI⟩|⟨F,G⟩|⟨F,G,n⟩|⟨F,G⟩|⟨F,G,n⟩|⟨F,G,n⟩|⟨F,G⟩
  ·rcases h.ucJ with ⟨V,x⟩|⟨V,x⟩|⟨V,x,YE,YG⟩|⟨V,x,YE,YG⟩|⟨V,x,YE,YG⟩|⟨V,x,YE,YG⟩|⟨V,x,YE,YG⟩
   ·linarith only[B,f,K,S,l,ue,m,P,YH,F,G,n,s,V]
   ·rcases step53 i (0) with O|O
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with R|R
     ·linarith only[B,A,h.b0,K,h.so,S,l,U,m,P,F,G,n,s]
     ·linarith only[B,A,h.b0,K,S,I,l,U,ya,m,P,F,G,n,s,R]
    ·rcases step53 k (-1) with R|R
     ·linarith only[B,A,M,h.b0,h.so,S,YC,uk,o,G,n,s,O,R]
     ·linarith only[B,J,M,K,S,U,o,F,G,n,s,V,O,R]
   ·linarith only[B,YB,f,K,S,U,o,P,F,G,n,s,V,x,YE]
   ·linarith only[B,YB,f,K,S,U,o,P,F,G,n,s,V,x,YE]
   ·linarith only[B,YB,f,K,S,U,o,P,F,G,n,s,V,x,YE]
   ·linarith only[B,A,K,S,U,o,P,F,G,n,s,V,x,YE,YG]
   ·linarith only[B,A,h.so,S,U,o,P,F,G,n,s,V,x,YE,YG]
  ·linarith only[B,f,K,S,YC,l,ue,m,P,kz,F,G,n,YI]
  ·rcases h.noGPay with V|⟨V,x⟩|V
   ·linarith only[B,D,E,C,A,K,S,um,U,o,P,az,F,G,V]
   ·rcases h.cash67 with O|⟨O,j⟩
    ·linarith only[V,O]
    ·linarith only[B,D,E,C,A,J,M,K,h.pay.floor,av,m,P,F,G,j]
   ·rcases h.ucJ with ⟨O,j⟩|⟨O,j⟩|⟨O,j,g,W⟩|⟨O,j,g,W⟩|⟨O,j,g,W⟩|⟨O,j,g,W⟩|⟨O,j,g,W⟩
    ·rcases h.cash67 with R|⟨R,YA⟩
     ·linarith only[O,R]
     ·linarith only[B,D,E,C,A,J,K,av,m,P,az,F,G,V,YA]
    ·linarith only[B,D,E,f,K,I,l,U,uv,o,m,F,G,V,j]
    ·rcases h.ucM with R|R|R|R|⟨R,YA⟩|R|R|R
     ·linarith only[O,R]
     ·linarith only[j,R]
     ·linarith only[B,D,E,A,K,l,U,m,P,hz.hw,F,G,g,W,R]
     ·rcases ubS h.q.hp (by decide) (5) with Q|Q
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (10) with N|N
       ·linarith only[B,D,E,C,A,J,K,I,U,ay,P,F,G,O,R,N]
       ·linarith only[B,D,E,C,A,K,I,U,o,P,F,G,O,R,Q]
      ·linarith only[B,D,E,C,A,J,K,h.pay.floor,U,P,az,F,G,O,Q]
     ·linarith only[B,D,E,C,M,K,I,U,o,P,F,G,O,R,YA]
     ·linarith only[B,D,E,C,A,M,K,U,o,P,F,G,O,g,R]
     ·linarith only[B,D,E,C,A,M,K,I,U,o,P,F,G,O,R]
     ·linarith only[B,D,E,C,A,M,K,I,U,o,P,F,G,O,R]
    ·rcases h.zero67 with R|R|R|⟨R,YA⟩|R|R|R
     ·linarith only[O,R]
     ·linarith only[j,R]
     ·rcases h.ucM with Q|Q|Q|Q|⟨Q,YD⟩|Q|Q|Q
      ·linarith only[O,Q]
      ·linarith only[j,Q]
      ·linarith only[B,D,E,C,A,M,K,U,P,F,G,O,W,R,Q]
      ·linarith only[B,D,E,C,A,K,I,U,o,P,F,G,O,W,Q]
      ·linarith only[B,D,E,C,A,M,K,I,U,o,P,F,G,O,YD]
      ·linarith only[B,D,E,C,A,M,K,U,o,P,F,G,O,W,Q]
      ·linarith only[B,D,E,C,A,M,K,I,U,o,P,F,G,O,Q]
      ·linarith only[B,D,E,C,A,M,K,I,U,o,P,F,G,O,Q]
     ·rcases h.ucM with Q|Q|Q|Q|⟨Q,YD⟩|Q|Q|Q
      ·linarith only[O,Q]
      ·linarith only[j,Q]
      ·linarith only[B,D,E,C,M,K,U,m,P,F,G,O,R,YA,Q]
      ·linarith only[B,D,E,C,A,K,I,U,o,P,F,G,O,W,Q]
      ·linarith only[B,D,E,A,J,M,K,I,l,U,m,P,F,G,Q]
      ·linarith only[B,D,E,C,A,J,M,K,U,P,F,G,O,R,Q]
      ·linarith only[B,D,E,C,A,J,M,K,I,U,P,F,G,O,Q]
      ·linarith only[B,D,E,C,A,J,M,K,I,U,P,F,G,O,Q]
     ·linarith only[B,D,E,C,A,J,M,K,U,P,F,G,O,W,R]
     ·rcases h.ucM with Q|Q|Q|Q|⟨Q,YD⟩|Q|Q|Q
      ·linarith only[O,Q]
      ·linarith only[j,Q]
      ·linarith only[B,D,E,M,K,re,U,m,P,F,G,O,W,R,Q]
      ·linarith only[B,D,E,C,A,K,I,U,o,P,F,G,O,W,Q]
      ·linarith only[B,D,E,A,J,M,K,I,l,U,m,P,F,G,Q]
      ·linarith only[B,D,E,C,A,J,M,K,U,P,F,G,O,W,Q]
      ·linarith only[B,D,E,C,A,J,M,K,I,U,P,F,G,O,Q]
      ·linarith only[B,D,E,C,A,J,M,K,I,U,P,F,G,O,Q]
     ·linarith only[B,D,E,C,A,J,K,I,l,U,m,P,F,G,R]
    ·rcases h.neg hz with R|⟨R,YA⟩
     ·linarith only[B,D,E,C,A,M,K,U,o,P,F,G,O,g,W]
     ·linarith only[B,D,E,YB,f,A,K,l,U,yn,ya,m,F,G,W,R]
    ·rcases h.vCases with R|⟨R,YA,YJ,YQ,YP,YO⟩
     ·rcases h.zero67 with Q|Q|Q|⟨Q,YD⟩|Q|Q|Q
      ·linarith only[O,Q]
      ·linarith only[j,Q]
      ·rcases h.ucM with N|N|N|N|⟨N,d⟩|N|N|N
       ·linarith only[O,N]
       ·linarith only[j,N]
       ·linarith only[B,D,E,C,A,M,K,U,P,F,G,O,W,Q,N]
       ·rcases ubS h.q.hp (by decide) (0) with YF|YF
        ·linarith only[B,D,E,A,J,M,K,I,U,P,F,G,O,N,YF]
        ·linarith only[B,D,E,C,A,J,K,I,U,P,F,G,O,W,N]
       ·linarith only[B,D,E,C,A,J,M,K,I,U,P,F,G,O,d]
       ·linarith only[B,D,E,C,A,J,M,K,U,P,F,G,O,W,N]
       ·linarith only[B,D,E,C,A,J,M,K,I,U,P,F,G,O,N]
       ·linarith only[B,D,E,C,A,J,M,K,I,U,P,F,G,O,N]
      ·rcases h.ucM with N|N|N|N|⟨N,d⟩|N|N|N
       ·linarith only[O,N]
       ·linarith only[j,N]
       ·linarith only[B,D,E,M,K,re,U,P,F,G,O,W,R,YD,N]
       ·linarith only[B,D,E,C,A,J,K,I,U,P,F,G,O,Q,N]
       ·linarith only[B,D,E,C,A,J,M,K,I,U,P,F,G,O,d]
       ·linarith only[B,D,E,C,A,J,M,K,U,P,F,G,O,W,N]
       ·linarith only[B,D,E,C,A,J,M,K,I,U,P,F,G,O,N]
       ·linarith only[B,D,E,C,A,J,M,K,I,U,P,F,G,O,N]
      ·linarith only[B,D,E,C,A,J,M,K,U,P,F,G,O,W,Q]
      ·rcases h.ucM with N|N|N|N|⟨N,d⟩|N|N|N
       ·linarith only[O,N]
       ·linarith only[j,N]
       ·linarith only[B,D,E,M,K,re,U,P,F,G,O,W,R,Q,N]
       ·rcases ubS h.q.hp (by decide) (0) with YF|YF
        ·linarith only[B,D,E,A,J,M,K,I,U,P,F,G,O,N,YF]
        ·linarith only[B,D,E,C,A,J,K,I,U,P,F,G,O,Q,YF]
       ·linarith only[B,D,E,C,A,J,M,K,I,U,P,F,G,O,d]
       ·linarith only[B,D,E,C,A,J,M,K,U,P,F,G,O,W,N]
       ·linarith only[B,D,E,C,A,J,M,K,I,U,P,F,G,O,N]
       ·linarith only[B,D,E,C,A,J,M,K,I,U,P,F,G,O,N]
      ·rcases step53 i (0) with N|N
       ·linarith only[B,D,E,K,I,re,U,P,hz.hw,F,G,O,R,Q,N]
       ·linarith only[B,D,E,C,A,J,M,K,I,U,P,F,G,O,Q]
     ·linarith only[B,D,E,C,f,K,YC,l,m,F,G,V,W,R,YA]
    ·rcases h.neg hz with R|⟨R,YA⟩
     ·rcases h.zero67 with Q|Q|Q|⟨Q,YD⟩|Q|Q|Q
      ·linarith only[O,Q]
      ·linarith only[j,Q]
      ·rcases h.ucM with N|N|N|N|⟨N,d⟩|N|N|N
       ·linarith only[O,N]
       ·linarith only[j,N]
       ·linarith only[B,D,E,C,A,M,K,U,P,F,G,O,W,Q,N]
       ·linarith only[B,D,E,C,A,J,K,I,U,P,F,G,O,W,N]
       ·linarith only[B,D,E,J,M,K,I,re,U,P,F,G,O,N,d]
       ·linarith only[B,D,E,C,A,M,K,U,o,P,F,G,O,W,N]
       ·linarith only[B,D,E,C,A,M,K,I,U,o,P,F,G,O,N]
       ·linarith only[B,D,E,C,A,M,K,I,U,o,P,F,G,O,N]
      ·rcases h.ucM with N|N|N|N|⟨N,d⟩|N|N|N
       ·linarith only[O,N]
       ·linarith only[j,N]
       ·linarith only[B,D,E,M,K,re,U,m,P,F,G,O,W,YD,N]
       ·linarith only[B,D,E,C,A,K,I,U,o,P,F,G,O,Q,N]
       ·linarith only[B,D,E,C,A,J,K,I,l,U,m,P,F,G,d]
       ·linarith only[B,D,E,C,A,J,K,l,U,m,P,F,G,W,N]
       ·linarith only[B,D,E,C,A,J,K,I,l,U,m,P,F,G,N]
       ·linarith only[B,D,E,C,A,J,M,K,I,U,P,F,G,O,N]
      ·linarith only[B,D,E,C,A,J,K,l,U,m,P,F,G,W,Q]
      ·rcases h.ucM with N|N|N|N|⟨N,d⟩|N|N|N
       ·linarith only[O,N]
       ·linarith only[j,N]
       ·linarith only[B,D,E,M,K,re,U,m,P,F,G,O,W,Q,N]
       ·linarith only[B,D,E,C,A,K,I,U,o,P,F,G,O,Q,N]
       ·linarith only[B,D,E,C,A,J,K,I,l,U,m,P,F,G,d]
       ·linarith only[B,D,E,C,A,J,K,l,U,m,P,F,G,W,N]
       ·linarith only[B,D,E,C,A,J,K,I,l,U,m,P,F,G,N]
       ·linarith only[B,D,E,C,A,J,M,K,I,U,P,F,G,O,N]
      ·linarith only[B,D,E,C,A,J,M,K,I,U,P,F,G,O,Q]
     ·rcases h.vCases with Q|⟨Q,YD,YN,YM,YL,YK⟩
      ·rcases h.zero67 with N|N|N|⟨N,d⟩|N|N|N
       ·linarith only[O,N]
       ·linarith only[j,N]
       ·linarith only[B,D,E,f,M,K,I,re,U,F,G,O,R,Q,N]
       ·linarith only[B,D,E,M,K,I,re,U,ue,F,G,O,R,Q,d]
       ·linarith only[B,D,E,f,M,K,U,ue,yn,ya,F,G,O,R,Q,N]
       ·linarith only[B,D,E,M,K,I,re,U,ue,F,G,O,R,Q,N]
       ·linarith only[B,D,E,M,K,I,re,l,U,ue,F,G,R,Q,N]
      ·linarith only[B,D,E,C,f,K,YC,l,m,F,G,W,R,Q,YD]
  ·rcases h.noGPay with V|⟨V,x⟩|V
   ·linarith only[B,D,E,C,A,K,S,um,U,o,P,az,F,n,V]
   ·linarith only[B,D,E,C,A,M,K,h.pay.floor,av,o,m,P,F,n,x]
   ·linarith only[B,D,E,C,A,K,U,av,o,m,P,az,F,n,V]
  ·rcases h.noGPay with V|⟨V,x⟩|V
   ·linarith only[C,A,J,h.b0,h.so,az,hz.hw,F,V]
   ·rcases h.cash67 with O|⟨O,j⟩
    ·linarith only[V,O]
    ·linarith only[B,D,E,C,A,J,M,K,h.pay.floor,av,m,P,F,G,j]
   ·rcases h.ucJ with ⟨O,j⟩|⟨O,j⟩|⟨O,j,g,W⟩|⟨O,j,g,W⟩|⟨O,j,g,W⟩|⟨O,j,g,W⟩|⟨O,j,g,W⟩
    ·linarith only[B,D,E,C,A,K,av,o,m,P,az,F,G,V,j]
    ·linarith only[B,D,E,f,K,I,l,U,uv,o,m,F,G,V,j]
    ·linarith only[B,D,E,C,A,K,I,U,o,P,F,G,V,O,W]
    ·linarith only[B,D,E,YB,A,K,I,l,U,o,m,P,F,G,W]
    ·linarith only[B,D,E,C,A,M,K,U,o,P,F,G,O,g,W]
    ·linarith only[B,D,E,f,K,I,l,U,uv,o,m,F,G,V,W]
    ·linarith only[B,D,E,f,K,I,l,U,uv,o,m,P,F,G,W]
  ·rcases ubS h.q.hp (by decide) (7) with V|V
   ·linarith only[A,o,YH,F,V]
   ·linarith only[B,D,f,K,S,U,uv,uk,o,kz,F,G,n,V]
  ·linarith only[B,D,E,f,K,S,U,uv,uk,o,kz,YH,F,n]
  ·rcases ubS h.q.hp (by decide) (15) with V|V
   ·linarith only[A,o,YH,F,V]
   ·rcases h.cash67 with O|⟨O,j⟩
    ·linarith only[B,D,E,f,h.b0,h.so,S,U,o,kz,F,G,V,O]
    ·rcases h.fix with R|⟨R,YA,YJ⟩
     ·linarith only[O,R]
     ·linarith only[B,D,E,YB,f,h.b0,h.so,S,uk,F,G,V,O,YA]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 M P hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨s,m,n,W,Q,R,f,j,o,U,V,d,N,x⟩:=h.basics
  have B:=h.pay.pole.1
  have C:=h.pay.pos
  have F:=h.q.hi
  have I:=h.q.hX
  have K:=h.q.he.1
  have O:=h.q.hL
  have S:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside M hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨E,A⟩|⟨E,A,J⟩|⟨E,A,J⟩|⟨E,A⟩
  ·rcases hf with D|D
   ·linarith only[O,I,F,h.q.hK,S,h.so,C,B,Q,f,N,M,P,A,D]
   ·linarith only[O,I,K,F,h.q.hv.1,S,h.so,C,B,R,U,V,N,M,E,A,D]
  ·rcases hf with D|D
   ·linarith only[O,I,K,F,S,h.so,C,W,Q,N,M,P,A,J,D]
   ·linarith only[O,I,K,F,h.q.hv.1,S,h.so,C,B,R,U,V,N,M,A,J,D]
  ·rcases hf with D|D
   ·linarith only[I,K,F,S,h.so,C,W,Q,N,M,P,E,A,J,D]
   ·linarith only[I,K,F,S,C,B,R,N,M,P,ef,gr,E,A,J,D]
  ·linarith only[O,I,F,h.q.hv.2,h.bi,B,h.pay.floor,Q,R,N,P,hw,gr,her,E,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev S Q hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,um,U,W,f,s,o,ue,n,V,ay,x,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.q.he.1
  have C:=h.pay.pole.1
  have D:=h.q.hi
  have I:=h.q.hc
  have N:=h.bi
  have R:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step S with J|J
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨F,K⟩|⟨F,K,O,P⟩|⟨F,K,O,P⟩|⟨F,K,O⟩
   ·rcases nu with E|E
    ·linarith only[I,B,D,R,N,A,C,f,n,V,S,hk,hs,hL,hX,F,K,E]
    ·linarith only[I,B,D,N,A,U,W,S,Q,hk,hs,hL,hX,F,K,E]
   ·rcases nu with E|E
    ·linarith only[I,B,D,R,N,A,C,f,n,V,S,hk,hs,F,K,O,P,E]
    ·linarith only[I,B,D,N,A,U,W,S,Q,hk,hs,F,K,O,P,E]
   ·rcases nu with E|E
    ·linarith only[I,B,D,R,N,A,C,f,n,V,S,hk,hs,F,K,O,P,E]
    ·linarith only[I,B,D,N,A,U,W,S,Q,hk,hs,F,K,O,P,E]
   ·rcases nu with E|E
    ·linarith only[I,B,D,h.q.hs,N,A,C,f,s,o,hs,rv,lmu,xmu,J,O,E]
    ·rcases uca nuq with m|⟨m,d⟩
     ·linarith only[I,B,D,N,A,U,W,Q,hk,hs,J,F,K,O,E,m]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with j|j
      ·linarith only[I,B,D,N,A,C,s,o,Q,hs,rv,J,F,K,O]
      ·linarith only[I,D,N,A,h.limit,U,o,V,Q,hk,hs,rv,J,F,K,O,j]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with F|F
   ·linarith only[B,D,R,N,A,C,f,n,V,x,hk,hs,hX,lmu,xmu,J,y,F]
   ·rcases uca nuq with E|⟨E,g⟩
    ·linarith only[B,D,N,A,U,W,x,Q,hk,hs,lmu,xmu,J,y,F,E]
    ·linarith only[D,h.q.hs,N,A,C,s,o,x,Q,hs,rv,xmu,J,y,F,E]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,l,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.pay.pos
  have C:=h.q.hv.1
  have D:=h.q.he.1
  have E:=h.q.hc
  have F:=h.q.hX
  have I:=h.q.hL
  have M:=h.q.hi
  have R:=high.w2
  have S:=h.bi
  have U:=h.b0
  have j:=h.so
  have n:=h.q.he.2
  have s:=h.q.hv.2
  have d:=h.pay.pole.1
  have YM:=high.w5
  have YQ:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with J|⟨J,YA⟩|⟨J,YA⟩|⟨J,YA⟩
  ·specialize one J
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨K,N,V,YG⟩|⟨K,N,V⟩|⟨K,N,V⟩|⟨K,N⟩|⟨K,N,V,YG⟩|⟨K,N,V⟩|⟨K,N,V,_⟩|⟨K,N⟩
   ·linarith only[C,s,YQ,U,j,hg,hw,A,K]
   ·linarith only[C,s,YQ,U,j,hg,hw,A,K]
   ·linarith only[E,F,C,U,j,B,l,av,hg,ie,hw,A,la,K,N,V]
   ·rcases ubS h.q.hp (by decide) (28) with P|P
    ·linarith only[E,I,F,C,s,U,B,d,un,av,hg,A,la,K,N,P]
    ·linarith only[E,I,F,D,M,U,j,B,l,av,ie,A,J,K,N,P]
   ·rcases ubS h.q.hp (by decide) (25) with P|P
    ·linarith only[E,C,U,B,d,un,av,hg,ie,A,la,K,N,V,YG,P]
    ·rcases h.vCases with O|⟨O,x,YJ,YF,YO,YS⟩
     ·rcases h.ueM high with ⟨Q,W⟩|Q|⟨Q,W,YB,g⟩|⟨Q,W,YB,g⟩
      ·rcases h.uCases with f|⟨f,YN,Yf,Ys,Yo⟩
       ·rcases ubS h.modT (by decide) (0) with m|m
        ·linarith only[Q,f,m]
        ·linarith only[E,D,M,U,j,B,J,K,N,V,YG,P,O,f,m]
       ·linarith only[E,D,M,U,j,B,um,hg,A,K,N,V,YG,O,Q,Yf]
      ·rcases h.cash67 with f|⟨f,YN⟩
       ·linarith only[E,D,M,S,B,l,A,J,K,N,V,YG,P,O,Q,f]
       ·rcases h.uCases with m|⟨m,YW,YU,YP,Z64⟩
        ·linarith only[E,D,M,S,B,A,J,K,N,V,YG,P,O,Q,f,m]
        ·linarith only[Q,YU]
      ·linarith only[E,D,M,U,j,B,l,hg,A,K,N,V,YG,O,Q,W]
      ·linarith only[E,n,C,s,U,j,h.pay.floor,l,hg,A,K,N,V,YG,Q,YB]
     ·linarith only[E,M,S,B,d,ie,A,J,K,N,V,YG,P,O,x,YS]
   ·rcases ubS h.q.hp (by decide) (22) with P|P
    ·rcases h.cash67 with O|⟨O,x⟩
     ·rcases step53 i (0) with Q|Q
      ·linarith only[E,I,C,U,B,un,l,av,hg,A,la,K,N,V,P,Q]
      ·rcases ubS h.q.hp (by decide) (21) with f|f
       ·linarith only[n,C,s,YQ,U,j,hg,A,K,f]
       ·linarith only[E,I,C,U,j,B,l,ie,J,K,N,V,O,Q,f]
     ·rcases ubS h.modT (by decide) (0) with Q|Q
      ·linarith only[n,C,s,U,j,av,hg,A,K,P,O,Q]
      ·rcases ubS h.q.hp (by decide) (21) with f|f
       ·linarith only[n,C,s,YQ,U,j,hg,A,K,f]
       ·rcases step53 i (0) with m|m
        ·linarith only[E,I,C,U,B,un,av,hg,A,la,K,N,V,P,Q,m]
        ·linarith only[E,I,C,U,j,B,av,ie,A,J,K,N,V,Q,f,m]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with O|O
     ·rcases h.cash67 with Q|⟨Q,W⟩
      ·linarith only[E,I,D,M,S,B,l,ay,ie,A,J,K,N,V,P,O,Q]
      ·linarith only[E,I,D,M,S,B,av,ay,ie,A,J,K,N,V,P,O,W]
     ·rcases h.cash67 with Q|⟨Q,W⟩
      ·linarith only[E,I,D,M,U,j,B,l,ya,hg,ie,A,K,N,V,O,Q]
      ·rcases h.uCases with f|⟨f,YN,Yf,Ys,Yo⟩
       ·rcases ubS h.modT (by decide) (0) with m|m
        ·linarith only[Q,f,m]
        ·linarith only[E,I,D,M,U,j,B,ie,J,K,N,V,P,f,m]
       ·rcases ubS h.q.hp (by decide) (23) with m|m
        ·linarith only[E,I,C,U,j,B,uv,hg,ie,A,K,N,V,Q,Yf,m]
        ·linarith only[E,I,D,M,C,U,j,B,uv,A,J,K,N,V,W,m]
   ·rcases h.cash67 with P|⟨P,YE⟩
    ·rcases h.vCases with O|⟨O,x,YJ,YF,YO,YS⟩
     ·rcases h.ubv high with ⟨Q,W⟩|⟨Q,W,YB,g⟩|⟨Q,W,YB,g⟩|⟨Q,W,YB,g,YR⟩|⟨Q,W,YB,g,YR⟩
      ·linarith only[P,Q]
      ·rcases ubS h.q.hp (by decide) (21) with f|f
       ·linarith only[E,F,C,S,l,ie,A,R,J,K,N,V,P,W,g,f]
       ·linarith only[E,F,D,M,S,l,A,J,K,N,V,P,O,W,g,f]
      ·linarith only[E,F,n,S,l,A,YM,lm,J,K,N,V,P,O,W,g]
      ·linarith only[E,F,D,C,S,l,ie,A,lm,J,K,N,V,P,W,g]
      ·linarith only[E,F,D,C,S,l,ie,A,lm,J,K,N,V,P,W,g]
     ·linarith only[E,F,M,S,d,h.pay.floor,ie,A,R,J,K,N,V,O,x,YS]
    ·rcases ubS h.q.hp (by decide) (21) with O|O
     ·linarith only[E,F,C,S,h.pay.floor,av,ie,A,R,lm,J,K,N,V,YE,O]
     ·linarith only[E,F,M,S,h.pay.floor,uv,av,ie,A,lm,J,K,N,V,YE,O]
   ·rcases se J K with ⟨P,YE⟩|P
    ·simp only at YE
     rcases h.vCases with O|⟨O,x,YJ,YF,YO,YS⟩
     ·rcases h.ubv high with ⟨Q,W⟩|⟨Q,W,YB,g⟩|⟨Q,W,YB,g⟩|⟨Q,W,YB,g,YR⟩|⟨Q,W,YB,g,YR⟩
      ·rcases h.cash67 with f|⟨f,YN⟩
       ·linarith only[Q,f]
       ·rcases ubS h.q.hp (by decide) (21) with m|m
        ·linarith only[E,I,F,C,S,h.pay.floor,av,ie,A,R,lm,J,K,N,YN,m]
        ·rcases h.uCases with YC|⟨YC,Yq,Ym,Yl,Yg⟩
         ·linarith only[E,I,F,D,S,h.pay.floor,ie,A,lm,J,K,N,O,YN,m,YC]
         ·rcases ubS h.q.hp (by decide) (22) with YH|YH
          ·rcases ubS h.modT (by decide) (53) with YI|YI
           ·linarith only[E,I,F,S,um,ie,A,lm,J,K,N,O,YN,Ym,YH,YI]
           ·linarith only[E,I,F,S,h.pay.floor,um,ie,A,lm,J,K,N,O,Ym,YH,YI]
          ·linarith only[E,I,F,D,S,h.pay.floor,um,ie,A,YM,J,K,N,O,YN,YH]
      ·rcases ubS h.q.hp (by decide) (20) with f|f
       ·linarith only[n,C,s,YQ,hg,lm,f]
       ·rcases step53 i (0) with m|m
        ·rcases ubS h.q.hp (by decide) (21) with YC|YC
         ·linarith only[E,I,F,C,S,l,yn,ya,hg,A,K,N,Q,YB,g,m,YC]
         ·linarith only[E,I,F,D,U,S,l,A,J,K,N,O,Q,W,g,YC]
        ·rcases step53 p (478) with YC|YC
         ·linarith only[E,I,F,n,C,s,S,l,A,J,K,N,Q,W,g,YC]
         ·linarith only[E,I,F,s,S,l,ie,A,J,K,N,Q,W,f,m,YC]
      ·rcases ubS h.q.hp (by decide) (21) with f|f
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with m|m
        ·rcases ubS h.q.hp (by decide) (20) with YC|YC
         ·linarith only[n,s,YQ,hg,lm,W,YC]
         ·rcases step53 i (0) with YH|YH
          ·rcases step53 e (0) with YI|YI
           ·linarith only[M,hg,R,lm,W,YB,f,YI]
           ·rcases step53 k (69) with YT|YT
            ·linarith only[A,lm,J,K,YH,YI,YT]
            ·linarith only[E,I,F,n,U,S,l,A,J,N,P,O,Q,g,f,YT]
          ·linarith only[n,O,W,YH]
        ·linarith only[n,ya,hg,lm,O,W,f,m]
       ·rcases h.ueM high with ⟨m,YW⟩|m|⟨m,YW,YU,YP⟩|⟨m,YW,YU,YP⟩
        ·linarith only[Q,m]
        ·linarith only[M,A,J,O,W,YB,f,m]
        ·linarith only[E,I,F,M,S,l,A,J,K,N,O,Q,W,f,YU,YP]
        ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with YC|YC
         ·linarith only[E,I,F,M,S,l,ay,A,J,K,N,O,Q,W,f,YP,YC]
         ·rcases step53 i (0) with YH|YH
          ·rcases ubS h.q.hp (by decide) (22) with YI|YI
           ·linarith only[E,I,F,S,l,ya,A,YM,J,K,N,O,Q,YP,YC,YH,YI]
           ·linarith only[E,I,F,U,S,l,A,YM,J,K,N,O,Q,W,YP,YI]
          ·linarith only[n,O,W,YH]
      ·linarith only[E,I,F,D,C,S,l,ie,A,lm,J,K,N,Q,W,g]
      ·linarith only[E,I,F,D,C,S,l,ie,A,lm,J,K,N,Q,W,g]
     ·rcases h.ubv high with ⟨Q,W⟩|⟨Q,W,YB,g⟩|⟨Q,W,YB,g⟩|⟨Q,W,YB,g,YR⟩|⟨Q,W,YB,g,YR⟩
      ·linarith only[YO,Q]
      ·linarith only[E,I,F,M,S,d,ie,A,R,J,K,N,O,x,YS,g]
      ·linarith only[n,M,R,O,x,YB]
      ·linarith only[ie,R,O,x,W]
      ·linarith only[ie,R,O,x,W]
    ·rcases h.ubv high with ⟨O,x⟩|⟨O,x,YJ,YF⟩|⟨O,x,YJ,YF⟩|⟨O,x,YJ,YF,YO⟩|⟨O,x,YJ,YF,YO⟩
     ·linarith only[E,I,F,D,M,S,h.pay.floor,av,ie,A,R,lm,J,N,P,x]
     ·linarith only[E,I,F,D,M,C,S,l,A,R,J,N,P,O,x,YF]
     ·linarith only[E,I,F,M,S,l,uv,ie,A,R,YM,J,N,P,O,YF]
     ·linarith only[E,I,F,D,C,S,l,ie,A,lm,J,N,P,O,x,YF]
     ·linarith only[E,I,F,D,C,S,l,ie,A,lm,J,N,P,O,x,YF]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 J with o|⟨o,YD⟩|o
   ·linarith only[I,F,D,C,U,j,B,l,av,ie,A,la,J,YA,y,o]
   ·linarith only[F,D,C,U,j,B,l,av,ie,A,la,J,YA,y,o,YD]
   ·rcases h.ubv high with ⟨P,YE⟩|⟨P,YE,YV,YL⟩|⟨P,YE,YV,YL⟩|⟨P,YE,YV,YL,Yn⟩|⟨P,YE,YV,YL,Yn⟩
    ·linarith only[I,F,D,M,S,h.pay.floor,av,ie,A,R,lm,J,YA,y,o,YE]
    ·linarith only[I,F,D,M,C,S,l,A,R,J,YA,y,o,P,YE,YL]
    ·linarith only[I,F,M,S,l,uv,ie,A,R,YM,J,YA,y,o,P,YL]
    ·linarith only[I,F,D,C,S,l,ie,A,lm,J,YA,y,o,P,YE,YL]
    ·linarith only[I,F,D,C,S,l,ie,A,lm,J,YA,y,o,P,YE,YL]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 J with o|⟨o,YD,YK⟩|o
   ·rcases ubS h.q.hp (by decide) (67) with P|P
    ·linarith only[I,F,C,U,B,un,l,av,cm,ie,A,la,J,y,o,P]
    ·linarith only[I,F,D,M,U,j,B,l,av,cm,ie,A,J,y,o,P]
   ·rcases h.cash67 with P|⟨P,YE⟩
    ·rcases h.ubv high with ⟨O,x⟩|⟨O,x,YJ,YF⟩|⟨O,x,YJ,YF⟩|⟨O,x,YJ,YF,YO⟩|⟨O,x,YJ,YF,YO⟩
     ·linarith only[P,O]
     ·linarith only[D,M,C,S,B,l,cm,A,R,J,y,o,YD,YK,P,x]
     ·linarith only[M,U,j,B,l,cm,A,la,J,y,o,YD,YK,P,x,YJ]
     ·linarith only[C,U,j,B,l,cm,ie,A,lm,J,y,o,YD,YK,P,x]
     ·linarith only[C,U,j,B,l,cm,ie,A,lm,J,y,o,YD,YK,P,x]
    ·rcases ubS h.modT (by decide) (0) with O|O
     ·linarith only[D,M,C,U,j,B,av,cm,A,J,y,o,YD,YK,P,O]
     ·linarith only[D,M,U,j,B,un,av,cm,R,lm,J,y,o,YD,YK,O]
   ·linarith only[I,F,D,S,d,h.pay.floor,l,av,cm,ie,A,R,lm,J,y,o]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases h.ubv high with ⟨o,YD⟩|⟨o,YD,YK,Yj⟩|⟨o,YD,YK,Yj⟩|⟨o,YD,YK,Yj,Yd⟩|⟨o,YD,YK,Yj,Yd⟩
   ·linarith only[I,F,D,M,U,j,B,av,cm,A,R,lm,la,YA,y,o]
   ·rcases h.vCases with P|⟨P,YE,YV,YL,Yn,Yx⟩
    ·linarith only[I,F,D,M,C,U,j,B,l,yn,ya,cm,A,R,YA,y,o]
    ·linarith only[I,F,M,U,j,B,d,cm,ie,A,R,YA,y,P,YE,Yx]
   ·linarith only[I,F,M,U,B,l,av,cm,A,R,lm,la,YA,y,o,YD]
   ·linarith only[I,F,D,M,U,j,B,l,cm,ie,A,lm,YA,y,o,YD]
   ·rcases ubV hb0 (by decide) (26) with P|P
    ·linarith only[I,F,D,M,U,j,B,l,ie,A,lm,YA,y,o,YD,P]
    ·linarith only[I,F,D,M,U,j,B,l,cm,ie,A,lm,y,o,YD,P]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5153 (z:Site74) (pay:∀ (d:Line53),ub6 .p 64 d → 0≤T0 64 z d):F5153 z:=by
 have h:=pay ⟨24457023,24387787,-31596487,6087181,18032100,-24119141,-6382109,0,2127470,35769100,584934,948075,-8229111,0,349460,367137,954997⟩ ⟨by decide,by decide,by decide,cast75xp497k0⟩
 dsimp only [F5153,holds,coords,R5153,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet75dk208k134:JRulesB72 .d .psi 128 ⟨97895237,97895237,-95070155,23249651,53943446,-77192957,-14188745,0,2108343,140025908,1409826,19877320,-31763082,0,3022263,57921,1000774⟩ 1748902 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,x,um,m,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hv.1
  have C:=h.q.hc
  have E:=h.q.hL
  have F:=h.q.hX
  have I:=h.q.hi
  have J:=h.q.he.1
  have K:=h.limit
  have M:=h.q.hr
  have R:=h.pay.pos
  have U:=h.q.he.2
  have l:=h.pay.pole.1
  have YG:=h.so
  have YH:=h.b0
  have YI:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,V,O,kz,YF,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨D,G,s,o⟩|⟨D,G⟩|⟨D,G⟩|⟨D,G⟩|⟨D,G⟩
  ·rcases uqn (mix) D (by decide) with ⟨g,N,YC,YB⟩|⟨g,N,YC,YB,YJ⟩
   ·rcases h.ucJ with ⟨Q,n⟩|⟨Q,n⟩|⟨Q,n,YA,YE⟩|⟨Q,n,YA,YE⟩|⟨Q,n,YA,YE⟩|⟨Q,n,YA,YE⟩|⟨Q,n,YA,YE⟩
    ·linarith only[A,C,I,YH,YG,R,x,ue,V,O,D,G,s,o,YB,Q]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with S|S
     ·linarith only[A,C,I,B,h.q.hK,R,x,m,V,O,D,G,s,o,YB]
     ·linarith only[A,C,I,B,R,K,x,m,ya,V,O,D,G,s,o,YB,S]
    ·rcases ubS h.q.hp (by decide) (0) with S|S
     ·linarith only[A,U,D,n,YA,S]
     ·linarith only[A,C,I,YH,YG,R,m,ez,kz,D,G,s,o,YB,Q,S]
    ·linarith only[A,C,U,I,R,m,ez,O,D,G,s,o,YB,Q,n,YA]
    ·linarith only[A,C,U,I,R,m,ez,O,D,G,s,o,YB,Q,n,YA]
    ·linarith only[A,C,U,I,B,m,O,D,G,s,o,YB,Q,n,YA,YE]
    ·linarith only[A,C,U,I,B,m,O,D,G,s,o,YB,Q,n,YA,YE]
   ·rcases h.noGPay with Q|⟨Q,n⟩|Q
    ·linarith only[A,C,I,R,l,x,ue,V,O,YF,D,G,s,o,YJ]
    ·linarith only[A,C,I,YH,YG,R,x,ue,V,O,D,G,s,o,YJ,Q]
    ·linarith only[A,C,I,B,h.q.hs,R,l,x,V,O,D,G,s,o,YJ]
  ·rcases uhz (mix) D (by decide) with ⟨g,N⟩|⟨g,N,YC⟩
   ·rcases h.noGPay with Q|⟨Q,n⟩|Q
    ·linarith only[A,J,B,YI,YH,YG,az,hz.hw,D,Q]
    ·linarith only[A,C,E,F,B,M,h.pay.floor,av,ez,V,O,hz.hw,D,G,N,n]
    ·rcases h.ucJ with ⟨S,j⟩|⟨S,j⟩|⟨S,j,d,f⟩|⟨S,j,d,f⟩|⟨S,j,d,f⟩|⟨S,j,d,f⟩|⟨S,j,d,f⟩
     ·linarith only[A,C,E,F,B,x,ez,V,O,az,hz.hw,D,G,N,Q,j]
     ·linarith only[A,C,E,F,U,I,K,x,m,ez,V,D,G,N,Q,j]
     ·rcases h.zero67 with P|P|P|⟨P,YD⟩|P|P|P
      ·linarith only[A,S,P]
      ·linarith only[A,j,P]
      ·linarith only[A,C,E,F,J,I,B,M,K,m,O,D,G,N,S,f]
      ·linarith only[A,C,E,F,I,B,M,K,x,m,V,O,D,G,N,YD]
      ·linarith only[A,C,E,F,J,I,B,M,m,O,D,G,N,S,f,P]
      ·linarith only[A,C,E,F,I,B,M,K,re,m,O,D,G,N,S,P]
      ·linarith only[A,C,E,F,J,I,B,M,K,m,O,D,G,N,S,P]
     ·rcases h.zero67 with P|P|P|⟨P,YD⟩|P|P|P
      ·linarith only[A,S,P]
      ·linarith only[A,j,P]
      ·linarith only[A,C,E,F,J,I,B,M,K,m,O,D,G,N,S,P]
      ·linarith only[A,C,E,F,J,I,B,K,x,m,V,O,D,G,N,YD]
      ·linarith only[A,C,E,F,J,I,B,x,m,V,O,D,G,N,f,P]
      ·rcases step53 p (598) with W|W
       ·linarith only[A,C,E,F,J,B,K,x,m,V,O,D,G,N,P,W]
       ·linarith only[A,C,E,F,J,I,B,x,m,V,O,D,G,N,W]
      ·linarith only[A,C,E,F,J,I,B,M,K,m,O,D,G,N,S,P]
     ·linarith only[A,C,E,F,B,re,x,m,ue,yn,ya,O,D,G,N,d,f]
     ·rcases h.vCases with P|⟨P,YD,YO,YN,YM,YL⟩
      ·rcases h.zero67 with W|W|W|⟨W,YK⟩|W|W|W
       ·linarith only[A,S,W]
       ·linarith only[A,j,W]
       ·linarith only[A,C,E,F,J,I,B,M,K,m,O,D,G,N,S,W]
       ·linarith only[A,C,E,F,M,K,x,m,ue,O,hz.hw,D,G,N,P,YK]
       ·linarith only[A,C,E,F,M,x,m,ue,O,hz.hw,D,G,N,f,P,W]
       ·linarith only[A,C,E,F,M,K,x,m,ue,O,hz.hw,D,G,N,P,W]
       ·linarith only[A,C,E,F,J,I,B,M,K,m,O,D,G,N,S,W]
      ·linarith only[A,C,E,F,J,I,l,x,V,D,G,N,Q,f,P,YD]
     ·rcases h.zero67 with P|P|P|⟨P,YD⟩|P|P|P
      ·linarith only[A,S,P]
      ·linarith only[A,j,P]
      ·linarith only[A,C,E,F,J,I,B,M,K,m,O,D,G,N,S,P]
      ·linarith only[A,C,E,F,I,B,M,K,x,m,ue,O,D,G,N,YD]
      ·rcases step53 a (0) with W|W
       ·linarith only[A,C,E,F,M,re,x,m,av,ue,O,D,G,N,f,W]
       ·linarith only[A,C,E,F,J,B,M,m,O,D,G,N,S,f,P,W]
      ·linarith only[A,C,E,F,I,B,M,K,x,m,ue,O,D,G,N,P]
      ·rcases step53 p (601) with W|W
       ·linarith only[A,C,E,F,J,B,M,K,m,O,D,G,N,S,P,W]
       ·linarith only[A,C,E,F,I,M,x,m,ue,V,O,D,G,N,W]
   ·rcases h.noGPay with Q|⟨Q,n⟩|Q
    ·linarith only[A,J,B,YI,YH,YG,az,hz.hw,D,Q]
    ·linarith only[A,C,E,F,B,M,h.pay.floor,av,ez,V,O,hz.hw,D,G,YC,n]
    ·linarith only[A,C,E,F,B,l,x,ez,V,O,az,hz.hw,D,G,YC,Q]
  ·obtain ⟨g,N⟩:=ugc (mix) D (by decide)
   rcases h.noGPay with Q|⟨Q,n⟩|Q
   ·linarith only[A,J,B,YI,YH,YG,az,hz.hw,D,Q]
   ·linarith only[A,C,E,F,B,M,h.pay.floor,av,ez,V,O,hz.hw,D,G,N,n]
   ·rcases h.ucJ with ⟨S,j⟩|⟨S,j⟩|⟨S,j,d,f⟩|⟨S,j,d,f⟩|⟨S,j,d,f⟩|⟨S,j,d,f⟩|⟨S,j,d,f⟩
    ·linarith only[A,C,E,F,B,x,ez,V,O,az,hz.hw,D,G,N,Q,j]
    ·linarith only[A,C,E,F,U,I,K,x,m,ez,V,D,G,N,Q,j]
    ·linarith only[A,C,E,F,J,I,B,M,K,m,O,D,G,N,S,f]
    ·linarith only[A,C,E,F,U,I,B,K,x,m,V,O,D,G,N,f]
    ·linarith only[A,C,E,F,B,re,x,m,ue,yn,ya,O,D,G,N,d,f]
    ·linarith only[A,C,E,F,U,I,K,x,m,ez,V,D,G,N,Q,f]
    ·linarith only[A,C,E,F,U,I,K,x,m,ez,V,O,D,G,N,f]
  ·obtain ⟨g,N⟩:=ugT (mix) D (by decide)
   linarith only[A,C,E,F,J,B,YI,um,m,rb,V,O,D,G,N]
  ·rcases uqo (mix) D (by decide) with ⟨g,N,YC⟩|⟨g,N,YC⟩|⟨g,N⟩
   ·rcases ubS h.q.hp (by decide) (15) with Q|Q
    ·linarith only[A,B,ez,YF,D,Q]
    ·linarith only[A,C,E,I,YH,YG,R,m,uk,ez,kz,G,g,N,YC,Q]
   ·linarith only[A,C,E,F,U,I,R,m,uk,ez,kz,YF,D,G,YC]
   ·rcases ubS h.q.hp (by decide) (31) with Q|Q
    ·linarith only[A,B,ez,YF,g,Q]
    ·linarith only[A,C,E,F,I,YH,YG,R,m,uk,ez,kz,YF,G,N,Q]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 m V hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,d,U,l,j,uk,ur,ue,s,x,ay,S,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have D:=h.q.hi
  have E:=h.q.hX
  have F:=h.q.hL
  have K:=h.pay.pole.1
  have M:=h.q.he.1
  have W:=h.so
  have f:=h.b0
  have n:=h.q.hv.2
  have g:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside m hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  rcases cost with ⟨C,I⟩|⟨C,I⟩|⟨C,I,P⟩|⟨C,I,P⟩|⟨C,I⟩
  ·rcases ulh (ucN mix hp) C (by decide) with ⟨R,N⟩|⟨R,N,O⟩
   ·rcases hf with J|J
    ·linarith only[A,F,E,h.q.he.2,D,h.q.hK,B,K,h.pay.floor,U,j,S,m,V,I,N,J]
    ·rcases ubS h.q.hp (by decide) (76) with Q|Q
     ·linarith only[A,F,E,g,f,W,B,U,j,s,x,S,m,V,C,I,N,J,Q]
     ·linarith only[A,F,E,M,D,f,W,B,U,j,s,x,S,m,V,I,N,J,Q]
   ·rcases hf with J|J
    ·linarith only[A,F,E,M,D,f,W,B,d,U,S,m,V,I,R,O,J]
    ·linarith only[A,F,E,M,D,g,f,W,B,K,j,s,x,S,m,C,I,O,J]
  ·obtain ⟨R,N,O⟩:=uet (ucN mix hp) C (by decide)
   rcases hf with J|J
   ·linarith only[A,F,E,M,D,f,W,B,U,l,S,m,V,C,I,O,J]
   ·rcases h.far1 m more C with Q|Q
    ·rcases ubS h.q.hp (by decide) (70) with o|o
     ·linarith only[A,F,g,f,W,B,U,j,s,x,S,m,V,C,I,O,J,Q,o]
     ·linarith only[A,F,M,D,f,W,B,U,j,s,x,S,V,C,I,O,J,Q,o]
    ·linarith only[A,F,E,M,D,f,W,B,U,j,s,x,S,V,C,I,O,J,Q]
  ·rcases umh (ucN mix hp) C (by decide) with ⟨R,N,O⟩|⟨R,N⟩
   ·rcases hf with J|J
    ·linarith only[A,E,M,D,f,W,B,d,U,S,m,V,C,P,N,O,J]
    ·linarith only[A,E,M,D,f,W,B,U,j,S,m,V,gr,C,P,N,O,J]
   ·linarith only[A,F,E,D,n,K,h.pay.floor,U,j,S,V,hw,gr,her,P,R,N]
  ·obtain ⟨R,N⟩:=uqh (ucN mix hp) C (by decide)
   rcases ubS h.q.hp (by decide) (77) with J|J
   ·linarith only[A,F,E,D,n,K,h.pay.floor,U,j,S,V,hw,gr,her,C,P,N]
   ·linarith only[A,F,E,D,n,K,h.pay.floor,U,j,S,V,hw,gr,C,P,N,J]
  ·obtain ⟨R,N⟩:=uqi (ucN mix hp) C (by decide)
   linarith only[A,F,E,D,n,K,h.pay.floor,U,j,S,V,hw,gr,her,C,I,N]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev Q S hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,x,m,V,s,j,g,n,d,W,f,ay,o,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have C:=h.q.he.1
  have D:=h.pay.pole.1
  have F:=h.q.hi
  have I:=h.q.hc
  have K:=h.so
  have N:=h.b0
  have O:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step Q with J|J
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 J
   simp only[ubq,psiSpec] at eqn2
   rcases uz3 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·rcases nu with E|E
    ·rcases ubS h.q.hp (by decide) (66) with P|P
     ·linarith only[A,h.q.he.2,O,h.q.hv.2,h.q.ha,Q,hs,wx0,E,P]
     ·linarith only[A,I,C,F,N,K,B,V,j,W,f,Q,S,hs,hL,hX,wx0,wx1,wx3,E]
    ·linarith only[A,I,C,F,N,K,B,m,V,Q,S,hs,hL,hX,wx0,wx1,wx3,E]
   ·rcases nu with E|E
    ·linarith only[A,I,C,F,O,N,K,B,D,j,W,f,Q,hs,wx0,wx1,wx2,wx3,wx7,E]
    ·linarith only[A,I,C,F,N,K,B,m,V,Q,S,hs,wx0,wx1,wx2,wx3,wx7,E]
   ·rcases nu with E|E
    ·linarith only[A,I,C,F,O,N,K,B,D,j,W,f,Q,hs,wx0,wx1,wx2,wx3,wx7,E]
    ·rcases step53 k (21) with P|P
     ·linarith only[A,I,O,N,K,B,m,V,Q,S,hk,wx0,wx1,wx2,wx3,wx7,E,P]
     ·linarith only[A,I,F,N,K,B,V,s,Q,S,hk,wx0,wx1,wx2,wx3,wx7,E,P]
   ·rcases nu with E|E
    ·linarith only[A,I,C,F,N,K,B,D,x,n,W,f,S,hk,lmu,xmu,J,wx2,wx5,E]
    ·linarith only[A,I,C,F,h.q.hr,N,K,B,D,n,S,hs,J,wx0,wx1,wx2,wx5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-384+3*U67≤yT:=by linarith only[y,um67]
   have w71:-256+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with U|U
   ·linarith only[A,C,F,O,N,K,B,D,j,W,f,o,hk,hL,hX,lmu,J,y71,w71,U]
   ·linarith only[A,C,F,N,K,B,D,V,d,o,S,hk,lmu,xmu,J,y71,w71,U]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,x,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have C:=h.q.hX
  have D:=h.q.he.1
  have E:=h.q.hv.1
  have F:=h.q.hc
  have K:=h.q.hi
  have M:=h.q.hL
  have N:=h.pay.pos
  have P:=h.pay.pole.1
  have U:=high.w2
  have o:=h.b0
  have YE:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have d:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with J|⟨J,s⟩|⟨J,s⟩|⟨J,s⟩
  ·specialize one J
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY J
   simp only[Main,ubq,psiSpec] at extra
   rcases one with ⟨I,O,S,YI⟩|⟨I,O,S⟩|⟨I,O,S⟩|⟨I,O⟩|⟨I,O,S,YI⟩|⟨I,O,S⟩|⟨I,O,S,_⟩|⟨I,O⟩
   ·obtain ⟨n,W,f,YB⟩:=compatibleMain67x0 (extra) I (by decide)
    linarith only[A,E,h.q.hv.2,h.q.ha,o,YE,hg,hw,B,I]
   ·obtain ⟨n,W,f⟩:=compatibleMain67x1 (extra) I (by decide)
    linarith only[A,E,h.q.hv.2,h.q.ha,o,YE,hg,hw,B,I]
   ·obtain ⟨n,W,f⟩:=uqj (extra) I (by decide)
    linarith only[A,F,C,E,o,YE,N,x,av,hg,d,hw,B,la,I,O,S,f]
   ·have ineq:=ex rfl rfl J I
    obtain ⟨n,W⟩:=uqk (extra) I (by decide)
    rcases ubS h.q.hp (by decide) (57) with R|R
    ·linarith only[A,F,M,C,E,o,N,P,av,yn,ya,hg,d,B,la,I,O,ineq,R]
    ·rcases h.ueM high with ⟨Q,V⟩|Q|⟨Q,V,YA,j⟩|⟨Q,V,YA,j⟩
     ·linarith only[A,F,M,C,D,K,o,YE,N,av,d,B,J,I,O,ineq,R,Q]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with g|g
      ·linarith only[A,F,M,C,D,K,N,x,av,d,B,J,I,O,ineq,R,Q]
      ·linarith only[A,ya,Q,g]
     ·linarith only[A,F,M,C,D,K,o,YE,N,x,hg,d,B,I,O,ineq,Q,V]
     ·linarith only[A,h.q.he.2,E,h.q.hv.2,o,YE,hg,hw,B,I,YA]
   ·obtain ⟨n,W,f,YB⟩:=uql (extra) I (by decide)
    rcases ubS h.q.hp (by decide) (51) with R|R
    ·linarith only[A,F,E,o,N,P,av,yn,ya,hg,d,B,la,I,O,S,YI,YB,R]
    ·linarith only[A,F,D,K,o,YE,N,x,av,d,B,J,I,O,S,YI,YB,R]
   ·obtain ⟨n,W,f⟩:=uqm (extra) I (by decide)
    rcases ubS h.q.hp (by decide) (44) with R|R
    ·linarith only[A,F,M,E,o,YE,N,P,un,av,hg,d,B,I,O,S,f,R]
    ·rcases step53 k (83) with Q|Q
     ·linarith only[A,F,M,E,o,YE,N,x,av,d,B,J,I,O,S,f,R,Q]
     ·rcases h.vCases with g|⟨g,YD,YK,YG,YO,YM⟩
      ·linarith only[A,F,M,D,K,N,x,av,yn,ya,hg,B,I,O,S,f,Q,g]
      ·linarith only[A,F,M,K,N,P,d,B,J,I,O,S,f,R,g,YD,YM]
   ·obtain ⟨n,W,f,_⟩:=uiO (extra) I (by decide)
    rcases h.ubv high with ⟨R,m⟩|⟨R,m,YH,YF⟩|⟨R,m,YH,YF⟩|⟨R,m,YH,YF,YP⟩|⟨R,m,YH,YF,YP⟩
    ·linarith only[A,F,C,D,K,h.pay.floor,av,d,B,U,lm,J,I,O,S,f,m]
    ·rcases ubS h.q.hp (by decide) (42) with Q|Q
     ·linarith only[A,F,C,E,x,yn,ya,d,B,U,J,I,O,S,f,R,YF,Q]
     ·rcases h.ueM high with ⟨g,YD⟩|g|⟨g,YD,YK,YG⟩|⟨g,YD,YK,YG⟩
      ·linarith only[A,R,g]
      ·rcases step53 p (399) with YC|YC
       ·linarith only[A,F,C,E,x,d,B,J,I,O,S,f,R,YF,Q,g,YC]
       ·linarith only[A,F,C,D,K,x,d,B,J,I,O,S,f,R,Q,g,YC]
      ·rcases ubS h.q.hp (by decide) (43) with YC|YC
       ·linarith only[A,F,C,x,hg,d,B,I,O,S,f,R,m,YH,YD,YG,YC]
       ·linarith only[A,F,C,K,x,d,B,J,I,O,S,f,R,m,YH,YG,YC]
      ·rcases h.vCases with YC|⟨YC,YN,YV,YU,YT,YS⟩
       ·linarith only[A,F,C,K,x,B,J,I,O,S,f,R,m,YH,YD,YG,YC]
       ·linarith only[A,YD,YN]
    ·rcases h.ueM high with ⟨Q,V⟩|Q|⟨Q,V,YA,j⟩|⟨Q,V,YA,j⟩
     ·linarith only[A,R,Q]
     ·linarith only[A,F,C,K,x,B,U,lm,J,I,O,S,f,R,m,YF,Q]
     ·linarith only[A,F,C,K,x,d,B,J,I,O,S,f,R,m,V,YA,j]
     ·rcases h.vCases with g|⟨g,YD,YK,YG,YO,YM⟩
      ·linarith only[A,F,C,K,x,B,lm,J,I,O,S,f,R,m,V,j,g]
      ·linarith only[A,V,YD]
    ·linarith only[A,F,C,D,E,x,d,B,lm,J,I,O,S,f,R,m,YF]
    ·linarith only[A,F,C,D,E,x,d,B,lm,J,I,O,S,f,R,m,YF]
   ·obtain ⟨n,W⟩:=ued (extra) I (by decide)
    rcases se J I with ⟨R,m⟩|R
    ·simp only at m
     rcases h.ubv high with ⟨Q,V⟩|⟨Q,V,YA,j⟩|⟨Q,V,YA,j⟩|⟨Q,V,YA,j,YL⟩|⟨Q,V,YA,j,YL⟩
     ·linarith only[A,F,M,C,D,K,h.pay.floor,av,d,B,U,lm,J,I,W,m,V]
     ·linarith only[A,F,M,C,D,K,E,x,B,U,J,I,W,m,Q,V,j]
     ·linarith only[A,F,M,C,K,x,d,U,high.w5,lm,J,I,W,m,Q,V,j]
     ·linarith only[A,F,M,C,D,E,x,d,B,lm,J,I,W,m,Q,V,j]
     ·linarith only[A,F,M,C,D,E,x,d,B,lm,J,I,W,m,Q,V,j]
    ·rcases h.ubv high with ⟨Q,V⟩|⟨Q,V,YA,j⟩|⟨Q,V,YA,j⟩|⟨Q,V,YA,j,YL⟩|⟨Q,V,YA,j,YL⟩
     ·linarith only[A,F,M,C,D,K,h.pay.floor,av,d,B,U,lm,J,O,W,R,V]
     ·linarith only[A,F,M,C,D,K,E,x,B,U,J,O,W,R,Q,V,j]
     ·linarith only[A,F,M,C,K,x,d,U,high.w5,lm,J,O,W,R,Q,V,j]
     ·linarith only[A,F,M,C,D,E,x,d,B,lm,J,O,W,R,Q,V,j]
     ·linarith only[A,F,M,C,D,E,x,d,B,lm,J,O,W,R,Q,V,j]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb2 J with l|⟨l,YJ⟩|l
   ·linarith only[A,M,C,D,K,E,o,N,P,x,av,B,la,J,s,y,y2,l]
   ·rcases ubS h.q.hp (by decide) (89) with n|n
    ·linarith only[A,C,E,o,N,P,av,yn,ya,d,B,la,J,s,y,y2,l,YJ,n]
    ·linarith only[A,C,D,K,o,YE,N,x,av,d,B,J,s,y,y2,l,YJ,n]
   ·rcases h.ubv high with ⟨n,W⟩|⟨n,W,f,YB⟩|⟨n,W,f,YB⟩|⟨n,W,f,YB,YQ⟩|⟨n,W,f,YB,YQ⟩
    ·linarith only[A,M,C,D,K,h.pay.floor,av,d,B,U,lm,J,s,y,y2,l,W]
    ·linarith only[A,M,C,D,K,E,x,B,U,J,s,y,y2,l,n,W,YB]
    ·linarith only[A,M,C,K,x,d,U,high.w5,lm,J,s,y,y2,l,n,W,YB]
    ·linarith only[A,M,C,D,E,x,d,B,lm,J,s,y,y2,l,n,W,YB]
    ·linarith only[A,M,C,D,E,x,d,B,lm,J,s,y,y2,l,n,W,YB]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb3 J with l|⟨l,YJ,YR⟩|l
   ·linarith only[A,M,C,D,K,E,o,N,P,x,av,cm,B,la,J,y,y2,l]
   ·linarith only[A,D,K,o,YE,N,P,av,cm,U,lm,la,J,y,y2,l,YJ,YR]
   ·linarith only[A,M,C,D,P,h.pay.floor,x,av,cm,d,B,U,lm,J,y,y2,l]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[A,M,C,D,K,o,N,P,x,av,B,U,lm,la,J,s,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5183j (z:Site74) (J:ℚ) (b:J+256≤(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 128 d C E → 0≤d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F5183 z:=by
 have h:=pay ⟨97895237,97895237,-95070155,23249651,53943446,-77192957,-14188745,0,2108343,140025908,1409826,19877320,-31763082,0,3022263,57921,1000774⟩ (1748902) (0) ⟨by decide,by decide,by decide,jet75dk208k134⟩
 dsimp only [F5183,holds,coords,R5183,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
theorem LF5183 (z:Site74) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 128 d C E → 0≤d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*z.JB):F5183 z:=by
 have h:=pay ⟨97895237,97895237,-95070155,23249651,53943446,-77192957,-14188745,0,2108343,140025908,1409826,19877320,-31763082,0,3022263,57921,1000774⟩ (1748902) (0) ⟨by decide,by decide,by decide,jet75dk208k134⟩
 dsimp only [F5183,holds,coords,R5183,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xh414k6:Rules53 .p 128 ⟨24872438,24074017,-30750291,6023219,18815394,-24838473,-6464301,0,2142259,41823299,625414,4311041,-8536185,0,262541,659841,917770⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,s,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have B:=h.q.hv.1
  have E:=h.q.he.1
  have F:=h.q.hL
  have G:=h.q.hX
  have I:=h.pay.pos
  have J:=h.bi
  have K:=h.limit
  have M:=h.q.hv.2
  have O:=h.q.hr
  have Q:=h.pay.pole.1
  have S:=h.q.hi
  have n:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨g,j,R,kz,YD,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨C,D,U,o⟩|⟨C,D,U,o,YC⟩|⟨C,D⟩|⟨C,D,U⟩|⟨C,D⟩|⟨C,D,U⟩|⟨C,D,U⟩|⟨C,D⟩
  ·rcases h.cash67 with P|⟨P,YB⟩
   ·rcases h.vCases with N|⟨N,m,d,f,YK,YJ⟩
    ·rcases h.ucJ with ⟨V,x⟩|⟨V,x⟩|⟨V,x,l,YA⟩|⟨V,x,l,YA⟩|⟨V,x,l,YA⟩|⟨V,x,l,YA⟩|⟨V,x,l,YA⟩
     ·linarith only[P,V]
     ·rcases ubS h.q.hp (by decide) (0) with W|W
      ·rcases step53 i (0) with YE|YE
       ·linarith only[A,O,h.b0,J,I,re,s,R,C,D,U,o,P,N]
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YG|YG
        ·linarith only[A,B,O,h.so,I,Q,g,j,hz.hw,C,D,U,o,YE]
        ·linarith only[A,B,O,h.so,I,Q,g,j,hz.hw,C,D,U,o,YE]
      ·linarith only[A,n,S,h.b0,h.so,I,s,R,D,U,o,P,N,W]
     ·linarith only[A,n,S,J,I,s,R,C,D,U,o,P,N,x,l]
     ·linarith only[A,n,S,J,I,s,R,C,D,U,o,P,N,x,l]
     ·linarith only[A,n,S,J,I,s,R,C,D,U,o,P,N,x,l]
     ·linarith only[A,B,J,I,s,g,R,C,D,U,o,P,x,l,YA]
     ·linarith only[A,B,h.so,I,s,g,R,C,D,U,o,P,x,l,YA]
    ·linarith only[A,S,J,I,Q,un,g,j,kz,C,D,U,o,N]
   ·linarith only[A,S,J,I,un,ue,j,R,YD,C,D,U,o,P]
  ·rcases h.vCases with P|⟨P,YB,YO,YN,YM,YL⟩
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with N|N
    ·linarith only[A,O,J,I,Q,re,ue,j,R,C,D,U,YC,P]
    ·linarith only[A,J,I,Q,K,re,ue,ya,j,R,C,D,U,YC,P,N]
   ·linarith only[A,S,J,I,Q,un,g,j,kz,C,D,U,YC,P]
  ·rcases h.noGPay with P|⟨P,YB⟩|P
   ·linarith only[E,B,M,h.b0,h.so,az,hz.hw,C,P]
   ·linarith only[A,F,G,E,B,O,J,h.pay.floor,yn,ya,g,j,R,C,D,YB]
   ·rcases h.ucJ with ⟨N,m⟩|⟨N,m⟩|⟨N,m,d,f⟩|⟨N,m,d,f⟩|⟨N,m,d,f⟩|⟨N,m,d,f⟩|⟨N,m,d,f⟩
    ·linarith only[A,F,G,E,B,J,av,g,j,R,az,C,D,P,m]
    ·linarith only[A,F,G,S,J,K,un,s,uv,g,j,C,D,P,m]
    ·rcases h.ucM with V|V|V|V|⟨V,x⟩|V|V|V
     ·linarith only[N,V]
     ·linarith only[m,V]
     ·linarith only[A,F,G,E,B,O,J,s,R,C,D,N,d,f,V]
     ·linarith only[A,F,G,E,B,J,h.pay.floor,K,s,g,R,C,D,N,V]
     ·linarith only[A,F,G,B,M,O,J,K,un,s,j,R,C,D,V]
     ·linarith only[A,F,G,E,B,M,O,J,s,R,C,D,N,d,V]
     ·linarith only[A,F,G,E,B,M,O,J,K,s,R,C,D,N,V]
     ·linarith only[A,F,G,E,B,M,O,J,K,s,R,C,D,N,V]
    ·linarith only[A,F,G,n,B,J,K,un,s,g,j,R,C,D,f]
    ·linarith only[A,F,G,E,B,O,J,s,g,R,C,D,N,d,f]
    ·rcases h.vCases with V|⟨V,x,l,YA,YI,YH⟩
     ·rcases h.zero67 with W|W|W|⟨W,YF⟩|W|W|W
      ·linarith only[N,W]
      ·linarith only[m,W]
      ·linarith only[A,F,G,E,B,M,J,K,s,R,C,D,N,f,W]
      ·linarith only[A,F,G,E,B,M,O,J,K,s,R,C,D,N,YF]
      ·linarith only[A,F,G,E,B,M,O,J,s,R,C,D,N,f,W]
      ·linarith only[A,F,G,E,B,M,O,J,K,s,R,C,D,N,W]
      ·linarith only[A,F,G,E,B,M,O,J,K,s,R,C,D,N,W]
     ·linarith only[A,F,G,E,S,J,Q,un,j,C,D,P,f,V,x]
    ·rcases h.vCases with V|⟨V,x,l,YA,YI,YH⟩
     ·rcases h.zero67 with W|W|W|⟨W,YF⟩|W|W|W
      ·linarith only[N,W]
      ·linarith only[m,W]
      ·linarith only[A,F,G,E,B,M,J,K,s,R,C,D,N,f,W]
      ·linarith only[A,F,G,E,B,M,O,J,K,s,R,C,D,N,YF]
      ·linarith only[A,F,G,E,B,M,O,J,s,R,C,D,N,f,W]
      ·linarith only[A,F,G,E,B,M,O,J,K,s,R,C,D,N,W]
      ·linarith only[A,F,G,E,B,M,O,J,K,s,R,C,D,N,W]
     ·linarith only[A,F,G,E,S,J,Q,un,j,C,D,P,f,V,x]
  ·linarith only[A,F,G,E,B,J,h.pay.floor,um,rb,g,j,R,az,C,U]
  ·rcases h.noGPay with P|⟨P,YB⟩|P
   ·linarith only[E,B,M,h.b0,h.so,az,hz.hw,C,P]
   ·linarith only[A,F,G,E,B,O,J,h.pay.floor,yn,ya,g,j,R,C,D,YB]
   ·rcases h.ucJ with ⟨N,m⟩|⟨N,m⟩|⟨N,m,d,f⟩|⟨N,m,d,f⟩|⟨N,m,d,f⟩|⟨N,m,d,f⟩|⟨N,m,d,f⟩
    ·linarith only[A,F,G,E,B,J,av,g,j,R,az,C,D,P,m]
    ·linarith only[A,F,G,S,J,K,un,s,uv,g,j,C,D,P,m]
    ·linarith only[A,F,G,E,B,M,J,K,s,R,C,D,P,N,f]
    ·linarith only[A,F,G,n,B,J,K,un,s,g,j,R,C,D,f]
    ·linarith only[A,F,G,E,B,O,J,s,g,R,C,D,N,d,f]
    ·linarith only[A,F,G,S,J,K,un,s,uv,g,j,C,D,P,f]
    ·linarith only[A,F,G,S,J,K,un,s,uv,g,j,C,D,P,f]
  ·linarith only[A,F,n,S,J,I,s,uk,g,kz,YD,C,D,U]
  ·linarith only[A,F,G,n,S,J,I,s,uk,g,kz,YD,C,U]
  ·rcases h.neg hz with P|⟨P,YB⟩
   ·linarith only[A,F,G,n,J,I,Q,s,uk,g,kz,C,D,P]
   ·rcases ubS h.q.hp (by decide) (32) with N|N
    ·linarith only[A,F,G,S,J,I,s,uv,g,YD,C,D,P,YB]
    ·linarith only[A,F,G,S,J,I,s,uv,g,kz,D,P,YB,N]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 M O hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨o,W,m,Q,P,R,f,j,n,U,V,x,N,s⟩:=h.basics
  have C:=h.pay.pole.1
  have D:=h.pay.pos
  have I:=h.q.hi
  have J:=h.q.hX
  have K:=h.q.he.1
  have S:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside M hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,F⟩|⟨B,A,F⟩|⟨B,A⟩
  ·rcases hf with E|E
   ·linarith only[S,J,I,h.b0,h.so,D,C,Q,P,f,N,M,O,A,E]
   ·linarith only[S,J,K,I,h.q.hv.1,h.b0,h.so,D,C,R,U,V,N,M,B,A,E]
  ·linarith only[S,J,K,I,h.b0,h.so,D,Q,P,N,M,O,gr,A,F]
  ·rcases hf with E|E
   ·linarith only[J,K,I,h.b0,h.so,D,Q,P,N,M,O,B,A,F,E]
   ·linarith only[J,K,I,h.b0,D,C,W,R,N,M,O,ef,B,A,F,E]
  ·linarith only[S,J,I,h.bi,C,h.pay.floor,Q,P,R,N,O,hw,gr,her,B,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev S j hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,d,g,U,m,f,o,x,s,V,W,ay,n,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.q.he.1
  have C:=h.q.hi
  have D:=h.pay.pole.1
  have I:=h.q.hc
  have O:=h.so
  have Q:=h.b0
  have R:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step S with K|K
  ·specialize eqn K
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨F,J⟩|⟨F,J,N,P⟩|⟨F,J,N,P⟩|⟨F,J,N⟩
   ·rcases nu with E|E
    ·linarith only[I,B,C,R,Q,O,A,D,f,V,W,S,hs,hL,hX,F,J,E]
    ·linarith only[I,B,C,Q,O,A,U,m,S,j,hs,hL,hX,F,J,E]
   ·rcases nu with E|E
    ·linarith only[I,B,C,R,Q,O,A,D,f,V,W,S,hs,F,J,N,P,E]
    ·linarith only[I,B,C,Q,O,A,U,m,S,j,hs,F,J,N,P,E]
   ·rcases nu with E|E
    ·linarith only[I,B,C,R,Q,O,A,D,f,V,W,S,hs,F,J,N,P,E]
    ·linarith only[I,B,C,Q,O,A,U,m,S,j,hs,F,J,N,P,E]
   ·rcases nu with E|E
    ·linarith only[I,B,C,h.q.hs,h.bi,O,A,U,f,V,W,hs,rv,lmu,xmu,K,N,E]
    ·linarith only[I,B,C,h.q.hr,h.q.hs,h.bi,A,D,s,j,hs,K,F,J,N]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with F|F
   ·linarith only[B,C,R,Q,O,A,U,f,V,W,n,hs,hL,hX,xmu,K,y,F]
   ·linarith only[B,C,Q,O,A,D,U,o,n,hs,rv,lmu,xmu,K,y,F]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,g,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.hv.1
  have C:=h.q.he.1
  have D:=h.q.hc
  have E:=h.pay.pos
  have I:=h.q.hX
  have J:=h.q.hL
  have O:=h.pay.pole.1
  have P:=high.w2
  have R:=h.q.hi
  have V:=h.bi
  have j:=h.b0
  have n:=h.so
  have YA:=h.q.he.2
  have YH:=high.w5
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have s:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with F|⟨F,x⟩|⟨F,x⟩|⟨F,x⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨M,K,S,l⟩|⟨M,K,S⟩|⟨M,K,S⟩|⟨M,K⟩|⟨M,K,S,l⟩|⟨M,K,S⟩|⟨M,K,S,_⟩|⟨M,K⟩
   ·linarith only[B,h.q.hv.2,h.q.ha,j,n,hg,hw,A,M]
   ·linarith only[B,h.q.hv.2,h.q.ha,j,n,hg,hw,A,M]
   ·linarith only[D,I,B,j,n,E,O,av,yn,ya,hg,s,hw,A,M,K,S]
   ·linarith only[D,J,I,C,R,B,j,n,E,O,av,yn,ya,hg,A,M,K]
   ·rcases ubS h.q.hp (by decide) (51) with W|W
    ·rcases step53 i (0) with N|N
     ·rcases step53 e (0) with f|f
      ·linarith only[B,h.q.ha,j,hg,A,la,M,W,N,f]
      ·rcases ubS h.q.hp (by decide) (50) with o|o
       ·linarith only[YA,B,h.q.ha,j,hg,A,la,M,N,o]
       ·linarith only[D,j,E,un,g,av,hg,A,la,M,K,S,l,N,f,o]
     ·linarith only[D,B,j,n,E,g,av,yn,ya,hg,s,A,M,K,S,l,N]
    ·rcases h.cash67 with N|⟨N,Q⟩
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with f|f
      ·linarith only[D,C,R,V,E,g,ay,s,A,F,M,K,S,l,W,N,f]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with o|o
       ·linarith only[D,C,R,j,n,E,g,s,F,M,K,S,l,W,N]
       ·linarith only[D,C,R,j,n,E,g,ya,hg,s,A,M,K,S,l,N,o]
     ·rcases h.uCases with f|⟨f,YE,YF,YQ,YP⟩
      ·linarith only[D,C,R,j,n,E,s,F,M,K,S,l,W,N,f]
      ·linarith only[D,C,R,B,j,n,E,uv,hg,A,M,K,S,l,N,YF]
   ·rcases ubS h.q.hp (by decide) (45) with W|W
    ·rcases ubS h.q.hp (by decide) (44) with N|N
     ·linarith only[D,J,B,j,n,E,O,av,yn,ya,hg,s,A,M,K,S,N]
     ·rcases h.cash67 with f|⟨f,YE⟩
      ·rcases h.vCases with o|⟨o,YK,YJ,YI,YO,YN⟩
       ·rcases step53 k (83) with YC|YC
        ·linarith only[D,J,B,j,n,E,g,s,F,M,K,S,N,f,YC]
        ·linarith only[D,J,C,R,V,E,g,F,M,K,S,N,f,o,YC]
       ·linarith only[D,J,R,V,E,O,s,A,F,K,S,N,o,YK,YI,YN]
      ·rcases h.uCases with o|⟨o,YK,YJ,YI,YO⟩
       ·linarith only[D,J,C,R,j,n,E,s,F,M,K,S,N,f,o]
       ·linarith only[D,J,B,j,n,E,uv,hg,s,A,M,K,S,W,f,YJ]
    ·linarith only[D,J,C,R,j,n,E,g,uv,s,F,M,K,S,W]
   ·rcases h.vCases with W|⟨W,YD,YL,Ym,YS,YR⟩
    ·rcases h.ubv high with ⟨N,Q⟩|⟨N,Q,m,U⟩|⟨N,Q,m,U⟩|⟨N,Q,m,U,YB⟩|⟨N,Q,m,U,YB⟩
     ·linarith only[D,I,C,B,V,h.pay.floor,av,s,A,P,lm,F,M,K,S,Q]
     ·linarith only[D,I,C,B,V,g,s,A,P,F,M,K,S,N,Q,U]
     ·linarith only[D,I,YA,V,g,A,YH,lm,F,M,K,S,W,N,Q,U]
     ·linarith only[D,I,C,B,V,g,s,A,lm,F,M,K,S,N,Q,U]
     ·linarith only[D,I,C,B,V,g,s,A,lm,F,M,K,S,N,Q,U]
    ·rcases h.ubv high with ⟨N,Q⟩|⟨N,Q,m,U⟩|⟨N,Q,m,U⟩|⟨N,Q,m,U,YB⟩|⟨N,Q,m,U,YB⟩
     ·linarith only[YS,N]
     ·linarith only[D,I,R,V,O,s,A,P,F,M,K,S,W,YD,YR,U]
     ·linarith only[YA,R,P,W,YD,m]
     ·linarith only[s,P,W,YD,Q]
     ·linarith only[s,P,W,YD,Q]
   ·rcases se F M with ⟨W,YD⟩|W
    ·simp only at YD
     rcases h.ubv high with ⟨N,Q⟩|⟨N,Q,m,U⟩|⟨N,Q,m,U⟩|⟨N,Q,m,U,YB⟩|⟨N,Q,m,U,YB⟩
     ·rcases h.fix with f|⟨f,YE,YF⟩
      ·linarith only[N,f]
      ·linarith only[D,J,I,C,B,V,h.pay.floor,av,s,A,P,lm,F,M,K,Q]
     ·rcases ubS h.q.hp (by decide) (42) with f|f
      ·linarith only[D,J,I,YA,B,V,g,yn,ya,s,P,F,M,K,N,U,f]
      ·rcases step53 p (1039) with o|o
       ·rcases h.vCases with YC|⟨YC,YM,Yf,YW,YV,YU⟩
        ·linarith only[D,J,I,V,g,s,A,F,M,K,N,Q,U,f,o,YC]
        ·linarith only[h.q.hv.2,A,P,F,M,U,o,YC,YM]
       ·linarith only[D,J,I,R,V,g,s,A,F,M,K,N,Q,m,f,o]
     ·rcases h.vCases with f|⟨f,YE,YF,YQ,YP,Yj⟩
      ·linarith only[D,J,I,YA,V,g,A,YH,lm,F,M,K,N,Q,U,f]
      ·linarith only[YA,R,P,m,f,YE]
     ·linarith only[D,J,I,C,B,V,g,s,A,lm,F,M,K,N,Q,U]
     ·linarith only[D,J,I,C,B,V,g,s,A,lm,F,M,K,N,Q,U]
    ·rcases h.ubv high with ⟨N,Q⟩|⟨N,Q,m,U⟩|⟨N,Q,m,U⟩|⟨N,Q,m,U,YB⟩|⟨N,Q,m,U,YB⟩
     ·linarith only[D,J,I,C,B,V,h.pay.floor,av,s,A,P,lm,F,K,W,Q]
     ·linarith only[D,J,I,C,B,V,g,s,A,P,F,K,W,N,Q,U]
     ·linarith only[D,J,I,R,V,g,s,A,P,YH,lm,F,K,W,N,U]
     ·linarith only[D,J,I,C,B,V,g,s,A,lm,F,K,W,N,Q,U]
     ·linarith only[D,J,I,C,B,V,g,s,A,lm,F,K,W,N,Q,U]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 F with d|⟨d,YG⟩|d
   ·linarith only[J,I,C,R,B,j,n,E,O,av,yn,ya,A,F,x,y,d]
   ·linarith only[I,C,R,B,j,n,E,O,av,yn,ya,A,F,x,y,d,YG]
   ·rcases h.fix with W|⟨W,YD,YL⟩
    ·rcases h.ubv high with ⟨N,Q⟩|⟨N,Q,m,U⟩|⟨N,Q,m,U⟩|⟨N,Q,m,U,YB⟩|⟨N,Q,m,U,YB⟩
     ·linarith only[W,N]
     ·linarith only[J,I,C,B,V,g,s,A,P,F,x,y,d,W,Q,U]
     ·linarith only[J,I,R,V,g,s,A,P,YH,lm,F,x,y,d,W,U]
     ·linarith only[J,I,C,B,V,g,s,A,lm,F,x,y,d,W,Q,U]
     ·linarith only[J,I,C,B,V,g,s,A,lm,F,x,y,d,W,Q,U]
    ·linarith only[J,I,C,B,V,h.pay.floor,av,s,A,P,lm,F,x,y,d,YL]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 F with d|⟨d,YG,YT⟩|d
   ·linarith only[J,I,C,R,B,j,n,E,O,av,yn,ya,cm,A,F,y,d]
   ·linarith only[C,R,V,E,O,g,av,cm,A,P,lm,F,y,d,YG,YT]
   ·linarith only[J,I,C,B,V,O,h.pay.floor,av,cm,s,A,P,lm,F,y,d]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[J,I,C,R,B,j,n,E,O,g,av,cm,A,P,x,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5134 (z:Site74) (pay:∀ (d:Line53),ub6 .p 128 d → 0≤T0 128 z d):F5134 z:=by
 have h:=pay ⟨24872438,24074017,-30750291,6023219,18815394,-24838473,-6464301,0,2142259,41823299,625414,4311041,-8536185,0,262541,659841,917770⟩ ⟨by decide,by decide,by decide,cast75xh414k6⟩
 dsimp only [F5134,holds,coords,R5134,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xu58k15:EvenRules53 32 ⟨13236588,8502592,-6895648,3629535,2744801,-5331300,-3753828,243826,1133441,4545369,79284,-376224,120,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,L,l,P,d,av,uk,g,ue,n,f,S,cm,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.q.hv.1
  have C:=h.q.hc
  have D:=h.q.he.2
  have E:=h.q.hi
  have G:=h.bi
  have K:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨m,s,J,kz,o,U,ar⟩:=h.noG hz
  rcases cost with N|N|N
  ·rcases h.cash67 with W|⟨W,x⟩
   ·rcases ubS h.q.hp (by decide) (2) with R|R
    ·rcases h.ucJ with ⟨O,I⟩|⟨O,I⟩|⟨O,I,V,Q⟩|⟨O,I,V,Q⟩|⟨O,I,V,Q⟩|⟨O,I,V,Q⟩|⟨O,I,V,Q⟩
     ·linarith only[W,O]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (2) with F|F
      ·rcases ubS h.q.hp (by decide) (0) with M|M
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with j|j
        ·linarith only[C,E,B,G,K,A,L,P,n,J,N,M]
        ·linarith only[C,E,B,G,A,h.limit,L,P,f,J,N,M,j]
       ·linarith only[C,E,B,G,K,A,L,P,S,J,N,I,M]
      ·rcases ubS h.q.hp (by decide) (0) with M|M
       ·linarith only[D,B,h.limit,f,m,F,M]
       ·linarith only[C,D,E,B,G,K,A,L,P,N,F,M]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with F|F
      ·linarith only[C,E,B,G,A,L,P,S,J,U,N,I,F]
      ·linarith only[C,D,E,B,G,K,A,L,P,f,N,I,F]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with F|F
      ·linarith only[C,D,B,G,A,L,P,S,m,J,U,I,F]
      ·linarith only[C,D,E,B,G,K,A,L,P,J,U,I,F]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with F|F
      ·linarith only[C,D,B,G,A,L,P,S,m,J,U,I,F]
      ·linarith only[C,D,E,B,G,K,A,L,P,f,J,I,F]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with F|F
      ·linarith only[C,B,G,A,L,P,S,J,U,N,I,Q,F]
      ·linarith only[C,D,E,B,G,K,A,L,P,f,J,I,F]
     ·linarith only[C,D,B,G,K,L,P,S,m,J,N,I,Q]
    ·linarith only[C,D,E,B,G,K,A,L,P,S,U,N,R]
   ·rcases ubS h.modT (by decide) (0) with R|R
    ·linarith only[C,D,E,B,G,K,A,S,s,U,N,W,R]
    ·linarith only[C,E,B,G,K,A,L,n,S,J,U,N,R]
  ·linarith only[C,B,G,K,A,h.pay.pole.1,h.pay.floor,L,S,J,U,hz.hw,N]
  ·linarith only[C,D,E,B,G,K,A,h.pay.pole.1,L,n,o,N]
 ·intro k r e w a H G c b v i p T u h lev hb0 L R hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨W,K,d,s,o,av,g,x,V,J,U,ay,cm,l⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.hc
  have F:=h.q.he.2
  have M:=h.so
  have Q:=h.bi
  have S:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases ubV hb0 (by decide) (0) with N|N
  ·rcases step53 k (0) with E|E
   ·rcases step53 i (0) with C|C
    ·rcases ubV hb0 (by decide) (-1) with I|I
     ·linarith only[D,F,h.q.hv.2,h.q.hK,Q,M,B,A,K,J,L,E,I]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with O|O
      ·linarith only[D,S,h.q.hr,h.q.hK,Q,M,B,A,K,V,J,L,E]
      ·linarith only[S,h.b0,M,h.limit,U,E,C,I,O]
    ·linarith only[D,S,Q,M,B,A,W,K,J,L,R,N,C]
   ·rcases h.vCases with C|⟨C,n,P,m,j,f⟩
    ·linarith only[D,F,h.q.hi,Q,M,B,A,K,J,L,N,E,C]
    ·linarith only[D,F,h.q.hi,Q,M,B,A,K,J,L,N,C,P]
  ·linarith only[D,F,h.q.hi,Q,M,B,A,K,J,L,R,hw,N]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,V,um,g,uv,av,uk,ur,ue,yn,ya,d,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.hi
  have C:=h.pay.pos
  have D:=h.q.hv.1
  have E:=h.q.he.2
  have I:=h.q.hc
  have J:=h.pay.pole.1
  have K:=h.bi
  have Q:=high.w5
  have R:=h.q.he.1
  have m:=h.so
  have n:=high.w2
  have s:=high.toHigh53
  have l:=h.q.ha
  have YF:=h.q.hv.2
  have YI:=h.b0
  have YN:=high.step66
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak s
  rcases ubV hb0 (by decide) (2) with o|o
  ·rcases ubS h.q.hp (by decide) (12) with L|L
   ·linarith only[E,D,YI,m,C,J,V,yn,cm,hg,A,la,o,L]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with j|j
    ·rcases h.bucket hg with N|⟨N,f⟩|⟨N,f⟩|⟨N,f⟩
     ·rcases step53 e (0) with F|F
      ·rcases step53 k (19) with O|O
       ·rcases ubV hb0 (by decide) (1) with M|M
        ·linarith only[D,l,YI,m,hg,ie,hw,A,F,M]
        ·linarith only[D,YI,m,ie,L,F,O,M]
       ·linarith only[I,B,K,C,J,V,d,ie,A,o,j,N,F,O]
      ·rcases ubV hb0 (by decide) (1) with O|O
       ·linarith only[I,D,YI,m,C,J,V,yn,hg,hw,A,la,F,O]
       ·linarith only[I,B,K,m,C,J,V,d,A,L,j,N,F,O]
     ·linarith only[D,l,YI,m,C,J,V,yn,hw,A,la,o,N,f]
     ·linarith only[D,YF,l,YI,m,hw,A,o,N]
     ·linarith only[D,YF,l,YI,m,hw,A,o,N]
    ·rcases step53 k (19) with N|N
     ·linarith only[D,YI,m,C,J,V,ya,cm,hg,ie,A,L,j,N]
     ·rcases ubS h.q.hp (by decide) (13) with F|F
      ·rcases h.vCases with O|⟨O,YB,YG,YL,YO,YU⟩
       ·linarith only[E,B,K,C,V,g,cm,hg,o,j,N,F,O]
       ·linarith only[ya,j,YB]
      ·linarith only[R,B,K,m,C,J,V,d,cm,hg,A,o,N,F]
  ·rcases h.bucket hg with L|⟨L,YM⟩|⟨L,YM⟩|⟨L,YM⟩
   ·rcases h.ubv s with ⟨j,U⟩|⟨j,U,YC,YE⟩|⟨j,U,YC,YE⟩|⟨j,U,YC,YE,YQ⟩|⟨j,U,YC,YE,YQ⟩
    ·rcases h.cash67 with N|⟨N,f⟩
     ·linarith only[j,N]
     ·rcases ubS h.q.hp (by decide) (11) with F|F
      ·rcases ubS h.modT (by decide) (0) with O|O
       ·linarith only[I,K,uv,av,d,ie,A,lm,o,L,j,f,F,O]
       ·rcases h.fix with M|⟨M,YA,YK⟩
        ·linarith only[N,M]
        ·rcases ubS h.modT (by decide) (10) with P|P
         ·linarith only[I,R,B,K,V,d,A,lm,o,L,f,F,YA,P]
         ·linarith only[I,K,h.pay.floor,V,d,ie,A,lm,o,L,f,F,YA,P]
      ·rcases ubS h.modT (by decide) (10) with O|O
       ·rcases h.fix with M|⟨M,YA,YK⟩
        ·linarith only[j,M]
        ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (2) with P|P
         ·linarith only[I,R,B,K,V,d,A,o,L,f,F,O,YA,P]
         ·linarith only[I,R,B,K,V,ya,A,Q,o,L,f,O,YA,P]
       ·rcases h.fix with M|⟨M,YA,YK⟩
        ·linarith only[V,O,M]
        ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (2) with P|P
         ·linarith only[I,R,B,K,h.pay.floor,V,d,A,o,L,F,O,YA,P]
         ·linarith only[I,R,K,h.pay.floor,V,ya,ie,A,Q,o,L,O,YA,P]
    ·rcases ubS h.q.hp (by decide) (10) with N|N
     ·rcases step53 b (0) with F|F
      ·linarith only[I,E,D,l,V,g,yn,hg,n,o,YC,YE,N,F]
      ·linarith only[I,E,D,YF,l,K,V,g,yn,hg,n,o,YE,N]
     ·linarith only[I,B,K,V,g,d,ie,A,o,L,U,YC,YE,N]
    ·rcases h.ueM s with ⟨N,f⟩|N|⟨N,f,YH,x⟩|⟨N,f,YH,x⟩
     ·linarith only[j,N]
     ·rcases ubS h.q.hp (by decide) (10) with F|F
      ·linarith only[E,l,hg,A,n,lm,U,F]
      ·linarith only[B,A,n,L,U,YC,N,F]
     ·linarith only[I,B,K,V,g,d,ie,A,o,L,U,f,YH,x]
     ·rcases h.vCases with F|⟨F,YP,Yj,Yf,YW,YV⟩
      ·rcases YN (1) B R J with O|O|O
       ·rcases ubS h.q.hp (by decide) (12) with M|M
        ·rcases ubS h.q.hp (by decide) (11) with P|P
         ·rcases step53 p (54) with S|S
          ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with W|W
           ·rcases ubS h.q.hp (by decide) (10) with YD|YD
            ·linarith only[E,YF,hg,lm,U,f,YD]
            ·rcases step53 i (0) with YJ|YJ
             ·linarith only[E,d,A,Q,o,L,x,F,S,W,YJ]
             ·linarith only[E,U,F,YJ]
           ·linarith only[E,ya,hg,lm,U,F,P,W]
          ·linarith only[I,K,V,g,d,A,lm,o,L,x,F,O,P,S]
         ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (2) with S|S
          ·linarith only[I,B,K,V,g,d,A,o,L,U,x,F,P,S]
          ·rcases step53 i (0) with W|W
           ·rcases step53 k (27) with YD|YD
            ·linarith only[o,L,j,U,F,O,P,W,YD]
            ·linarith only[I,E,YI,K,V,g,A,Q,L,x,F,M,S,YD]
           ·linarith only[E,U,F,W]
        ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (5) with P|P
         ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (4) with S|S
          ·linarith only[I,B,K,V,g,d,A,o,L,U,x,F,M,S]
          ·rcases step53 i (0) with W|W
           ·linarith only[I,K,h.pay.floor,V,A,Q,o,L,j,F,O,M,S,W]
           ·linarith only[E,U,F,W]
         ·linarith only[I,K,C,h.pay.floor,V,g,ya,A,Q,o,L,U,F,P]
       ·rcases step53 p (54) with M|M
        ·rcases ubS h.q.hp (by decide) (11) with P|P
         ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with S|S
          ·rcases step53 i (0) with W|W
           ·linarith only[E,d,A,Q,o,L,x,F,M,S,W]
           ·linarith only[E,U,F,W]
          ·linarith only[E,ya,hg,lm,U,F,P,S]
         ·linarith only[B,A,o,L,U,x,F,O,M,P]
        ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with P|P
         ·rcases YN (0) B R J with S|S|S
          ·rcases ubS h.q.hp (by decide) (11) with W|W
           ·linarith only[I,K,V,g,d,A,lm,o,L,x,F,M,S,W]
           ·linarith only[B,d,A,L,U,YC,F,P,W]
          ·linarith only[f,S]
          ·linarith only[d,P,S]
         ·rcases ubS h.q.hp (by decide) (11) with S|S
          ·linarith only[E,ya,hg,lm,U,F,P,S]
          ·linarith only[B,A,L,U,YC,F,O,S]
       ·rcases ubS h.q.hp (by decide) (12) with M|M
        ·linarith only[E,hg,A,Q,U,F,O,M]
        ·rcases YN (2) B R J with P|P|P
         ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (4) with S|S
          ·linarith only[I,B,K,V,g,d,A,o,L,U,x,F,M,S]
          ·rcases step53 i (0) with W|W
           ·linarith only[I,K,h.pay.floor,V,A,Q,o,L,j,F,M,P,S,W]
           ·linarith only[E,U,F,W]
         ·linarith only[I,B,K,V,g,d,A,o,L,U,x,F,M,P]
         ·linarith only[I,K,C,h.pay.floor,V,g,d,A,Q,o,L,U,F,P]
      ·linarith only[f,YP]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with N|N
     ·linarith only[I,B,K,V,g,d,ie,A,lm,o,L,YC,YE,N]
     ·linarith only[I,R,B,K,V,g,ya,ie,A,Q,o,L,YE,N]
    ·linarith only[I,B,K,V,g,d,ie,A,Q,lm,o,L,YC,YE]
   ·linarith only[B,D,K,m,C,J,V,yn,A,n,lm,la,L,YM]
   ·rcases ubV hb0 (by decide) (7) with j|j
    ·linarith only[R,B,D,K,m,C,J,V,yn,cm,A,la,L,j]
    ·rcases h.ueM s with ⟨N,f⟩|N|⟨N,f,YH,x⟩|⟨N,f,YH,x⟩
     ·rcases ubS h.modT (by decide) (0) with F|F
      ·linarith only[B,D,K,m,C,av,d,cm,A,Q,lm,L,N,F]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with O|O
       ·rcases h.fix with M|⟨M,YA,YK⟩
        ·linarith only[N,M]
        ·linarith only[B,D,K,m,C,V,yn,cm,A,n,lm,la,L,F]
       ·rcases ubV hb0 (by decide) (8) with M|M
        ·linarith only[E,B,D,K,m,C,V,ya,cm,A,L,F,O,M]
        ·linarith only[B,K,h.pay.floor,V,uv,d,cm,ie,A,n,Q,L,f,M]
     ·rcases ubS h.q.hp (by decide) (31) with F|F
      ·linarith only[E,D,YF,l,lm,L,F]
      ·rcases h.ubv s with ⟨O,YB⟩|⟨O,YB,YG,YL⟩|⟨O,YB,YG,YL⟩|⟨O,YB,YG,YL,YO⟩|⟨O,YB,YG,YL,YO⟩
       ·rcases ubS h.modT (by decide) (0) with M|M
        ·linarith only[D,av,N,O,M]
        ·linarith only[B,D,K,m,C,V,yn,cm,A,n,lm,la,L,M]
       ·rcases step53 e (0) with M|M
        ·linarith only[B,D,K,m,C,V,g,yn,cm,A,n,L,YB,M]
        ·linarith only[B,K,C,V,g,yn,cm,A,n,L,j,F,YG,M]
       ·rcases h.vCases with M|⟨M,YA,YK,YT,YS,YR⟩
        ·linarith only[B,K,C,V,g,yn,cm,A,L,j,N,F,YB,M]
        ·linarith only[E,B,n,N,YG,M]
       ·linarith only[D,ie,A,lm,N,YB]
       ·linarith only[D,ie,A,lm,N,YB]
     ·linarith only[R,B,D,K,m,C,V,g,d,cm,A,L,f,YH]
     ·rcases ubV hb0 (by decide) (8) with F|F
      ·rcases ubS h.q.hp (by decide) (32) with O|O
       ·rcases step53 i (0) with M|M
        ·linarith only[E,lm,L,f,O,M]
        ·linarith only[E,D,K,m,C,V,g,d,cm,A,L,f,F,M]
       ·linarith only[B,D,K,m,C,V,g,d,cm,A,L,YH,F,O]
      ·linarith only[B,K,h.pay.floor,V,g,uv,d,cm,ie,A,Q,L,x,F]
   ·linarith only[R,B,D,K,m,C,J,V,yn,cm,A,lm,la,YM]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5267 (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d → 0≤T0 32 z d):F5267 z:=by
 have h:=pay ⟨13236588,8502592,-6895648,3629535,2744801,-5331300,-3753828,243826,1133441,4545369,79284,-376224,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast75xu58k15⟩⟩
 dsimp only [F5267,holds,coords,R5267,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xp1113k0:MixRules62 .psi 32 ⟨178517453,99266268,-195633546,43035509,55045182,-10750496,-28578814,-527584,5693188,77677284,0,13760739,-28195785,19039816,3640182,453805,0⟩ 2048375:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,m,um,o,d,av,uk,ur,ue,yn,W,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have B:=h.q.he.1
  have D:=h.q.hi
  have E:=h.q.hv.2
  have F:=h.limit
  have G:=h.pay.pole.1
  have I:=h.bi
  have K:=h.cz
  have O:=h.q.hL
  have Q:=h.q.hX
  have g:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,R,V,kz,l,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨C,J,P,YD⟩|⟨C,J⟩|⟨C,J⟩|⟨C,J⟩|⟨C,J⟩
  ·rcases uqn (mix) C (by decide) with ⟨f,N,n,U⟩|⟨f,N,n,U,YC⟩
   ·rcases h.ucJ with ⟨M,S⟩|⟨M,S⟩|⟨M,S,s,x⟩|⟨M,S,s,x⟩|⟨M,S,s,x⟩|⟨M,S,s,x⟩|⟨M,S,s,x⟩
    ·linarith only[A,B,D,E,I,g,K,F,m,W,R,C,J,P,U,M]
    ·rcases h.vCases with j|⟨j,YB,YH,YG,YF,YE⟩
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YA|YA
      ·linarith only[A,D,h.q.hr,h.q.hs,I,K,re,o,V,J,P,U,M,j,YA]
      ·linarith only[A,D,I,g,K,F,o,W,V,C,J,P,U,M,j,YA]
     ·linarith only[A,B,D,I,K,G,m,W,R,C,J,P,U,S,j,YB]
    ·linarith only[A,B,D,I,g,K,m,o,d,W,R,C,J,P,U,S]
    ·linarith only[A,B,D,I,g,K,m,o,d,W,R,C,J,P,U,S]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with j|j
     ·linarith only[A,B,D,I,K,m,o,R,V,kz,J,P,U,S,s,j]
     ·linarith only[A,D,I,g,K,m,o,d,W,ez,C,J,P,U,S,j]
    ·linarith only[A,B,D,I,g,K,m,o,d,W,R,C,J,P,U,S]
    ·linarith only[A,B,D,I,g,K,m,o,d,W,R,C,J,P,U,S]
   ·linarith only[A,B,D,E,I,g,G,F,m,W,R,C,J,P,U,YC]
  ·rcases uhz (mix) C (by decide) with ⟨f,N⟩|⟨f,N,n⟩
   ·rcases h.noGPay with M|⟨M,S⟩|M
    ·linarith only[A,O,Q,B,h.q.hr,h.q.ha,I,K,G,m,W,R,V,C,N,M]
    ·linarith only[A,O,Q,B,D,E,I,K,F,m,W,R,V,C,N,M]
    ·linarith only[A,O,Q,B,D,E,I,K,G,F,m,W,R,V,C,N]
   ·linarith only[A,O,Q,B,D,E,I,G,F,m,W,R,V,C,N,n]
  ·obtain ⟨f,N⟩:=ugc (mix) C (by decide)
   rcases h.noGPay with M|⟨M,S⟩|M
   ·linarith only[A,O,Q,B,h.q.hv.1,E,I,K,um,o,W,V,az,C,N,M]
   ·linarith only[A,O,Q,B,D,E,I,K,F,m,W,R,V,C,N,M]
   ·linarith only[A,O,Q,B,D,E,I,K,G,F,m,W,R,V,C,N]
  ·obtain ⟨f,N⟩:=ugT (mix) C (by decide)
   linarith only[A,O,Q,B,D,E,I,K,G,F,m,W,R,V,C,N]
  ·rcases uqo (mix) C (by decide) with ⟨f,N,n⟩|⟨f,N,n⟩|⟨f,N⟩
   ·linarith only[A,O,D,E,I,K,F,o,d,W,ez,kz,l,C,N,n]
   ·linarith only[A,O,Q,D,E,I,F,o,d,W,ez,kz,l,C,N,n]
   ·linarith only[A,O,Q,D,E,I,K,F,o,d,W,ez,kz,l,f,N]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 f O hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨g,j,s,U,S,m,x,o,d,n,N,ay,P,l⟩:=h.basics
  have B:=h.q.hv.2
  have D:=h.limit
  have E:=h.q.hi
  have F:=h.q.hX
  have J:=h.q.hL
  have Q:=h.cz
  have R:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside f hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  rcases cost with ⟨A,K⟩|⟨A,K⟩|⟨A,K,W⟩|⟨A,K,W⟩|⟨A,K⟩
  ·rcases ulh (ucN mix hp) A (by decide) with ⟨I,C⟩|⟨I,C,M⟩
   ·linarith only[J,F,E,B,h.q.hK,R,h.so,Q,D,U,S,N,P,O,gr,her,C]
   ·linarith only[J,F,E,B,R,h.so,Q,D,U,S,N,P,O,gr,her,A,M]
  ·obtain ⟨I,C,M⟩:=uet (ucN mix hp) A (by decide)
   rcases hf with V|V
   ·linarith only[J,F,E,B,R,h.so,Q,D,U,S,N,P,f,O,A,M,V]
   ·linarith only[J,F,h.q.he.1,E,R,h.so,Q,h.pay.pole.1,j,m,N,P,f,O,A,M,V]
  ·rcases umh (ucN mix hp) A (by decide) with ⟨I,C,M⟩|⟨I,C⟩
   ·linarith only[F,E,B,R,h.so,Q,D,U,S,N,P,O,gr,her,I,C,M]
   ·linarith only[J,F,E,B,R,Q,D,U,S,N,P,O,hw,gr,her,I,C]
  ·obtain ⟨I,C⟩:=uqh (ucN mix hp) A (by decide)
   linarith only[J,F,E,B,R,Q,D,U,S,N,P,O,hw,gr,her,A,C]
  ·obtain ⟨I,C⟩:=uqi (ucN mix hp) A (by decide)
   linarith only[J,F,E,B,R,Q,D,U,S,N,P,O,hw,gr,her,A,C]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev Q P hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨g,W,x,j,V,U,o,n,d,s,O,ay,m,l⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.q.he.1
  have F:=h.q.hc
  have I:=h.so
  have J:=h.cz
  have K:=h.bi
  have N:=h.limit
  have f:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step Q with E|E
  ·specialize eqn E
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 E
   simp only[ubq,psiSpec] at eqn2
   rcases uz3 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·rcases nu with C|C
    ·linarith only[F,D,B,f,K,I,J,A,U,O,Q,P,hk,hL,hX,wx0,wx3,C]
    ·linarith only[F,B,K,I,J,A,N,W,V,O,Q,P,hk,hL,hX,wx0,wx3,C]
   ·rcases nu with C|C
    ·linarith only[F,D,B,f,K,I,J,A,U,O,Q,P,hk,wx0,wx1,wx2,wx7,C]
    ·linarith only[F,B,K,I,J,A,N,W,V,O,Q,P,hk,wx0,wx1,wx2,wx7,C]
   ·rcases nu with C|C
    ·linarith only[F,D,B,f,K,I,J,A,U,O,Q,P,hk,wx0,wx1,wx2,wx7,C]
    ·linarith only[F,B,K,I,J,A,N,W,V,O,Q,P,hk,wx0,wx1,wx2,wx7,C]
   ·linarith only[F,D,B,K,I,J,N,j,n,O,P,hk,rv,E,wx0,wx1,wx5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-96+3*U67≤yT:=by linarith only[y,um67]
   have w71:-64+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with S|S
   ·linarith only[D,B,f,K,I,J,A,U,O,m,P,hs,hL,hX,lmu,E,w71,S]
   ·linarith only[D,B,K,I,J,N,j,o,O,m,P,hk,rv,lmu,xmu,E,w71,S]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,x,uv,d,uk,ur,ue,yn,f,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have C:=h.pay.pole.1
  have E:=h.q.hi
  have F:=h.q.hc
  have J:=h.q.he.1
  have K:=h.q.hX
  have M:=h.cz
  have P:=h.bi
  have R:=h.q.hL
  have S:=high.w2
  have V:=h.so
  have W:=h.q.hv.1
  have YD:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have o:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨l,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with D|⟨D,n⟩|⟨D,n⟩|⟨D,n⟩
  ·specialize one D
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY D
   simp only[Main,ubq,psiSpec] at extra
   rcases one with ⟨B,I,U,YH⟩|⟨B,I,U⟩|⟨B,I,U⟩|⟨B,I⟩|⟨B,I,U,YH⟩|⟨B,I,U⟩|⟨B,I,U,_⟩|⟨B,I⟩
   ·obtain ⟨s,m,Q,YC⟩:=compatibleMain67x0 (extra) B (by decide)
    linarith only[W,h.q.hv.2,YD,h.b0,V,hg,hw,A,B]
   ·obtain ⟨s,m,Q⟩:=compatibleMain67x1 (extra) B (by decide)
    linarith only[W,h.q.hv.2,YD,h.b0,V,hg,hw,A,B]
   ·obtain ⟨s,m,Q⟩:=uqj (extra) B (by decide)
    linarith only[F,K,W,h.b0,V,M,C,un,d,f,hg,o,hw,A,B,I,Q]
   ·obtain ⟨s,m⟩:=uqk (extra) B (by decide)
    linarith only[F,R,K,J,E,P,V,M,C,un,d,f,hg,o,A,B,m]
   ·obtain ⟨s,m,Q,YC⟩:=uql (extra) B (by decide)
    rcases ubS h.q.hp (by decide) (12) with O|O
    ·linarith only[F,W,h.q.hv.2,V,M,C,un,d,f,hg,A,la,B,I,U,YC,O]
    ·rcases h.vCases with N|⟨N,j,YB,YA,YG,YI⟩
     ·linarith only[F,J,E,P,V,M,x,d,f,A,D,B,I,U,YC,O,N]
     ·linarith only[F,E,P,M,C,f,o,A,D,B,I,U,YC,O,N,j,YI]
   ·obtain ⟨s,m,Q⟩:=uqm (extra) B (by decide)
    rcases ubS h.q.hp (by decide) (11) with O|O
    ·rcases step53 e (0) with N|N
     ·linarith only[W,YD,h.b0,V,hg,o,A,B,O,N]
     ·linarith only[F,R,E,h.b0,M,C,un,d,f,hg,A,la,B,I,Q,O,N]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with N|N
     ·linarith only[F,R,J,E,P,V,M,x,d,o,A,D,B,I,Q,O,N]
     ·linarith only[F,R,J,E,P,V,M,x,uv,f,hg,o,A,B,I,Q,N]
   ·obtain ⟨s,m,Q,_⟩:=uiO (extra) B (by decide)
    rcases h.vCases with O|⟨O,YF,YN,YM,YL,YJ⟩
    ·rcases h.ubv high with ⟨N,j⟩|⟨N,j,YB,YA⟩|⟨N,j,YB,YA⟩|⟨N,j,YB,YA,YG⟩|⟨N,j,YB,YA,YG⟩
     ·linarith only[F,K,J,E,P,M,d,f,A,S,l,D,B,I,Q,O,N]
     ·rcases ubS h.q.hp (by decide) (10) with YE|YE
      ·linarith only[F,K,h.q.he.2,W,YD,P,M,x,f,hg,S,l,B,I,Q,N,YE]
      ·linarith only[F,K,J,E,P,M,x,f,A,D,B,I,Q,O,N,j,YE]
     ·linarith only[F,K,E,YD,P,M,x,f,A,l,D,B,I,Q,O,N,j]
     ·linarith only[F,K,J,P,M,x,f,o,A,l,D,B,I,Q,O,N,j]
     ·linarith only[F,K,J,P,M,x,f,o,A,l,D,B,I,Q,O,N,j]
    ·linarith only[F,K,E,P,M,C,f,o,A,S,D,B,I,Q,O,YF,YJ]
   ·obtain ⟨s,m⟩:=ued (extra) B (by decide)
    rcases se D B with ⟨O,YF⟩|O
    ·simp only at YF
     linarith only[F,R,K,E,P,M,x,uv,f,o,A,S,high.w5,l,D,B,m]
    ·linarith only[F,R,K,E,P,M,x,uv,f,o,A,S,high.w5,l,D,m,O]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb2 D with g|⟨g,YK⟩|g
   ·linarith only[R,K,J,E,P,V,M,C,un,d,f,o,A,D,n,y2,g]
   ·linarith only[K,J,E,P,V,M,C,un,d,f,o,A,D,n,y2,g,YK]
   ·linarith only[R,K,E,P,M,x,uv,f,o,A,S,high.w5,l,D,n,y2,g]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[R,K,J,E,P,V,M,C,un,d,f,cm,o,S,l,D,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[R,K,J,E,P,V,M,C,un,d,f,cm,o,S,l,n,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5219 (z:Site74) (pay:∀ (d:Line53) (C:ℤ),udV .psi 32 d C → 0≤T0 32 z d+C*z.mix):F5219 z:=by
 have h:=pay ⟨178517453,99266268,-195633546,43035509,55045182,-10750496,-28578814,-527584,5693188,77677284,0,13760739,-28195785,19039816,3640182,453805,0⟩ (2048375) ⟨by decide,by decide,by decide,cast75xp1113k0⟩
 dsimp only [F5219,holds,coords,R5219,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xp402k1:Rules53 .p 1024 ⟨11952678,11952678,-18357586,7074746,7563051,-14637657,-4877479,0,4000000010,42329535,1040,1343275,-3445586,4000000002,114033,326464,335031⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨d,V,um,j,uv,av,x,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have B:=h.q.hv.1
  have E:=h.pay.pos
  have F:=h.q.he.2
  have G:=h.q.hi
  have K:=h.cz
  have M:=h.q.hL
  have O:=h.q.hX
  have P:=h.pay.pole.1
  have m:=h.so
  have n:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨W,o,S,kz,s,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨D,C,I,R⟩|⟨D,C,I,R,l⟩|⟨D,C⟩|⟨D,C,I⟩|⟨D,C⟩|⟨D,C,I⟩|⟨D,C,I⟩|⟨D,C⟩
  ·rcases h.ucJ with ⟨N,J⟩|⟨N,J⟩|⟨N,J,Q,U⟩|⟨N,J,Q,U⟩|⟨N,J,Q,U⟩|⟨N,J,Q,U⟩|⟨N,J,Q,U⟩
   ·linarith only[A,B,K,E,d,x,ue,o,S,D,C,I,R,N]
   ·rcases ubS h.q.hp (by decide) (0) with f|f
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with g|g
     ·linarith only[A,G,B,h.q.hs,K,E,d,V,j,S,D,C,I,R]
     ·linarith only[A,G,B,K,E,h.limit,d,V,j,ya,S,D,C,I,R,g]
    ·linarith only[A,F,G,n,m,K,E,V,j,W,S,C,I,R,f]
   ·linarith only[A,F,B,K,E,V,j,W,S,az,C,I,R,J,Q]
   ·linarith only[A,F,G,B,K,E,V,j,S,D,C,I,R,J,Q]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with f|f
    ·linarith only[A,F,G,B,K,E,V,j,S,D,C,I,R,J,Q]
    ·linarith only[A,F,B,n,m,K,E,V,j,ya,W,D,C,I,R,J,f]
   ·linarith only[A,F,B,K,V,j,W,S,D,C,I,R,J,Q,U]
   ·linarith only[A,F,B,K,V,j,W,S,D,C,I,R,J,Q,U]
  ·linarith only[A,G,B,E,P,V,x,o,S,D,C,I,R,l]
  ·rcases h.noGPay with N|⟨N,J⟩|N
   ·linarith only[h.q.he.1,B,h.q.hv.2,n,m,az,hz.hw,D,N]
   ·linarith only[A,M,O,B,K,d,W,o,S,az,hz.hw,D,C,N,J]
   ·linarith only[A,M,O,B,K,P,d,j,av,W,S,hz.hw,D,C,N]
  ·linarith only[A,M,O,B,P,V,rb,W,o,S,hz.hw,D,C,I]
  ·linarith only[A,M,O,B,K,P,V,rb,W,o,S,hz.hw,D,C]
  ·linarith only[A,M,G,K,E,P,V,x,W,kz,s,D,C,I]
  ·linarith only[A,M,O,G,E,P,V,x,W,kz,s,D,C,I]
  ·rcases h.ucJ with ⟨N,J⟩|⟨N,J⟩|⟨N,J,Q,U⟩|⟨N,J,Q,U⟩|⟨N,J,Q,U⟩|⟨N,J,Q,U⟩|⟨N,J,Q,U⟩
   ·linarith only[A,M,O,F,G,n,m,K,E,x,W,s,D,C,N]
   ·rcases ubS h.q.hp (by decide) (255) with f|f
    ·linarith only[B,W,s,D,f]
    ·linarith only[A,M,O,F,G,n,m,K,E,V,j,W,kz,C,f]
   ·linarith only[A,M,O,G,B,n,m,K,h.pay.floor,V,j,W,D,C,J,Q]
   ·linarith only[A,M,O,F,G,n,m,K,V,j,W,D,C,J,Q,U]
   ·linarith only[A,M,O,F,G,n,m,K,h.pay.floor,V,j,W,D,C,J,Q]
   ·linarith only[A,M,O,F,G,n,m,K,V,j,W,D,C,J,Q,U]
   ·linarith only[A,M,O,F,G,n,m,K,V,j,W,D,C,J,Q,U]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 F J hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨m,V,W,I,S,P,f,U,j,Q,R,o,K,n⟩:=h.basics
  have B:=h.pay.pole.1
  have E:=h.q.he.1
  have M:=h.pay.pos
  have N:=h.q.hi
  have O:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside F hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨C,A⟩|⟨C,A,D⟩|⟨C,A,D⟩|⟨C,A⟩
  ·linarith only[h.q.hL,O,E,N,h.q.hK,h.b0,h.so,h.cz,M,B,I,K,F,J,gr,A]
  ·linarith only[h.q.hL,O,E,N,h.b0,h.so,h.cz,M,B,I,K,F,J,gr,A,D]
  ·linarith only[O,E,N,h.b0,h.cz,M,B,I,K,F,J,ef,gr,C,A,D]
  ·linarith only[h.q.hL,O,E,N,h.cz,B,h.pay.floor,I,P,K,F,J,hw,gr,C,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev R Q hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨d,o,s,S,n,j,m,W,x,U,V,l,f,g⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have C:=h.q.he.1
  have E:=h.q.hv.1
  have J:=h.q.hc
  have O:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step R with K|K
  ·specialize eqn K
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨D,I⟩|⟨D,I,N,P⟩|⟨D,I,N,P⟩|⟨D,I,N⟩
   ·rcases nu with F|F
    ·linarith only[J,C,E,O,B,A,j,U,V,R,Q,hk,hs,hL,hX,D,I,F]
    ·linarith only[J,C,E,O,B,A,S,R,Q,hk,hs,hL,hX,D,I,F]
   ·rcases nu with F|F
    ·linarith only[J,C,E,O,B,A,S,U,V,R,Q,hk,hs,D,I,N,P,F]
    ·linarith only[J,C,E,O,B,A,S,R,Q,hk,hs,D,I,N,P,F]
   ·rcases nu with F|F
    ·linarith only[J,C,E,O,B,A,S,U,V,R,Q,hk,hs,D,I,N,P,F]
    ·linarith only[J,C,E,O,B,A,S,R,Q,hk,hs,D,I,N,P,F]
   ·linarith only[J,C,h.q.hs,h.b0,h.so,O,B,A,W,Q,hs,rv,K,D,I,N]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D
   ·linarith only[C,E,h.b0,h.so,O,B,A,j,U,V,f,Q,hs,hX,lmu,xmu,K,y,D]
   ·linarith only[C,h.q.hr,h.b0,h.so,O,B,A,m,W,f,Q,hs,lmu,xmu,K,y,D]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,g,um,s,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.he.1
  have D:=h.q.hc
  have F:=h.pay.pole.1
  have I:=h.q.hv.1
  have J:=h.q.hX
  have K:=h.q.hL
  have M:=h.pay.pos
  have O:=h.cz
  have Q:=h.q.hi
  have R:=high.w2
  have m:=h.b0
  have o:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have l:=high.hi
  have j:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket l with N|⟨N,d⟩|⟨N,d⟩|⟨N,d⟩
  ·specialize one N
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨C,E,P,YA⟩|⟨C,E,P⟩|⟨C,E,P⟩|⟨C,E⟩|⟨C,E,P,YA⟩|⟨C,E,P⟩|⟨C,E,P,_⟩|⟨C,E⟩
   ·linarith only[I,h.q.hv.2,h.q.ha,m,o,l,hw,A,C]
   ·linarith only[I,h.q.hv.2,h.q.ha,m,o,l,hw,A,C]
   ·linarith only[D,J,I,m,o,O,M,F,av,yn,ya,l,j,hw,A,C,E,P]
   ·linarith only[D,K,J,B,I,m,o,O,M,F,av,yn,ya,l,j,A,C,E]
   ·linarith only[D,B,I,m,o,O,M,F,av,yn,ya,l,j,A,C,E,P,YA]
   ·rcases ubS h.q.hp (by decide) (358) with U|U
    ·rcases step53 i (0) with S|S
     ·linarith only[D,K,I,m,O,M,F,av,yn,ya,l,A,la,C,E,P,U,S]
     ·linarith only[D,K,I,m,o,O,M,F,s,yn,ya,l,j,A,C,E,P,S]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with S|S
     ·linarith only[D,K,B,Q,O,M,F,s,ay,j,A,N,C,E,P,U,S]
     ·rcases h.cash67 with f|⟨f,YF⟩
      ·linarith only[D,K,B,I,m,o,O,M,g,s,ya,l,j,A,C,E,P,S]
      ·linarith only[D,K,B,I,m,o,O,M,av,j,A,N,C,E,P,U,f]
   ·rcases h.ubv high with ⟨U,W⟩|⟨U,W,YC,x⟩|⟨U,W,YC,x⟩|⟨U,W,YC,x,YE⟩|⟨U,W,YC,x,YE⟩
    ·rcases h.cash67 with S|⟨S,V⟩
     ·linarith only[U,S]
     ·linarith only[D,J,B,Q,O,av,j,A,R,lm,N,C,E,P,U,W]
    ·linarith only[D,J,B,Q,I,O,g,s,A,R,N,C,E,P,W,x]
    ·linarith only[D,J,Q,O,g,s,j,R,high.w5,lm,N,C,E,P,W,x]
    ·linarith only[D,J,B,Q,O,g,s,j,A,lm,N,C,E,P,W,x]
    ·linarith only[D,J,B,Q,O,g,s,j,A,lm,N,C,E,P,W,x]
   ·rcases se N C with ⟨U,W⟩|U
    ·simp only at W
     rcases h.ubv high with ⟨S,V⟩|⟨S,V,YB,n⟩|⟨S,V,YB,n⟩|⟨S,V,YB,n,YD⟩|⟨S,V,YB,n,YD⟩
     ·linarith only[D,K,J,B,Q,O,av,j,A,R,lm,N,C,E,S,V]
     ·rcases ubS h.q.hp (by decide) (341) with f|f
      ·linarith only[D,K,J,I,O,g,s,yn,ya,l,A,R,C,E,V,n,f]
      ·linarith only[D,K,J,B,Q,O,g,s,j,A,N,C,E,V,n,f]
     ·rcases ubS h.q.hp (by decide) (341) with f|f
      ·linarith only[D,K,J,O,g,s,av,l,A,R,lm,C,E,V,n,f]
      ·linarith only[D,K,J,Q,O,g,s,j,high.w5,lm,N,C,E,V,n,f]
     ·linarith only[D,K,J,B,Q,O,g,s,j,A,lm,N,C,E,V,n]
     ·linarith only[D,K,J,B,Q,O,g,s,j,A,lm,N,C,E,V,n]
    ·linarith only[D,K,J,B,Q,O,F,h.pay.floor,s,j,A,R,lm,N,E,U]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[K,J,B,I,m,o,O,M,F,av,yn,ya,j,A,R,N,d,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[K,J,B,I,m,o,O,M,F,av,yn,ya,cm,j,A,R,N,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[K,J,B,I,m,o,O,M,F,s,cm,j,A,R,la,d,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5130 (z:Site74) (pay:∀ (d:Line53),ub6 .p 1024 d → 0≤T0 1024 z d):F5130 z:=by
 have h:=pay ⟨11952678,11952678,-18357586,7074746,7563051,-14637657,-4877479,0,4000000010,42329535,1040,1343275,-3445586,4000000002,114033,326464,335031⟩ ⟨by decide,by decide,by decide,cast75xp402k1⟩
 dsimp only [F5130,holds,coords,R5130,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xp650k0:EvenRules53 64 ⟨75439930,54712823,-83846494,24119843,17803529,-41923232,-24059309,6523022,6227634,35727910,0,-2860750,120,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,Q,um,R,g,av,n,l,ue,P,d,U,cm,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have C:=h.q.hc
  have D:=h.q.he.2
  have G:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨f,S,O,W,o,j,ar⟩:=h.noG hz
  rcases cost with L|L|L
  ·rcases h.vCases with K|⟨K,N,x,s,m,V⟩
   ·rcases h.ucJ with ⟨J,E⟩|⟨J,E⟩|⟨J,E,F,M⟩|⟨J,E,F,M⟩|⟨J,E,F,M⟩|⟨J,E,F,M⟩|⟨J,E,F,M⟩
    ·linarith only[C,B,G,n,P,U,S,O,j,L,K,J]
    ·rcases ubS h.q.hp (by decide) (0) with I|I
     ·linarith only[C,B,h.q.hv.1,h.q.hs,G,Q,R,P,O,L,I]
     ·linarith only[C,D,B,G,h.so,Q,R,U,L,K,E,I]
    ·rcases ubS h.q.hp (by decide) (0) with I|I
     ·linarith only[D,L,E,F,I]
     ·linarith only[C,D,B,G,h.so,Q,R,U,j,L,K,I]
    ·rcases ubS h.q.hp (by decide) (0) with I|I
     ·linarith only[D,L,E,F,I]
     ·linarith only[C,D,B,G,h.so,Q,R,U,j,L,K,I]
    ·linarith only[C,D,B,G,Q,R,U,O,L,K,E,F]
    ·linarith only[C,D,B,G,Q,R,U,O,L,K,E,F]
    ·rcases ubS h.q.hp (by decide) (0) with I|I
     ·linarith only[D,L,E,F,I]
     ·linarith only[C,D,B,G,h.so,Q,R,U,j,L,K,I]
   ·rcases h.ucJ with ⟨J,E⟩|⟨J,E⟩|⟨J,E,F,M⟩|⟨J,E,F,M⟩|⟨J,E,F,M⟩|⟨J,E,F,M⟩|⟨J,E,F,M⟩
    ·linarith only[m,J]
    ·linarith only[C,h.q.he.1,B,G,A,Q,P,S,L,K,N,E]
    ·linarith only[C,B,G,A,P,f,W,L,K,N,V,F]
    ·linarith only[C,B,G,A,Q,P,f,S,W,K,N,F]
    ·linarith only[C,B,G,A,P,f,W,L,K,N,V,F]
    ·linarith only[C,B,G,A,P,f,W,L,K,N,V,F]
    ·linarith only[C,B,G,A,Q,P,f,S,W,K,N,F]
  ·linarith only[C,h.q.he.1,B,h.q.hv.1,G,A,R,P,U,O,j,L]
  ·linarith only[C,D,B,G,h.so,A,R,n,P,W,L]
 ·intro k r e w a H G c b v i p T u h lev hb0 K N hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨V,s,x,o,n,P,S,R,U,J,m,O,g,d⟩:=h.basics
  have A:=h.pay.pole.1
  have C:=h.q.he.2
  have D:=h.q.hi
  have E:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases ubV hb0 (by decide) (-2) with Q|Q
  ·linarith only[E,C,D,h.q.hv.2,h.q.hK,h.bi,h.so,A,S,J,K,Q]
  ·rcases ubV hb0 (by decide) (0) with F|F
   ·rcases step53 k (1) with I|I
    ·rcases h.vCases with B|⟨B,j,M,f,W,L⟩
     ·linarith only[E,D,h.bi,h.so,A,V,R,J,K,hw,F,B]
     ·linarith only[E,C,D,h.b0,h.so,A,J,K,I,B,M,L]
    ·rcases ubS h.q.hp (by decide) (0) with B|B
     ·linarith only[E,C,D,h.bi,A,U,J,K,N,F,I,B]
     ·linarith only[E,C,D,h.bi,h.so,A,P,J,O,K,N,F,B]
   ·linarith only[E,C,D,h.q.hv.2,h.bi,h.so,A,P,J,O,K,hw,F]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,um,V,uv,g,uk,ur,ue,P,ya,d,o,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=high.eq
  have C:=h.q.hi
  have F:=h.q.he.2
  have I:=h.so
  have J:=h.bi
  have M:=h.q.hc
  have O:=h.q.he.1
  have R:=high.w2
  have U:=h.q.hv.1
  have W:=h.q.ha
  have j:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have n:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨m,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with Q|⟨Q,s,Z2,Z3,Z4,x⟩
  ·rcases ubV hb0 (by decide) (2) with E|E
   ·rcases ubS h.q.hp (by decide) (25) with L|L
    ·linarith only[F,j,I,A,V,P,o,n,B,la,Q,E,L]
    ·rcases h.bucket n with D|⟨D,N⟩|⟨D,N⟩|⟨D,N⟩
     ·linarith only[M,O,C,J,I,A,V,d,B,Q,E,L,D]
     ·linarith only[U,W,j,I,A,V,P,hw,B,la,E,D,N]
     ·linarith only[U,h.q.hv.2,W,j,I,hw,B,E,D]
     ·linarith only[U,h.q.hv.2,W,j,I,hw,B,E,D]
   ·rcases ubV hb0 (by decide) (3) with L|L
    ·rcases h.bucket n with D|⟨D,N⟩|⟨D,N⟩|⟨D,N⟩
     ·rcases high.step66 (0) C O A with K|K|K
      ·rcases ubS h.q.hp (by decide) (21) with S|S
       ·linarith only[M,C,W,J,A,V,P,B,m,Q,E,D,S]
       ·linarith only[M,O,C,J,V,d,B,m,Q,E,D,K,S]
      ·rcases ubS h.q.hp (by decide) (21) with S|S
       ·linarith only[M,C,J,A,l,g,P,B,m,E,D,K,S]
       ·linarith only[M,O,C,J,A,l,g,P,B,E,D,K,S]
      ·linarith only[M,O,C,J,A,V,d,B,high.w5,Q,E,D,K]
     ·linarith only[F,C,j,I,A,V,P,B,la,Q,L,D,N]
     ·linarith only[U,W,j,I,A,V,P,o,hw,B,la,L,D]
     ·linarith only[U,h.q.hv.2,W,j,I,hw,B,L,D]
    ·rcases h.bucket n with D|⟨D,N⟩|⟨D,N⟩|⟨D,N⟩
     ·linarith only[M,O,C,J,A,V,P,d,B,m,Q,L,D]
     ·linarith only[C,J,I,A,V,P,B,R,m,la,Q,D,N]
     ·rcases ubV hb0 (by decide) (7) with K|K
      ·linarith only[F,C,j,I,A,V,P,o,B,la,Q,D,K]
      ·linarith only[C,J,I,A,V,P,o,B,R,m,la,Q,D]
     ·linarith only[C,J,I,A,V,g,P,o,B,m,la,Q,N]
  ·rcases h.bucket n with E|⟨E,f⟩|⟨E,f⟩|⟨E,f⟩
   ·rcases ubV hb0 (by decide) (2) with L|L
    ·rcases ubS h.q.hp (by decide) (25) with D|D
     ·linarith only[F,n,B,s,Z3,L,D]
     ·rcases ubV hb0 (by decide) (1) with K|K
      ·linarith only[n,hw,B,s,Z3,K]
      ·linarith only[M,C,J,A,P,ie,B,Q,s,x,E,D,K]
    ·linarith only[M,F,C,J,A,P,B,R,Q,s,x,E,L]
   ·linarith only[F,C,J,I,A,P,B,R,Q,s,x,E,f]
   ·linarith only[F,C,J,I,A,P,o,B,R,Q,s,x,E]
   ·linarith only[F,C,J,I,A,P,o,B,R,Q,s,x,f]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5177 (z:Site74) (pay:∀ (d:Line53),ub6 .even 64 d → 0≤T0 64 z d):F5177 z:=by
 have h:=pay ⟨75439930,54712823,-83846494,24119843,17803529,-41923232,-24059309,6523022,6227634,35727910,0,-2860750,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast75xp650k0⟩⟩
 dsimp only [F5177,holds,coords,R5177,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast75xt594k0:EvenRules53 128 ⟨800987582,583674275,-827882745,331993641,226932402,-247944560,-319386247,-21012251,495889179,495889179,0,42024509,120,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨V,G,um,ut,l,av,U,ur,ue,g,O,m,cm,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.hc
  have C:=h.q.hv.1
  have I:=h.so
  have J:=h.bi
  have K:=h.q.hi
  have P:=h.limit
  have S:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨f,n,L,W,Q,j,ar⟩:=h.noG hz
  rcases cost with E|E|E
  ·rcases h.vCases with N|⟨N,R,d,x,s,o⟩
   ·rcases ubS h.q.hp (by decide) (0) with F|F
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with D|D
     ·linarith only[B,K,C,J,I,A,V,G,L,E,D]
     ·linarith only[B,C,J,I,A,P,G,O,L,E,F,D]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with D|D
     ·linarith only[B,h.b0,J,I,A,G,m,j,E,N,F,D]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (3) with M|M
      ·linarith only[B,S,C,h.b0,J,I,A,G,E,F,M]
      ·linarith only[B,S,K,C,J,I,A,P,G,O,E,M]
   ·linarith only[B,K,J,I,A,G,O,f,W,E,N,R]
  ·linarith only[B,K,C,J,I,A,P,G,O,L,hz.hw,E]
  ·linarith only[B,S,K,J,I,A,P,G,U,O,Q,E]
 ·intro k r e w a H G c b v i p T u h lev hb0 E J hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨Q,D,N,L,I,V,O,M,P,K,F,U,S,R⟩:=h.basics
  have A:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases ubV hb0 (by decide) (0) with C|C
  ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with B|B
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.so,A,D,E,hw,C,B]
   ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,A,h.limit,D,F,E,C,B]
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,A,h.limit,D,I,F,E,J,hw,C]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,N,um,ut,uv,s,uk,ur,ue,o,Q,m,P,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=high.eq
  have C:=h.q.he.1
  have E:=h.q.hv.1
  have K:=high.w5
  have M:=h.q.hi
  have S:=h.bi
  have U:=h.so
  have V:=h.b0
  have W:=high.step66
  have n:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have O:=high.hi
  have R:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨f,la,lb⟩:=h.peak high.toHigh53
  rcases ubV hb0 (by decide) (2) with L|L
  ·rcases ubS h.q.hp (by decide) (51) with J|J
   ·rcases step53 i (0) with D|D
    ·rcases step53 e (0) with I|I
     ·linarith only[E,h.q.ha,V,U,O,B,L,J,D,I]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with F|F
      ·linarith only[E,V,A,N,m,P,O,B,la,L,D,I,F]
      ·linarith only[n,E,V,U,Q,O,B,L,J,D,F]
    ·linarith only[E,h.q.ha,V,U,A,N,Q,P,O,R,B,L,D]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with D|D
    ·rcases step53 k (77) with I|I
     ·rcases ubV hb0 (by decide) (1) with F|F
      ·linarith only[E,V,U,A,N,o,Q,P,O,R,hw,B,F]
      ·linarith only[E,V,U,A,N,m,P,R,B,J,D,I,F]
     ·linarith only[M,S,U,A,N,P,O,R,L,J,D,I]
    ·rcases ubS h.q.hp (by decide) (52) with I|I
     ·linarith only[E,V,U,A,N,Q,P,O,R,B,L,D,I]
     ·linarith only[C,M,E,V,U,A,N,Q,P,O,B,L,I]
  ·rcases ubS h.q.hp (by decide) (43) with J|J
   ·rcases W (0) M C A with D|D|D
    ·linarith only[M,S,N,Q,P,O,R,B,high.w2,f,L,J,D]
    ·linarith only[C,S,A,N,s,Q,P,O,R,B,f,L,D]
    ·linarith only[n,S,A,N,Q,P,O,R,K,f,L,J,D]
   ·rcases h.vCases with D|⟨D,j,l,g,d,x⟩
    ·rcases W (10) M C A with I|I|I
     ·linarith only[C,S,N,Q,P,O,R,B,K,L,J,D,I]
     ·rcases W (1) M C A with F|F|F
      ·linarith only[C,S,N,Q,P,O,R,B,K,L,J,D,F]
      ·linarith only[C,S,A,N,Q,P,R,B,K,L,J,D,F]
      ·linarith only[C,S,A,N,Q,P,O,R,B,K,L,D,F]
     ·rcases ubS h.q.hp (by decide) (54) with F|F
      ·linarith only[n,E,h.q.hv.2,O,B,K,I,F]
      ·linarith only[C,S,A,N,Q,P,O,R,B,K,L,D,F]
    ·linarith only[M,S,A,N,Q,P,R,B,high.w2,L,J,D,j]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF5038 (z:Site74) (pay:∀ (d:Line53),ub6 .even 128 d → 0≤T0 128 z d):F5038 z:=by
 have h:=pay ⟨800987582,583674275,-827882745,331993641,226932402,-247944560,-319386247,-21012251,495889179,495889179,0,42024509,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast75xt594k0⟩⟩
 dsimp only [F5038,holds,coords,R5038,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xb572k0:Rules53 .a 64 ⟨164225535,88312786,-239063375,43737467,84986484,-81704495,-32820038,-11754827,29754040,110361251,0,37838021,-39366060,10071070,3650443,0,1663204⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,U,um,f,n,av,uk,ur,ue,yn,S,ay,cm,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.q.hc
  have E:=h.q.hi
  have F:=h.limit
  have G:=h.q.hL
  have I:=h.bi
  have J:=h.q.he.1
  have M:=h.cz
  have x:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨d,N,P,kz,g,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨D,C,R,Q⟩|⟨D,C,R,Q,m⟩|⟨D,C⟩|⟨D,C,R⟩|⟨D,C⟩|⟨D,C,R⟩|⟨D,C,R⟩|⟨D,C⟩
  ·rcases h.vCases with O|⟨O,s,YE,YD,YC,YB⟩
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with K|K
    ·linarith only[B,E,h.q.hs,I,h.so,M,A,U,N,P,C,Q,O,K]
    ·rcases ubS h.q.hp (by decide) (0) with V|V
     ·rcases step53 i (0) with l|l
      ·linarith only[B,I,M,A,F,S,N,P,D,C,Q,O,K,V,l]
      ·linarith only[B,x,h.q.hr,I,h.so,M,A,S,d,N,ar,D,C,Q,l]
     ·linarith only[B,h.q.he.2,E,I,h.so,M,F,um,f,S,D,C,Q,O,V]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with K|K
    ·linarith only[B,E,I,M,A,U,d,N,kz,D,C,Q,O,K]
    ·linarith only[S,s,K]
  ·rcases h.vCases with O|⟨O,s,YE,YD,YC,YB⟩
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with K|K
    ·linarith only[B,E,h.q.hs,I,h.so,A,U,N,P,C,Q,m,O,K]
    ·linarith only[B,I,h.so,A,F,U,S,N,P,D,C,Q,m,O,K]
   ·linarith only[B,E,I,A,U,S,d,N,kz,D,C,Q,m,O,s]
  ·rcases h.noGPay with O|⟨O,s⟩|O
   ·linarith only[B,G,J,h.q.hv.1,x,I,M,um,f,S,P,az,D,C,O]
   ·linarith only[B,G,J,E,I,M,F,U,n,S,N,P,D,C,O]
   ·rcases h.ucJ with ⟨K,W⟩|⟨K,W⟩|⟨K,W,j,o⟩|⟨K,W,j,o⟩|⟨K,W,j,o⟩|⟨K,W,j,o⟩|⟨K,W,j,o⟩
    ·linarith only[B,G,J,E,x,I,M,F,U,S,N,P,D,C,K]
    ·linarith only[B,G,E,I,M,F,U,f,n,S,d,N,D,C,W]
    ·linarith only[B,G,J,E,I,M,F,U,f,n,S,N,P,D,C]
    ·linarith only[B,G,J,E,I,M,F,U,f,n,S,N,P,D,C]
    ·linarith only[B,G,J,E,I,M,F,U,f,n,S,N,P,D,C]
    ·rcases h.vCases with V|⟨V,YA,YI,YH,YG,YF⟩
     ·linarith only[B,G,E,I,M,F,re,f,S,P,hz.hw,D,C,K,V]
     ·linarith only[B,G,J,E,I,M,A,U,S,N,D,C,j,V,YA]
    ·linarith only[B,G,J,E,I,M,F,U,f,n,S,N,P,D,C]
  ·linarith only[B,G,J,E,x,I,A,F,U,S,N,P,D,C,R]
  ·linarith only[B,G,J,E,I,M,A,F,U,n,S,N,P,D,C]
  ·linarith only[B,G,E,I,M,A,F,f,n,S,d,kz,g,D,R]
  ·linarith only[B,G,E,I,A,F,f,n,S,d,kz,g,D,C,R]
  ·linarith only[B,G,E,I,M,A,F,f,n,S,d,kz,g,D,C]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 O I hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨j,Q,V,N,M,R,W,U,f,S,F,n,J,m⟩:=h.basics
  have C:=h.q.hv.2
  have K:=h.limit
  have P:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside O hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,D⟩|⟨B,A,D⟩|⟨B,A⟩
  ·linarith only[P,h.q.hi,C,h.bi,h.so,h.cz,K,N,M,F,J,I,gr,her,B,A]
  ·rcases hf with E|E
   ·linarith only[P,h.q.hi,C,h.bi,h.so,h.cz,K,N,M,F,J,O,I,A,D,E]
   ·linarith only[P,h.q.hi,C,h.bi,h.so,h.cz,h.pay.pole.1,Q,R,F,J,O,I,A,D,E]
  ·linarith only[C,h.b0,h.bi,h.so,h.cz,K,N,M,F,J,I,gr,her,B,A,D]
  ·linarith only[P,C,h.b0,h.bi,h.cz,K,N,M,F,J,I,hw,gr,her,B,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev W Q hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,f,g,o,V,j,l,s,x,d,P,ay,m,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have E:=h.q.hi
  have F:=h.q.hc
  have J:=h.so
  have K:=h.cz
  have N:=h.bi
  have O:=h.limit
  have U:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step W with D|D
  ·specialize eqn D
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨C,I⟩|⟨C,I,S,R⟩|⟨C,I,S,R⟩|⟨C,I,S⟩
   ·rcases nu with B|B
    ·linarith only[F,E,N,J,K,A,f,V,j,P,W,Q,hs,hL,C,I,B]
    ·linarith only[F,U,N,J,K,A,O,f,V,P,W,Q,hs,hL,C,I,B]
   ·rcases nu with B|B
    ·linarith only[F,E,N,J,K,A,f,V,j,P,W,Q,hs,C,I,R,B]
    ·linarith only[F,U,N,J,K,A,O,f,V,P,W,Q,hs,C,I,R,B]
   ·rcases nu with B|B
    ·linarith only[F,E,N,J,K,A,f,V,j,P,W,Q,hs,C,I,R,B]
    ·linarith only[F,U,N,J,K,A,O,f,V,P,W,Q,hs,C,I,R,B]
   ·rcases nu with B|B
    ·linarith only[F,E,h.q.ha,N,J,K,A,j,x,P,Q,hs,rv,lmu,D,S,B]
    ·linarith only[F,E,N,J,K,A,O,o,s,P,Q,hs,rv,D,C,S]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with C|C
   ·linarith only[E,h.q.ha,N,J,K,A,j,x,P,m,Q,hk,rv,lmu,D,y,C]
   ·rcases uca nuq with B|⟨B,n⟩
    ·linarith only[E,U,N,J,K,A,O,V,P,m,Q,hs,lmu,D,y,C,B]
    ·linarith only[E,N,J,K,O,o,s,P,m,Q,hs,rv,D,y,C,B,n]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,d,uv,av,uk,ur,ue,yn,V,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.pay.pole.1
  have D:=h.q.hc
  have F:=h.q.hi
  have J:=h.cz
  have K:=h.q.hL
  have O:=h.bi
  have P:=high.w2
  have U:=h.q.he.1
  have W:=h.q.hv.2
  have m:=h.so
  have o:=h.q.ha
  have x:=h.q.hv.1
  have YB:=high.w5
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have l:=high.hi
  have f:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket l with E|⟨E,n⟩|⟨E,n⟩|⟨E,n⟩
  ·specialize one E
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨C,I,N,YC⟩|⟨C,I,N⟩|⟨C,I,N⟩|⟨C,I⟩|⟨C,I,N,YC⟩|⟨C,I,N⟩|⟨C,I,N,_⟩|⟨C,I⟩
   ·linarith only[x,W,o,h.b0,m,l,hw,A,C]
   ·linarith only[x,W,o,h.b0,m,l,hw,A,C]
   ·linarith only[D,x,o,m,J,B,av,V,l,f,hw,A,la,C,I,N]
   ·linarith only[D,K,F,O,m,J,B,un,uv,av,V,l,f,A,C,I]
   ·rcases ubS h.q.hp (by decide) (25) with Q|Q
    ·linarith only[D,o,m,J,B,un,av,V,l,f,A,la,C,I,YC,Q]
    ·linarith only[D,F,O,m,J,B,un,uv,V,f,A,E,C,I,YC,Q]
   ·rcases h.vCases with Q|⟨Q,g,YH,YF,YG,YE⟩
    ·rcases ubS h.q.hp (by decide) (22) with M|M
     ·rcases step53 i (0) with S|S
      ·linarith only[D,K,o,h.b0,J,d,av,V,l,A,la,C,N,Q,M,S]
      ·linarith only[D,K,W,m,J,B,d,av,V,l,f,A,la,C,N,S]
     ·linarith only[D,K,U,F,O,m,J,d,av,V,A,E,C,N,Q,M]
    ·rcases ubS h.q.hp (by decide) (22) with M|M
     ·linarith only[h.q.he.2,l,A,C,g,YF,M]
     ·linarith only[D,K,F,W,O,J,B,V,f,A,E,C,N,g,YE,M]
   ·rcases h.vCases with Q|⟨Q,g,YH,YF,YG,YE⟩
    ·rcases h.ubv high with ⟨M,R⟩|⟨M,R,j,s⟩|⟨M,R,j,s⟩|⟨M,R,j,s,YD⟩|⟨M,R,j,s,YD⟩
     ·linarith only[D,U,O,J,av,V,f,A,P,lm,E,C,I,N,Q,M]
     ·rcases ubS h.q.hp (by decide) (20) with S|S
      ·linarith only[h.q.he.2,x,W,o,l,lm,S]
      ·linarith only[D,U,F,O,J,d,V,A,P,E,C,I,N,Q,M,R]
     ·rcases ubS h.q.hp (by decide) (21) with S|S
      ·linarith only[D,o,O,J,d,V,A,lm,E,C,I,N,Q,M,R,S]
      ·linarith only[D,F,O,J,d,V,A,YB,E,C,I,N,Q,M,R,S]
     ·linarith only[D,U,O,J,d,V,f,A,lm,E,C,I,N,Q,M,R]
     ·rcases ubS h.q.hp (by decide) (21) with S|S
      ·linarith only[x,W,l,f,A,lm,R,S]
      ·linarith only[D,U,F,O,J,d,V,A,lm,E,C,I,N,Q,M,S]
    ·linarith only[D,F,O,J,B,V,f,A,P,E,C,I,N,Q,g,YE]
   ·rcases se E C with ⟨Q,g⟩|Q
    ·simp only at g
     rcases h.ubv high with ⟨M,R⟩|⟨M,R,j,s⟩|⟨M,R,j,s⟩|⟨M,R,j,s,YD⟩|⟨M,R,j,s,YD⟩
     ·linarith only[D,K,F,O,J,un,uv,V,f,A,P,YB,E,C,I,M]
     ·linarith only[D,K,F,O,J,d,V,f,A,P,E,C,I,M,R,j]
     ·linarith only[D,K,F,O,J,un,d,uv,V,f,A,P,YB,E,C,I]
     ·linarith only[D,K,F,O,J,d,V,f,A,lm,E,C,I,M,R,j]
     ·linarith only[D,K,F,O,J,d,V,f,A,lm,E,C,I,M,R,j]
    ·linarith only[D,K,F,O,J,B,un,uv,V,f,A,P,YB,E,I,Q]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 E with YA|⟨YA,YI⟩|YA
   ·linarith only[K,F,O,m,J,B,un,uv,av,V,f,A,E,n,y,YA]
   ·linarith only[F,O,m,J,B,un,uv,av,V,f,A,E,n,y,YA,YI]
   ·linarith only[K,F,O,J,B,un,uv,V,f,A,P,YB,E,n,y,YA]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[K,U,F,O,m,J,B,d,av,V,cm,f,A,P,E,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[K,U,F,O,m,J,B,d,av,V,f,A,P,E,n,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6027 (z:Site74) (pay:∀ (d:Line53),ub6 .a 64 d → 0≤T0 64 z d):F6027 z:=by
 have h:=pay ⟨164225535,88312786,-239063375,43737467,84986484,-81704495,-32820038,-11754827,29754040,110361251,0,37838021,-39366060,10071070,3650443,0,1663204⟩ ⟨by decide,by decide,by decide,cast76xb572k0⟩
 dsimp only [F6027,holds,coords,R6027,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xb136k13:Rules53 .f 256 ⟨48682247,48682247,-42217066,12131717,22332791,-34464369,-3859191,0,10218027,40883985,347801,9236769,-16292086,0,1125548,0,393000⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨d,m,um,f,uv,av,uk,ur,ue,yn,x,ay,cm,rb⟩:=h.basics
  have A:=h.q.hv.1
  have B:=h.q.hc
  have D:=h.q.hi
  have F:=h.q.hL
  have G:=h.limit
  have M:=h.q.hr
  have N:=h.pay.pos
  have Q:=h.pay.pole.1
  have V:=h.q.he.2
  have W:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨o,O,K,kz,g,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  rcases cost with ⟨E,C,YB,U⟩|⟨E,C⟩|⟨tn71,C⟩
  ·rcases ubS h.q.hp (by decide) (0) with P|P
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with J|J
    ·linarith only[B,D,A,h.q.hs,N,Q,d,O,K,E,C,U]
    ·rcases step53 i (0) with I|I
     ·rcases step53 e (0) with n|n
      ·linarith only[G,x,P,J,I,n]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with s|s
       ·linarith only[B,A,h.b0,h.bi,N,Q,d,O,K,E,C,U,n]
       ·linarith only[V,A,G,x,o,P,s]
     ·linarith only[B,A,M,N,Q,o,O,hz.hw,E,C,U,I]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (2) with J|J
    ·linarith only[B,W,D,N,Q,f,O,K,E,C,U,P]
    ·linarith only[B,D,N,G,f,x,o,O,K,E,C,U,P,J]
  ·rcases h.noGPay with P|⟨P,YA⟩|P
   ·linarith only[W,A,h.q.hv.2,h.b0,h.so,az,hz.hw,E,P]
   ·linarith only[B,F,W,D,A,M,av,ur,K,E,C,P,YA]
   ·rcases h.ucJ with ⟨J,S⟩|⟨J,S⟩|⟨J,S,j,R⟩|⟨J,S,j,R⟩|⟨J,S,j,R⟩|⟨J,S,j,R⟩|⟨J,S,j,R⟩
    ·linarith only[B,F,W,D,A,M,av,ur,K,E,C,J,S]
    ·linarith only[B,F,V,D,G,m,f,o,O,E,C,P,S]
    ·linarith only[B,F,D,A,M,G,d,f,K,E,C,J,R]
    ·linarith only[B,F,V,D,A,G,m,f,O,K,E,C,R]
    ·linarith only[B,F,D,A,m,f,ue,yn,x,K,E,C,j,R]
    ·rcases h.zero67 with I|I|I|⟨I,l⟩|I|I|I
     ·linarith only[J,I]
     ·linarith only[S,I]
     ·linarith only[B,F,W,D,A,M,G,f,K,E,C,J,I]
     ·linarith only[B,F,D,A,M,G,m,f,O,K,E,C,l]
     ·linarith only[B,F,D,M,m,f,ue,O,K,E,C,R,I]
     ·linarith only[B,F,D,A,M,G,m,f,O,K,E,C,I]
     ·linarith only[B,F,D,A,M,G,m,f,O,K,E,C,I]
    ·linarith only[B,F,V,D,A,G,m,f,O,K,E,C,R]
  ·have tf:4*(k-r+w)≤ -256:=by omega
   linarith only[B,F,V,D,N,f,uk,o,kz,g,C,tf]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 K N hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨x,j,n,P,O,Q,o,m,s,U,V,g,M,d⟩:=h.basics
  have A:=h.pay.pos
  have F:=h.q.hi
  have I:=h.q.hL
  have J:=h.pay.pole.1
  have R:=h.so
  have S:=h.b0
  have W:=h.q.hv.2
  have f:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside K hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨C,B⟩|⟨C,B⟩
  ·rcases hf with E|E
   ·rcases more (by omega) with D|D
    ·linarith only[I,f,F,h.q.hv.1,S,R,A,J,Q,U,V,M,K,B,E,D]
    ·linarith only[I,F,W,S,R,A,P,O,M,K,N,C,B,D]
   ·rcases more (by omega) with D|D
    ·linarith only[I,f,F,h.q.hv.1,S,R,A,J,Q,U,V,M,K,C,B,D]
    ·linarith only[I,F,W,S,R,A,P,O,M,K,N,C,B,D]
  ·rcases hf with E|E
   ·linarith only[I,F,W,S,R,A,P,O,M,K,N,C,B,E]
   ·linarith only[I,f,F,S,R,A,J,j,Q,M,K,N,hw,B,E]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev j f hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,l,V,o,d,uk,s,ue,n,W,ay,x,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.pay.pole.1
  have C:=h.q.hi
  have E:=h.q.hc
  have J:=h.so
  have K:=h.b0
  have N:=h.q.he.1
  have R:=h.q.hv.2
  have m:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step j with I|I
  ·specialize eqn I
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨F,O⟩|⟨F,O,U,Q⟩|⟨F,O,U,Q⟩|⟨F,O,U⟩
   ·rcases nu with D|D
    ·linarith only[E,N,C,m,K,J,A,B,d,n,W,j,hk,hL,F,O,D]
    ·linarith only[E,C,R,K,J,A,V,o,j,f,hk,hL,F,O,D]
   ·rcases nu with D|D
    ·linarith only[E,N,C,m,K,J,A,B,d,n,W,j,hk,F,O,Q,D]
    ·linarith only[E,C,R,K,J,A,V,o,j,f,hk,F,O,Q,D]
   ·rcases nu with D|D
    ·linarith only[E,N,C,m,K,J,A,B,d,n,W,j,hk,F,O,Q,D]
    ·rcases ubS h.q.hp (by decide) (63) with P|P
     ·rcases step53 k (41) with S|S
      ·linarith only[m,R,K,J,j,hk,F,D,S]
      ·linarith only[E,h.q.he.2,R,A,l,V,j,hk,F,O,Q,D,P,S]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (128) with S|S
      ·linarith only[E,N,C,K,J,A,l,V,f,hk,I,O,Q,P]
      ·linarith only[E,C,K,J,h.pay.floor,h.limit,V,o,W,f,hk,I,O,Q,P,S]
   ·rcases nu with D|D
    ·linarith only[E,C,h.q.hr,K,J,A,B,s,n,W,f,hk,rv,lmu,I,U,D]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with P|P
     ·linarith only[E,N,C,h.q.hs,K,J,A,B,s,hk,rv,I,F,U]
     ·linarith only[E,C,K,J,A,h.limit,V,s,W,f,hk,rv,I,F,U,P]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with F|F
   ·linarith only[N,C,h.q.hr,K,J,A,B,d,uk,n,W,x,hs,lmu,I,y,F]
   ·rcases uca nuq with D|⟨D,g⟩
    ·linarith only[C,R,K,J,A,V,o,x,f,hk,lmu,I,y,F,D]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with P|P
     ·linarith only[N,C,K,J,A,B,V,uk,x,hk,rv,I,y,F,D]
     ·linarith only[C,K,J,A,h.limit,V,s,W,x,f,hk,rv,I,y,D,g,P]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,j,uv,x,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have C:=h.q.hc
  have D:=h.q.he.1
  have E:=h.q.hi
  have F:=h.q.hv.1
  have I:=h.pay.pos
  have M:=h.pay.pole.1
  have N:=h.q.hL
  have Q:=high.w2
  have S:=h.b0
  have f:=h.q.hv.2
  have o:=h.so
  have YA:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have s:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨l,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with J|⟨J,YB⟩|⟨J,YB⟩|⟨J,YB⟩
  ·specialize one J
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨B,O,P,g⟩|⟨B,O,P⟩|⟨B,O,P⟩|⟨B,O⟩|⟨B,O,P,g⟩|⟨B,O,P⟩|⟨B,O,P,_⟩|⟨B,O⟩
   ·linarith only[F,f,h.q.ha,S,o,hg,hw,A,B]
   ·linarith only[F,f,h.q.ha,S,o,hg,hw,A,B]
   ·linarith only[C,F,S,I,M,j,x,hg,s,hw,A,la,B,O,P]
   ·linarith only[C,N,D,E,F,S,I,M,j,x,hg,A,la,B,O]
   ·rcases ubS h.q.hp (by decide) (102) with R|R
    ·rcases step53 i (0) with K|K
     ·linarith only[C,F,S,I,M,x,yn,ya,hg,A,la,B,O,g,R,K]
     ·linarith only[C,F,S,o,I,j,x,yn,ya,hg,s,A,B,O,g,K]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with K|K
     ·linarith only[C,D,E,I,j,x,ay,s,A,J,B,O,g,R,K]
     ·linarith only[C,D,E,S,o,I,j,x,ya,hg,s,A,B,O,g,K]
   ·rcases ubS h.q.hp (by decide) (88) with R|R
    ·linarith only[YA,F,f,h.q.ha,S,o,hg,A,B,R]
    ·rcases ubS h.q.hp (by decide) (89) with K|K
     ·rcases step53 i (0) with V|V
      ·linarith only[YA,F,h.q.ha,S,hg,A,la,B,K,V]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with W|W
       ·linarith only[C,N,F,S,o,I,j,x,s,A,J,B,P,R,V]
       ·linarith only[YA,F,f,S,o,ya,hg,A,B,K,W]
     ·rcases ubS h.q.hp (by decide) (96) with V|V
      ·rcases h.ueM high with ⟨W,YG⟩|W|⟨W,YG,YH,YI⟩|⟨W,YG,YH,YI⟩
       ·linarith only[C,N,D,E,S,o,I,x,s,A,J,B,P,K,W]
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YC|YC
        ·linarith only[C,N,D,E,I,j,x,s,A,J,B,P,K,W]
        ·linarith only[ya,W,YC]
       ·rcases ubS h.q.hp (by decide) (90) with YC|YC
        ·linarith only[C,N,E,F,S,o,I,j,hg,A,B,P,W,YG,YC]
        ·linarith only[C,N,D,E,S,o,I,j,s,J,B,P,W,YC]
       ·linarith only[YA,F,S,o,hg,A,B,V,YH]
      ·linarith only[C,N,D,E,S,o,I,j,uv,s,J,B,P,V]
   ·rcases h.ubv high with ⟨R,U⟩|⟨R,U,YE,d⟩|⟨R,U,YE,d⟩|⟨R,U,YE,d,YK⟩|⟨R,U,YE,d,YK⟩
    ·linarith only[C,D,E,x,s,A,Q,l,J,B,O,P,R,U]
    ·rcases ubS h.q.hp (by decide) (85) with K|K
     ·rcases step53 i (0) with V|V
      ·linarith only[C,F,j,yn,ya,hg,A,B,O,P,R,YE,d,K,V]
      ·linarith only[C,F,j,s,A,Q,J,B,O,P,R,U,d,V]
     ·linarith only[C,E,j,s,A,J,B,O,P,R,U,YE,d,K]
    ·rcases h.ueM high with ⟨K,m⟩|K|⟨K,m,YD,n⟩|⟨K,m,YD,n⟩
     ·linarith only[R,K]
     ·rcases ubS h.q.hp (by decide) (85) with V|V
      ·rcases step53 i (0) with W|W
       ·linarith only[C,S,h.bi,un,j,x,A,Q,l,J,B,O,P,d,V]
       ·linarith only[YA,f,U,W]
      ·linarith only[E,A,Q,J,U,YE,K,V]
     ·linarith only[C,E,j,s,A,J,B,O,P,R,U,m,YD,n]
     ·linarith only[C,E,j,A,Q,high.w5,l,J,B,O,P,R,U,n]
    ·rcases ubS h.q.hp (by decide) (85) with K|K
     ·linarith only[F,f,hg,s,A,l,U,K]
     ·linarith only[C,D,E,j,s,A,l,J,B,O,P,R,d,K]
    ·rcases ubS h.q.hp (by decide) (85) with K|K
     ·linarith only[F,f,hg,s,A,l,U,K]
     ·linarith only[C,D,E,j,s,A,l,J,B,O,P,R,d,K]
   ·rcases se J B with ⟨R,U⟩|R
    ·simp only at U
     rcases h.ubv high with ⟨K,m⟩|⟨K,m,YD,n⟩|⟨K,m,YD,n⟩|⟨K,m,YD,n,YJ⟩|⟨K,m,YD,n,YJ⟩
     ·linarith only[C,N,D,E,x,s,A,Q,l,J,B,U,K,m]
     ·linarith only[C,N,D,E,F,j,A,Q,J,B,U,K,m,n]
     ·rcases ubS h.q.hp (by decide) (85) with V|V
      ·linarith only[C,N,E,un,j,x,A,Q,l,J,B,U,n,V]
      ·linarith only[C,N,E,j,Q,high.w5,l,J,B,U,K,m,n,V]
     ·linarith only[C,N,D,E,j,s,A,l,J,B,U,K,m,n]
     ·linarith only[C,N,D,E,j,s,A,l,J,B,U,K,m,n]
    ·linarith only[C,N,D,E,M,h.pay.floor,j,x,A,Q,l,J,O,R]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[N,D,E,F,S,I,M,j,x,A,Q,la,J,YB,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 J with YF|⟨YF,YL,YM⟩|YF
   ·linarith only[N,D,E,F,S,I,M,j,x,cm,A,la,J,y,YF]
   ·linarith only[D,E,I,M,j,x,cm,A,Q,l,J,y,YF,YL]
   ·linarith only[N,D,E,M,h.pay.floor,j,x,cm,A,Q,l,J,y,YF]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[N,D,E,S,o,I,M,x,A,Q,l,la,J,YB,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6039 (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d → 0≤T0 256 z d):F6039 z:=by
 have h:=pay ⟨48682247,48682247,-42217066,12131717,22332791,-34464369,-3859191,0,10218027,40883985,347801,9236769,-16292086,0,1125548,0,393000⟩ ⟨by decide,by decide,by decide,cast76xb136k13⟩
 dsimp only [F6039,holds,coords,R6039,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa724k1:Rules53 .f 256 ⟨55287657,23033224,-78644262,14722345,24599911,-26577328,-10268197,-3186195,5740642,40909009,0,15764628,-11781488,0,1086219,270339,221271⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,j,um,n,s,av,uk,ur,ue,yn,W,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have C:=h.pay.pole.1
  have E:=h.q.hv.2
  have F:=h.limit
  have G:=h.q.he.1
  have I:=h.q.hX
  have J:=h.q.hL
  have M:=h.bi
  have O:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨d,N,Q,kz,g,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  rcases cost with ⟨D,B,S,R⟩|⟨D,B⟩|⟨tn71,B⟩
  ·rcases h.vCases with P|⟨P,x,YH,YG,YF,YE⟩
   ·rcases ubS h.q.hp (by decide) (0) with K|K
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with U|U
     ·linarith only[A,O,M,h.so,C,re,N,Q,D,B,S,R,P,U]
     ·rcases step53 i (0) with o|o
      ·linarith only[A,M,C,F,W,N,Q,D,B,S,R,P,K,U,o]
      ·linarith only[A,E,h.q.hr,M,h.so,C,W,d,N,ar,D,B,S,R,o]
    ·linarith only[A,h.q.he.2,O,M,h.so,C,F,n,W,D,B,S,R,P,K]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with K|K
    ·linarith only[A,O,M,C,j,d,N,kz,D,B,S,R,P,K]
    ·linarith only[W,x,K]
  ·rcases h.noGPay with P|⟨P,x⟩|P
   ·linarith only[G,h.q.hv.1,E,h.b0,h.so,az,hz.hw,D,P]
   ·linarith only[A,J,I,G,O,E,M,F,j,W,N,Q,D,B,P]
   ·rcases h.ucJ with ⟨K,V⟩|⟨K,V⟩|⟨K,V,f,m⟩|⟨K,V,f,m⟩|⟨K,V,f,m⟩|⟨K,V,f,m⟩|⟨K,V,f,m⟩
    ·linarith only[A,J,I,G,O,E,M,F,j,W,N,Q,D,B,K]
    ·linarith only[A,J,I,O,M,F,j,n,s,W,d,N,D,B,V]
    ·linarith only[A,J,I,G,E,M,F,j,n,s,W,N,Q,D,B]
    ·rcases h.vCases with U|⟨U,l,YD,YC,YB,YA⟩
     ·linarith only[A,J,I,E,h.q.hr,M,F,re,j,n,W,Q,D,B,U]
     ·linarith only[A,J,I,G,O,M,C,j,W,N,D,B,f,U,l]
    ·linarith only[A,J,I,G,E,M,F,j,n,s,W,N,Q,D,B]
    ·linarith only[A,J,I,G,E,M,F,j,n,s,W,N,Q,D,B]
    ·linarith only[A,J,I,G,E,M,F,j,n,s,W,N,Q,D,B]
  ·have tf:4*(k-r+w)≤ -256:=by omega
   linarith only[A,J,I,O,E,M,C,F,n,W,d,kz,g,B,tf]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 F J hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨m,Q,f,P,V,S,R,W,j,U,I,o,K,n⟩:=h.basics
  have A:=h.pay.pole.1
  have D:=h.q.hv.2
  have M:=h.q.hi
  have N:=h.q.hX
  have O:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside F hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨E,B⟩|⟨E,B⟩
  ·rcases hf with C|C
   ·linarith only[O,N,M,D,h.bi,h.so,A,h.limit,Q,R,I,K,F,J,B,C]
   ·linarith only[O,N,M,D,h.bi,h.so,A,Q,S,I,K,F,J,E,B,C]
  ·rcases hf with C|C
   ·linarith only[O,N,M,D,h.bi,h.so,A,h.limit,P,I,K,F,J,ef,B,C]
   ·linarith only[O,N,M,D,h.bi,h.so,A,P,I,K,F,J,ef,her,B,C]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev U R hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,f,d,V,s,W,g,x,n,o,Q,ay,j,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have C:=h.q.hi
  have E:=h.q.hv.2
  have I:=h.q.hc
  have K:=h.so
  have N:=h.bi
  have P:=h.limit
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step U with F|F
  ·specialize eqn F
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨D,J⟩|⟨D,J,O,S⟩|⟨D,J,O,S⟩|⟨D,J,O⟩
   ·rcases nu with B|B
    ·linarith only[I,C,E,N,K,A,f,W,Q,U,R,hs,hL,hX,D,J,B]
    ·linarith only[I,C,E,N,K,A,P,V,Q,U,R,hs,hL,hX,D,J,B]
   ·rcases nu with B|B
    ·linarith only[I,C,E,N,K,A,f,W,Q,U,R,hs,D,J,O,S,B]
    ·linarith only[I,C,E,N,K,A,P,V,Q,U,R,hs,D,J,O,S,B]
   ·rcases nu with B|B
    ·linarith only[I,C,E,N,K,A,f,W,Q,U,R,hs,D,J,O,S,B]
    ·linarith only[I,C,E,N,K,A,P,V,Q,U,R,hs,D,J,O,S,B]
   ·rcases nu with B|B
    ·linarith only[I,C,h.q.ha,N,K,A,W,n,Q,R,hs,rv,lmu,xmu,F,O,B]
    ·linarith only[I,h.q.he.1,C,N,K,A,P,V,Q,R,hs,rv,F,D,J,O]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with D|D
   ·linarith only[h.q.he.1,C,N,K,A,f,W,Q,j,R,hs,rv,lmu,xmu,F,y,D]
   ·rcases uca nuq with B|⟨B,m⟩
    ·linarith only[C,E,N,K,A,P,V,Q,j,R,hs,lmu,xmu,F,y,D,B]
    ·linarith only[C,N,K,A,P,V,Q,j,R,hs,rv,xmu,F,y,D,B,m]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,n,um,x,uv,av,uk,ur,ue,yn,V,ay,cm,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=high.eq
  have E:=h.q.hc
  have F:=h.q.hL
  have K:=h.q.hi
  have M:=h.q.hv.2
  have N:=h.q.hv.1
  have O:=h.so
  have P:=h.q.hX
  have Q:=h.bi
  have S:=high.w2
  have U:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have s:=high.hi
  have j:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket s with J|⟨J,m⟩|⟨J,m⟩|⟨J,m⟩
  ·specialize one J
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨C,D,I,YB⟩|⟨C,D,I⟩|⟨C,D,I⟩|⟨C,D⟩|⟨C,D,I,YB⟩|⟨C,D,I⟩|⟨C,D,I,_⟩|⟨C,D⟩
   ·linarith only[N,M,h.q.ha,h.b0,O,s,hw,B,C]
   ·linarith only[N,M,h.q.ha,h.b0,O,s,hw,B,C]
   ·linarith only[E,P,N,O,A,n,av,V,s,j,hw,B,la,C,D,I]
   ·linarith only[E,F,P,K,M,Q,O,A,n,av,V,s,j,B,C,D]
   ·linarith only[E,K,M,Q,O,A,n,av,V,s,j,B,C,D,I,YB]
   ·rcases ubS h.q.hp (by decide) (89) with R|R
    ·linarith only[E,F,N,O,A,n,av,V,s,j,B,la,C,D,I,R]
    ·rcases h.ueM high with ⟨o,l⟩|o|⟨o,l,YD,YF⟩|⟨o,l,YD,YF⟩
     ·linarith only[E,F,K,M,Q,O,uv,V,j,B,J,C,D,I,R,o]
     ·linarith only[E,F,U,K,Q,A,x,V,j,B,J,C,D,I,R,o]
     ·rcases h.vCases with W|⟨W,f,g,d,YE,YH⟩
      ·rcases ubS h.q.hp (by decide) (90) with YC|YC
       ·linarith only[E,F,Q,O,n,x,V,s,j,B,C,D,I,l,W,YC]
       ·linarith only[E,F,U,K,Q,O,n,x,V,B,J,C,D,I,W,YC]
      ·linarith only[l,f]
     ·rcases h.ubv high with ⟨W,f⟩|⟨W,f,g,d⟩|⟨W,f,g,d⟩|⟨W,f,g,d,YE⟩|⟨W,f,g,d,YE⟩
      ·linarith only[o,W]
      ·linarith only[E,F,h.q.he.2,K,N,h.b0,O,n,x,V,s,B,C,D,I,YD]
      ·linarith only[E,F,h.q.he.2,K,N,h.b0,O,n,x,V,s,B,C,D,I,YD]
      ·linarith only[E,F,N,M,h.b0,O,n,x,V,s,j,B,C,D,I,f]
      ·linarith only[E,F,N,M,h.b0,O,n,x,V,s,j,B,C,D,I,f]
   ·rcases h.vCases with R|⟨R,YA,YK,YJ,YI,YG⟩
    ·linarith only[E,P,U,Q,A,x,V,j,B,S,lm,J,C,D,I,R]
    ·linarith only[E,P,K,Q,A,V,j,B,S,J,C,D,I,R,YA,YG]
   ·rcases se J C with ⟨R,YA⟩|R
    ·simp only at YA
     linarith only[E,F,P,K,M,Q,A,x,V,j,B,S,high.w5,J,C,YA]
    ·linarith only[E,F,P,K,M,Q,A,x,V,j,B,S,high.w5,J,D,R]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[F,P,U,K,Q,O,A,n,av,V,j,B,S,J,m,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[F,P,U,K,Q,O,A,n,av,V,cm,j,B,S,J,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[F,P,U,K,Q,O,A,n,av,V,j,B,S,J,m,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6045 (z:Site74) (pay:∀ (d:Line53),ub6 .f 256 d → 0≤T0 256 z d):F6045 z:=by
 have h:=pay ⟨55287657,23033224,-78644262,14722345,24599911,-26577328,-10268197,-3186195,5740642,40909009,0,15764628,-11781488,0,1086219,270339,221271⟩ ⟨by decide,by decide,by decide,cast76xa724k1⟩
 dsimp only [F6045,holds,coords,R6045,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76eb269k2:JRulesB72 .e .psi 2048 ⟨4000000500,4000000500,-3999999980,1065428785,2076725697,-3142154342,-688900528,0,286597557,3509937365,33088021,225981262,-1141767241,4000000002,108898576,0,62330550⟩ 0 36299524:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  obtain ⟨re,d,um,j,uv,av,uk,ur,x,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hv.1
  have D:=h.q.hc
  have E:=h.q.hi
  have G:=h.q.hL
  have I:=h.cz
  have K:=h.q.hr
  have M:=h.pay.pos
  have P:=h.limit
  have Q:=h.q.he.2
  have s:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨g,m,N,kz,l,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,eSpec] at jet
  rcases cost with ⟨C,F,YE,W⟩|⟨C,F⟩|⟨C,F⟩|⟨C,F⟩|⟨C,F⟩
  ·have S:0≤yJ:=by clear * - lev jet C h;have:=h.cz;omega
   rcases uqn (mix) C (by omega) with ⟨o,n,YA,YD⟩|⟨o,n,YA,YD,YF⟩
   ·rcases ubS h.q.hp (by omega) (2) with U|U
    ·rcases h.ucJ with ⟨J,R⟩|⟨J,R⟩|⟨J,R,f,V⟩|⟨J,R,f,V⟩|⟨J,R,f,V⟩|⟨J,R,f,V⟩|⟨J,R,f,V⟩
     ·linarith only[lev,A,D,s,E,I,M,d,x,m,N,C,F,W,S,J]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by omega) (0) with O|O
      ·linarith only[lev,A,D,E,B,h.q.hs,I,M,d,j,m,N,C,F,W,S]
      ·linarith only[lev,A,D,E,B,I,M,P,d,j,ya,m,N,C,F,W,S,O]
     ·linarith only[lev,A,D,Q,E,I,M,j,g,N,C,F,W,S,J,R,f]
     ·linarith only[lev,A,D,Q,E,I,M,j,g,N,C,F,W,S,J,R,f]
     ·linarith only[lev,A,D,Q,E,I,M,j,g,N,C,F,W,S,J,R,f]
     ·linarith only[lev,A,D,Q,E,B,I,j,N,C,F,W,S,J,R,f,V]
     ·linarith only[lev,A,D,Q,E,B,I,j,N,C,F,W,S,J,R,f,V]
    ·linarith only[lev,A,D,Q,E,h.b0,h.so,I,M,j,uv,g,C,F,W,S,U]
   ·linarith only[lev,A,D,E,M,h.pay.pole.1,d,x,m,N,kz,C,F,W,YD,lev,S]
  ·have S:-(2*H)≤yJ:=by clear * - lev jet C h;have:=h.cz;omega
   rcases uhz (mix) C (by omega) with ⟨o,n⟩|⟨o,n,YA⟩
   ·rcases h.noGPay with U|⟨U,YC⟩|U
    ·linarith only[lev,A,s,B,h.q.hv.2,h.b0,h.so,az,hz.hw,C,lev,U]
    ·linarith only[lev,A,D,G,B,K,I,h.pay.floor,ur,x,yn,ya,m,N,C,F,lev,S,YC]
    ·rcases h.ucJ with ⟨J,R⟩|⟨J,R⟩|⟨J,R,f,V⟩|⟨J,R,f,V⟩|⟨J,R,f,V⟩|⟨J,R,f,V⟩|⟨J,R,f,V⟩
     ·linarith only[lev,A,D,G,B,K,I,ur,yn,ya,m,N,hz.hw,C,F,lev,S,U,R]
     ·linarith only[lev,A,D,G,Q,E,I,P,d,j,g,m,C,F,lev,S,U,R]
     ·linarith only[lev,A,D,G,E,B,K,I,P,re,j,N,C,F,lev,S,J,V]
     ·linarith only[lev,A,D,G,Q,E,B,I,P,d,j,m,N,C,F,lev,S,V]
     ·linarith only[lev,A,D,G,E,B,K,I,j,x,N,C,F,lev,S,J,f,V]
     ·rcases h.zero67 with O|O|O|⟨O,YB⟩|O|O|O
      ·linarith only[lev,A,J,O]
      ·linarith only[lev,A,R,O]
      ·linarith only[lev,A,D,G,s,E,B,K,I,P,j,N,C,F,lev,S,J,O]
      ·linarith only[lev,A,D,G,E,B,K,I,P,j,x,N,C,F,lev,S,J,YB]
      ·linarith only[lev,A,D,G,E,B,K,I,j,x,N,C,F,lev,S,J,V,O]
      ·linarith only[lev,A,D,G,E,B,K,I,P,j,x,N,C,F,lev,S,J,O]
      ·linarith only[lev,A,D,G,E,B,K,I,P,j,x,N,C,F,lev,S,J,O]
     ·rcases h.zero67 with O|O|O|⟨O,YB⟩|O|O|O
      ·linarith only[lev,A,J,O]
      ·linarith only[lev,A,R,O]
      ·linarith only[lev,A,D,G,s,E,B,K,I,P,j,N,C,F,lev,S,J,O]
      ·linarith only[lev,A,D,G,E,B,K,I,P,j,x,N,C,F,lev,S,J,YB]
      ·linarith only[lev,A,D,G,E,B,K,I,j,x,N,C,F,lev,S,J,V,O]
      ·linarith only[lev,A,D,G,E,B,K,I,P,j,x,N,C,F,lev,S,J,O]
      ·linarith only[lev,A,D,G,E,B,K,I,P,j,x,N,C,F,lev,S,J,O]
   ·linarith only[lev,A,D,G,B,K,h.pay.floor,d,ur,yn,ya,rb,m,N,C,F,n,lev,S]
  ·have S:-(4*H)≤yJ:=by clear * - lev jet C h;have:=h.cz;omega
   obtain ⟨o,n⟩:=ugc (mix) C (by omega)
   rcases h.noGPay with U|⟨U,YC⟩|U
   ·linarith only[lev,A,s,B,h.q.hv.2,h.b0,h.so,az,hz.hw,C,lev,U]
   ·linarith only[lev,A,D,G,B,K,I,h.pay.floor,ur,x,yn,ya,m,N,C,F,lev,S,YC]
   ·linarith only[lev,A,D,G,B,I,h.pay.pole.1,d,ur,x,m,N,az,C,F,lev,S,U]
  ·have S:-(4*H)≤yJ:=by clear * - lev jet C h;have:=h.cz;omega
   obtain ⟨o,n⟩:=ugT (mix) C (by omega)
   linarith only[lev,A,D,G,B,K,I,h.pay.floor,d,ur,yn,ya,rb,m,N,C,F,lev,S]
  ·have S:-(4*H)≤yJ:=by clear * - lev jet C h;have:=h.cz;omega
   rcases uqo (mix) C (by omega) with ⟨o,n,YA⟩|⟨o,n,YA⟩|⟨o,n⟩
   ·rcases ubS h.q.hp (by omega) (255) with U|U
    ·linarith only[lev,A,B,g,l,C,lev,U]
    ·linarith only[lev,A,D,G,E,h.b0,h.so,I,M,j,uk,g,kz,l,C,F,S,U]
   ·linarith only[lev,A,D,G,Q,E,M,j,uk,g,kz,l,C,F,n,lev,S]
   ·linarith only[lev,A,D,G,Q,E,I,M,j,uk,g,kz,l,F,o,lev,S]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 W V hw hf hp cost mix jet
  norm_num[ubJ] at lev
  obtain ⟨re,un,g,U,S,f,uk,l,ue,m,n,ay,o,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have D:=h.pay.pos
  have E:=h.q.hi
  have F:=h.q.hL
  have J:=h.q.hv.2
  have M:=h.q.hc
  have O:=h.cz
  have R:=h.pay.pole.1
  have s:=h.b0
  have x:=h.q.hv.1
  have d:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside W hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  have Q:-(4*H)≤yJ:=by norm_num[urn,eSpec] at jet;exact jet
  rcases cost with ⟨B,C⟩|⟨B,C⟩|⟨B,C,P⟩|⟨B,C,P⟩|⟨B,C⟩
  ·rcases ulh (ucN mix hp) B (by omega) with ⟨K,N⟩|⟨K,N,j⟩
   ·rcases hf with I|I
    ·linarith only[lev,A,M,F,E,J,h.q.hK,O,D,h.pay.floor,U,S,f,W,V,C,lev,Q,I]
    ·linarith only[lev,A,M,F,d,E,x,s,h.so,O,D,R,f,m,n,W,B,C,lev,Q,I]
   ·rcases hf with I|I
    ·linarith only[lev,A,M,F,E,J,s,h.so,O,D,U,S,W,V,C,K,lev,Q,I]
    ·linarith only[lev,A,M,F,d,E,x,s,h.so,O,D,R,f,m,n,W,B,C,lev,Q,I]
  ·obtain ⟨K,N,j⟩:=uet (ucN mix hp) B (by omega)
   rcases hf with I|I
   ·linarith only[lev,A,M,F,E,J,s,h.so,O,D,U,S,W,V,B,C,lev,Q,I]
   ·linarith only[lev,A,M,F,d,E,x,s,h.so,O,D,R,f,m,n,W,B,C,lev,Q,I]
  ·rcases umh (ucN mix hp) B (by omega) with ⟨K,N,j⟩|⟨K,N⟩
   ·linarith only[lev,A,M,E,s,O,D,g,U,S,V,ef,gr,her,B,P,N,lev,Q]
   ·linarith only[lev,A,F,E,J,O,h.pay.floor,U,S,f,o,V,hw,gr,her,P,K,lev,Q]
  ·obtain ⟨K,N⟩:=uqh (ucN mix hp) B (by omega)
   linarith only[lev,A,F,E,J,O,h.pay.floor,U,S,f,o,V,hw,gr,her,B,P,lev,Q]
  ·obtain ⟨K,N⟩:=uqi (ucN mix hp) B (by omega)
   linarith only[lev,A,F,E,J,O,h.pay.floor,U,S,f,o,V,hw,gr,her,B,C,lev,Q]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev S x hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  obtain ⟨re,un,d,f,s,j,uk,o,ue,m,n,ay,g,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have C:=h.pay.pole.1
  have E:=h.q.hi
  have I:=h.q.he.1
  have J:=h.q.hc
  have N:=h.so
  have O:=h.cz
  have P:=h.b0
  have U:=h.q.hv.1
  have l:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  rcases h.step S with K|K
  ·specialize eqn K
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 K
   simp only[ubq,psiSpec] at eqn2
   specialize eqn3 K
   simp only[urn,eSpec] at eqn3
   obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3
   rcases align75e1 eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by omega) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,Q⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,Q⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,Q⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,Q⟩
   ·rcases nu with F|F
    ·linarith only[lev,A,J,I,E,U,P,N,O,B,C,j,m,n,S,hs,hL,wx0,wx1,lev,Q,F]
    ·linarith only[lev,A,J,E,l,P,N,O,B,f,s,S,x,hs,hL,wx0,wx1,lev,Q,F]
   ·rcases nu with F|F
    ·linarith only[lev,A,J,I,E,U,P,N,O,B,C,j,m,n,S,hk,wx0,wx1,wx3,lev,Q,F]
    ·linarith only[lev,A,J,E,l,P,N,O,B,f,s,S,x,hk,wx0,wx1,wx3,lev,Q,F]
   ·rcases nu with F|F
    ·linarith only[lev,A,J,I,E,U,P,N,O,B,C,j,m,n,S,hs,lmu,wx0,wx3,lev,Q,F]
    ·rcases ubS h.q.hp (by omega) (511) with V|V
     ·linarith only[lev,A,J,h.q.he.2,l,P,N,O,B,d,f,S,hs,lmu,wx0,wx3,lev,Q,F,V]
     ·linarith only[lev,A,J,E,P,N,O,B,d,f,s,S,x,hs,lmu,wx0,wx3,Q,F,V]
   ·rcases nu with F|F
    ·linarith only[lev,A,J,I,E,P,N,O,B,un,f,j,o,hk,rv,lmu,K,wx2,lev,Q,F]
    ·linarith only[lev,A,J,I,E,h.q.hr,P,N,O,B,C,o,hk,rv,K,wx0,wx2,lev,Q]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:(-3*H)+3*U67≤yT:=by linarith only[lev,y,um67]
   have w71:(-2*H)+2*U67≤yW:=by linarith only[lev,y2,ur67]
   have Q:=rest3 (by omega)
   norm_num[urn,eSpec] at Q
   rcases nu with W|W
   ·linarith only[lev,A,I,E,U,P,N,O,B,C,j,o,m,n,g,hs,lmu,K,y71,lev,Q,W]
   ·linarith only[lev,A,I,E,P,N,O,B,C,f,o,g,hk,rv,lmu,K,y71,lev,Q,W]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  obtain ⟨re,un,um,g,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have D:=h.q.hc
  have E:=h.q.hv.1
  have F:=h.q.hi
  have I:=h.q.hL
  have J:=h.pay.pos
  have K:=h.pay.pole.1
  have N:=h.cz
  have O:=high.w2
  have P:=h.q.he.1
  have m:=h.b0
  have n:=h.so
  have YE:=h.q.hv.2
  have YK:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have l:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨x,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with M|⟨M,YF⟩|⟨M,YF⟩|⟨M,YF⟩
  ·specialize one M
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY M
   simp only[Main,ubq,psiSpec] at extra
   specialize jm M
   simp only[Main,urn,eSpec] at jm
   rcases one with ⟨C,Q,S,YI⟩|⟨C,Q,S⟩|⟨C,Q,S⟩|⟨C,Q⟩|⟨C,Q,S,YI⟩|⟨C,Q,S⟩|⟨C,Q,S,_⟩|⟨C,Q⟩
   ·have W:-(4*H)≤yJ:=by clear * - lev jm C;omega
    obtain ⟨YD,YC,YH,YQ⟩:=compatibleMain67x0 (extra) C (by omega)
    linarith only[lev,A,E,YE,h.q.ha,m,n,hg,hw,B,C,lev]
   ·have W:0≤yJ:=by clear * - lev jm C;omega
    obtain ⟨YD,YC,YH⟩:=compatibleMain67x1 (extra) C (by omega)
    linarith only[lev,A,E,YE,h.q.ha,m,n,hg,hw,B,C,lev]
   ·have W:-(2*H)≤yJ:=by clear * - lev jm C;omega
    obtain ⟨YD,YC,YH⟩:=uqj (extra) C (by omega)
    linarith only[lev,A,D,E,m,n,N,J,K,av,hg,l,hw,B,la,C,Q,S,lev,W]
   ·have W:-(2*H)≤yJ:=by clear * - lev jm C;omega
    obtain ⟨YD,YC⟩:=uqk (extra) C (by omega)
    rcases ubS h.q.hp (by omega) (921) with U|U
    ·linarith only[lev,A,D,I,E,m,n,N,J,K,un,av,hg,B,la,C,Q,lev,W,U]
    ·rcases step53 k (1126) with R|R
     ·linarith only[lev,A,D,I,E,YE,m,n,N,J,um,g,l,M,C,Q,W,U,R]
     ·linarith only[lev,A,D,I,P,F,E,m,n,N,J,K,av,yn,ya,hg,B,C,Q,W,R]
   ·have W:-(4*H)≤yJ:=by clear * - lev jm C;omega
    obtain ⟨YD,YC,YH,YQ⟩:=uql (extra) C (by omega)
    rcases ubS h.q.hp (by omega) (819) with U|U
    ·linarith only[lev,A,D,E,m,n,N,J,K,av,yn,ya,hg,B,la,C,Q,YI,lev,W,U]
    ·linarith only[lev,A,D,P,F,E,m,n,N,J,K,av,yn,ya,hg,B,C,Q,YI,W,U]
   ·have W:0≤yJ:=by clear * - lev jm C;omega
    obtain ⟨YD,YC,YH⟩:=uqm (extra) C (by omega)
    rcases ubS h.q.hp (by omega) (135418) with U|U
    ·rcases step53 k (251490) with R|R
     ·rcases ubS h.q.hp (by omega) (135417) with V|V
      ·rcases step53 k (251488) with YL|YL
       ·rcases ubS h.q.hp (by omega) (135416) with YN|YN
        ·linarith only[lev,A,D,I,P,F,E,m,n,N,J,K,un,av,hg,B,C,S,lev,W]
        ·linarith only[lev,A,D,I,P,E,m,n,N,J,g,av,l,B,M,C,S,W,YL,YN]
       ·linarith only[lev,A,D,I,F,m,N,J,K,un,av,hg,l,B,la,C,S,W,V,YL]
      ·linarith only[lev,A,D,I,P,E,m,n,N,J,g,av,l,B,M,C,S,W,R,V]
     ·rcases step53 e (0) with V|V
      ·linarith only[lev,A,D,I,F,N,J,g,av,yn,ya,hg,l,B,C,S,W,U,R,V]
      ·linarith only[lev,A,D,I,F,E,m,n,N,J,g,av,hg,B,la,C,S,W,R,V]
    ·linarith only[lev,A,D,I,P,F,E,m,n,N,J,K,av,hg,B,la,C,S,W,U]
   ·have W:-(2*H)≤yJ:=by clear * - lev jm C;omega
    obtain ⟨YD,YC,YH,_⟩:=uiO (extra) C (by omega)
    rcases h.ubv high with ⟨U,f⟩|⟨U,f,YJ,YA⟩|⟨U,f,YJ,YA⟩|⟨U,f,YJ,YA,YP⟩|⟨U,f,YJ,YA,YP⟩
    ·linarith only[lev,A,D,F,N,h.pay.floor,uv,av,l,B,O,x,M,C,Q,S,lev,W,f]
    ·rcases ubS h.q.hp (by omega) (682) with R|R
     ·linarith only[lev,A,D,E,N,g,yn,ya,O,x,M,C,Q,S,lev,W,U,YJ,YA,R]
     ·linarith only[lev,A,D,F,E,N,g,B,O,x,M,C,Q,S,W,U,f,YA,R]
    ·rcases h.ueM high with ⟨R,o⟩|R|⟨R,o,YG,d⟩|⟨R,o,YG,d⟩
     ·linarith only[lev,A,U,R]
     ·rcases ubS h.q.hp (by omega) (682) with V|V
      ·linarith only[lev,A,YK,h.q.ha,hg,B,O,x,lev,f,V]
      ·linarith only[lev,A,D,F,N,g,B,O,x,M,C,Q,S,W,U,f,YA,R,V]
     ·linarith only[lev,A,D,F,N,g,l,B,M,C,Q,S,lev,W,U,f,o,YG,d]
     ·linarith only[lev,A,D,F,N,g,l,O,high.w5,x,M,C,Q,S,lev,W,U,f,d]
    ·linarith only[lev,A,D,P,F,N,g,l,B,x,M,C,Q,S,lev,W,U,f,YA]
    ·linarith only[lev,A,D,P,F,N,g,l,B,x,M,C,Q,S,lev,W,U,f,YA]
   ·have W:-(4*H)≤yJ:=by clear * - lev jm C;omega
    obtain ⟨YD,YC⟩:=ued (extra) C (by omega)
    rcases se M C with ⟨U,f⟩|U
    ·simp only at f
     rcases ubS h.q.hp (by omega) (682) with R|R
     ·rcases h.ubv high with ⟨V,j⟩|⟨V,j,YB,s⟩|⟨V,j,YB,s⟩|⟨V,j,YB,s,YM⟩|⟨V,j,YB,s,YM⟩
      ·linarith only[lev,A,D,I,YK,E,N,h.pay.floor,un,av,hg,B,O,C,f,lev,W,R,j]
      ·linarith only[lev,A,D,I,YK,E,N,g,yn,ya,hg,O,x,C,f,lev,W,R,V,s]
      ·linarith only[lev,A,YK,h.q.ha,hg,B,O,x,lev,R,j]
      ·linarith only[lev,A,E,YE,hg,l,B,x,lev,R,j]
      ·linarith only[lev,A,E,YE,hg,l,B,x,lev,R,j]
     ·rcases h.ubv high with ⟨V,j⟩|⟨V,j,YB,s⟩|⟨V,j,YB,s⟩|⟨V,j,YB,s,YM⟩|⟨V,j,YB,s,YM⟩
      ·linarith only[lev,A,D,I,F,N,h.pay.floor,uv,av,l,B,O,x,M,C,f,lev,W,j]
      ·linarith only[lev,A,D,I,F,E,N,g,B,O,x,M,C,f,W,R,V,j,s]
      ·linarith only[lev,A,D,I,F,N,g,l,O,high.w5,x,M,C,f,lev,W,V,j,s]
      ·linarith only[lev,A,D,I,P,F,N,g,l,B,x,M,C,f,lev,W,V,j,s]
      ·linarith only[lev,A,D,I,P,F,N,g,l,B,x,M,C,f,lev,W,V,j,s]
    ·rcases h.ubv high with ⟨R,o⟩|⟨R,o,YG,d⟩|⟨R,o,YG,d⟩|⟨R,o,YG,d,YO⟩|⟨R,o,YG,d,YO⟩
     ·linarith only[lev,A,D,I,F,N,h.pay.floor,uv,av,l,B,O,x,M,Q,U,lev,W,o]
     ·linarith only[lev,A,D,I,F,E,N,g,B,O,x,M,Q,U,lev,W,R,o,d]
     ·linarith only[lev,A,D,I,F,N,g,l,O,high.w5,x,M,Q,U,lev,W,R,o,d]
     ·linarith only[lev,A,D,I,P,F,N,g,l,B,x,M,Q,U,lev,W,R,o,d]
     ·linarith only[lev,A,D,I,P,F,N,g,l,B,x,M,Q,U,lev,W,R,o,d]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have W:=jr (by omega)
   norm_num[urn,eSpec] at W
   linarith only[lev,A,I,P,F,E,m,n,N,J,K,av,B,O,la,M,YF,y,lev,W]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have W:=jr (by omega)
   norm_num[urn,eSpec] at W
   linarith only[lev,A,I,P,F,E,m,n,N,J,K,av,cm,B,O,la,M,y,lev,W]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have W:=jr (by omega)
   norm_num[urn,eSpec] at W
   linarith only[lev,A,I,P,F,m,n,N,J,K,un,av,B,O,x,M,YF,y,lev,W]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6053 (z:Site74) (J:ℚ) (b:J+8192≤2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 2048 d C E → 0≤d.total 2048 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F6053 z:=by
 have h:=pay ⟨4000000500,4000000500,-3999999980,1065428785,2076725697,-3142154342,-688900528,0,286597557,3509937365,33088021,225981262,-1141767241,4000000002,108898576,0,62330550⟩ (0) (36299524) ⟨by decide,by decide,by decide,jet76eb269k2⟩
 dsimp only [F6053,holds,coords,R6053,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (145198096:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xb76k1:Rules53 .f 1024 ⟨27034853,27034853,-33554969,5346542,21800016,-27146418,-380420,0,10132078,10,667376,998279,-15978508,0,1071499,0,390141⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,um,f,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have B:=h.q.hv.1
  have E:=h.pay.pos
  have F:=h.q.hL
  have I:=h.q.hr
  have K:=h.q.hv.2
  have M:=h.limit
  have Q:=h.q.hi
  have R:=h.q.he.2
  have S:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨o,O,P,kz,YB,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  rcases cost with ⟨D,C,YC,V⟩|⟨D,C⟩|⟨tn71,C⟩
  ·rcases h.cash67 with N|⟨N,YA⟩
   ·rcases h.ucJ with ⟨G,U⟩|⟨G,U⟩|⟨G,U,n,s⟩|⟨G,U,n,s⟩|⟨G,U,n,s⟩|⟨G,U,n,s⟩|⟨G,U,n,s⟩
    ·linarith only[N,G]
    ·rcases ubS h.q.hp (by decide) (0) with W|W
     ·rcases h.neg hz with J|⟨J,g⟩
      ·rcases step53 i (0) with x|x
       ·linarith only[A,I,h.b0,h.bi,E,re,l,f,O,P,D,C,V]
       ·linarith only[A,B,I,E,h.pay.pole.1,o,O,hz.hw,D,C,V,x]
      ·rcases step53 i (0) with x|x
       ·linarith only[A,I,h.b0,h.bi,E,re,l,f,O,D,C,V,J]
       ·linarith only[A,B,I,E,h.pay.pole.1,o,O,D,C,V,J,x]
     ·linarith only[A,Q,E,f,o,O,P,kz,C,V,N,W]
    ·linarith only[A,Q,E,f,o,O,P,D,C,V,N,U,n]
    ·linarith only[A,Q,E,f,o,O,P,D,C,V,N,U,n]
    ·linarith only[A,Q,E,f,o,O,P,D,C,V,N,U,n]
    ·linarith only[A,R,Q,f,o,P,D,C,V,N,U,n,s]
    ·linarith only[A,R,B,f,o,P,D,C,V,N,U,n,s]
   ·linarith only[A,Q,E,l,ue,O,P,kz,D,C,V,N]
  ·rcases h.noGPay with N|⟨N,YA⟩|N
   ·linarith only[S,B,K,h.b0,h.so,az,hz.hw,D,N]
   ·rcases h.cash67 with G|⟨G,U⟩
    ·linarith only[N,G]
    ·linarith only[A,F,S,B,I,h.pay.floor,av,ur,O,P,D,C,U]
   ·rcases h.cash67 with G|⟨G,U⟩
    ·rcases h.ucJ with ⟨W,j⟩|⟨W,j⟩|⟨W,j,d,m⟩|⟨W,j,d,m⟩|⟨W,j,d,m⟩|⟨W,j,d,m⟩|⟨W,j,d,m⟩
     ·linarith only[G,W]
     ·linarith only[A,F,R,B,M,l,f,o,O,D,C,N,j]
     ·linarith only[A,F,B,K,M,f,O,P,hz.hw,D,C,G,m]
     ·linarith only[A,F,R,Q,B,M,l,f,O,D,C,N,m]
     ·linarith only[A,F,B,I,re,f,o,P,D,C,G,d,m]
     ·rcases h.zero67 with J|J|J|⟨J,g⟩|J|J|J
      ·linarith only[G,J]
      ·linarith only[j,J]
      ·linarith only[A,F,S,B,K,I,M,f,P,D,C,G,J]
      ·linarith only[A,F,S,I,M,f,o,O,P,D,C,G,g]
      ·linarith only[A,F,S,K,I,f,O,P,D,C,G,m,J]
      ·linarith only[A,F,B,K,I,M,f,O,P,D,C,G,J]
      ·linarith only[A,F,B,K,I,M,f,O,P,D,C,G,J]
     ·rcases h.zero67 with J|J|J|⟨J,g⟩|J|J|J
      ·linarith only[G,J]
      ·linarith only[j,J]
      ·linarith only[A,F,S,B,K,I,M,f,P,D,C,G,J]
      ·linarith only[A,F,B,I,M,l,f,O,hz.hw,D,C,J,g]
      ·linarith only[A,F,S,K,I,f,P,hz.hw,D,C,G,m,J]
      ·linarith only[A,F,B,K,M,l,f,O,P,hz.hw,D,C,J]
      ·linarith only[A,F,B,K,I,M,f,O,P,D,C,G,J]
    ·linarith only[A,F,S,B,K,I,av,O,P,D,C,N,U]
  ·have tf:4*(k-r+w)≤ -1024:=by omega
   rcases h.cash67 with N|⟨N,YA⟩
   ·rcases ubS h.q.hp (by decide) (127) with G|G
    ·linarith only[B,o,YB,tf,G]
    ·rcases h.neg hz with W|⟨W,j⟩
     ·linarith only[A,F,R,Q,h.q.hK,E,f,kz,C,N,G,W]
     ·linarith only[A,F,R,Q,E,f,o,C,N,G,W,j]
   ·rcases h.neg hz with G|⟨G,U⟩
    ·linarith only[A,F,R,Q,E,uk,o,kz,C,tf,N,G]
    ·linarith only[A,F,R,Q,E,um,av,YB,C,tf,YA,G,U]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 J o hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨m,R,W,O,N,S,f,V,j,P,Q,s,K,n⟩:=h.basics
  have B:=h.pay.pos
  have E:=h.q.he.2
  have F:=h.q.hi
  have I:=h.q.hL
  have U:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside J hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨C,A⟩|⟨C,A⟩
  ·rcases hf with M|M
   ·rcases more (by omega) with D|D
    ·linarith only[I,E,F,h.b0,h.so,B,h.pay.pole.1,R,S,P,Q,K,J,A,M,D]
    ·linarith only[I,E,F,U,h.b0,h.so,B,O,N,K,J,C,A,D]
   ·rcases more (by omega) with D|D
    ·linarith only[I,E,F,h.b0,h.so,B,h.pay.pole.1,R,S,P,Q,K,J,C,A,D]
    ·linarith only[I,E,F,U,h.b0,h.so,B,O,N,K,J,C,A,D]
  ·linarith only[I,E,F,U,h.b0,h.so,B,O,N,K,gr,her,C,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev f ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,W,um,V,o,j,uk,ur,s,l,ya,ay,x,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.q.he.2
  have C:=h.pay.pole.1
  have D:=h.q.hi
  have I:=h.q.hc
  have K:=h.so
  have N:=h.b0
  have Q:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step f with F|F
  ·specialize eqn F
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨J,O⟩|⟨J,O,P,U⟩|⟨J,O,P,U⟩|⟨J,O,P⟩
   ·rcases nu with E|E
    ·linarith only[I,B,D,N,K,A,C,W,j,l,ya,f,hk,hL,J,O,E]
    ·linarith only[I,B,D,Q,N,K,A,V,o,f,hk,hL,J,O,E]
   ·rcases nu with E|E
    ·linarith only[I,B,D,N,K,A,C,W,j,l,ya,f,hk,J,O,U,E]
    ·linarith only[I,B,D,Q,N,K,A,V,o,f,hk,J,O,U,E]
   ·rcases nu with E|E
    ·linarith only[I,B,D,N,K,A,C,W,j,l,ya,f,hk,J,O,U,E]
    ·linarith only[I,B,D,Q,N,K,A,V,o,f,hk,J,O,U,E]
   ·rcases nu with E|E
    ·linarith only[I,B,D,N,K,A,C,V,j,s,hk,rv,lmu,F,P,E]
    ·rcases uca nuq with S|⟨S,g⟩
     ·linarith only[I,B,D,Q,N,K,A,V,o,hk,F,J,P,E,S]
     ·rcases h.cash67 with R|⟨R,d⟩
      ·rcases h.vCases with m|⟨m,YF,YE,YD,YC,YA⟩
       ·linarith only[I,B,N,K,A,re,W,V,s,hk,F,J,P,m]
       ·linarith only[I,B,D,N,K,A,C,hk,rv,F,J,P,m,YA]
      ·linarith only[I,B,N,K,A,re,W,j,s,hk,rv,F,J,P,d]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with J|J
   ·linarith only[B,D,N,K,A,C,W,j,s,l,ya,x,hs,lmu,F,y,J]
   ·rcases uca nuq with E|⟨E,n⟩
    ·linarith only[B,D,Q,N,K,A,V,o,x,hk,lmu,F,y,J,E]
    ·rcases h.cash67 with S|⟨S,g⟩
     ·rcases h.vCases with R|⟨R,d,YI,YH,YG,YB⟩
      ·linarith only[B,D,N,K,A,re,V,x,hk,F,y,E,n,S,R]
      ·linarith only[B,D,N,K,A,C,x,hk,rv,F,y,E,n,R,YB]
     ·linarith only[B,N,K,A,re,W,j,s,x,hk,rv,F,y,E,n,g]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,n,uv,g,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.hv.2
  have C:=h.q.he.2
  have D:=h.q.hc
  have E:=h.q.hv.1
  have M:=h.q.hL
  have N:=high.w2
  have O:=h.pay.pole.1
  have S:=h.pay.pos
  have j:=h.b0
  have m:=h.q.hi
  have YC:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have x:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨f,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket x with I|⟨I,s⟩|⟨I,s⟩|⟨I,s⟩
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨F,J,Q,YB⟩|⟨F,J,Q⟩|⟨F,J,Q⟩|⟨F,J⟩|⟨F,J,Q,YB⟩|⟨F,J,Q⟩|⟨F,J,Q,_⟩|⟨F,J⟩
   ·linarith only[E,B,YC,j,h.so,x,hw,A,F]
   ·linarith only[E,B,YC,j,h.so,x,hw,A,F]
   ·linarith only[D,C,E,j,S,O,g,yn,ya,x,hw,A,la,F,J,Q]
   ·linarith only[D,M,C,m,j,S,O,un,g,yn,ya,x,A,la,F,J]
   ·linarith only[D,C,m,j,S,O,un,g,yn,ya,x,A,la,F,J,YB]
   ·rcases ubS h.q.hp (by decide) (357) with R|R
    ·linarith only[C,E,B,YC,j,h.so,x,A,F,R]
    ·rcases h.vCases with K|⟨K,P,W,U,l,YF⟩
     ·linarith only[D,M,C,m,j,S,n,g,x,A,la,F,Q,R,K]
     ·linarith only[D,M,C,m,B,j,h.so,S,O,x,A,F,Q,P,YF]
   ·rcases h.ubv high with ⟨R,V⟩|⟨R,V,YA,o⟩|⟨R,V,YA,o⟩|⟨R,V,YA,o,YG⟩|⟨R,V,YA,o,YG⟩
    ·rcases h.cash67 with K|⟨K,P⟩
     ·linarith only[R,K]
     ·rcases ubS h.q.hp (by decide) (340) with d|d
      ·linarith only[C,E,B,YC,x,f,d]
      ·linarith only[D,C,B,h.pay.floor,uv,g,A,N,f,I,F,J,Q,P]
    ·rcases ubS h.q.hp (by decide) (340) with K|K
     ·linarith only[C,E,B,YC,x,f,K]
     ·linarith only[D,C,B,n,A,N,I,F,J,Q,R,YA,o,K]
    ·rcases h.ueM high with ⟨K,P⟩|K|⟨K,P,W,U⟩|⟨K,P,W,U⟩
     ·linarith only[R,K]
     ·linarith only[D,C,n,A,N,f,I,F,J,Q,R,V,o,K]
     ·linarith only[D,B,n,ie,A,N,I,F,J,Q,R,P,W,U]
     ·rcases ubS h.q.hp (by decide) (418) with d|d
      ·rcases h.vCases with YD|⟨YD,YE,YK,YJ,YI,YH⟩
       ·linarith only[D,C,n,A,f,I,F,J,Q,R,V,P,U,YD]
       ·linarith only[P,YE]
      ·linarith only[D,B,h.pay.floor,un,n,uv,ie,A,high.w5,I,F,J,Q,d]
    ·linarith only[D,E,B,n,ie,A,f,I,F,J,Q,R,V,o]
    ·linarith only[D,E,B,n,ie,A,f,I,F,J,Q,R,V,o]
   ·rcases se I F with ⟨R,V⟩|R
    ·simp only at V
     rcases h.ubv high with ⟨K,P⟩|⟨K,P,W,U⟩|⟨K,P,W,U⟩|⟨K,P,W,U,l⟩|⟨K,P,W,U,l⟩
     ·linarith only[D,M,C,E,B,h.pay.floor,g,A,N,f,I,F,V,P]
     ·linarith only[D,M,C,E,B,n,A,N,I,F,V,K,W,U]
     ·linarith only[D,M,C,B,n,A,N,high.w5,f,I,F,V,K,U]
     ·linarith only[D,M,E,B,n,ie,A,f,I,F,V,K,P,U]
     ·linarith only[D,M,E,B,n,ie,A,f,I,F,V,K,P,U]
    ·rcases h.ubv high with ⟨K,P⟩|⟨K,P,W,U⟩|⟨K,P,W,U⟩|⟨K,P,W,U,l⟩|⟨K,P,W,U,l⟩
     ·linarith only[D,M,C,E,B,h.pay.floor,g,A,N,f,I,J,R,P]
     ·linarith only[D,M,C,E,B,n,A,N,I,J,R,K,W,U]
     ·linarith only[D,M,C,B,n,A,N,high.w5,f,I,J,R,K,U]
     ·linarith only[D,M,E,B,n,ie,A,f,I,J,R,K,P,U]
     ·linarith only[D,M,E,B,n,ie,A,f,I,J,R,K,P,U]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[M,C,m,j,S,O,un,g,A,N,f,la,I,s,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[M,C,m,j,S,O,un,g,cm,A,N,f,la,I,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[M,C,m,j,S,O,un,g,A,N,f,la,I,s,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6065 (z:Site74) (pay:∀ (d:Line53),ub6 .f 1024 d → 0≤T0 1024 z d):F6065 z:=by
 have h:=pay ⟨27034853,27034853,-33554969,5346542,21800016,-27146418,-380420,0,10132078,10,667376,998279,-15978508,0,1071499,0,390141⟩ ⟨by decide,by decide,by decide,cast76xb76k1⟩
 dsimp only [F6065,holds,coords,R6065,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/2*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76zb1253k0:JRulesB72 .z .skip 64 ⟨65686503,27858490,-121054884,24067623,42644534,-66712017,-3790414,0,29299916,115536127,0,19427029,-35589573,0,5880449,0,34111⟩ 0 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨g,W,um,V,s,av,uk,ur,n,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hc
  have E:=h.q.hi
  have F:=h.q.hL
  have G:=h.bi
  have K:=h.q.hv.1
  have O:=h.q.he.2
  have Q:=h.q.hr
  have m:=h.pay.pole.1
  have x:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨f,U,P,l,o,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨C,D,YA,S⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩|⟨C,D⟩
  ·rcases h.vCases with N|⟨N,j,YE,YD,YC,YB⟩
   ·rcases h.ucJ with ⟨J,I⟩|⟨J,I⟩|⟨J,I,M,R⟩|⟨J,I,M,R⟩|⟨J,I,M,R⟩|⟨J,I,M,R⟩|⟨J,I,M,R⟩
    ·linarith only[A,B,K,G,W,n,U,P,o,C,D,S,J]
    ·rcases ubS h.q.hp (by decide) (0) with d|d
     ·linarith only[A,B,E,G,g,V,P,o,C,D,S,N,J]
     ·linarith only[A,B,O,E,G,x,V,C,D,S,N,J,d]
    ·linarith only[A,B,O,E,G,V,P,C,D,S,N,J,I,M]
    ·linarith only[A,B,O,E,G,V,P,C,D,S,N,J,I,M]
    ·linarith only[A,B,O,E,G,V,P,C,D,S,N,J,I,M]
    ·linarith only[A,B,O,E,G,V,P,C,D,S,N,J,I,M]
    ·linarith only[A,B,O,E,G,V,P,C,D,S,N,J,I,M]
   ·linarith only[A,B,E,G,m,W,f,U,l,C,D,S,N]
  ·rcases h.noGPay with N|⟨N,j⟩|N
   ·linarith only[A,B,F,h.q.he.1,K,G,um,V,f,P,az,C,D,N]
   ·linarith only[A,B,F,K,Q,G,W,n,U,P,C,D,N]
   ·rcases h.ucJ with ⟨J,I⟩|⟨J,I⟩|⟨J,I,M,R⟩|⟨J,I,M,R⟩|⟨J,I,M,R⟩|⟨J,I,M,R⟩|⟨J,I,M,R⟩
    ·linarith only[A,B,F,Q,G,g,W,n,U,P,C,D,J]
    ·linarith only[A,B,F,E,G,h.limit,W,V,s,f,U,C,D,I]
    ·linarith only[A,B,F,E,K,Q,G,W,V,U,P,C,D]
    ·linarith only[A,B,F,E,K,Q,G,W,V,U,P,C,D]
    ·linarith only[A,B,F,K,Q,G,W,V,n,U,P,C,D]
    ·linarith only[A,B,F,E,K,Q,G,W,V,U,P,C,D]
    ·linarith only[A,B,F,E,K,Q,G,W,V,U,P,C,D]
  ·linarith only[A,B,F,K,Q,G,m,W,n,U,P,C,D]
  ·rcases h.noGPay with N|⟨N,j⟩|N
   ·linarith only[A,h.q.he.1,K,h.q.hv.2,h.b0,x,az,hz.hw,C,N]
   ·linarith only[A,B,F,K,Q,G,W,n,U,P,C,D,N]
   ·linarith only[A,B,F,Q,G,m,g,W,n,U,P,C,D]
  ·rcases h.neg hz with N|⟨N,j⟩
   ·rcases h.ucJ with ⟨J,I⟩|⟨J,I⟩|⟨J,I,M,R⟩|⟨J,I,M,R⟩|⟨J,I,M,R⟩|⟨J,I,M,R⟩|⟨J,I,M,R⟩
    ·linarith only[A,B,F,O,E,G,uk,f,l,C,D,N,J]
    ·linarith only[A,B,F,O,E,G,V,f,l,o,C,D,J]
    ·linarith only[A,B,F,E,G,x,W,V,s,f,C,D,I,M]
    ·linarith only[A,B,F,E,G,x,W,V,s,f,C,D,I,M]
    ·linarith only[A,B,F,E,G,x,W,V,s,f,C,D,I,M]
    ·linarith only[A,B,F,E,G,x,W,V,s,f,C,D,I,M]
    ·linarith only[A,B,F,E,G,x,W,V,s,f,C,D,I,M]
   ·linarith only[A,B,F,O,E,G,um,V,f,C,D,N,j]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 O K hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨n,R,S,N,P,V,U,j,m,W,f,s,M,o⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have D:=h.q.hL
  have F:=h.q.hv.2
  have I:=h.q.hi
  have Q:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside O hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨B,C⟩|⟨B,C⟩|⟨B,C,E⟩|⟨B,C,E⟩|⟨B,C⟩
  ·linarith only[A,D,I,F,Q,h.so,h.pay.pole.1,N,U,M,K,gr,her,C]
  ·rcases hf with J|J
   ·linarith only[A,D,F,h.b0,Q,h.so,N,P,M,O,K,B,C,J]
   ·linarith only[A,D,h.q.he.1,I,Q,h.so,h.pay.pole.1,R,V,M,O,K,B,C,J]
  ·linarith only[A,D,I,Q,h.so,S,N,M,O,K,gr,her,B,E]
  ·linarith only[A,D,I,F,Q,N,P,M,K,hw,gr,her,B,E]
  ·linarith only[A,D,I,F,Q,N,P,M,K,hw,gr,her,B,C]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev R Q hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨g,j,x,U,f,m,d,n,s,V,W,ay,o,l⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have I:=h.q.hc
  have J:=h.q.he.1
  have K:=h.q.hi
  have N:=h.so
  have O:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step R with E|E
  ·specialize eqn E
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨C,F⟩|⟨C,F,S,P⟩|⟨C,F,S,P⟩|⟨C,F,S⟩
   ·have lh:=(logs rfl E).1 hL
    rcases nu with D|D
    ·linarith only[A,I,J,O,N,B,j,m,V,W,R,Q,hs,C,F,lh,D]
    ·linarith only[A,I,K,O,N,B,U,f,R,Q,hk,C,F,lh,D]
   ·rcases nu with D|D
    ·linarith only[A,I,J,O,N,B,j,m,V,W,R,Q,hs,C,F,P,D]
    ·linarith only[A,I,K,O,N,B,U,f,R,Q,hk,C,F,P,D]
   ·rcases nu with D|D
    ·linarith only[A,I,J,O,N,B,j,m,V,W,R,Q,hs,C,F,P,D]
    ·linarith only[A,I,K,O,N,B,U,f,R,Q,hk,C,F,P,D]
   ·have lz:=(logs rfl E).2 C
    linarith only[A,I,J,K,O,N,B,n,Q,hk,rv,E,S,lz]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with C|C
   ·linarith only[A,J,K,O,N,B,U,s,V,W,o,Q,hk,lmu,E,y,C]
   ·linarith only[A,K,O,N,B,U,n,o,Q,hk,rv,lmu,E,y,C]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,um,s,uv,f,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have C:=high.eq
  have F:=h.q.he.1
  have I:=h.q.hc
  have M:=h.q.hi
  have N:=h.q.hL
  have O:=h.q.hv.1
  have P:=high.w2
  have R:=h.bi
  have V:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have d:=high.hi
  have W:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨x,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket d with E|⟨E,j⟩|⟨E,j⟩|⟨E,j⟩
  ·specialize one E
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨D,K,J,g⟩|⟨D,K,J⟩|⟨D,K,J⟩|⟨D,K⟩|⟨D,K,J,g⟩|⟨D,K,J⟩|⟨D,K,J,_⟩|⟨D,K⟩
   ·have lz:=(logs rfl E).1 K
    linarith only[A,O,h.q.hv.2,h.q.ha,h.b0,V,d,hw,C,D]
   ·linarith only[A,O,h.q.hv.2,h.q.ha,h.b0,V,d,hw,C,D]
   ·have lz:=(logs rfl E).1 K
    linarith only[A,I,O,h.b0,V,B,l,f,d,W,hw,C,D,J,lz]
   ·linarith only[A,I,N,F,M,R,V,B,l,f,d,W,C,D,K]
   ·have lz:=(logs rfl E).1 K
    linarith only[A,I,F,M,R,V,B,l,f,d,W,C,D,g,lz]
   ·rcases h.vCases with Q|⟨Q,S,n,m,YB,YD⟩
    ·rcases ubS h.q.hp (by decide) (22) with U|U
     ·rcases step53 i (0) with YA|YA
      ·linarith only[A,I,N,O,h.b0,s,f,yn,ya,d,C,la,D,J,U,YA]
      ·linarith only[A,I,N,O,V,s,f,yn,ya,d,W,C,la,D,J,YA]
     ·linarith only[A,I,N,F,M,R,V,s,f,C,E,D,J,Q,U]
    ·rcases ubS h.q.hp (by decide) (22) with U|U
     ·linarith only[A,h.q.he.2,d,C,D,S,m,U]
     ·linarith only[A,I,N,M,R,B,W,C,E,D,J,Q,S,YD,U]
   ·have lz:=(logs rfl E).1 K
    rcases h.ubv high with ⟨Q,S⟩|⟨Q,S,n,m⟩|⟨Q,S,n,m⟩|⟨Q,S,n,m,YB⟩|⟨Q,S,n,m,YB⟩
    ·linarith only[A,I,F,M,R,f,W,C,P,x,E,D,J,lz,Q]
    ·linarith only[A,I,F,O,R,s,yn,ya,W,C,P,E,D,J,lz,Q]
    ·rcases h.vCases with U|⟨U,YC,YI,YH,YG,YF⟩
     ·linarith only[A,I,M,R,s,yn,ya,C,x,E,D,J,lz,Q,S,U]
     ·linarith only[A,h.q.he.2,M,P,n,U,YC]
    ·linarith only[A,I,F,M,R,s,W,C,x,E,D,J,lz,Q,S]
    ·linarith only[A,I,F,M,R,s,W,C,x,E,D,J,lz,Q,S]
   ·rcases se E D with ⟨Q,S⟩|Q
    ·simp only at S
     linarith only[A,I,N,F,O,R,B,s,f,W,P,x,E,D,S]
    ·linarith only[A,I,N,F,R,B,s,f,W,C,P,x,E,K,Q]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[A,N,F,R,V,B,l,f,W,C,P,x,E,j,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 E with o|⟨o,YE,YJ⟩|o
   ·linarith only[A,N,F,M,R,V,B,l,f,cm,W,C,E,y,o]
   ·linarith only[A,M,R,V,B,l,f,cm,W,P,x,E,y,o,YE]
   ·linarith only[A,N,F,O,R,B,s,f,cm,W,P,x,E,y,o]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[A,N,F,R,V,B,l,f,W,C,P,la,E,j,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6081 (z:Site74) (J:ℚ) (b:J≤0) (pay:∀ (d:Line53) (C E:ℤ),ule .z .skip 64 d C E → 0≤d.total 64 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F6081 z:=by
 have h:=pay ⟨65686503,27858490,-121054884,24067623,42644534,-66712017,-3790414,0,29299916,115536127,0,19427029,-35589573,0,5880449,0,34111⟩ (0) (0) ⟨by decide,by decide,by decide,jet76zb1253k0⟩
 dsimp only [F6081,holds,coords,R6081,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76eb297k33:JRulesB72 .e .psi 256 ⟨14996983,14996983,-26524692,3464715,14736317,-18200892,-2913625,0,4000000010,44089113,465849,3096761,-8080575,921999,750899,0,408268⟩ 67836 248914:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,x,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hc
  have C:=h.q.hv.1
  have E:=h.q.he.1
  have F:=h.q.hL
  have I:=h.cz
  have J:=h.q.hv.2
  have K:=h.pay.pole.1
  have M:=h.limit
  have N:=h.pay.pos
  have R:=h.q.hr
  have V:=h.q.hi
  have YE:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨g,j,W,kz,YG,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,eSpec] at jet
  rcases cost with ⟨D,G,YK,o⟩|⟨D,G⟩|⟨D,G⟩|⟨D,G⟩|⟨D,G⟩
  ·have f:0≤yJ:=by clear * - jet D h;have:=h.cz;omega
   rcases uqn (mix) D (by decide) with ⟨YB,P,YD,d⟩|⟨YB,P,YD,d,YJ⟩
   ·rcases h.vCases with S|⟨S,YF,YQ,YP,YO,YN⟩
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Q|Q
     ·rcases h.ucJ with ⟨U,s⟩|⟨U,s⟩|⟨U,s,YA,YC⟩|⟨U,s,YA,YC⟩|⟨U,s,YA,YC⟩|⟨U,s,YA,YC⟩|⟨U,s,YA,YC⟩
      ·linarith only[A,B,R,I,N,re,ue,j,W,D,G,o,d,f,S,U]
      ·rcases step53 i (0) with O|O
       ·linarith only[A,B,h.q.hK,h.b0,h.bi,I,N,re,x,W,D,G,o,d,f,S,U]
       ·rcases step53 k (-1) with YI|YI
        ·linarith only[A,B,C,R,h.b0,h.so,I,N,K,uk,g,G,o,d,f,O,YI]
        ·linarith only[A,B,J,R,I,N,x,g,D,G,o,d,f,U,O,YI]
      ·linarith only[A,B,YE,V,I,N,x,ay,D,G,o,d,f,S,Q,U,s,YA]
      ·linarith only[A,B,V,I,N,x,ay,g,D,G,o,d,f,S,Q,U,s,YA]
      ·linarith only[A,B,YE,V,I,N,x,ay,D,G,o,d,f,S,Q,U,s,YA]
      ·linarith only[A,B,V,I,x,ay,g,D,G,o,d,f,S,Q,U,s,YA,YC]
      ·linarith only[A,B,YE,V,I,x,ay,D,G,o,d,f,S,Q,U,s,YA,YC]
     ·rcases step53 i (0) with U|U
      ·rcases step53 e (0) with O|O
       ·linarith only[A,B,h.b0,h.bi,h.so,I,N,M,x,uk,ya,D,G,o,d,f,S,Q,O]
       ·linarith only[A,B,I,N,K,ue,W,D,G,o,d,f,S,U,O]
      ·rcases step53 k (-1) with O|O
       ·linarith only[A,B,C,R,h.b0,h.so,I,N,K,uk,g,G,o,d,f,U,O]
       ·linarith only[A,B,J,I,N,K,M,ya,g,j,D,G,o,d,f,Q,U,O]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Q|Q
     ·linarith only[A,B,V,I,N,K,un,g,j,kz,D,G,o,d,f,S]
     ·linarith only[A,ya,YF,Q]
   ·linarith only[A,B,V,N,K,un,ue,j,W,kz,D,G,o,d,YJ,f]
  ·have f:-512≤yJ:=by clear * - jet D h;have:=h.cz;omega
   rcases uhz (mix) D (by decide) with ⟨YB,P⟩|⟨YB,P,YD⟩
   ·rcases h.noGPay with S|⟨S,YF⟩|S
    ·linarith only[A,E,C,J,h.b0,h.so,az,hz.hw,D,S]
    ·rcases h.cash67 with Q|⟨Q,n⟩
     ·linarith only[A,S,Q]
     ·linarith only[A,B,F,E,V,C,I,av,ur,yn,ya,W,D,G,P,f,S,n]
    ·rcases h.ucJ with ⟨Q,n⟩|⟨Q,n⟩|⟨Q,n,l,m⟩|⟨Q,n,l,m⟩|⟨Q,n,l,m⟩|⟨Q,n,l,m⟩|⟨Q,n,l,m⟩
     ·linarith only[A,B,F,E,C,R,I,av,g,j,W,D,G,P,f,S,n]
     ·linarith only[A,B,F,C,J,I,M,un,x,g,j,D,G,P,f,S,n]
     ·linarith only[A,B,F,E,C,J,R,I,M,x,W,D,G,P,f,Q,m]
     ·linarith only[A,B,F,YE,C,I,M,un,x,g,j,W,D,G,P,f,m]
     ·linarith only[A,B,F,C,J,R,I,x,g,W,D,G,P,f,Q,l,m]
     ·rcases h.vCases with U|⟨U,s,YA,YC,YM,YL⟩
      ·rcases h.zero67 with O|O|O|⟨O,YH⟩|O|O|O
       ·linarith only[A,Q,O]
       ·linarith only[A,n,O]
       ·linarith only[A,B,F,E,C,R,I,M,x,g,W,D,G,P,f,Q,O]
       ·linarith only[A,B,F,C,J,R,I,M,x,g,W,D,G,P,f,Q,YH]
       ·linarith only[A,B,F,E,C,J,R,I,x,W,D,G,P,f,Q,m,O]
       ·linarith only[A,B,F,E,C,J,R,I,M,x,W,D,G,P,f,Q,O]
       ·linarith only[A,B,F,E,C,J,R,I,M,x,W,D,G,P,f,Q,O]
      ·rcases h.zero67 with O|O|O|⟨O,YH⟩|O|O|O
       ·linarith only[A,Q,O]
       ·linarith only[A,n,O]
       ·linarith only[A,B,F,E,V,I,K,un,j,D,G,P,f,m,U,s,O]
       ·linarith only[A,B,F,E,V,I,K,un,j,D,G,P,f,m,U,s,YH]
       ·linarith only[A,B,F,E,V,I,K,un,j,D,G,P,f,m,U,s,O]
       ·linarith only[A,B,F,E,V,I,K,un,j,D,G,P,f,m,U,s,O]
       ·linarith only[A,B,F,E,V,I,K,un,j,D,G,P,f,m,U,s,O]
     ·rcases h.zero67 with U|U|U|⟨U,s⟩|U|U|U
      ·linarith only[A,Q,U]
      ·linarith only[A,n,U]
      ·linarith only[A,B,F,E,C,I,M,x,g,j,W,D,G,P,f,Q,U]
      ·rcases h.ucM with O|O|O|O|⟨O,YH⟩|O|O|O
       ·linarith only[A,Q,O]
       ·linarith only[A,n,O]
       ·linarith only[A,B,F,R,I,re,un,x,j,W,D,G,P,f,m,s,O]
       ·linarith only[A,B,F,E,C,I,M,x,g,j,W,D,G,P,f,Q,O]
       ·linarith only[A,B,F,C,J,R,I,M,x,g,W,D,G,P,f,Q,YH]
       ·linarith only[A,B,F,E,C,J,R,I,x,W,D,G,P,f,Q,m,O]
       ·linarith only[A,B,F,E,C,J,I,M,un,x,j,W,D,G,P,f,O]
       ·linarith only[A,B,F,E,C,J,I,M,un,x,j,W,D,G,P,f,O]
      ·linarith only[A,B,F,E,C,J,R,I,x,W,D,G,P,f,Q,m,U]
      ·linarith only[A,B,F,E,C,J,I,M,un,x,j,W,D,G,P,f,U]
      ·linarith only[A,B,F,E,C,J,I,M,un,x,j,W,D,G,P,f,U]
   ·linarith only[A,B,F,E,C,J,h.pay.floor,um,rb,j,W,az,D,G,P,YD,f]
  ·have f:-1024≤yJ:=by clear * - jet D h;have:=h.cz;omega
   obtain ⟨YB,P⟩:=ugc (mix) D (by decide)
   rcases h.noGPay with S|⟨S,YF⟩|S
   ·linarith only[A,E,C,J,h.b0,h.so,az,hz.hw,D,S]
   ·linarith only[A,B,F,E,C,R,I,h.pay.floor,av,g,j,W,D,G,P,f,YF]
   ·rcases h.ucJ with ⟨Q,n⟩|⟨Q,n⟩|⟨Q,n,l,m⟩|⟨Q,n,l,m⟩|⟨Q,n,l,m⟩|⟨Q,n,l,m⟩|⟨Q,n,l,m⟩
    ·linarith only[A,B,F,E,C,R,I,av,g,j,W,D,G,P,f,S,n]
    ·linarith only[A,B,F,C,J,I,M,un,x,g,j,D,G,P,f,S,n]
    ·linarith only[A,B,F,E,C,J,R,I,M,x,W,D,G,P,f,Q,m]
    ·linarith only[A,B,F,YE,C,I,M,un,x,g,j,W,D,G,P,f,m]
    ·linarith only[A,B,F,C,J,R,I,x,g,W,D,G,P,f,Q,l,m]
    ·linarith only[A,B,F,V,I,M,un,x,uv,g,j,D,G,P,f,S,m]
    ·linarith only[A,B,F,V,I,M,un,x,uv,g,j,D,G,P,f,S,m]
  ·have f:-1024≤yJ:=by clear * - jet D h;have:=h.cz;omega
   obtain ⟨YB,P⟩:=ugT (mix) D (by decide)
   rcases h.noGPay with S|⟨S,YF⟩|S
   ·linarith only[A,E,C,J,h.b0,h.so,az,hz.hw,D,S]
   ·linarith only[A,B,F,E,C,R,I,h.pay.floor,av,g,j,W,D,G,P,f,YF]
   ·linarith only[A,B,F,E,C,J,R,I,K,av,j,W,D,G,P,f,S]
  ·have f:-1024≤yJ:=by clear * - jet D h;have:=h.cz;omega
   rcases uqo (mix) D (by decide) with ⟨YB,P,YD⟩|⟨YB,P,YD⟩|⟨YB,P⟩
   ·rcases ubS h.q.hp (by decide) (31) with S|S
    ·linarith only[A,C,g,YG,D,S]
    ·linarith only[A,B,F,V,I,N,x,uv,g,kz,YG,G,YB,YD,f,S]
   ·linarith only[A,B,F,V,N,x,uv,uk,g,kz,YG,D,G,P,YD,f]
   ·rcases ubS h.q.hp (by decide) (63) with S|S
    ·linarith only[A,C,g,YG,YB,S]
    ·linarith only[A,B,F,V,I,N,x,uv,uk,g,kz,YG,G,P,f,S]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 R f hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,g,o,uv,j,uk,ur,ue,x,d,ay,U,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have D:=h.q.he.1
  have E:=h.q.hL
  have I:=h.q.hi
  have J:=h.pay.pole.1
  have M:=h.cz
  have V:=h.so
  have W:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside R hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  have S:-1024≤yJ:=by norm_num[urn,eSpec] at jet;exact jet
  rcases cost with ⟨C,F⟩|⟨C,F⟩|⟨C,F,Q⟩|⟨C,F,Q⟩|⟨C,F⟩
  ·rcases ulh (ucN mix hp) C (by decide) with ⟨P,N⟩|⟨P,N,O⟩
   ·rcases hf with K|K
    ·linarith only[A,E,D,I,h.q.hK,M,J,h.pay.floor,j,uk,U,R,f,lf,F,N,S,K]
    ·linarith only[A,E,D,I,W,V,M,B,J,un,j,x,d,U,R,C,F,N,S,K]
   ·rcases hf with K|K
    ·linarith only[A,E,D,I,W,V,M,B,g,o,U,R,f,F,P,O,S,K]
    ·linarith only[A,E,D,I,W,V,M,B,J,un,j,x,d,U,R,C,F,O,S,K]
  ·obtain ⟨P,N,O⟩:=uet (ucN mix hp) C (by decide)
   rcases hf with K|K
   ·linarith only[A,E,D,I,W,V,M,B,g,o,U,R,f,C,F,O,S,K]
   ·rcases h.far1 R more C with l|l
    ·rcases ubS h.q.hp (by decide) (140) with n|n
     ·linarith only[A,E,h.q.hv.1,W,V,M,B,J,j,x,d,U,R,f,C,F,O,S,K,n]
     ·rcases h.cash67 with m|⟨m,YA⟩
      ·rcases step53 k (115) with s|s
       ·linarith only[A,E,h.q.hv.1,W,V,M,B,o,U,R,f,C,F,O,S,n,m,s]
       ·linarith only[A,E,I,M,B,o,j,x,d,U,R,f,C,F,O,S,K,m,s]
      ·linarith only[A,E,D,I,W,V,M,B,j,U,R,f,C,F,O,S,K,n,m]
    ·linarith only[A,E,D,I,W,V,M,B,J,un,j,x,d,U,C,F,O,S,K,l]
  ·rcases umh (ucN mix hp) C (by decide) with ⟨P,N,O⟩|⟨P,N⟩
   ·linarith only[A,D,I,W,V,M,B,o,uv,U,R,f,gr,C,Q,N,O,S]
   ·rcases hf with K|K
    ·linarith only[A,E,D,I,W,V,M,B,g,o,U,R,f,Q,P,N,S,K]
    ·linarith only[A,E,D,I,M,J,h.pay.floor,j,U,R,f,hw,gr,Q,P,N,S,K]
  ·obtain ⟨P,N⟩:=uqh (ucN mix hp) C (by decide)
   linarith only[A,E,D,I,M,h.pay.floor,g,o,j,U,R,f,hw,gr,C,Q,N,S]
  ·obtain ⟨P,N⟩:=uqi (ucN mix hp) C (by decide)
   linarith only[A,E,D,I,M,h.pay.floor,g,o,j,U,R,f,hw,gr,C,F,N,S]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev V U hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,d,s,f,uv,j,l,x,ue,o,m,ay,g,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have C:=h.q.he.1
  have E:=h.pay.pole.1
  have F:=h.q.hi
  have I:=h.q.hc
  have N:=h.cz
  have P:=h.so
  have Q:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  rcases h.step V with J|J
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 J
   simp only[ubq,psiSpec] at eqn2
   specialize eqn3 J
   simp only[urn,eSpec] at eqn3
   obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3
   rcases align75e1 eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,O⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,O⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,O⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,O⟩
   ·rcases nu with K|K
    ·rcases ubS h.q.hp (by decide) (134) with S|S
     ·linarith only[A,I,h.q.hv.1,Q,P,N,B,E,j,o,m,V,U,hs,hL,wx0,wx1,wx3,O,K,S]
     ·linarith only[A,I,C,F,Q,P,N,B,f,j,U,hs,hL,J,wx0,wx1,wx3,O,K,S]
    ·linarith only[A,I,C,F,Q,P,N,B,s,f,V,U,hs,hL,wx0,wx1,wx3,O,K]
   ·rcases nu with K|K
    ·linarith only[A,I,C,F,Q,P,N,B,E,d,j,o,m,V,hs,wx0,wx1,wx3,wx7,O,K]
    ·linarith only[A,I,C,F,Q,P,N,B,s,f,V,U,hs,wx0,wx1,wx3,wx7,O,K]
   ·rcases nu with K|K
    ·linarith only[A,I,C,F,Q,P,N,B,E,d,j,o,m,V,hs,wx0,wx1,wx3,wx7,O,K]
    ·linarith only[A,I,C,F,Q,P,N,B,s,f,V,U,hs,wx0,wx1,wx3,wx7,O,K]
   ·rcases nu with K|K
    ·linarith only[A,I,C,F,Q,P,N,B,E,d,j,x,hs,rv,lmu,J,wx2,wx5,O,K]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with S|S
     ·linarith only[A,I,C,F,h.q.hr,h.q.hs,N,B,E,x,U,hs,J,wx0,wx2,wx5,O]
     ·rcases uca nuq with n|⟨n,YA⟩
      ·linarith only[A,I,C,F,Q,P,N,B,s,f,U,hs,J,wx0,wx2,wx5,O,K,n]
      ·linarith only[A,I,C,F,N,B,h.limit,f,l,m,U,hk,hs,J,wx0,wx2,wx5,O,S]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-768+3*U67≤yT:=by linarith only[y,um67]
   have w71:-512+2*U67≤yW:=by linarith only[y2,ur67]
   have O:=rest3 (by omega)
   norm_num[urn,eSpec] at O
   rcases nu with W|W
   ·linarith only[A,C,F,Q,P,N,B,E,j,o,m,g,U,hs,hL,lmu,J,y71,w71,O,W]
   ·linarith only[A,C,F,Q,P,N,B,E,x,g,U,hs,rv,lmu,J,y71,w71,O,W]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,l,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have C:=h.q.hc
  have E:=h.q.he.1
  have F:=h.pay.pos
  have I:=h.q.hv.1
  have K:=h.q.hL
  have M:=h.cz
  have P:=h.q.hi
  have W:=high.w2
  have f:=h.pay.pole.1
  have m:=h.b0
  have s:=h.so
  have YH:=h.q.hv.2
  have YO:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have g:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with N|⟨N,YI⟩|⟨N,YI⟩|⟨N,YI⟩
  ·specialize one N
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY N
   simp only[Main,ubq,psiSpec] at extra
   specialize jm N
   simp only[Main,urn,eSpec] at jm
   rcases one with ⟨D,O,S,YC⟩|⟨D,O,S⟩|⟨D,O,S⟩|⟨D,O⟩|⟨D,O,S,YC⟩|⟨D,O,S⟩|⟨D,O,S,_⟩|⟨D,O⟩
   ·have j:-1024≤yJ:=by clear * - jm D;omega
    obtain ⟨YG,o,n,YF⟩:=compatibleMain67x0 (extra) D (by decide)
    linarith only[A,I,YH,h.q.ha,m,s,hg,hw,B,D]
   ·have j:0≤yJ:=by clear * - jm D;omega
    obtain ⟨YG,o,n⟩:=compatibleMain67x1 (extra) D (by decide)
    linarith only[A,I,YH,h.q.ha,m,s,hg,hw,B,D]
   ·have j:-512≤yJ:=by clear * - jm D;omega
    obtain ⟨YG,o,n⟩:=uqj (extra) D (by decide)
    linarith only[A,C,I,m,s,M,F,f,av,yn,ya,hg,g,hw,B,D,O,S,n,j]
   ·have j:-512≤yJ:=by clear * - jm D;omega
    obtain ⟨YG,o⟩:=uqk (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (115) with U|U
    ·rcases step53 i (0) with J|J
     ·rcases step53 e (0) with Q|Q
      ·linarith only[A,I,h.q.ha,m,s,hg,B,D,U,J,Q]
      ·linarith only[A,C,K,m,M,F,f,un,av,hg,B,la,D,O,o,j,U,J,Q]
     ·linarith only[A,C,K,I,m,s,M,F,l,av,yn,ya,hg,g,B,D,O,o,j,J]
    ·rcases h.cash67 with J|⟨J,R⟩
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with Q|Q
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with x|x
       ·linarith only[A,C,K,E,P,M,F,l,ay,g,B,N,D,O,o,j,U,J,x]
       ·linarith only[A,C,K,E,P,m,s,M,F,l,g,N,D,O,o,j,U,J]
      ·linarith only[A,C,K,E,P,m,s,M,F,l,ya,hg,g,B,D,O,o,j,J,Q]
     ·rcases h.uCases with Q|⟨Q,YN,YM,YQ,YP⟩
      ·linarith only[A,C,K,E,P,m,s,M,F,g,N,D,O,o,j,U,J,Q]
      ·rcases ubS h.q.hp (by decide) (116) with x|x
       ·linarith only[A,C,K,I,m,s,M,F,uv,hg,g,B,D,O,o,j,J,YM,x]
       ·linarith only[A,C,K,E,P,I,m,s,M,uv,B,N,D,O,o,j,J,R,x]
   ·have j:-1024≤yJ:=by clear * - jm D;omega
    obtain ⟨YG,o,n,YF⟩:=uql (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (102) with U|U
    ·rcases step53 i (0) with J|J
     ·linarith only[A,C,I,m,M,F,f,un,av,hg,B,la,D,O,YC,YF,j,U,J]
     ·linarith only[A,C,I,m,s,M,F,l,av,yn,ya,hg,g,B,D,O,YC,YF,j,J]
    ·rcases h.cash67 with J|⟨J,R⟩
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Q|Q
      ·linarith only[A,C,E,P,M,F,l,ay,g,B,N,D,O,YC,YF,j,U,J,Q]
      ·linarith only[A,C,E,P,m,s,M,F,l,ya,hg,g,B,D,O,YC,YF,j,J,Q]
     ·rcases h.uCases with Q|⟨Q,YN,YM,YQ,YP⟩
      ·linarith only[A,C,E,P,m,s,M,F,g,N,D,O,YC,YF,j,U,J,Q]
      ·linarith only[A,C,E,P,I,m,s,M,F,uv,hg,B,D,O,YC,YF,j,J,YM]
   ·have j:0≤yJ:=by clear * - jm D;omega
    obtain ⟨YG,o,n⟩:=uqm (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (89) with U|U
    ·linarith only[A,C,K,I,m,s,M,F,f,av,yn,ya,hg,g,B,D,S,n,j,U]
    ·rcases h.ueM high with ⟨J,R⟩|J|⟨J,R,d,V⟩|⟨J,R,d,V⟩
     ·rcases h.uCases with Q|⟨Q,YN,YM,YQ,YP⟩
      ·linarith only[A,C,K,E,P,m,s,M,F,g,N,D,S,n,j,U,J,Q]
      ·linarith only[A,C,K,E,P,I,m,s,M,F,uv,hg,B,D,S,n,j,J,YM]
     ·rcases h.cash67 with Q|⟨Q,YN⟩
      ·linarith only[A,C,K,E,P,M,F,l,g,B,N,D,S,n,j,U,J,Q]
      ·rcases h.uCases with x|⟨x,YJ,YL,YK,YR⟩
       ·linarith only[A,C,K,E,P,M,F,g,B,N,D,S,n,j,U,J,Q,x]
       ·linarith only[A,J,YL]
     ·rcases ubS h.q.hp (by decide) (90) with Q|Q
      ·rcases h.vCases with x|⟨x,YJ,YL,YK,YR,YU⟩
       ·linarith only[A,C,K,I,m,s,M,F,l,hg,g,B,D,S,n,j,J,R,Q]
       ·linarith only[A,R,YJ]
      ·linarith only[A,C,K,E,P,m,s,M,F,l,g,N,D,S,n,j,J,Q]
     ·linarith only[A,C,K,YO,I,YH,m,s,M,h.pay.floor,l,hg,B,D,S,n,j,J,d]
   ·have j:-512≤yJ:=by clear * - jm D;omega
    obtain ⟨YG,o,n,_⟩:=uiO (extra) D (by decide)
    rcases h.vCases with U|⟨U,YA,YW,YV,YT,YS⟩
    ·rcases h.ubv high with ⟨J,R⟩|⟨J,R,d,V⟩|⟨J,R,d,V⟩|⟨J,R,d,V,YE⟩|⟨J,R,d,V,YE⟩
     ·rcases h.cash67 with Q|⟨Q,YN⟩
      ·linarith only[A,J,Q]
      ·linarith only[A,C,E,P,M,av,B,W,lm,N,D,O,S,n,j,U,J,YN]
     ·rcases ubS h.q.hp (by decide) (85) with Q|Q
      ·rcases step53 i (0) with x|x
       ·linarith only[A,C,I,M,l,yn,ya,hg,B,D,O,S,n,j,J,d,V,Q,x]
       ·rcases ubS h.q.hp (by decide) (84) with YD|YD
        ·linarith only[A,YO,I,YH,h.q.ha,hg,lm,YD]
        ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YB|YB
         ·linarith only[A,C,I,M,l,ay,g,B,N,D,O,S,n,j,J,V,x,YD,YB]
         ·linarith only[A,YO,ya,hg,B,R,Q,YB]
      ·rcases h.ueM high with ⟨x,YJ⟩|x|⟨x,YJ,YL,YK⟩|⟨x,YJ,YL,YK⟩
       ·linarith only[A,J,x]
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YD|YD
        ·rcases step53 p (839) with YB|YB
         ·linarith only[A,C,I,M,l,g,B,N,D,O,S,n,j,J,V,Q,x,YB]
         ·linarith only[A,C,E,P,M,l,B,N,D,O,S,n,j,U,J,Q,x,YB]
        ·linarith only[A,ya,x,YD]
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with YD|YD
        ·linarith only[A,ay,YJ,YD]
        ·rcases step53 p (829) with YB|YB
         ·linarith only[A,C,M,l,g,B,N,D,O,S,n,j,U,J,R,Q,YK,YB]
         ·linarith only[A,C,E,P,M,l,ya,B,N,D,O,S,n,j,U,J,R,YD,YB]
       ·linarith only[A,C,P,M,l,B,N,D,O,S,n,j,U,J,R,Q,YL,YK]
     ·linarith only[A,C,P,M,l,yn,ya,B,lm,N,D,O,S,n,j,U,J,R,V]
     ·linarith only[A,C,E,I,M,l,g,B,lm,N,D,O,S,n,j,J,R,V]
     ·rcases ubS h.q.hp (by decide) (85) with Q|Q
      ·linarith only[A,I,YH,hg,g,B,lm,R,Q]
      ·linarith only[A,C,E,I,M,l,g,B,lm,N,D,O,S,n,j,J,V,Q]
    ·rcases h.ubv high with ⟨J,R⟩|⟨J,R,d,V⟩|⟨J,R,d,V⟩|⟨J,R,d,V,YE⟩|⟨J,R,d,V,YE⟩
     ·linarith only[A,YT,J]
     ·linarith only[A,C,P,M,f,g,B,W,N,D,O,S,n,j,U,YA,YS,V]
     ·linarith only[A,YO,P,W,U,YA,d]
     ·linarith only[A,g,W,U,YA,R]
     ·linarith only[A,g,W,U,YA,R]
   ·have j:-1024≤yJ:=by clear * - jm D;omega
    obtain ⟨YG,o⟩:=ued (extra) D (by decide)
    rcases se N D with ⟨U,YA⟩|U
    ·simp only at YA
     rcases h.ubv high with ⟨J,R⟩|⟨J,R,d,V⟩|⟨J,R,d,V⟩|⟨J,R,d,V,YE⟩|⟨J,R,d,V,YE⟩
     ·linarith only[A,C,K,E,M,h.pay.floor,un,av,g,B,W,lm,N,D,o,YA,j,R]
     ·rcases ubS h.q.hp (by decide) (85) with Q|Q
      ·linarith only[A,C,K,I,M,l,yn,ya,g,B,W,N,D,o,YA,j,J,V,Q]
      ·linarith only[A,C,K,E,P,M,l,g,B,N,D,o,YA,j,J,R,V,Q]
     ·linarith only[A,C,K,P,M,l,g,W,high.w5,lm,N,D,o,YA,j,J,R,V]
     ·linarith only[A,C,K,E,I,M,l,g,B,lm,N,D,o,YA,j,J,R,V]
     ·linarith only[A,C,K,E,I,M,l,g,B,lm,N,D,o,YA,j,J,R,V]
    ·rcases h.ubv high with ⟨J,R⟩|⟨J,R,d,V⟩|⟨J,R,d,V⟩|⟨J,R,d,V,YE⟩|⟨J,R,d,V,YE⟩
     ·linarith only[A,C,K,E,M,h.pay.floor,av,yn,ya,g,B,W,lm,N,O,o,U,j,R]
     ·linarith only[A,C,K,E,I,M,l,g,B,W,N,O,o,U,j,J,R,V]
     ·linarith only[A,C,K,P,M,l,g,W,high.w5,lm,N,O,o,U,j,J,R,V]
     ·linarith only[A,C,K,E,I,M,l,g,B,lm,N,O,o,U,j,J,R,V]
     ·linarith only[A,C,K,E,I,M,l,g,B,lm,N,O,o,U,j,J,R,V]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have j:=jr (by omega)
   norm_num[urn,eSpec] at j
   linarith only[A,K,E,P,m,s,M,F,f,un,av,B,W,lm,N,YI,y,y2,j]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have j:=jr (by omega)
   norm_num[urn,eSpec] at j
   linarith only[A,K,E,P,m,s,M,F,f,un,av,cm,B,W,lm,N,y,y2,j]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have j:=jr (by omega)
   norm_num[urn,eSpec] at j
   linarith only[A,K,E,P,m,s,M,F,f,un,av,B,W,lm,N,YI,y,y2,j]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6093 (z:Site74) (J:ℚ) (b:J+1024≤2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 256 d C E → 0≤d.total 256 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F6093 z:=by
 have h:=pay ⟨14996983,14996983,-26524692,3464715,14736317,-18200892,-2913625,0,4000000010,44089113,465849,3096761,-8080575,921999,750899,0,408268⟩ (67836) (248914) ⟨by decide,by decide,by decide,jet76eb297k33⟩
 dsimp only [F6093,holds,coords,R6093,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (995656:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76eb355k86:JRulesB72 .e .psi 512 ⟨2560244687,2536922406,-2462623529,515791798,1484208317,-1999999975,-376204979,0,77711350,4000000010,36363637,554001638,-812336827,5858268,78360124,0,45519118⟩ 517190 21530307:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,x,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hc
  have D:=h.q.hi
  have E:=h.q.hL
  have G:=h.q.hv.1
  have I:=h.q.he.2
  have J:=h.bi
  have K:=h.cz
  have N:=h.limit
  have O:=h.q.he.1
  have Q:=h.pay.pos
  have f:=h.q.hv.2
  have n:=h.q.hr
  have o:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,m,U,kz,YD,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  simp only[Zero,urn,eSpec] at jet
  rcases cost with ⟨C,F,YL,s⟩|⟨C,F⟩|⟨C,F⟩|⟨C,F⟩|⟨C,F⟩
  ·have j:0≤yJ:=by clear * - jet C h;have:=h.cz;omega
   rcases uqn (mix) C (by decide) with ⟨YB,P,g,YA⟩|⟨YB,P,g,YA,YF⟩
   ·rcases h.vCases with V|⟨V,YC,YP,YO,YN,YM⟩
    ·rcases h.ucJ with ⟨M,R⟩|⟨M,R⟩|⟨M,R,W,S⟩|⟨M,R,W,S⟩|⟨M,R,W,S⟩|⟨M,R,W,S⟩|⟨M,R,W,S⟩
     ·linarith only[A,B,D,G,h.q.hs,J,K,Q,un,m,U,C,F,s,YA,j,M]
     ·rcases ubS h.q.hp (by decide) (0) with d|d
      ·linarith only[A,B,D,h.q.hs,J,K,Q,re,x,U,C,F,s,YA,j,V,M]
      ·linarith only[A,B,D,J,h.so,K,Q,x,U,C,F,s,YA,j,V,M,d]
     ·linarith only[A,B,I,D,J,K,Q,x,U,C,F,s,YA,j,V,M,R,W]
     ·linarith only[A,B,I,D,J,K,Q,x,U,C,F,s,YA,j,V,M,R,W]
     ·linarith only[A,B,I,D,J,K,Q,x,U,C,F,s,YA,j,V,M,R,W]
     ·rcases ubS h.q.hp (by decide) (0) with d|d
      ·linarith only[A,I,C,R,W,d]
      ·linarith only[A,B,I,D,h.b0,h.so,K,Q,x,C,F,s,YA,j,V,M,d]
     ·linarith only[A,B,I,D,G,J,K,x,U,C,F,s,YA,j,M,R,W,S]
    ·linarith only[A,B,D,J,K,Q,o,un,ez,m,kz,C,F,s,YA,j,V]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with V|V
    ·linarith only[A,B,D,G,h.q.hs,J,Q,o,re,m,U,C,F,s,YA,YF,j]
    ·linarith only[A,B,D,G,J,Q,o,N,un,ya,m,U,C,F,s,YA,YF,j,V]
  ·have j:-1024≤yJ:=by clear * - jet C h;have:=h.cz;omega
   rcases uhz (mix) C (by decide) with ⟨YB,P⟩|⟨YB,P,g⟩
   ·rcases h.noGPay with V|⟨V,YC⟩|V
    ·linarith only[A,O,G,f,h.b0,h.so,az,hz.hw,C,V]
    ·linarith only[A,B,E,O,G,f,n,J,K,h.pay.floor,av,m,U,C,F,P,j,YC]
    ·rcases h.ucJ with ⟨M,R⟩|⟨M,R⟩|⟨M,R,W,S⟩|⟨M,R,W,S⟩|⟨M,R,W,S⟩|⟨M,R,W,S⟩|⟨M,R,W,S⟩
     ·linarith only[A,B,E,O,G,f,n,J,K,av,m,U,C,F,P,j,V,R]
     ·linarith only[A,B,E,I,D,J,K,N,un,x,ez,m,C,F,P,j,V,R]
     ·rcases h.vCases with d|⟨d,YE,YK,YJ,YI,YH⟩
      ·linarith only[A,B,E,O,D,G,n,J,K,N,x,U,C,F,P,j,M,S]
      ·linarith only[A,B,E,O,D,J,K,o,un,m,C,F,P,j,W,S,d,YE]
     ·linarith only[A,B,E,I,D,G,J,K,N,un,x,m,U,C,F,P,j,S]
     ·linarith only[A,B,E,D,G,n,J,K,re,x,U,C,F,P,j,M,W,S]
     ·rcases h.vCases with d|⟨d,YE,YK,YJ,YI,YH⟩
      ·rcases h.zero67 with l|l|l|⟨l,YG⟩|l|l|l
       ·linarith only[A,M,l]
       ·linarith only[A,R,l]
       ·linarith only[A,B,E,O,D,G,n,J,K,N,x,U,C,F,P,j,M,l]
       ·linarith only[A,B,E,D,J,K,N,re,x,U,hz.hw,C,F,P,j,M,d,YG]
       ·linarith only[A,B,E,D,J,K,re,x,U,hz.hw,C,F,P,j,M,S,d,l]
       ·linarith only[A,B,E,D,J,K,N,re,x,U,hz.hw,C,F,P,j,M,d,l]
       ·linarith only[A,B,E,D,J,K,N,re,x,U,hz.hw,C,F,P,j,M,d,l]
      ·linarith only[A,B,E,O,D,J,K,o,un,m,C,F,P,j,V,S,d,YE]
     ·linarith only[A,B,E,I,D,J,K,N,un,x,ez,m,U,C,F,P,j,S]
   ·rcases h.noGPay with V|⟨V,YC⟩|V
    ·linarith only[A,O,G,f,h.b0,h.so,az,hz.hw,C,V]
    ·linarith only[A,B,E,O,G,f,n,J,h.pay.floor,av,m,U,C,F,P,g,j,YC]
    ·rcases h.ucJ with ⟨M,R⟩|⟨M,R⟩|⟨M,R,W,S⟩|⟨M,R,W,S⟩|⟨M,R,W,S⟩|⟨M,R,W,S⟩|⟨M,R,W,S⟩
     ·linarith only[A,B,E,O,G,f,n,J,av,m,U,C,F,P,g,j,V,R]
     ·linarith only[A,B,E,I,D,J,N,un,x,ez,m,C,F,P,g,j,V,R]
     ·linarith only[A,B,E,O,D,G,n,J,N,x,U,C,F,P,g,j,M,S]
     ·linarith only[A,B,E,I,D,G,J,N,un,x,m,U,C,F,P,g,j,S]
     ·linarith only[A,B,E,D,G,n,J,re,x,U,C,F,P,g,j,M,W,S]
     ·linarith only[A,B,E,I,D,J,N,un,x,ez,m,C,F,P,g,j,V,S]
     ·linarith only[A,B,E,I,D,J,N,un,x,ez,m,U,C,F,P,g,j,S]
  ·have j:-2048≤yJ:=by clear * - jet C h;have:=h.cz;omega
   obtain ⟨YB,P⟩:=ugc (mix) C (by decide)
   rcases h.noGPay with V|⟨V,YC⟩|V
   ·linarith only[A,O,G,f,h.b0,h.so,az,hz.hw,C,V]
   ·linarith only[A,B,E,O,G,f,n,J,K,h.pay.floor,av,m,U,C,F,P,j,YC]
   ·rcases h.ucJ with ⟨M,R⟩|⟨M,R⟩|⟨M,R,W,S⟩|⟨M,R,W,S⟩|⟨M,R,W,S⟩|⟨M,R,W,S⟩|⟨M,R,W,S⟩
    ·linarith only[A,B,E,O,G,f,n,J,K,av,m,U,C,F,P,j,V,R]
    ·linarith only[A,B,E,I,D,J,K,N,un,x,ez,m,C,F,P,j,V,R]
    ·linarith only[A,B,E,O,D,G,n,J,K,N,x,U,C,F,P,j,M,S]
    ·linarith only[A,B,E,I,D,G,J,K,N,un,x,m,U,C,F,P,j,S]
    ·linarith only[A,B,E,D,G,n,J,K,re,x,U,C,F,P,j,M,W,S]
    ·linarith only[A,B,E,I,D,J,K,N,un,x,ez,m,C,F,P,j,V,S]
    ·linarith only[A,B,E,I,D,J,K,N,un,x,ez,m,U,C,F,P,j,S]
  ·have j:-2048≤yJ:=by clear * - jet C h;have:=h.cz;omega
   obtain ⟨YB,P⟩:=ugT (mix) C (by decide)
   linarith only[A,B,E,O,G,f,J,K,o,x,rb,m,U,C,F,P,j]
  ·have j:-2048≤yJ:=by clear * - jet C h;have:=h.cz;omega
   rcases uqo (mix) C (by decide) with ⟨YB,P,g⟩|⟨YB,P,g⟩|⟨YB,P⟩
   ·linarith only[A,B,E,I,D,J,K,Q,x,uk,ez,kz,YD,C,F,g,j]
   ·linarith only[A,B,E,I,D,J,Q,x,uk,ez,kz,YD,C,F,P,g,j]
   ·linarith only[A,B,E,I,D,J,K,Q,x,uk,ez,kz,YD,F,YB,P,j]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 W f hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,d,n,uv,j,l,ur,ue,s,x,ay,V,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have D:=h.q.hi
  have F:=h.q.hL
  have I:=h.pay.pos
  have J:=h.q.he.1
  have N:=h.cz
  have Q:=h.q.hv.2
  have m:=h.q.hv.1
  have o:=h.b0
  have g:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside W hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  have U:-2048≤yJ:=by norm_num[urn,eSpec] at jet;exact jet
  rcases cost with ⟨C,E⟩|⟨C,E⟩|⟨C,E,R⟩|⟨C,E,R⟩|⟨C,E⟩
  ·rcases ulh (ucN mix hp) C (by decide) with ⟨P,M⟩|⟨P,M,O⟩
   ·rcases hf with K|K
    ·rcases ubV hb0 (by decide) (-49) with S|S
     ·linarith only[A,F,D,Q,h.q.hK,h.bi,N,B,l,V,W,f,lf,E,M,U,K,S]
     ·linarith only[A,F,D,Q,h.bi,N,B,h.pay.floor,un,j,l,V,W,f,E,M,U,K,S]
    ·linarith only[A,F,J,D,m,o,g,N,I,B,j,s,x,V,W,C,E,M,U,K]
   ·rcases hf with K|K
    ·linarith only[A,F,J,D,o,g,N,I,d,n,V,W,f,E,P,O,U,K]
    ·linarith only[A,F,J,D,m,o,g,N,I,B,j,s,x,V,W,C,E,O,U,K]
  ·obtain ⟨P,M,O⟩:=uet (ucN mix hp) C (by decide)
   rcases hf with K|K
   ·linarith only[A,F,J,D,o,g,N,I,d,n,V,W,f,C,E,O,U,K]
   ·rcases h.far1 W more C with S|S
    ·linarith only[A,F,J,D,m,o,g,N,I,B,j,s,x,V,W,C,E,O,U,K]
    ·linarith only[A,F,J,D,m,o,g,N,I,B,j,s,x,V,C,E,O,U,K,S]
  ·rcases umh (ucN mix hp) C (by decide) with ⟨P,M,O⟩|⟨P,M⟩
   ·linarith only[A,J,D,o,N,I,d,n,V,W,f,ef,gr,C,R,M,O,U]
   ·linarith only[A,F,D,Q,h.bi,N,B,h.pay.floor,n,j,V,f,hw,gr,her,R,P,M,U]
  ·obtain ⟨P,M⟩:=uqh (ucN mix hp) C (by decide)
   linarith only[A,F,D,Q,h.bi,N,B,h.pay.floor,n,j,V,f,hw,gr,her,C,R,M,U]
  ·obtain ⟨P,M⟩:=uqi (ucN mix hp) C (by decide)
   linarith only[A,F,D,Q,h.bi,N,B,h.pay.floor,n,j,V,f,hw,gr,her,C,E,M,U]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev U n hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,m,V,g,W,o,x,ue,f,j,ay,s,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have C:=h.q.he.1
  have E:=h.pay.pole.1
  have I:=h.q.hi
  have K:=h.q.hc
  have N:=h.cz
  have O:=h.bi
  have S:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  obtain ⟨D,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jet
  rcases h.step U with J|J
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 J
   simp only[ubq,psiSpec] at eqn2
   specialize eqn3 J
   simp only[urn,eSpec] at eqn3
   obtain ⟨U75,nu,lmu,xmu,nuq,lo,ud⟩:=uq7 nu lmu xmu nuq nu3 lmu3 xmu3 nuq3
   rcases align75e1 eqn (lo.trans um67) eqn2 (lo.trans ur67) eqn3 ud (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩,P⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,P⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩,P⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩,P⟩
   ·rcases nu with F|F
    ·linarith only[A,K,C,I,S,O,N,B,E,W,f,j,U,hk,hs,hL,wx0,wx1,wx3,P,F]
    ·linarith only[A,K,C,I,O,N,B,m,V,U,n,hk,hs,hL,wx0,wx1,wx3,P,F]
   ·rcases nu with F|F
    ·linarith only[A,K,C,I,S,O,N,B,E,W,f,j,U,hk,hs,wx0,wx1,wx3,wx7,P,F]
    ·linarith only[A,K,C,I,O,N,B,m,V,U,n,hk,hs,wx0,wx1,wx3,wx7,P,F]
   ·rcases nu with F|F
    ·linarith only[A,K,C,I,S,O,N,B,E,W,f,j,U,hk,hs,wx0,wx1,wx3,wx7,P,F]
    ·linarith only[A,K,C,I,O,N,B,m,V,U,n,hk,hs,wx0,wx1,wx3,wx7,P,F]
   ·rcases nu with F|F
    ·linarith only[A,K,C,I,h.q.hs,O,N,B,E,W,o,x,hs,rv,lmu,J,wx2,wx5,P,F]
    ·linarith only[A,K,C,I,O,N,B,E,V,o,x,hs,rv,J,wx0,wx2,wx5,P]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-1536+3*U67≤yT:=by linarith only[y,um67]
   have w71:-1024+2*U67≤yW:=by linarith only[y2,ur67]
   have P:=rest3 (by omega)
   norm_num[urn,eSpec] at P
   rcases nu with Q|Q
   ·linarith only[A,C,I,S,O,N,B,E,W,f,j,s,hk,hs,hL,lmu,J,y71,w71,P,Q]
   ·rcases uca nuq with F|⟨F,d⟩
    ·linarith only[A,C,I,O,N,B,m,V,s,n,hk,hs,lmu,J,y71,w71,P,Q,F]
    ·linarith only[A,C,I,O,N,B,E,V,o,s,hk,hs,rv,J,y71,w71,P,Q,F]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,x,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have C:=h.q.he.1
  have E:=h.pay.pos
  have F:=h.q.hv.1
  have J:=h.q.hc
  have K:=h.q.hi
  have M:=h.q.hL
  have N:=h.cz
  have Q:=h.pay.pole.1
  have R:=high.w2
  have W:=h.bi
  have f:=h.b0
  have YC:=h.so
  have YG:=h.q.he.2
  have YM:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have l:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with I|⟨I,g⟩|⟨I,g⟩|⟨I,g⟩
  ·specialize one I
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY I
   simp only[Main,ubq,psiSpec] at extra
   specialize jm I
   simp only[Main,urn,eSpec] at jm
   rcases one with ⟨D,P,V,YH⟩|⟨D,P,V⟩|⟨D,P,V⟩|⟨D,P⟩|⟨D,P,V,YH⟩|⟨D,P,V⟩|⟨D,P,V,_⟩|⟨D,P⟩
   ·have U:-2048≤yJ:=by clear * - jm D;omega
    obtain ⟨YB,j,s,YI⟩:=compatibleMain67x0 (extra) D (by decide)
    linarith only[A,F,h.q.hv.2,YM,f,YC,hg,hw,B,D]
   ·have U:0≤yJ:=by clear * - jm D;omega
    obtain ⟨YB,j,s⟩:=compatibleMain67x1 (extra) D (by decide)
    linarith only[A,F,h.q.hv.2,YM,f,YC,hg,hw,B,D]
   ·have U:-1024≤yJ:=by clear * - jm D;omega
    obtain ⟨YB,j,s⟩:=uqj (extra) D (by decide)
    linarith only[A,J,F,f,YC,N,E,x,av,hg,l,hw,B,la,D,P,V,s,U]
   ·have U:-1024≤yJ:=by clear * - jm D;omega
    obtain ⟨YB,j⟩:=uqk (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (230) with S|S
    ·rcases step53 i (0) with O|O
     ·linarith only[A,J,M,F,f,N,E,Q,av,yn,ya,hg,B,la,D,P,j,U,S,O]
     ·linarith only[A,J,M,F,f,YC,N,E,x,av,yn,ya,hg,l,B,D,P,j,U,O]
    ·linarith only[A,J,M,C,K,f,YC,N,E,x,av,l,B,I,D,P,j,U,S]
   ·have U:-2048≤yJ:=by clear * - jm D;omega
    obtain ⟨YB,j,s,YI⟩:=uql (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (204) with S|S
    ·linarith only[A,J,F,f,N,E,Q,un,av,hg,l,B,la,D,P,YH,YI,U,S]
    ·rcases step53 k (307) with O|O
     ·linarith only[A,J,F,f,YC,N,E,x,av,l,B,I,D,P,YH,YI,U,S,O]
     ·linarith only[A,J,C,K,W,N,E,Q,un,av,hg,l,B,D,P,YH,YI,U,O]
   ·have U:0≤yJ:=by clear * - jm D;omega
    obtain ⟨YB,j,s⟩:=uqm (extra) D (by decide)
    rcases ubS h.q.hp (by decide) (179) with S|S
    ·rcases step53 e (0) with O|O
     ·linarith only[A,F,YM,f,YC,hg,l,B,D,S,O]
     ·rcases h.vCases with YA|⟨YA,YQ,YV,YP,YU,YT⟩
      ·rcases ubS h.q.hp (by decide) (178) with YN|YN
       ·linarith only[A,YG,F,h.q.hv.2,YM,f,YC,hg,B,D,YN]
       ·linarith only[A,J,M,K,f,N,E,x,av,hg,B,la,D,V,s,U,O,YA,YN]
      ·linarith only[A,YG,hg,B,D,S,YQ,YP]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with O|O
     ·linarith only[A,J,M,C,K,W,N,E,x,av,ay,l,B,I,D,V,s,U,S,O]
     ·rcases step53 k (333) with YA|YA
      ·linarith only[A,J,M,F,f,YC,N,E,um,x,l,I,D,V,s,U,S,YA]
      ·linarith only[A,J,M,K,W,N,E,x,av,ya,l,B,I,D,V,s,U,S,O,YA]
   ·have U:-1024≤yJ:=by clear * - jm D;omega
    obtain ⟨YB,j,s,_⟩:=uiO (extra) D (by decide)
    rcases h.ubv high with ⟨S,o⟩|⟨S,o,YL,YF⟩|⟨S,o,YL,YF⟩|⟨S,o,YL,YF,YR⟩|⟨S,o,YL,YF,YR⟩
    ·linarith only[A,J,C,K,W,N,h.pay.floor,av,l,B,R,lm,I,D,P,V,s,U,o]
    ·rcases ubS h.q.hp (by decide) (170) with O|O
     ·linarith only[A,J,F,W,N,x,yn,ya,l,R,lm,I,D,P,V,s,U,S,YF,O]
     ·rcases step53 p (1679) with YA|YA
      ·linarith only[A,J,K,W,N,x,l,B,I,D,P,V,s,U,S,o,YF,O,YA]
      ·linarith only[A,J,C,K,W,N,x,l,B,I,D,P,V,s,U,S,o,O,YA]
    ·rcases h.vCases with O|⟨O,n,YE,d,YK,YW⟩
     ·rcases ubS h.q.hp (by decide) (170) with YA|YA
      ·linarith only[A,YG,YM,hg,lm,o,O,YA]
      ·linarith only[A,J,K,W,N,x,B,lm,I,D,P,V,s,U,S,o,YF,O,YA]
     ·linarith only[A,YG,K,R,YL,O,n]
    ·linarith only[A,J,C,F,W,N,x,l,B,lm,I,D,P,V,s,U,S,o,YF]
    ·linarith only[A,J,C,F,W,N,x,l,B,lm,I,D,P,V,s,U,S,o,YF]
   ·have U:-2048≤yJ:=by clear * - jm D;omega
    obtain ⟨YB,j⟩:=ued (extra) D (by decide)
    rcases se I D with ⟨S,o⟩|S
    ·simp only at o
     rcases h.ubv high with ⟨O,n⟩|⟨O,n,YE,d⟩|⟨O,n,YE,d⟩|⟨O,n,YE,d,YK⟩|⟨O,n,YE,d,YK⟩
     ·linarith only[A,J,M,C,K,W,N,h.pay.floor,av,l,B,R,lm,I,D,j,o,U,n]
     ·linarith only[A,J,M,C,K,F,W,N,x,B,R,I,D,j,o,U,O,n,d]
     ·linarith only[A,J,M,K,W,N,x,l,R,high.w5,lm,I,D,j,o,U,O,n,d]
     ·linarith only[A,J,M,C,F,W,N,x,l,B,lm,I,D,j,o,U,O,n,d]
     ·linarith only[A,J,M,C,F,W,N,x,l,B,lm,I,D,j,o,U,O,n,d]
    ·rcases h.ubv high with ⟨O,n⟩|⟨O,n,YE,d⟩|⟨O,n,YE,d⟩|⟨O,n,YE,d,YK⟩|⟨O,n,YE,d,YK⟩
     ·linarith only[A,J,M,C,K,W,N,h.pay.floor,av,l,B,R,lm,I,P,j,S,U,n]
     ·linarith only[A,J,M,C,K,F,W,N,x,B,R,I,P,j,S,U,O,n,d]
     ·linarith only[A,J,M,K,W,N,x,l,R,high.w5,lm,I,P,j,S,U,O,n,d]
     ·linarith only[A,J,M,C,F,W,N,x,l,B,lm,I,P,j,S,U,O,n,d]
     ·linarith only[A,J,M,C,F,W,N,x,l,B,lm,I,P,j,S,U,O,n,d]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have U:=jr (by omega)
   norm_num[urn,eSpec] at U
   rcases hb2 I with m|⟨m,YD⟩|m
   ·linarith only[A,M,C,K,F,f,N,E,Q,x,av,B,la,I,g,y,y2,U,m]
   ·linarith only[A,C,K,F,f,N,E,Q,x,av,B,la,I,g,y,y2,U,m,YD]
   ·linarith only[A,M,C,W,N,Q,h.pay.floor,x,av,l,B,R,lm,I,g,y,y2,U,m]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have U:=jr (by omega)
   norm_num[urn,eSpec] at U
   rcases hb3 I with m|⟨m,YD,YJ⟩|m
   ·linarith only[A,M,C,K,F,f,N,E,Q,x,av,cm,B,la,I,y,y2,U,m]
   ·linarith only[A,C,K,N,E,Q,x,av,cm,B,R,lm,la,I,y,y2,U,m,YD]
   ·linarith only[A,M,C,W,N,Q,h.pay.floor,x,av,cm,l,B,R,lm,I,y,y2,U,m]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   have U:=jr (by omega)
   norm_num[urn,eSpec] at U
   rcases h.ubv high with ⟨m,YD⟩|⟨m,YD,YJ,YO⟩|⟨m,YD,YJ,YO⟩|⟨m,YD,YJ,YO,YS⟩|⟨m,YD,YJ,YO,YS⟩
   ·linarith only[A,M,C,K,f,YC,N,E,av,B,R,lm,la,I,g,y,y2,U,m]
   ·linarith only[A,M,C,K,F,f,YC,N,E,x,yn,ya,B,R,I,g,y,y2,U,m]
   ·rcases h.vCases with YB|⟨YB,j,s,YI,Yj,Yf⟩
    ·linarith only[A,M,K,f,N,E,x,yn,ya,B,lm,la,I,g,y,y2,U,m,YD,YB]
    ·linarith only[A,YG,K,R,YJ,YB,j]
   ·linarith only[A,M,C,K,f,YC,N,E,x,l,B,lm,I,g,y,y2,U,m,YD]
   ·rcases ubV hb0 (by decide) (26) with YB|YB
    ·linarith only[A,M,C,K,f,YC,N,E,x,l,B,lm,I,g,y,y2,U,m,YD]
    ·linarith only[A,M,C,K,f,YC,N,E,x,cm,l,B,lm,y,y2,U,m,YD,YB]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6112 (z:Site74) (J:ℚ) (b:J+2048≤2*(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .e .psi 512 d C E → 0≤d.total 512 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F6112 z:=by
 have h:=pay ⟨2560244687,2536922406,-2462623529,515791798,1484208317,-1999999975,-376204979,0,77711350,4000000010,36363637,554001638,-812336827,5858268,78360124,0,45519118⟩ (517190) (21530307) ⟨by decide,by decide,by decide,jet76eb355k86⟩
 dsimp only [F6112,holds,coords,R6112,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/4*h + (86121228:ℚ)/4*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xa157k0:Rules53 .f 512 ⟨3766206,3766206,-2772779,-82661,2067258,-1984458,-82708,0,4000000010,6688372,128478,863668,-1168855,4000000002,75382,131040,15810⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,x,um,m,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have C:=h.pay.pos
  have D:=h.q.hv.1
  have F:=h.cz
  have G:=h.q.hX
  have I:=h.q.hL
  have K:=h.q.hi
  have M:=h.q.he.1
  have s:=h.q.he.2
  have d:=h.limit
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨n,f,W,kz,g,l,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  rcases cost with ⟨E,B,R,Q⟩|⟨E,B⟩|⟨tn71,B⟩
  ·rcases h.noGPay with J|⟨J,V⟩|J
   ·rcases step53 e (0) with O|O
    ·linarith only[A,K,F,C,h.pay.pole.1,x,ur,f,W,E,B,R,Q,O]
    ·linarith only[A,K,D,F,C,h.pay.pole.1,x,f,W,E,B,R,Q,O]
   ·linarith only[A,K,F,C,x,ur,ue,f,W,E,B,R,Q,J]
   ·rcases h.cash67 with O|⟨O,YA⟩
    ·rcases h.ucJ with ⟨U,N⟩|⟨U,N⟩|⟨U,N,S,P⟩|⟨U,N,S,P⟩|⟨U,N,S,P⟩|⟨U,N,S,P⟩|⟨U,N,S,P⟩
     ·linarith only[O,U]
     ·linarith only[A,K,D,h.q.hr,F,C,x,m,f,W,E,B,R,Q]
     ·linarith only[A,K,F,C,x,m,n,f,W,E,B,R,Q,N,S]
     ·linarith only[A,K,F,C,x,m,n,f,W,E,B,R,Q,N,S]
     ·linarith only[A,K,F,C,x,m,n,f,W,E,B,R,Q,N,S]
     ·linarith only[A,s,D,F,m,n,W,E,B,R,Q,O,N,S,P]
     ·linarith only[A,D,F,C,m,n,W,E,B,R,Q,O,N,S,P]
    ·linarith only[A,M,K,F,C,x,ue,f,W,E,B,R,Q,O]
  ·rcases h.cash67 with J|⟨J,V⟩
   ·rcases h.noGPay with O|⟨O,YA⟩|O
    ·linarith only[M,D,h.q.hv.2,h.b0,h.so,l,hz.hw,E,O]
    ·linarith only[J,O]
    ·rcases h.ucJ with ⟨U,N⟩|⟨U,N⟩|⟨U,N,S,P⟩|⟨U,N,S,P⟩|⟨U,N,S,P⟩|⟨U,N,S,P⟩|⟨U,N,S,P⟩
     ·linarith only[J,U]
     ·linarith only[A,I,G,M,h.q.hr,F,d,x,m,n,f,E,B,O,N]
     ·linarith only[A,I,G,M,D,F,d,m,n,W,E,B,J,O,P]
     ·linarith only[A,I,G,D,h.q.hr,F,d,x,m,n,f,E,B,O,P]
     ·linarith only[A,I,G,M,D,F,m,n,W,l,E,B,J,S,P]
     ·linarith only[A,I,G,M,F,d,x,m,uv,n,f,E,B,O,P]
     ·linarith only[A,I,G,M,h.q.hr,F,d,x,m,n,f,E,B,O,P]
   ·linarith only[A,I,G,M,K,D,F,av,yn,ya,W,l,E,B,J,V]
  ·have tf:4*(k-r+w)≤ -512:=by omega
   rcases h.ucJ with ⟨J,V⟩|⟨J,V⟩|⟨J,V,j,o⟩|⟨J,V,j,o⟩|⟨J,V,j,o⟩|⟨J,V,j,o⟩|⟨J,V,j,o⟩
   ·linarith only[A,I,G,K,F,C,av,uk,n,kz,g,B,tf,J,V]
   ·linarith only[A,I,G,K,F,C,x,m,uv,n,kz,g,B,tf]
   ·linarith only[A,I,G,s,D,h.b0,h.so,F,h.pay.floor,m,n,B,tf,J,V,j]
   ·linarith only[A,I,G,M,K,h.b0,h.so,F,m,n,B,tf,J,V,j,o]
   ·linarith only[A,I,G,s,D,h.b0,h.so,F,h.pay.floor,m,n,B,tf,J,V,j]
   ·linarith only[A,I,G,s,K,h.b0,h.so,F,m,n,B,tf,J,V,j,o]
   ·linarith only[A,I,G,s,D,h.b0,h.so,F,m,n,B,tf,J,V,j,o]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 D E hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨V,R,S,J,O,I,P,Q,U,M,N,f,F,W⟩:=h.basics
  have K:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside D hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨B,A⟩|⟨B,A⟩
  ·rcases hf with C|C
   ·linarith only[h.q.hL,h.q.hX,K,h.q.hv.1,h.cz,h.pay.pole.1,h.pay.floor,J,I,P,F,D,E,lf,A,C]
   ·linarith only[h.q.hL,h.q.hX,K,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,I,M,N,F,D,E,B,A,C]
  ·linarith only[h.q.hL,h.q.hX,K,h.q.hi,h.cz,h.pay.pos,h.pay.floor,J,O,I,F,D,E,hw,gr,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev Q U hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨d,f,o,W,j,V,s,m,x,R,S,l,n,g⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.q.he.1
  have C:=h.pay.pole.1
  have D:=h.q.hi
  have I:=h.q.hc
  have O:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step Q with N|N
  ·specialize eqn N
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨F,J⟩|⟨F,J,K,P⟩|⟨F,J,K,P⟩|⟨F,J,K⟩
   ·rcases nu with E|E
    ·linarith only[I,B,D,O,A,C,f,V,R,S,Q,hk,hs,hL,hX,F,J,E]
    ·linarith only[I,B,D,O,A,W,j,Q,U,hk,hs,hL,hX,F,J,E]
   ·rcases nu with E|E
    ·linarith only[I,B,D,O,A,C,f,V,R,S,Q,hk,hs,F,J,K,P,E]
    ·linarith only[I,B,D,O,A,W,j,Q,U,hk,hs,F,J,K,P,E]
   ·rcases nu with E|E
    ·linarith only[I,B,D,O,A,C,f,V,R,S,Q,hk,hs,F,J,K,P,E]
    ·linarith only[I,B,D,O,A,W,j,Q,U,hk,hs,F,J,K,P,E]
   ·rcases nu with E|E
    ·linarith only[I,B,D,O,A,C,V,m,R,S,Q,hk,hs,rv,lmu,xmu,K,E]
    ·linarith only[I,B,D,h.q.hr,O,A,C,m,U,hk,hs,N,F,J,K]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with F|F
   ·linarith only[B,D,O,A,C,f,V,R,S,n,hk,hs,rv,lmu,xmu,N,y,F]
   ·linarith only[B,D,O,A,W,m,n,U,hk,hs,rv,lmu,xmu,N,y,F]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,n,uv,x,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.q.hv.1
  have C:=h.q.he.1
  have E:=h.q.hc
  have I:=h.pay.pos
  have K:=h.q.hX
  have M:=h.q.hL
  have O:=h.cz
  have P:=h.pay.pole.1
  have R:=high.w2
  have V:=h.q.hi
  have m:=h.b0
  have YA:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have f:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨g,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with F|⟨F,d⟩|⟨F,d⟩|⟨F,d⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨D,J,N,l⟩|⟨D,J,N⟩|⟨D,J,N⟩|⟨D,J⟩|⟨D,J,N,l⟩|⟨D,J,N⟩|⟨D,J,N,_⟩|⟨D,J⟩
   ·linarith only[B,h.q.hv.2,h.q.ha,m,YA,hg,hw,A,D]
   ·linarith only[B,h.q.hv.2,h.q.ha,m,YA,hg,hw,A,D]
   ·linarith only[E,K,B,m,YA,O,I,n,x,hg,f,hw,A,la,D,J,N]
   ·linarith only[E,M,K,C,V,m,O,I,P,un,x,hg,f,A,la,D,J]
   ·rcases ubS h.q.hp (by decide) (204) with Q|Q
    ·linarith only[E,B,m,O,I,P,un,x,hg,f,A,la,D,J,N,l,Q]
    ·linarith only[E,C,V,m,YA,O,I,n,x,f,A,F,D,J,N,l,Q]
   ·rcases ubS h.q.hp (by decide) (179) with Q|Q
    ·rcases step53 i (0) with S|S
     ·rcases step53 e (0) with W|W
      ·linarith only[B,h.q.ha,m,YA,hg,A,D,Q,S,W]
      ·linarith only[E,M,m,h.bi,O,I,P,un,x,hg,A,la,D,J,N,Q,W]
     ·rcases ubS h.q.hp (by decide) (178) with W|W
      ·linarith only[h.q.he.2,B,h.q.hv.2,h.q.ha,m,YA,hg,A,D,W]
      ·linarith only[E,M,B,m,YA,O,I,n,x,f,A,F,D,J,N,S,W]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with S|S
     ·linarith only[E,M,C,V,O,I,n,x,ay,f,A,F,D,J,N,Q,S]
     ·rcases step53 k (333) with W|W
      ·linarith only[E,M,B,m,YA,O,I,um,n,f,F,D,J,N,Q,W]
      ·rcases h.cash67 with YB|⟨YB,YE⟩
       ·linarith only[E,M,C,V,O,I,n,f,F,D,J,N,Q,W,YB]
       ·linarith only[E,M,C,V,O,x,ya,f,A,F,D,J,N,S,W,YB,YE]
   ·rcases h.ubv high with ⟨Q,U⟩|⟨Q,U,YD,s⟩|⟨Q,U,YD,s⟩|⟨Q,U,YD,s,YG⟩|⟨Q,U,YD,s,YG⟩
    ·linarith only[E,K,C,B,O,h.pay.floor,x,f,A,R,g,F,D,J,N,U]
    ·linarith only[E,K,C,B,O,n,f,A,R,F,D,J,N,Q,U,s]
    ·linarith only[E,K,V,O,n,f,R,high.w5,g,F,D,J,N,Q,U,s]
    ·linarith only[E,K,C,B,O,n,f,A,g,F,D,J,N,Q,U,s]
    ·linarith only[E,K,C,B,O,n,f,A,g,F,D,J,N,Q,U,s]
   ·rcases se F D with ⟨Q,U⟩|Q
    ·simp only at U
     rcases h.ubv high with ⟨S,j⟩|⟨S,j,YC,o⟩|⟨S,j,YC,o⟩|⟨S,j,YC,o,YF⟩|⟨S,j,YC,o,YF⟩
     ·linarith only[E,M,K,C,B,O,h.pay.floor,x,f,A,R,g,F,D,U,j]
     ·linarith only[E,M,K,C,B,O,n,f,A,R,F,D,U,S,j,o]
     ·linarith only[E,M,K,V,O,n,f,R,high.w5,g,F,D,U,S,j,o]
     ·linarith only[E,M,K,C,B,O,n,f,A,g,F,D,U,S,j,o]
     ·linarith only[E,M,K,C,B,O,n,f,A,g,F,D,U,S,j,o]
    ·linarith only[E,M,K,C,B,O,P,h.pay.floor,n,x,f,A,R,F,J,Q]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[M,K,C,V,O,I,P,h.pay.floor,un,x,f,R,g,F,d,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[M,K,C,V,O,I,P,h.pay.floor,un,x,cm,f,R,g,F,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[M,K,C,V,O,I,P,h.pay.floor,un,x,A,R,g,F,d,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6125 (z:Site74) (pay:∀ (d:Line53),ub6 .f 512 d → 0≤T0 512 z d):F6125 z:=by
 have h:=pay ⟨3766206,3766206,-2772779,-82661,2067258,-1984458,-82708,0,4000000010,6688372,128478,863668,-1168855,4000000002,75382,131040,15810⟩ ⟨by decide,by decide,by decide,cast76xa157k0⟩
 dsimp only [F6125,holds,coords,R6125,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xb595k0:EvenRules53 128 ⟨584900522,365311433,-467651369,237610997,171347258,-69657680,-233140315,-17976180,57145426,10486116,0,39737625,140559,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨x,M,o,S,f,av,s,n,j,m,N,ay,l,d⟩:=h.basics
  have A:=h.q.hv.1
  have B:=h.limit
  have C:=h.q.hc
  have D:=h.pay.pole.1
  have F:=h.so
  have G:=h.bi
  have K:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨U,W,I,g,V,az,ar⟩:=h.noG hz
  rcases cost with L|L|L
  ·rcases ubS h.q.hp (by decide) (2) with E|E
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with R|R
    ·linarith only[C,A,h.q.hr,G,F,D,M,j,W,L,R]
    ·rcases step53 i (0) with Q|Q
     ·linarith only[C,A,G,F,D,B,M,N,I,L,R,Q]
     ·linarith only[C,A,h.q.hr,G,F,D,B,M,N,U,L,Q]
   ·linarith only[C,h.q.he.2,h.q.hi,A,G,F,D,B,M,N,L,E]
  ·rcases h.ucJ with ⟨E,J⟩|⟨E,J⟩|⟨E,J,P,O⟩|⟨E,J,P,O⟩|⟨E,J,P,O⟩|⟨E,J,P,O⟩|⟨E,J,P,O⟩
   ·linarith only[C,A,G,F,B,M,N,U,I,hz.hw,L,E]
   ·linarith only[C,h.q.hi,G,F,B,M,S,f,N,U,L,J]
   ·linarith only[C,A,K,G,F,B,M,S,N,I,hz.hw,L]
   ·linarith only[C,A,K,G,F,B,M,S,N,I,hz.hw,L]
   ·linarith only[C,A,K,G,F,B,M,S,N,I,hz.hw,L]
   ·linarith only[C,A,K,G,F,B,M,S,N,I,hz.hw,L]
   ·linarith only[C,A,K,G,F,B,M,S,N,I,hz.hw,L]
  ·linarith only[C,h.q.he.2,A,G,F,D,B,M,N,U,V,L]
 ·intro k r e w a H G c b v i p T u h lev hb0 E R hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨J,D,O,M,L,V,P,N,I,K,F,U,S,Q⟩:=h.basics
  have A:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases ubV hb0 (by decide) (0) with C|C
  ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with B|B
   ·linarith only[h.q.hc,h.q.hv.1,h.q.hr,h.bi,h.so,A,J,D,I,E,C,B]
   ·linarith only[h.q.hc,h.q.hv.1,h.bi,h.so,A,h.limit,J,D,I,F,E,C,B]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,A,h.limit,D,F,E,hw,C]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,M,x,W,o,av,d,s,g,n,N,ay,P,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.pay.pole.1
  have C:=h.q.hv.1
  have E:=h.q.he.2
  have I:=h.q.hv.2
  have K:=h.bi
  have L:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have f:=high.hi
  have j:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨S,la,lb⟩:=h.peak high.toHigh53
  rcases ubV hb0 (by decide) (2) with U|U
  ·rcases ubS h.q.hp (by decide) (51) with D|D
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with F|F
    ·linarith only[E,C,h.b0,K,L,B,M,P,f,A,la,U,F]
    ·linarith only[E,C,I,L,B,M,N,P,f,A,U,D,F]
   ·linarith only[h.q.he.1,C,h.b0,K,L,B,M,N,P,f,A,U,D]
  ·rcases h.bucket f with D|⟨D,R⟩|⟨D,R⟩|⟨D,R⟩
   ·rcases h.vCases with F|⟨F,J,O,Q,V,m⟩
    ·linarith only[h.q.hc,h.q.he.1,K,B,M,N,j,A,high.w5,S,U,D,F]
    ·linarith only[h.q.hc,E,h.q.hi,K,B,M,N,A,high.w2,U,D,F,J]
   ·linarith only[E,C,I,K,L,B,M,N,A,S,la,D,R]
   ·rcases h.ubv high.toHigh53 with ⟨F,J⟩|⟨F,J,O,Q⟩|⟨F,J,O,Q⟩|⟨F,J,O,Q,V⟩|⟨F,J,O,Q,V⟩
    ·linarith only[E,C,I,K,L,M,N,P,A,S,la,D,F]
    ·linarith only[C,K,L,M,W,N,P,A,S,la,D,J,O]
    ·linarith only[E,C,K,L,M,W,N,P,A,S,la,D,J]
    ·linarith only[C,I,K,L,M,W,N,P,j,A,S,D,J]
    ·linarith only[C,I,K,L,M,W,N,P,j,A,S,D,J]
   ·linarith only[E,C,I,K,L,B,M,N,P,A,S,la,R]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6144 (z:Site74) (pay:∀ (d:Line53),ub6 .even 128 d → 0≤T0 128 z d):F6144 z:=by
 have h:=pay ⟨584900522,365311433,-467651369,237610997,171347258,-69657680,-233140315,-17976180,57145426,10486116,0,39737625,140559,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast76xb595k0⟩⟩
 dsimp only [F6144,holds,coords,R6144,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xt629k96:EvenRules53 32 ⟨18884652,7820135,-31916857,9767939,6190614,-10106986,-9116260,0,2274088,16171228,0,2712938,120,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨o,O,um,V,uv,av,uk,ur,ue,yn,f,n,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have B:=h.q.he.2
  have C:=h.pay.pole.1
  have F:=h.bi
  have G:=h.q.hv.1
  have I:=h.so
  have U:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨R,x,W,m,s,az,ar⟩:=h.noG hz
  rcases cost with L|L|L
  ·rcases h.vCases with N|⟨N,j,YA,l,g,d⟩
   ·rcases ubS h.q.hp (by decide) (0) with D|D
    ·rcases h.ucJ with ⟨K,E⟩|⟨K,E⟩|⟨K,E,J,Q⟩|⟨K,E,J,Q⟩|⟨K,E,J,Q⟩|⟨K,E,J,Q⟩|⟨K,E,J,Q⟩
     ·linarith only[A,F,I,o,O,R,W,L,N,K]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with M|M
      ·rcases step53 i (0) with P|P
       ·linarith only[A,G,h.q.hr,F,O,V,W,L,D,P]
       ·rcases step53 k (-1) with S|S
        ·linarith only[A,G,U,h.q.hr,I,C,O,R,L,S]
        ·linarith only[A,U,F,C,O,R,L,D,P,S]
      ·rcases step53 i (0) with P|P
       ·linarith only[A,G,F,h.limit,O,V,f,W,L,D,M,P]
       ·rcases step53 k (-1) with S|S
        ·linarith only[A,G,U,h.q.hr,I,C,O,R,L,S]
        ·linarith only[A,U,F,C,O,R,L,D,P,S]
     ·linarith only[B,L,D,E,J]
     ·linarith only[B,L,D,E,J]
     ·linarith only[B,L,D,E,J]
     ·linarith only[B,L,D,E,J]
     ·linarith only[B,L,D,E,J]
    ·rcases h.ucJ with ⟨K,E⟩|⟨K,E⟩|⟨K,E,J,Q⟩|⟨K,E,J,Q⟩|⟨K,E,J,Q⟩|⟨K,E,J,Q⟩|⟨K,E,J,Q⟩
     ·linarith only[A,B,F,I,O,R,L,N,D,K]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (3) with M|M
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (2) with P|P
       ·linarith only[A,F,I,O,V,n,R,W,N,D,E,P]
       ·linarith only[A,B,F,I,O,V,R,L,N,D]
      ·linarith only[A,B,F,I,h.limit,O,V,f,R,L,N,M]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with M|M
      ·linarith only[A,h.q.he.1,F,I,O,V,n,L,N,D,J,M]
      ·linarith only[A,B,G,F,I,O,V,f,R,L,E,M]
     ·linarith only[A,h.q.hi,F,I,O,V,R,L,N,D]
     ·linarith only[A,h.q.hi,F,I,O,V,R,L,N,D]
     ·linarith only[A,B,F,I,O,V,R,L,N,D]
     ·rcases step53 p (4) with M|M
      ·linarith only[A,G,F,I,O,V,R,L,D,E,Q,M]
      ·linarith only[A,B,F,I,O,V,R,L,N,D]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with D|D
    ·linarith only[A,h.q.hi,F,I,C,O,R,m,L,N]
    ·linarith only[f,j,D]
  ·linarith only[A,h.q.he.1,G,U,F,I,C,O,W,L]
  ·linarith only[A,B,G,F,I,C,O,R,m,L]
 ·intro k r e w a H G c b v i p T u h lev hb0 I N hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨V,F,x,o,n,av,d,s,g,m,Q,ay,cm,l⟩:=h.basics
  have A:=h.pay.pole.1
  have C:=h.q.hc
  have K:=h.so
  have L:=h.bi
  have R:=h.q.hv.2
  have S:=h.q.hv.1
  have U:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases ubV hb0 (by decide) (0) with M|M
  ·rcases step53 k (0) with E|E
   ·rcases step53 i (0) with B|B
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with D|D
     ·linarith only[C,U,S,h.q.hr,L,K,A,F,I,E,B]
     ·linarith only[C,U,S,L,K,A,h.limit,F,Q,I,E,B,D]
    ·linarith only[C,S,L,K,A,V,F,I,N,M,B]
   ·rcases h.vCases with B|⟨B,P,O,j,f,W⟩
    ·linarith only[C,U,h.q.hi,L,K,A,F,I,M,E,B]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with D|D
     ·rcases step53 k (1) with J|J
      ·linarith only[C,R,L,K,A,F,I,N,B,O,J]
      ·linarith only[C,h.q.hi,R,L,K,A,F,I,N,M,J]
     ·linarith only[Q,P,D]
  ·linarith only[C,h.q.hi,R,L,K,A,F,I,N,hw,M]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,O,um,ut,uv,av,uk,ur,ue,yn,d,g,W,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=high.eq
  have C:=h.q.he.1
  have F:=h.bi
  have K:=h.q.hi
  have M:=high.w5
  have N:=h.q.hc
  have Q:=h.q.hv.1
  have S:=h.so
  have m:=high.w2
  have l:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have f:=high.hi
  have P:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨j,la,lb⟩:=h.peak high.toHigh53
  rcases ubV hb0 (by decide) (2) with R|R
  ·rcases ubS h.q.hp (by decide) (12) with E|E
   ·linarith only[h.q.he.2,Q,S,A,O,W,f,P,B,la,R,E]
   ·rcases h.vCases with D|⟨D,U,x,s,o,n⟩
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with J|J
     ·rcases step53 k (19) with I|I
      ·linarith only[C,Q,F,S,A,O,W,f,P,E,I]
      ·linarith only[C,K,F,S,A,O,g,W,B,R,D,J,I]
     ·rcases step53 e (0) with I|I
      ·linarith only[Q,F,S,A,O,d,W,f,P,B,R,J,I]
      ·linarith only[l,F,S,A,O,W,f,R,E,D,I]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with J|J
     ·linarith only[K,F,S,A,O,W,f,P,R,E,D]
     ·linarith only[d,U,J]
  ·rcases h.bucket f with E|⟨E,V⟩|⟨E,V⟩|⟨E,V⟩
   ·rcases h.vCases with D|⟨D,U,x,s,o,n⟩
    ·rcases ubS h.q.hp (by decide) (11) with J|J
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with I|I
      ·linarith only[N,F,A,O,g,P,B,j,R,E,D,J,I]
      ·linarith only[N,F,A,O,d,P,M,j,R,E,D,J,I]
     ·rcases ubS h.q.hp (by decide) (12) with I|I
      ·rcases high.step66 (1) K C A with L|L|L
       ·linarith only[N,F,A,O,P,M,R,E,D,J,L]
       ·linarith only[N,C,K,F,A,O,B,R,E,D,J,L]
       ·linarith only[h.q.he.2,Q,l,f,B,M,I,L]
      ·rcases high.step66 (2) K C A with L|L|L
       ·linarith only[N,F,A,O,P,M,R,E,D,I,L]
       ·linarith only[N,C,K,F,A,O,B,R,E,D,I,L]
       ·linarith only[N,C,F,A,O,P,B,M,R,E,D,L]
    ·linarith only[N,K,F,A,O,P,B,m,R,E,D,U]
   ·rcases ubV hb0 (by decide) (5) with D|D
    ·linarith only[C,Q,F,S,A,O,P,B,la,E,V,D]
    ·linarith only[K,l,F,A,O,P,m,M,E,V,D]
   ·rcases h.vCases with D|⟨D,U,x,s,o,n⟩
    ·rcases ubV hb0 (by decide) (8) with J|J
     ·linarith only[C,F,S,A,O,yn,d,W,P,j,E,D,J]
     ·linarith only[C,F,A,O,W,P,B,M,j,E,D,J]
    ·linarith only[K,F,S,A,O,W,P,B,m,E,D,U]
   ·linarith only[C,F,S,A,O,W,P,B,m,j,la,V]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6152 (z:Site74) (pay:∀ (d:Line53),ub6 .even 32 d → 0≤T0 32 z d):F6152 z:=by
 have h:=pay ⟨18884652,7820135,-31916857,9767939,6190614,-10106986,-9116260,0,2274088,16171228,0,2712938,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast76xt629k96⟩⟩
 dsimp only [F6152,holds,coords,R6152,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xt1367k3:Rules53 .p 32 ⟨1130861,1130861,20,45,70,25,-2,0,10,-77555598,0,0,2423733,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨j,f,N,V,U,g,O,W,K,R,S,d,s,m⟩:=h.basics
  have B:=h.q.hv.1
  have C:=h.q.he.1
  have E:=h.q.hi
  have F:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨o,Q,J,n,I,x,l⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨A,D,G,M⟩|⟨A,D,G,M,P⟩|⟨A,D⟩|⟨A,D,G⟩|⟨A,D⟩|⟨A,D,G⟩|⟨A,D,G⟩|⟨A,D⟩
  ·linarith only[F,C,E,B,h.q.hK,K,A]
  ·linarith only[F,C,E,B,h.q.hK,K,A]
  ·linarith only[F,C,E,B,K,J,A]
  ·linarith only[F,C,E,B,K,J,A]
  ·linarith only[F,C,E,B,K,J,A]
  ·linarith only[F,C,E,B,N,O,I,A]
  ·linarith only[F,C,E,B,N,O,I,A]
  ·linarith only[F,C,E,B,N,O,I,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 E f hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨V,S,I,Q,P,n,M,R,U,N,O,m,j,W⟩:=h.basics
  have C:=h.q.hv.1
  have D:=h.q.he.2
  have J:=h.q.hi
  have K:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside E hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨A,B⟩|⟨A,B,F⟩|⟨A,B,F⟩|⟨A,B⟩
  ·linarith only[K,D,J,C,h.b0,h.so,I,M,E,her]
  ·linarith only[K,D,J,C,h.b0,h.so,I,E,her,A]
  ·linarith only[K,D,J,C,h.b0,I,E,ef,her,A]
  ·linarith only[K,D,J,C,I,E,hw,her,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev K o hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨m,I,f,V,U,x,j,W,J,R,S,s,Q,n⟩:=h.basics
  have A:=h.q.hv.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have P:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step K with C|C
  ·specialize eqn C
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨F,E⟩|⟨F,E,N,O⟩|⟨F,E,N,O⟩|⟨F,E,N⟩
   ·linarith only[P,B,D,A,I,J,K,hk,hs]
   ·linarith only[P,B,D,A,I,J,K,hk,hs]
   ·linarith only[P,B,D,A,I,J,K,hk,hs]
   ·linarith only[P,B,D,A,I,J,K,hk,hs]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[B,D,A,I,J,Q,hk,hs,C]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,s,x,n,m,P,d,o,g,Q,R,ay,j,rb⟩:=h.basics
  have A:=h.q.hv.1
  have B:=high.eq
  have D:=h.q.he.2
  have E:=h.q.hi
  have J:=h.q.hc
  have N:=h.b0
  have f:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have O:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨S,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket O with F|⟨F,M⟩|⟨F,M⟩|⟨F,M⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨C,I,K,V⟩|⟨C,I,K⟩|⟨C,I,K⟩|⟨C,I⟩|⟨C,I,K,V⟩|⟨C,I,K⟩|⟨C,I,K,_⟩|⟨C,I⟩
   ·linarith only[A,h.q.hv.2,h.q.ha,N,f,O,hw,B,C]
   ·linarith only[A,h.q.hv.2,h.q.ha,N,f,O,hw,B,C]
   ·linarith only[J,D,A,N,f,P,O,hw,B,la,C]
   ·linarith only[J,D,E,A,N,f,P,O,B,la,C]
   ·linarith only[J,D,E,A,N,f,P,O,B,la,C]
   ·linarith only[J,D,E,A,N,f,P,O,B,la,C]
   ·linarith only[J,D,E,A,P,Q,R,O,B,S,C]
   ·rcases se F C with ⟨U,W⟩|U
    ·simp only at W
     linarith only[J,D,E,A,P,Q,R,O,B,S,C]
    ·linarith only[J,D,E,A,P,Q,R,O,B,S,U]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[D,E,A,N,P,Q,R,B,S,la,F,M]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[D,E,A,N,P,Q,R,j,B,S,la,F]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[D,E,A,N,P,Q,R,B,S,la,F,M]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6167 (z:Site74) (pay:∀ (d:Line53),ub6 .p 32 d → 0≤T0 32 z d):F6167 z:=by
 have h:=pay ⟨1130861,1130861,20,45,70,25,-2,0,10,-77555598,0,0,2423733,0,0,0,0⟩ ⟨by decide,by decide,by decide,cast76xt1367k3⟩
 dsimp only [F6167,holds,coords,R6167,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76z209k1:JRulesB72 .z .psi 128 ⟨4000000500,4000000500,-3999999980,1149859552,3101579067,-2720603415,121901449,0,2209631423,4000000010,34265270,869195978,-2651557576,49524023,441926284,0,0⟩ 0 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,l,um,j,g,av,uk,d,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have C:=h.q.hc
  have D:=h.q.hv.1
  have E:=h.q.hi
  have F:=h.q.hL
  have G:=h.pay.pos
  have I:=h.q.hr
  have J:=h.pay.pole.1
  have K:=h.q.he.1
  have M:=h.cz
  have f:=h.limit
  have x:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,O,R,kz,n,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨B,N,YD,YC⟩|⟨B,N⟩|⟨B,N⟩|⟨B,N⟩|⟨B,N⟩
  ·rcases uqn (mix) B (by decide) with ⟨W,S,s,YA⟩|⟨W,S,s,YA,YE⟩
   ·rcases ubS h.q.hp (by decide) (2) with Q|Q
    ·rcases ubS h.q.hp (by decide) (0) with P|P
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with o|o
      ·linarith only[A,C,E,I,h.q.hs,M,G,J,re,l,O,n,N]
      ·linarith only[A,C,E,D,M,G,J,f,re,ya,O,R,B,N,o]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with o|o
      ·linarith only[A,C,K,E,x,h.b0,h.so,M,G,j,g,B,N,P]
      ·linarith only[A,C,K,E,M,G,J,j,O,R,B,N,P]
    ·linarith only[A,C,K,E,x,h.b0,h.so,M,G,j,g,B,N,Q]
   ·linarith only[A,C,E,G,J,l,d,ue,O,kz,B,N,YA]
  ·rcases uhz (mix) B (by decide) with ⟨W,S⟩|⟨W,S,s⟩
   ·rcases step53 p (678) with Q|Q
    ·rcases h.ucJ with ⟨P,V⟩|⟨P,V⟩|⟨P,V,m,U⟩|⟨P,V,m,U⟩|⟨P,V,m,U⟩|⟨P,V,m,U⟩|⟨P,V,m,U⟩
     ·linarith only[A,C,F,K,D,I,M,av,d,O,R,B,Q,V]
     ·linarith only[A,C,F,K,D,M,f,j,rb,ez,B,Q,P,V]
     ·linarith only[A,C,F,E,D,I,M,f,j,O,R,B,P,U]
     ·linarith only[A,C,F,E,D,I,M,f,l,j,O,R,B,U]
     ·linarith only[A,C,F,E,D,I,M,j,ue,yn,ya,R,B,P,U]
     ·linarith only[A,C,F,E,D,I,M,f,l,j,rb,O,R,ez,ay,yn,ya,ue,uk,um,g,K,h.q.he.2,x,Q,P,V,m,B,U]
     ·linarith only[A,C,F,E,D,I,M,f,l,j,O,R,B,U]
    ·linarith only[A,C,F,E,I,M,J,d,ue,O,R,B,Q]
   ·rcases h.noGPay with Q|⟨Q,YB⟩|Q
    ·linarith only[A,K,D,x,h.b0,h.so,az,hz.hw,B,Q]
    ·linarith only[A,C,F,K,D,I,d,yn,ya,O,R,B,S,Q,YB]
    ·linarith only[A,C,F,D,I,J,l,d,yn,ya,O,R,B,S,Q]
  ·obtain ⟨W,S⟩:=ugc (mix) B (by decide)
   linarith only[A,C,F,D,I,M,j,d,ue,rb,O,R,B]
  ·obtain ⟨W,S⟩:=ugT (mix) B (by decide)
   linarith only[A,C,F,D,I,M,j,d,ue,rb,O,R,B]
  ·rcases uqo (mix) B (by decide) with ⟨W,S,s⟩|⟨W,S,s⟩|⟨W,S⟩
   ·linarith only[A,C,F,E,M,G,j,g,uk,ez,kz,n,B]
   ·linarith only[A,C,F,E,G,j,g,uk,ez,kz,n,B,S]
   ·linarith only[A,C,F,E,M,G,j,g,uk,ez,kz,n,W]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 K R hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨d,o,s,M,Q,U,m,n,x,f,j,l,N,g⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have C:=h.q.hi
  have D:=h.pay.pos
  have F:=h.q.hL
  have O:=h.cz
  have P:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside K hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  rcases cost with ⟨B,J⟩|⟨B,J⟩|⟨B,J,W⟩|⟨B,J,W⟩|⟨B,J⟩
  ·rcases ulh (ucN mix hp) B (by decide) with ⟨E,I⟩|⟨E,I,V⟩
   ·linarith only[A,F,C,O,D,h.pay.floor,M,Q,U,m,N,K,R,gr,her]
   ·rcases hf with S|S
    ·linarith only[A,F,P,C,h.b0,h.so,O,D,M,Q,N,K,R,E,S]
    ·linarith only[A,F,P,C,h.q.hv.1,h.b0,h.so,O,D,M,U,f,j,N,K,B,S]
  ·obtain ⟨E,I,V⟩:=uet (ucN mix hp) B (by decide)
   linarith only[A,F,P,C,h.b0,h.so,O,D,M,Q,N,K,R,gr,B]
  ·rcases umh (ucN mix hp) B (by decide) with ⟨E,I,V⟩|⟨E,I⟩
   ·linarith only[A,P,C,h.b0,O,D,M,Q,N,K,R,ef,gr,B,I]
   ·linarith only[A,F,C,O,h.pay.floor,M,Q,U,N,K,R,hw,gr,her,E]
  ·obtain ⟨E,I⟩:=uqh (ucN mix hp) B (by decide)
   linarith only[A,F,C,O,h.pay.floor,M,Q,U,N,K,R,hw,gr,her,B]
  ·obtain ⟨E,I⟩:=uqi (ucN mix hp) B (by decide)
   linarith only[A,F,C,O,h.pay.floor,M,Q,U,N,K,R,hw,gr,her,B]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev N j hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,x,d,P,f,W,n,m,g,U,V,ay,o,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have C:=h.q.he.1
  have D:=h.q.hi
  have I:=h.pay.pole.1
  have J:=h.q.hc
  have K:=h.cz
  have Q:=h.so
  have S:=h.b0
  have s:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step N with E|E
  ·specialize eqn E
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 E
   simp only[ubq,psiSpec] at eqn2
   rcases uz3 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·have lh:=(logs rfl E).1 hL
    rcases nu with F|F
    ·linarith only[A,J,C,D,s,S,Q,K,B,I,W,U,V,N,hs,wx0,lh,F]
    ·linarith only[A,J,C,D,S,Q,K,B,P,f,N,j,hk,wx0,lh,F]
   ·rcases nu with F|F
    ·linarith only[A,J,C,D,s,S,Q,K,B,I,W,U,V,N,hs,wx0,wx1,F]
    ·linarith only[A,J,C,D,S,Q,K,B,P,f,N,j,hk,wx0,wx1,F]
   ·rcases nu with F|F
    ·linarith only[A,J,C,D,s,S,Q,K,B,I,W,U,V,N,hs,wx0,wx1,F]
    ·linarith only[A,J,C,D,S,Q,K,B,P,f,N,j,hk,wx0,wx1,F]
   ·have lz:=(logs rfl E).2 wx0
    linarith only[A,J,C,D,h.q.hr,K,B,P,n,m,hk,rv,E,lz]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-384+3*U67≤yT:=by linarith only[y,um67]
   have w71:-256+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with O|O
   ·linarith only[A,C,D,h.q.hs,S,Q,K,B,P,W,U,V,o,hk,rv,lmu,E,O]
   ·linarith only[A,C,D,K,B,I,P,n,m,o,hk,rv,lmu,E,O]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,V,uv,n,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hv.1
  have D:=high.eq
  have E:=h.q.he.1
  have I:=h.q.hc
  have J:=h.pay.pos
  have K:=h.cz
  have M:=h.q.hL
  have N:=high.w2
  have O:=h.q.hi
  have P:=h.pay.pole.1
  have W:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have l:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨d,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with F|⟨F,g⟩|⟨F,g⟩|⟨F,g⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY F
   simp only[Main,ubq,psiSpec] at extra
   rcases one with ⟨C,R,m,YE⟩|⟨C,R,m⟩|⟨C,R,m⟩|⟨C,R⟩|⟨C,R,m,YE⟩|⟨C,R,m⟩|⟨C,R,m,_⟩|⟨C,R⟩
   ·have lz:=(logs rfl F).1 R
    obtain ⟨x,s,YA,YH⟩:=compatibleMain67x0 (extra) C (by decide)
    linarith only[A,B,h.q.hv.2,h.q.ha,W,h.so,hg,hw,D,C]
   ·obtain ⟨x,s,YA⟩:=compatibleMain67x1 (extra) C (by decide)
    linarith only[A,B,h.q.hv.2,h.q.ha,W,h.so,hg,hw,D,C]
   ·have lz:=(logs rfl F).1 R
    obtain ⟨x,s,YA⟩:=uqj (extra) C (by decide)
    linarith only[A,I,B,W,h.so,K,J,P,n,hg,l,hw,D,la,C,lz]
   ·obtain ⟨x,s⟩:=uqk (extra) C (by decide)
    linarith only[A,I,M,E,B,W,K,J,P,n,yn,ya,hg,l,D,la,C]
   ·have lz:=(logs rfl F).1 R
    obtain ⟨x,s,YA,YH⟩:=uql (extra) C (by decide)
    linarith only[A,I,E,B,W,K,J,V,n,yn,ya,hg,l,D,la,C,lz]
   ·obtain ⟨x,s,YA⟩:=uqm (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (44) with Q|Q
    ·linarith only[A,I,M,B,W,K,J,V,n,yn,ya,hg,l,D,la,C,Q]
    ·rcases step53 k (83) with S|S
     ·linarith only[A,I,M,B,W,h.so,K,J,V,n,l,D,F,C,Q,S]
     ·linarith only[A,I,M,E,O,K,J,V,n,l,D,F,C,Q,S]
   ·have lz:=(logs rfl F).1 R
    obtain ⟨x,s,YA,_⟩:=uiO (extra) C (by decide)
    rcases h.ubv high with ⟨Q,U⟩|⟨Q,U,YD,j⟩|⟨Q,U,YD,j⟩|⟨Q,U,YD,j,YG⟩|⟨Q,U,YD,j,YG⟩
    ·linarith only[A,I,E,O,B,K,n,D,N,d,F,C,lz,Q,U]
    ·rcases ubS h.q.hp (by decide) (42) with S|S
     ·linarith only[A,I,h.q.he.2,B,K,V,yn,ya,N,d,F,C,lz,Q,j,S]
     ·linarith only[A,I,E,O,K,V,l,D,F,C,lz,Q,U,j,S]
    ·linarith only[A,I,O,K,un,V,n,D,N,d,F,C,lz,U,j]
    ·linarith only[A,I,E,B,K,V,l,D,d,F,C,lz,Q,U,j]
    ·linarith only[A,I,E,B,K,V,l,D,d,F,C,lz,Q,U,j]
   ·obtain ⟨x,s⟩:=ued (extra) C (by decide)
    rcases se F C with ⟨Q,U⟩|Q
    ·simp only at U
     rcases h.ubv high with ⟨S,f⟩|⟨S,f,YC,o⟩|⟨S,f,YC,o⟩|⟨S,f,YC,o,YF⟩|⟨S,f,YC,o,YF⟩
     ·linarith only[A,I,M,E,O,B,K,n,D,N,d,F,C,S,f]
     ·linarith only[A,I,M,E,O,B,K,V,yn,ya,N,d,F,C,S,o]
     ·linarith only[A,I,M,O,K,un,V,n,D,N,d,F,C,f,o]
     ·linarith only[A,I,M,E,B,K,V,l,D,d,F,C,S,f,o]
     ·linarith only[A,I,M,E,B,K,V,l,D,d,F,C,S,f,o]
    ·linarith only[A,I,M,E,O,B,K,P,h.pay.floor,V,n,N,d,F,Q]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[A,M,E,O,W,K,J,V,n,yn,ya,D,N,d,la,F,g]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb3 F with YB|⟨YB,YI,YJ⟩|YB
   ·linarith only[A,M,E,B,W,K,J,P,n,yn,ya,cm,l,D,la,F,YB]
   ·linarith only[A,E,O,W,K,J,P,un,n,cm,N,d,la,F,YB,YI]
   ·linarith only[A,M,E,O,B,K,h.pay.floor,V,n,yn,ya,cm,N,d,F,YB]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[A,M,E,O,B,W,K,J,P,V,n,D,N,la,F,g]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6173 (z:Site74) (J:ℚ) (b:J≤0) (pay:∀ (d:Line53) (C E:ℤ),ule .z .psi 128 d C E → 0≤d.total 128 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F6173 z:=by
 have h:=pay ⟨4000000500,4000000500,-3999999980,1149859552,3101579067,-2720603415,121901449,0,2209631423,4000000010,34265270,869195978,-2651557576,49524023,441926284,0,0⟩ (0) (0) ⟨by decide,by decide,by decide,jet76z209k1⟩
 dsimp only [F6173,holds,coords,R6173,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/4*h + (0:ℚ)/4*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xb7k125:Rules53 .a 128 ⟨34763378,34763378,-8772946,5660207,13695264,-19355332,1273677,0,12054271,8772976,438649,7484440,-12934008,4018089,722229,0,669680⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,x,um,j,uv,av,uk,ur,g,l,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hv.1
  have B:=h.q.hc
  have C:=h.q.hi
  have F:=h.q.hL
  have G:=h.q.he.2
  have I:=h.pay.pos
  have K:=h.limit
  have N:=h.cz
  have V:=h.q.he.1
  have m:=h.q.hr
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,n,M,kz,YA,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨D,E,U,P⟩|⟨D,E,U,P,d⟩|⟨D,E⟩|⟨D,E,U⟩|⟨D,E⟩|⟨D,E,U⟩|⟨D,E,U⟩|⟨D,E⟩
  ·rcases h.ucJ with ⟨J,O⟩|⟨J,O⟩|⟨J,O,f,o⟩|⟨J,O,f,o⟩|⟨J,O,f,o⟩|⟨J,O,f,o⟩|⟨J,O,f,o⟩
   ·linarith only[B,C,N,I,x,uk,g,M,kz,D,E,P,J]
   ·rcases h.vCases with R|⟨R,S,s,W,YD,YC⟩
    ·linarith only[B,C,h.q.hs,N,I,x,j,g,M,D,E,P,R]
    ·linarith only[B,V,C,N,I,h.pay.pole.1,x,n,D,E,P,O,R,S]
   ·linarith only[B,G,C,A,N,I,j,M,D,E,P,J,O,f]
   ·linarith only[B,G,C,A,N,I,j,M,D,E,P,J,O,f]
   ·rcases h.neg hz with R|⟨R,S⟩
    ·linarith only[B,G,C,A,N,I,j,M,D,E,P,J,O,f]
    ·linarith only[B,G,C,N,I,j,l,ya,ez,D,E,P,J,O,R]
   ·linarith only[B,G,C,A,N,j,M,D,E,P,J,O,f,o]
   ·linarith only[B,G,C,A,N,j,M,D,E,P,J,O,f,o]
  ·rcases h.ucJ with ⟨J,O⟩|⟨J,O⟩|⟨J,O,f,o⟩|⟨J,O,f,o⟩|⟨J,O,f,o⟩|⟨J,O,f,o⟩|⟨J,O,f,o⟩
   ·linarith only[B,C,I,x,uk,g,M,kz,D,E,P,d,J]
   ·linarith only[B,C,h.q.hs,I,x,j,g,M,kz,D,E,P,d]
   ·linarith only[B,G,C,A,I,j,M,D,E,P,d,J,O,f]
   ·linarith only[B,G,C,A,I,j,M,D,E,P,d,J,O,f]
   ·linarith only[B,G,C,A,I,j,M,D,E,P,d,J,O,f]
   ·linarith only[B,G,C,A,j,M,D,E,P,d,J,O,f,o]
   ·linarith only[B,G,C,A,j,M,D,E,P,d,J,O,f,o]
  ·rcases h.noGPay with J|⟨J,O⟩|J
   ·linarith only[V,A,h.q.hv.2,h.b0,h.so,az,hz.hw,D,J]
   ·linarith only[B,F,V,C,A,m,N,h.pay.floor,l,ya,n,M,D,E,O]
   ·rcases h.ucJ with ⟨R,S⟩|⟨R,S⟩|⟨R,S,s,W⟩|⟨R,S,s,W⟩|⟨R,S,s,W⟩|⟨R,S,s,W⟩|⟨R,S,s,W⟩
    ·linarith only[B,F,V,C,A,m,N,l,ya,n,M,D,E,J,S]
    ·linarith only[B,F,G,C,A,N,K,x,j,n,D,E,J,S]
    ·linarith only[B,F,C,A,m,N,K,x,j,g,M,D,E,W]
    ·linarith only[B,F,G,C,A,N,K,x,j,n,M,D,E,W]
    ·linarith only[B,F,C,A,N,x,j,g,l,ya,M,D,E,s,W]
    ·rcases h.zero67 with Q|Q|Q|⟨Q,YB⟩|Q|Q|Q
     ·linarith only[R,Q]
     ·linarith only[S,Q]
     ·linarith only[B,F,C,A,N,K,x,j,n,M,hz.hw,D,E,Q]
     ·linarith only[B,F,C,A,N,K,x,j,n,M,hz.hw,D,E,YB]
     ·linarith only[B,F,C,A,m,N,re,j,M,D,E,R,W,Q]
     ·linarith only[B,F,C,A,m,N,K,x,j,g,M,D,E,Q]
     ·linarith only[B,F,C,A,m,N,K,re,j,M,D,E,R,Q]
    ·rcases h.zero67 with Q|Q|Q|⟨Q,YB⟩|Q|Q|Q
     ·linarith only[R,Q]
     ·linarith only[S,Q]
     ·linarith only[B,F,C,A,N,K,x,j,n,M,hz.hw,D,E,Q]
     ·linarith only[B,F,C,A,N,K,x,j,n,M,hz.hw,D,E,YB]
     ·linarith only[B,F,C,A,m,N,x,j,g,M,D,E,W,Q]
     ·linarith only[B,F,V,C,A,N,K,x,j,n,M,D,E,Q]
     ·linarith only[B,F,C,A,m,N,K,x,j,g,M,D,E,Q]
  ·rcases h.noGPay with J|⟨J,O⟩|J
   ·linarith only[V,A,h.q.hv.2,h.b0,h.so,az,hz.hw,D,J]
   ·linarith only[B,F,V,C,A,m,h.pay.floor,l,ya,n,M,D,E,U,O]
   ·rcases h.ucJ with ⟨R,S⟩|⟨R,S⟩|⟨R,S,s,W⟩|⟨R,S,s,W⟩|⟨R,S,s,W⟩|⟨R,S,s,W⟩|⟨R,S,s,W⟩
    ·linarith only[B,F,V,C,A,m,l,ya,n,M,D,E,U,J,S]
    ·linarith only[B,F,G,C,A,K,x,j,n,D,E,U,J,S]
    ·linarith only[B,F,C,A,m,K,x,j,g,M,D,E,U,W]
    ·linarith only[B,F,G,C,A,K,x,j,n,M,D,E,U,W]
    ·linarith only[B,F,C,A,x,j,g,l,ya,M,D,E,U,s,W]
    ·linarith only[B,F,G,C,A,K,x,j,n,D,E,U,J,W]
    ·linarith only[B,F,G,C,A,K,x,j,n,D,E,U,J,W]
  ·linarith only[B,F,V,A,N,h.pay.pole.1,j,rb,ez,n,M,D,E]
  ·rcases ubS h.q.hp (by decide) (15) with J|J
   ·linarith only[A,ez,YA,D,J]
   ·linarith only[B,F,C,h.b0,h.so,N,I,j,uk,ez,kz,D,U,J]
  ·linarith only[B,F,G,C,I,j,uk,ez,kz,YA,D,E,U]
  ·linarith only[B,F,G,C,N,I,j,uk,ez,kz,YA,D,E]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 M V hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨o,j,m,O,Q,P,W,f,n,S,U,x,N,s⟩:=h.basics
  have C:=h.pay.pole.1
  have D:=h.pay.pos
  have I:=h.q.hi
  have J:=h.q.he.2
  have K:=h.q.hL
  have R:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside M hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,F⟩|⟨B,A,F⟩|⟨B,A⟩
  ·rcases hf with E|E
   ·linarith only[K,J,I,h.q.hv.2,R,D,C,h.pay.floor,O,P,W,N,M,A,E]
   ·linarith only[K,J,I,h.q.hv.1,h.b0,h.so,R,D,C,P,S,U,N,M,B,A,E]
  ·rcases hf with E|E
   ·linarith only[K,J,I,h.q.hv.2,h.b0,h.so,R,D,O,Q,N,M,B,F,E]
   ·linarith only[K,J,I,h.q.hv.1,h.b0,h.so,R,D,C,P,S,U,N,M,A,F,E]
  ·linarith only[I,h.b0,R,D,O,Q,N,M,V,ef,gr,her,B,A,F]
  ·linarith only[K,I,R,C,h.pay.floor,O,Q,P,N,V,hw,gr,her,B,A]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev j ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,W,o,x,uk,ur,d,m,n,ay,s,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.pay.pole.1
  have C:=h.q.hi
  have D:=h.q.he.2
  have J:=h.q.hc
  have K:=h.cz
  have N:=h.so
  have O:=h.b0
  have R:=h.q.hv.2
  have f:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step j with I|I
  ·specialize eqn I
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨F,P⟩|⟨F,P,U,V⟩|⟨F,P,U,V⟩|⟨F,P,U⟩
   ·rcases nu with E|E
    ·linarith only[J,D,C,f,O,N,K,A,B,x,m,n,j,hs,hL,F,P,E]
    ·linarith only[J,D,C,R,O,N,K,A,W,o,j,hk,hL,F,P,E]
   ·rcases nu with E|E
    ·linarith only[J,D,C,f,O,N,K,A,B,x,m,n,j,hs,F,P,V,E]
    ·linarith only[J,D,C,R,O,N,K,A,W,o,j,hk,F,P,V,E]
   ·rcases nu with E|E
    ·linarith only[J,D,C,f,O,N,K,A,B,x,m,n,j,hs,F,P,V,E]
    ·linarith only[J,D,C,R,O,N,K,A,W,o,j,hk,F,P,V,E]
   ·rcases nu with E|E
    ·linarith only[J,C,h.q.hs,O,N,K,A,B,x,d,m,n,hk,rv,lmu,I,U,E]
    ·rcases uca nuq with Q|⟨Q,l⟩
     ·linarith only[J,D,C,R,O,N,K,A,W,o,hk,I,F,U,E,Q]
     ·rcases step53 k (0) with S|S
      ·linarith only[J,C,h.q.hr,O,N,K,A,un,W,d,hk,I,F,U,S]
      ·linarith only[J,C,K,A,B,re,W,ur,hk,rv,I,F,U,S]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with F|F
   ·linarith only[D,C,f,O,N,K,A,B,x,d,m,n,s,hs,lmu,I,y,F]
   ·rcases uca nuq with E|⟨E,YA⟩
    ·linarith only[D,C,R,O,N,K,A,W,o,s,hk,lmu,I,y,F,E]
    ·rcases h.vCases with Q|⟨Q,l,YD,YC,YB,g⟩
     ·rcases step53 k (0) with S|S
      ·linarith only[C,h.q.hr,K,A,re,un,W,uk,s,hk,I,y,F,E,Q]
      ·linarith only[C,K,A,B,W,ur,d,s,hk,I,y,F,E,Q,S]
     ·linarith only[D,C,O,N,K,A,B,s,hk,rv,I,y,E,YA,Q,g]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,g,uv,s,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.pay.pole.1
  have D:=h.q.he.2
  have E:=h.q.hc
  have F:=h.q.hv.1
  have I:=h.pay.pos
  have J:=h.q.hi
  have P:=h.cz
  have R:=h.q.hL
  have f:=high.w2
  have j:=h.b0
  have x:=h.q.hv.2
  have d:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨l,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with K|⟨K,o⟩|⟨K,o⟩|⟨K,o⟩
  ·specialize one K
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨C,M,N,YA⟩|⟨C,M,N⟩|⟨C,M,N⟩|⟨C,M⟩|⟨C,M,N,YA⟩|⟨C,M,N⟩|⟨C,M,N,_⟩|⟨C,M⟩
   ·linarith only[F,x,h.q.ha,j,h.so,hg,hw,A,C]
   ·linarith only[F,x,h.q.ha,j,h.so,hg,hw,A,C]
   ·linarith only[E,D,F,j,P,I,B,g,s,hg,hw,A,la,C,M,N]
   ·rcases ubS h.q.hp (by decide) (57) with O|O
    ·linarith only[E,R,D,F,j,P,I,B,s,yn,ya,hg,A,la,C,M,O]
    ·linarith only[E,R,d,J,j,h.so,P,I,g,s,ie,A,K,C,M,O]
   ·rcases h.vCases with O|⟨O,n,YK,YJ,YG,YE⟩
    ·rcases ubS h.q.hp (by decide) (50) with Q|Q
     ·linarith only[D,F,x,h.q.ha,j,h.so,hg,A,C,Q]
     ·linarith only[E,J,F,j,P,I,g,s,yn,ya,A,la,K,C,M,YA,Q]
    ·linarith only[E,D,J,j,h.so,P,I,B,hg,A,C,M,YA,O,n,YE]
   ·rcases ubS h.q.hp (by decide) (44) with O|O
    ·linarith only[E,R,D,F,j,P,I,B,s,yn,ya,hg,A,la,C,N,O]
    ·rcases h.vCases with Q|⟨Q,S,m,W,YC,YI⟩
     ·rcases step53 e (0) with U|U
      ·rcases step53 k (83) with V|V
       ·linarith only[F,j,h.so,ie,C,O,U,V]
       ·linarith only[E,R,J,P,I,g,s,ie,A,K,C,N,O,U,V]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with V|V
       ·linarith only[E,R,J,P,I,g,s,ay,A,K,C,N,O,Q,U,V]
       ·linarith only[E,R,J,j,h.so,P,I,g,s,A,K,C,N,O,Q,U]
     ·linarith only[E,R,J,P,I,B,ie,A,K,C,N,O,Q,S,YI]
   ·rcases h.vCases with O|⟨O,n,YK,YJ,YG,YE⟩
    ·rcases h.ubv high with ⟨Q,S⟩|⟨Q,S,m,W⟩|⟨Q,S,m,W⟩|⟨Q,S,m,W,YC⟩|⟨Q,S,m,W,YC⟩
     ·linarith only[E,d,J,F,P,h.pay.floor,s,A,f,l,K,C,M,N,S]
     ·rcases ubS h.q.hp (by decide) (42) with U|U
      ·linarith only[E,F,x,P,g,yn,ya,l,K,C,M,N,Q,m,W,U]
      ·linarith only[E,d,J,P,g,A,K,C,M,N,O,Q,S,W,U]
     ·rcases h.ueM high with ⟨U,YB⟩|U|⟨U,YB,YF,YD⟩|⟨U,YB,YF,YD⟩
      ·linarith only[Q,U]
      ·rcases ubS h.q.hp (by decide) (42) with V|V
       ·linarith only[D,h.q.ha,hg,l,O,S,V]
       ·linarith only[J,A,K,O,S,m,U,V]
      ·linarith only[E,J,P,g,A,K,C,M,N,O,Q,S,YB,YF,YD]
      ·rcases ubS h.q.hp (by decide) (42) with V|V
       ·linarith only[D,x,hg,l,S,YB,V]
       ·linarith only[E,D,J,P,g,high.w5,l,K,C,M,N,O,Q,YD,V]
     ·rcases ubS h.q.hp (by decide) (43) with U|U
      ·linarith only[E,F,P,g,ie,A,l,K,C,M,N,Q,S,W,U]
      ·linarith only[E,d,P,g,ie,A,high.w5,K,C,M,N,O,Q,W,U]
     ·linarith only[E,d,F,P,g,ie,A,l,K,C,M,N,Q,S,W]
    ·rcases h.ubv high with ⟨Q,S⟩|⟨Q,S,m,W⟩|⟨Q,S,m,W⟩|⟨Q,S,m,W,YC⟩|⟨Q,S,m,W,YC⟩
     ·linarith only[YG,Q]
     ·linarith only[E,D,J,P,B,A,f,K,C,M,N,O,n,YE,W]
     ·linarith only[D,J,f,O,n,m]
     ·linarith only[ie,f,O,n,S]
     ·linarith only[ie,f,O,n,S]
   ·rcases se K C with ⟨O,n⟩|O
    ·simp only at n
     linarith only[E,R,D,J,P,B,h.pay.floor,un,s,A,f,l,K,C,M]
    ·linarith only[E,R,D,J,P,B,h.pay.floor,un,s,A,f,l,K,M,O]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[R,D,J,F,j,P,I,B,s,yn,ya,A,l,la,K,o,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[R,D,J,F,j,P,I,B,s,yn,ya,cm,A,l,la,K,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases ubV hb0 (by decide) (26) with YH|YH
   ·linarith only[R,D,J,F,j,P,I,B,s,yn,ya,A,l,la,K,o,y]
   ·linarith only[R,D,J,P,B,h.pay.floor,un,s,cm,A,f,l,o,y,YH]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6190 (z:Site74) (pay:∀ (d:Line53),ub6 .a 128 d → 0≤T0 128 z d):F6190 z:=by
 have h:=pay ⟨34763378,34763378,-8772946,5660207,13695264,-19355332,1273677,0,12054271,8772976,438649,7484440,-12934008,4018089,722229,0,669680⟩ ⟨by decide,by decide,by decide,cast76xb7k125⟩
 dsimp only [F6190,holds,coords,R6190,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xu598k27:EvenRules53 128 ⟨72112121,66954390,-114359178,34019157,23160557,-57179574,-32934779,4887147,8689965,124133499,0,2639061,120,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,O,um,P,uv,av,x,ur,ue,R,ya,V,cm,rb⟩:=h.basics
  have A:=h.q.hc
  have B:=h.pay.pole.1
  have C:=h.q.hi
  have D:=h.q.he.2
  have L:=h.bi
  have S:=h.so
  have f:=h.b0
  have l:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨U,W,m,o,d,j,ar⟩:=h.noG hz
  rcases cost with M|M|M
  ·rcases h.vCases with J|⟨J,Q,YB,YA,g,n⟩
   ·rcases h.ucJ with ⟨K,F⟩|⟨K,F⟩|⟨K,F,I,N⟩|⟨K,F,I,N⟩|⟨K,F,I,N⟩|⟨K,F,I,N⟩|⟨K,F,I,N⟩
    ·linarith only[A,C,l,L,S,x,R,V,m,j,M,K]
    ·rcases ubS h.q.hp (by decide) (0) with E|E
     ·rcases step53 i (0) with G|G
      ·linarith only[A,l,h.q.hr,f,L,O,P,R,m,M,E]
      ·rcases step53 k (-1) with s|s
       ·linarith only[A,h.q.hv.2,h.q.hr,h.q.hK,S,B,x,V,U,M,F,G]
       ·linarith only[A,h.q.hv.2,L,B,R,U,W,M,E,G,s]
     ·linarith only[A,D,C,f,S,O,P,V,M,J,F,E]
    ·rcases ubS h.q.hp (by decide) (0) with E|E
     ·linarith only[D,M,F,I,E]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with G|G
      ·linarith only[A,C,L,O,P,V,j,M,J,F,E,G]
      ·linarith only[A,D,f,S,O,P,ya,U,M,J,F,G]
    ·rcases ubS h.q.hp (by decide) (0) with E|E
     ·linarith only[D,M,F,I,E]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with G|G
      ·linarith only[A,C,L,O,P,V,j,M,J,F,E,G]
      ·linarith only[A,D,C,f,S,O,P,M,J,E,G]
    ·rcases ubS h.q.hp (by decide) (0) with E|E
     ·linarith only[D,M,F,I,E]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with G|G
      ·linarith only[A,C,L,O,P,V,j,M,J,F,E,G]
      ·linarith only[A,D,C,f,S,O,P,M,J,E,G]
    ·rcases ubS h.q.hp (by decide) (0) with E|E
     ·linarith only[D,M,F,I,E]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with G|G
      ·linarith only[A,C,L,O,P,V,j,M,J,F,E,G]
      ·linarith only[A,D,C,f,S,O,P,M,J,E,G]
    ·rcases ubS h.q.hp (by decide) (0) with E|E
     ·linarith only[D,M,F,I,E]
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with G|G
      ·linarith only[A,C,L,O,P,V,j,M,J,F,E,G]
      ·linarith only[A,D,C,f,S,O,P,M,J,E,G]
   ·rcases h.ucJ with ⟨K,F⟩|⟨K,F⟩|⟨K,F,I,N⟩|⟨K,F,I,N⟩|⟨K,F,I,N⟩|⟨K,F,I,N⟩|⟨K,F,I,N⟩
    ·linarith only[g,K]
    ·linarith only[A,h.q.he.1,C,L,B,O,R,W,M,J,Q,F]
    ·linarith only[A,C,L,B,R,U,o,M,J,Q,n,I]
    ·linarith only[A,C,L,B,O,R,U,W,o,J,Q,I]
    ·linarith only[A,C,L,B,R,U,o,M,J,Q,n,I]
    ·linarith only[A,C,L,B,R,U,o,M,J,Q,n,I]
    ·linarith only[A,C,L,B,O,R,U,W,o,J,Q,I]
  ·linarith only[A,h.q.he.1,C,l,L,B,P,R,V,m,j,M]
  ·linarith only[A,D,C,f,S,B,x,R,U,d,M]
 ·intro k r e w a H G c b v i p T u h lev hb0 I K hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨W,R,S,M,P,n,U,Q,V,F,O,m,j,f⟩:=h.basics
  have A:=h.pay.pole.1
  have C:=h.q.hi
  have D:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases h.vCases with J|⟨J,x,N,s,o,L⟩
  ·rcases ubV hb0 (by decide) (0) with B|B
   ·linarith only[D,h.q.he.1,C,h.q.hK,h.b0,h.so,A,M,F,I,hw,J]
   ·linarith only[D,h.q.he.1,C,h.b0,h.so,A,M,F,I,hw,J,B]
  ·rcases ubV hb0 (by decide) (0) with B|B
   ·linarith only[D,C,h.b0,h.so,A,F,I,K,J,N,L,B]
   ·rcases ubS h.q.hp (by decide) (61) with E|E
    ·linarith only[D,C,h.q.hv.2,h.bi,A,F,I,K,hw,L,B,E]
    ·linarith only[D,C,h.b0,h.so,A,F,I,K,hw,J,L,E]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,U,uv,av,uk,ur,ue,m,ya,s,cm,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=high.eq
  have C:=h.q.he.1
  have D:=h.q.hc
  have F:=h.q.hv.1
  have I:=h.q.hi
  have M:=h.b0
  have N:=h.so
  have P:=h.q.ha
  have Q:=h.q.hv.2
  have R:=h.bi
  have j:=h.q.he.2
  have YA:=high.w5
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have n:=high.hi
  have V:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨x,la,lb⟩:=h.peak high.toHigh53
  rcases ubV hb0 (by decide) (2) with S|S
  ·rcases ubS h.q.hp (by decide) (51) with L|L
   ·rcases step53 i (0) with E|E
    ·rcases step53 e (0) with K|K
     ·linarith only[F,P,M,N,n,B,S,L,E,K]
     ·rcases ubS h.q.hp (by decide) (50) with J|J
      ·linarith only[j,F,P,M,n,B,la,S,E,J]
      ·linarith only[M,N,un,U,m,cm,n,B,la,S,L,E,K]
    ·rcases ubS h.q.hp (by decide) (50) with K|K
     ·linarith only[j,F,Q,P,M,N,n,B,S,K]
     ·rcases h.bucket n with J|⟨J,YB⟩|⟨J,YB⟩|⟨J,YB⟩
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with O|O
       ·linarith only[D,F,M,N,un,U,s,V,B,E,K,J,O]
       ·linarith only[D,F,M,N,un,U,n,V,S,E,K,O]
      ·linarith only[j,F,Q,P,h.q.hs,B,S,L,J]
      ·linarith only[j,F,Q,P,h.q.hs,B,S,L,J]
      ·linarith only[j,F,Q,P,h.q.hs,B,S,L,J]
   ·rcases h.bucket n with E|⟨E,f⟩|⟨E,f⟩|⟨E,f⟩
    ·rcases h.vCases with K|⟨K,YD,YJ,YI,YH,YC⟩
     ·rcases ubV hb0 (by decide) (1) with J|J
      ·linarith only[D,F,M,N,A,U,m,ya,n,V,hw,B,J]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with O|O
       ·linarith only[D,C,I,R,A,U,s,B,L,E,K,J,O]
       ·rcases step53 k (77) with W|W
        ·linarith only[D,F,M,N,un,U,s,V,B,L,E,J,W]
        ·rcases ubS h.q.hp (by decide) (52) with g|g
         ·linarith only[D,C,I,R,A,U,n,S,K,O,W,g]
         ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (2) with d|d
          ·linarith only[D,C,I,R,A,U,s,B,E,K,J,g,d]
          ·linarith only[D,C,I,M,N,A,U,n,S,K,W,d]
     ·linarith only[D,I,M,N,A,m,V,B,L,E,K,YD,YC]
    ·linarith only[F,M,N,A,U,m,V,hw,B,la,S,E,f]
    ·linarith only[F,Q,P,M,N,hw,B,S,E]
    ·linarith only[F,Q,P,M,N,hw,B,S,E]
  ·rcases h.bucket n with L|⟨L,o⟩|⟨L,o⟩|⟨L,o⟩
   ·rcases h.vCases with E|⟨E,f,YG,YF,YE,l⟩
    ·rcases high.step66 (0) I C A with K|K|K
     ·rcases ubS h.q.hp (by decide) (42) with J|J
      ·linarith only[D,P,R,A,U,m,V,B,x,S,L,E,J]
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with O|O
       ·linarith only[D,C,I,R,A,U,s,B,S,L,E,J,O]
       ·rcases ubS h.q.hp (by decide) (43) with W|W
        ·linarith only[D,R,U,ya,V,B,x,S,L,E,K,O,W]
        ·linarith only[D,C,R,U,s,V,B,YA,S,L,E,K,W]
     ·rcases ubS h.q.hp (by decide) (42) with J|J
      ·linarith only[D,Q,R,A,un,av,m,n,B,x,S,K,J]
      ·linarith only[D,C,I,R,A,un,av,m,B,S,L,K,J]
     ·rcases ubS h.q.hp (by decide) (43) with J|J
      ·linarith only[D,R,A,U,s,V,YA,x,S,L,E,K,J]
      ·rcases high.step66 (1) I C A with O|O|O
       ·linarith only[D,C,R,U,s,V,B,YA,S,L,E,J,O]
       ·linarith only[D,C,I,R,A,U,s,B,S,L,E,J,O]
       ·linarith only[D,C,R,A,U,s,V,B,YA,S,L,E,O]
    ·linarith only[D,I,R,A,m,V,B,high.w2,S,L,E,f,l]
   ·linarith only[C,I,M,N,A,U,m,V,B,x,la,L,o]
   ·rcases ubV hb0 (by decide) (7) with E|E
    ·linarith only[C,I,M,N,A,U,m,cm,V,B,la,L,E]
    ·linarith only[C,I,M,N,A,U,m,cm,V,B,x,la,L]
   ·rcases h.vCases with E|⟨E,f,YG,YF,YE,l⟩
    ·rcases ubV hb0 (by decide) (13) with K|K
     ·linarith only[C,I,M,N,A,U,m,B,high.w2,x,o,E,K]
     ·linarith only[C,I,P,M,N,A,U,m,cm,B,x,E,K]
    ·linarith only[I,M,N,A,m,cm,V,B,high.w2,o,E,f,l]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6207 (z:Site74) (pay:∀ (d:Line53),ub6 .even 128 d → 0≤T0 128 z d):F6207 z:=by
 have h:=pay ⟨72112121,66954390,-114359178,34019157,23160557,-57179574,-32934779,4887147,8689965,124133499,0,2639061,120,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,cast76xu598k27⟩⟩
 dsimp only [F6207,holds,coords,R6207,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem jet76db183k32:JRulesB72 .d .psi 1024 ⟨4000000500,4000000500,-3999999980,1035244370,2215887017,-3251131246,-597108527,0,68370809,4000000010,54411763,809389214,-1323725295,4342779,125748300,8057052,29226522⟩ 88920392 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jet _ _ _
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,m,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.q.hc
  have D:=h.q.hL
  have E:=h.q.hv.1
  have F:=h.q.hX
  have I:=h.q.hi
  have J:=h.limit
  have M:=h.cz
  have N:=h.q.he.2
  have S:=h.pay.pos
  have j:=h.q.hr
  have g:=h.pay.pole.1
  have YE:=h.q.hv.2
  have YF:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨d,V,Q,kz,YC,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨C,G,x,s⟩|⟨C,G⟩|⟨C,G⟩|⟨C,G⟩|⟨C,G⟩
  ·rcases uqn (mix) C (by decide) with ⟨o,O,YB,YA⟩|⟨o,O,YB,YA,YH⟩
   ·rcases ubS h.q.hp (by decide) (0) with K|K
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with P|P
     ·rcases h.ucJ with ⟨W,n⟩|⟨W,n⟩|⟨W,n,l,YD⟩|⟨W,n,l,YD⟩|⟨W,n,l,YD⟩|⟨W,n,l,YD⟩|⟨W,n,l,YD⟩
      ·linarith only[A,B,I,E,h.q.hs,M,S,re,V,Q,C,G,x,s,YA,W]
      ·rcases step53 i (0) with YG|YG
       ·linarith only[A,B,j,h.b0,h.bi,M,S,re,un,m,V,Q,C,G,x,s,YA]
       ·linarith only[A,B,E,j,M,S,g,d,V,hz.hw,C,G,x,s,YA,YG]
      ·linarith only[A,N,C,K,n,l]
      ·linarith only[A,N,C,K,n,l]
      ·linarith only[A,N,C,K,n,l]
      ·linarith only[A,N,C,K,n,l]
      ·linarith only[A,N,C,K,n,l]
     ·linarith only[A,B,I,E,M,S,g,J,re,ya,V,Q,C,G,x,s,YA,P]
    ·linarith only[A,B,I,h.b0,h.so,M,S,g,m,d,V,C,G,x,s,YA,K]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with K|K
    ·linarith only[A,B,I,h.b0,h.so,S,g,un,ue,V,Q,C,G,x,s,YA,YH]
    ·linarith only[A,B,N,I,S,J,m,ya,d,V,Q,C,G,x,s,YA,YH,K]
  ·rcases uhz (mix) C (by decide) with ⟨o,O⟩|⟨o,O,YB⟩
   ·rcases ubS h.q.hp (by decide) (0) with K|K
    ·rcases h.ucJ with ⟨P,U⟩|⟨P,U⟩|⟨P,U,f,R⟩|⟨P,U,f,R⟩|⟨P,U,f,R⟩|⟨P,U,f,R⟩|⟨P,U,f,R⟩
     ·linarith only[A,B,D,F,E,YE,j,M,h.pay.floor,yn,ya,V,Q,C,G,O,K,U]
     ·linarith only[A,B,D,F,N,M,J,un,m,rb,d,V,C,G,O,K,U]
     ·rcases h.ucM with W|W|W|W|⟨W,n⟩|W|W|W
      ·linarith only[A,P,W]
      ·linarith only[A,U,W]
      ·linarith only[A,B,D,F,I,E,j,M,m,Q,C,G,O,K,P,R,W]
      ·linarith only[A,B,D,F,I,E,j,M,J,m,Q,C,G,O,K,P,W]
      ·linarith only[A,B,D,F,I,E,j,M,J,re,m,Q,C,G,O,P,n]
      ·linarith only[A,B,D,F,I,E,j,M,m,Q,C,G,O,K,P,f,W]
      ·linarith only[A,B,D,F,I,E,j,M,J,re,m,Q,C,G,O,P,W]
      ·linarith only[A,B,D,F,I,E,j,M,J,m,Q,C,G,O,K,P,W]
     ·linarith only[A,B,D,F,N,I,M,J,re,un,m,V,Q,C,G,O,R]
     ·linarith only[A,B,D,F,I,E,M,re,m,Q,hz.hw,C,G,O,P,f,R]
     ·linarith only[A,B,D,F,N,I,M,J,un,m,V,Q,C,G,O,K,R]
     ·linarith only[A,B,D,F,N,I,M,J,un,m,V,Q,C,G,O,K,R]
    ·rcases h.ucJ with ⟨P,U⟩|⟨P,U⟩|⟨P,U,f,R⟩|⟨P,U,f,R⟩|⟨P,U,f,R⟩|⟨P,U,f,R⟩|⟨P,U,f,R⟩
     ·linarith only[A,B,D,F,YE,M,h.pay.floor,um,d,Q,az,hz.hw,C,G,O,K,U]
     ·linarith only[A,B,D,F,I,M,J,un,m,uv,rb,d,C,G,O,K,U]
     ·linarith only[A,B,D,F,YF,I,E,M,J,m,Q,C,G,O,K,P,R]
     ·linarith only[A,B,D,F,I,M,J,un,m,uv,d,Q,C,G,O,K,R]
     ·linarith only[A,B,D,F,I,M,m,d,Q,az,C,G,O,K,P,f,R]
     ·linarith only[A,B,D,F,I,M,J,un,m,uv,d,Q,C,G,O,K,R]
     ·linarith only[A,B,D,F,I,M,J,un,m,d,V,Q,C,G,O,K,R]
   ·linarith only[A,B,D,F,E,um,m,rb,d,V,Q,hz.hw,C,G,O,YB]
  ·obtain ⟨o,O⟩:=ugc (mix) C (by decide)
   rcases h.noGPay with K|⟨K,YI⟩|K
   ·linarith only[A,YF,E,YE,h.b0,h.so,az,hz.hw,C,K]
   ·linarith only[A,B,D,F,E,M,h.pay.floor,un,d,V,Q,az,hz.hw,C,G,O,YI]
   ·rcases h.ucJ with ⟨P,U⟩|⟨P,U⟩|⟨P,U,f,R⟩|⟨P,U,f,R⟩|⟨P,U,f,R⟩|⟨P,U,f,R⟩|⟨P,U,f,R⟩
    ·linarith only[A,B,D,F,E,M,un,d,V,Q,az,hz.hw,C,G,O,K,U]
    ·linarith only[A,B,D,F,N,I,M,J,un,m,d,V,C,G,O,K,U]
    ·linarith only[A,B,D,F,YF,I,E,M,J,un,m,V,Q,C,G,O,R]
    ·linarith only[A,B,D,F,N,I,E,M,J,un,m,V,Q,C,G,O,R]
    ·linarith only[A,B,D,F,E,j,M,re,un,m,ue,Q,C,G,O,f,R]
    ·linarith only[A,B,D,F,N,I,M,J,un,m,d,V,Q,C,G,O,R]
    ·linarith only[A,B,D,F,N,I,M,J,un,m,d,V,Q,C,G,O,R]
  ·obtain ⟨o,O⟩:=ugT (mix) C (by decide)
   linarith only[A,B,D,F,YF,E,YE,M,um,m,rb,V,Q,C,G,O]
  ·rcases uqo (mix) C (by decide) with ⟨o,O,YB⟩|⟨o,O,YB⟩|⟨o,O⟩
   ·rcases ubS h.q.hp (by decide) (127) with K|K
    ·linarith only[A,E,d,YC,C,K]
    ·linarith only[A,B,D,I,h.b0,h.so,M,S,m,uv,d,kz,G,o,O,YB,K]
   ·rcases ubS h.q.hp (by decide) (127) with K|K
    ·linarith only[A,E,d,YC,C,K]
    ·linarith only[A,B,D,F,I,h.b0,h.so,S,m,uv,d,kz,G,o,O,YB,K]
   ·rcases ubS h.q.hp (by decide) (255) with K|K
    ·linarith only[A,E,d,YC,o,K]
    ·linarith only[A,B,D,F,N,I,M,S,m,uk,d,kz,YC,G,O,K]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 S U hw hf hp cost mix jet
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,d,um,s,j,V,l,ur,ue,n,o,ay,R,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pole.1
  have D:=h.pay.pos
  have E:=h.q.hi
  have F:=h.q.hX
  have M:=h.q.hL
  have O:=h.cz
  have W:=h.q.hv.2
  have f:=h.q.he.1
  have m:=h.b0
  have x:=h.so
  have g:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside S hw hf
  obtain ⟨cost,more⟩:=cost
  simp only[ubq,psiSpec] at mix
  rcases cost with ⟨C,I⟩|⟨C,I⟩|⟨C,I,Q⟩|⟨C,I,Q⟩|⟨C,I⟩
  ·rcases ulh (ucN mix hp) C (by decide) with ⟨N,K⟩|⟨N,K,P⟩
   ·rcases hf with J|J
    ·linarith only[A,M,F,E,W,O,D,B,h.pay.floor,d,V,l,R,S,U,I,K,J]
    ·linarith only[A,M,F,f,E,g,m,x,O,D,B,V,n,o,R,S,C,I,K,J]
   ·rcases hf with J|J
    ·linarith only[A,M,F,E,m,x,O,D,B,s,j,R,S,U,I,N,P,J]
    ·linarith only[A,M,F,f,E,g,m,x,O,D,B,V,n,o,R,S,C,I,P,J]
  ·obtain ⟨N,K,P⟩:=uet (ucN mix hp) C (by decide)
   rcases hf with J|J
   ·linarith only[A,M,F,E,m,x,O,D,B,s,j,R,S,U,C,I,P,J]
   ·linarith only[A,M,F,f,E,g,m,x,O,D,B,V,n,o,R,S,C,I,P,J]
  ·rcases umh (ucN mix hp) C (by decide) with ⟨N,K,P⟩|⟨N,K⟩
   ·rcases hf with J|J
    ·linarith only[A,F,E,m,x,O,D,B,s,j,R,S,U,C,Q,K,P,J]
    ·linarith only[A,F,f,E,m,O,D,B,d,V,R,S,U,ef,Q,N,K,P,J]
   ·linarith only[A,M,F,E,W,O,B,h.pay.floor,j,V,R,U,hw,gr,her,Q,N,K]
  ·obtain ⟨N,K⟩:=uqh (ucN mix hp) C (by decide)
   linarith only[A,M,F,E,W,O,B,h.pay.floor,j,V,R,U,hw,gr,her,C,Q,K]
  ·obtain ⟨N,K⟩:=uqi (ucN mix hp) C (by decide)
   linarith only[A,M,F,E,W,O,B,h.pay.floor,j,V,R,U,hw,gr,her,C,I,K]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev U S hk hs hv hL hX cost mix jet logs
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,d,l,P,n,m,g,o,ue,f,j,ay,s,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=h.pay.pos
  have C:=h.pay.pole.1
  have D:=h.q.hi
  have E:=h.q.hc
  have J:=h.so
  have K:=h.cz
  have N:=h.b0
  have O:=h.q.he.1
  have x:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
  rcases h.step U with I|I
  ·specialize eqn I
   simp only[Mode53.spec,ubL,ubM] at eqn
   specialize eqn2 I
   simp only[ubq,psiSpec] at eqn2
   rcases uz3 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wx0,wx1⟩,⟨wx2,wx3⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2,wx3⟩,⟨wx4,wx5,wx6,wx7⟩⟩|⟨⟨wx0,wx1,wx2⟩,⟨wx3,wx4,wx5⟩⟩
   ·rcases nu with F|F
    ·rcases ubS h.q.hp (by decide) (537) with Q|Q
     ·linarith only[A,E,h.q.he.2,x,N,J,K,B,P,m,f,j,U,hs,hL,hX,wx0,wx1,wx3,F,Q]
     ·rcases step53 k (358) with V|V
      ·linarith only[A,E,x,N,J,K,B,P,n,S,hk,hL,hX,I,wx1,wx3,Q,V]
      ·linarith only[A,E,D,N,J,K,B,P,m,S,hs,hL,hX,I,wx0,wx1,wx3,F,Q,V]
    ·linarith only[A,E,D,N,J,K,B,C,P,n,U,S,hs,hL,hX,wx0,wx1,wx3,F]
   ·rcases nu with F|F
    ·linarith only[A,E,O,D,N,J,K,B,P,m,f,j,U,S,hs,wx0,wx1,wx2,wx3,wx7,F]
    ·linarith only[A,E,D,N,J,K,B,C,P,n,U,S,hs,wx0,wx1,wx2,wx3,wx7,F]
   ·rcases nu with F|F
    ·linarith only[A,E,O,D,N,J,K,B,P,m,f,j,U,S,hs,wx0,wx1,wx2,wx3,wx7,F]
    ·linarith only[A,E,D,N,J,K,B,C,P,n,U,S,hs,wx0,wx1,wx2,wx3,wx7,F]
   ·rcases nu with F|F
    ·linarith only[A,E,D,N,J,K,B,C,d,o,f,j,S,hs,rv,lmu,xmu,I,wx2,wx5,F]
    ·linarith only[A,E,O,D,h.q.hs,N,J,K,B,P,g,hs,rv,I,wx0,wx1,wx2,wx5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y71:-3072+3*U67≤yT:=by linarith only[y,um67]
   have w71:-2048+2*U67≤yW:=by linarith only[y2,ur67]
   rcases nu with W|W
   ·linarith only[A,O,D,x,N,J,K,B,C,m,f,j,s,hs,hL,hX,lmu,I,y71,w71,W]
   ·linarith only[A,O,D,N,J,K,B,C,P,o,s,hk,rv,lmu,xmu,I,y71,w71,W]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY jr jm logs ex
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,d,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=le_max_right (T-2) 0
  have B:=high.eq
  have E:=h.q.hX
  have F:=h.q.he.1
  have I:=h.q.hv.1
  have J:=h.q.hi
  have K:=h.q.hL
  have M:=h.q.hc
  have N:=h.cz
  have O:=h.pay.pos
  have Q:=h.pay.pole.1
  have U:=high.w2
  have o:=h.b0
  have x:=h.so
  have YB:=h.q.hv.2
  have YI:=h.q.he.2
  have YO:=high.w5
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have g:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with D|⟨D,n⟩|⟨D,n⟩|⟨D,n⟩
  ·specialize one D
   simp only[Main,Mode53.spec,ubL,ubM] at one
   have extra:=mainY D
   simp only[Main,ubq,psiSpec] at extra
   rcases one with ⟨C,R,S,YK⟩|⟨C,R,S⟩|⟨C,R,S⟩|⟨C,R⟩|⟨C,R,S,YK⟩|⟨C,R,S⟩|⟨C,R,S,_⟩|⟨C,R⟩
   ·obtain ⟨f,W,m,YA⟩:=compatibleMain67x0 (extra) C (by decide)
    linarith only[A,I,YB,h.q.ha,o,x,hg,hw,B,C]
   ·obtain ⟨f,W,m⟩:=compatibleMain67x1 (extra) C (by decide)
    linarith only[A,I,YB,h.q.ha,o,x,hg,hw,B,C]
   ·obtain ⟨f,W,m⟩:=uqj (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (511) with P|P
    ·linarith only[A,YI,I,YB,h.q.ha,o,x,hg,B,C,P]
    ·linarith only[A,I,YB,o,x,g,hw,C,P]
   ·have ineq:=ex rfl rfl D C
    obtain ⟨f,W⟩:=uqk (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (460) with P|P
    ·linarith only[A,M,K,E,I,o,x,N,O,Q,un,av,hg,B,la,C,R,ineq,P]
    ·linarith only[A,M,K,E,F,J,o,x,N,O,d,av,g,B,D,C,R,ineq,P]
   ·obtain ⟨f,W,m,YA⟩:=uql (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (409) with P|P
    ·linarith only[A,M,I,o,x,N,O,Q,un,av,hg,B,la,C,R,S,YK,YA,P]
    ·linarith only[A,M,F,J,o,x,N,O,d,av,g,B,D,C,R,S,YK,YA,P]
   ·obtain ⟨f,W,m⟩:=uqm (extra) C (by decide)
    rcases ubS h.q.hp (by decide) (358) with P|P
    ·rcases step53 i (0) with V|V
     ·linarith only[A,M,K,I,o,N,O,Q,av,yn,ya,hg,B,la,C,R,S,m,P,V]
     ·rcases ubS h.q.hp (by decide) (357) with YD|YD
      ·linarith only[A,YI,I,YB,h.q.ha,o,x,hg,B,C,YD]
      ·rcases h.ueM high with ⟨YC,YG⟩|YC|⟨YC,YG,YL,YJ⟩|⟨YC,YG,YL,YJ⟩
       ·linarith only[A,M,K,I,o,x,N,O,av,g,B,D,C,R,S,m,V,YD,YC]
       ·linarith only[A,M,K,I,N,O,d,av,g,B,D,C,R,S,m,V,YD,YC]
       ·linarith only[A,YI,I,YB,o,x,hg,B,C,P,YG]
       ·linarith only[A,YI,I,o,x,hg,B,C,P,YL]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with V|V
     ·linarith only[A,M,K,F,J,N,O,d,av,ay,g,B,D,C,R,S,m,P,V]
     ·linarith only[A,M,K,F,J,o,x,N,O,d,av,ya,hg,g,B,C,R,S,m,V]
   ·obtain ⟨f,W,m,_⟩:=uiO (extra) C (by decide)
    rcases h.ubv high with ⟨P,j⟩|⟨P,j,YF,l⟩|⟨P,j,YF,l⟩|⟨P,j,YF,l,YQ⟩|⟨P,j,YF,l,YQ⟩
    ·linarith only[A,M,E,F,J,N,h.pay.floor,av,g,B,U,lm,D,C,R,S,m,j]
    ·rcases ubS h.q.hp (by decide) (341) with V|V
     ·linarith only[A,M,E,I,N,d,yn,ya,B,U,lm,D,C,R,S,m,P,l,V]
     ·rcases step53 p (3399) with YD|YD
      ·rcases h.ueM high with ⟨YC,YG⟩|YC|⟨YC,YG,YL,YJ⟩|⟨YC,YG,YL,YJ⟩
       ·linarith only[A,YI,un,B,D,C,P,j,V,YD,YG]
       ·linarith only[A,M,E,I,N,d,g,B,D,C,R,S,m,P,l,V,YD,YC]
       ·linarith only[A,M,E,J,N,d,g,B,D,C,R,S,m,P,j,YF,V,YJ]
       ·linarith only[A,M,E,J,N,d,g,B,D,C,R,S,m,P,j,YF,V,YJ]
      ·linarith only[A,M,E,J,N,d,g,B,D,C,R,S,m,P,j,YF,V,YD]
    ·linarith only[A,M,E,J,N,d,g,U,YO,lm,D,C,R,S,m,P,j,l]
    ·linarith only[A,M,E,F,J,N,d,g,B,lm,D,C,R,S,m,P,j,l]
    ·linarith only[A,M,E,F,J,N,d,g,B,lm,D,C,R,S,m,P,j,l]
   ·obtain ⟨f,W⟩:=ued (extra) C (by decide)
    rcases se D C with ⟨P,j⟩|P
    ·simp only at j
     rcases h.ubv high with ⟨V,YE⟩|⟨V,YE,YN,YH⟩|⟨V,YE,YN,YH⟩|⟨V,YE,YN,YH,YP⟩|⟨V,YE,YN,YH,YP⟩
     ·linarith only[A,M,K,E,F,J,N,h.pay.floor,av,g,B,U,lm,D,C,W,j,YE]
     ·linarith only[A,M,K,E,F,J,I,N,d,B,U,D,C,W,j,V,YE,YH]
     ·linarith only[A,M,K,E,J,N,d,g,U,YO,lm,D,C,W,j,V,YE,YH]
     ·linarith only[A,M,K,E,F,J,N,d,g,B,lm,D,C,W,j,V,YE,YH]
     ·linarith only[A,M,K,E,F,J,N,d,g,B,lm,D,C,W,j,V,YE,YH]
    ·linarith only[A,M,K,E,F,N,Q,h.pay.floor,d,av,g,B,U,lm,D,R,W,P]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb2 D with s|⟨s,YM⟩|s
   ·linarith only[A,K,E,F,J,I,o,N,O,Q,d,av,B,la,D,n,y,y2,s]
   ·rcases ubS h.q.hp (by decide) (716) with f|f
    ·linarith only[A,E,I,o,x,N,O,Q,un,av,B,la,D,n,y,y2,s,YM,f]
    ·linarith only[A,E,F,J,o,x,N,O,d,av,g,B,D,n,y,y2,s,YM,f]
   ·rcases h.ubv high with ⟨f,W⟩|⟨f,W,m,YA⟩|⟨f,W,m,YA⟩|⟨f,W,m,YA,YR⟩|⟨f,W,m,YA,YR⟩
    ·linarith only[A,K,E,F,J,N,h.pay.floor,av,g,B,U,lm,D,n,y,y2,s,W]
    ·linarith only[A,K,E,F,J,I,N,d,B,U,D,n,y,y2,s,f,W,YA]
    ·rcases h.ueM high with ⟨P,j⟩|P|⟨P,j,YF,l⟩|⟨P,j,YF,l⟩
     ·linarith only[A,f,P]
     ·linarith only[A,K,E,J,N,d,B,U,lm,D,n,y,y2,s,f,W,YA,P]
     ·linarith only[A,K,E,J,N,d,g,B,D,n,y,y2,s,f,W,j,YF,l]
     ·linarith only[A,K,E,J,N,d,g,U,YO,lm,D,n,y,y2,s,f,W,l]
    ·rcases ubS h.q.hp (by decide) (683) with P|P
     ·linarith only[A,K,E,I,N,d,g,B,lm,D,n,y,y2,s,f,W,YA,P]
     ·linarith only[A,K,E,F,J,N,d,g,B,YO,D,n,y,y2,s,f,YA,P]
    ·linarith only[A,K,E,F,J,N,d,g,B,lm,D,n,y,y2,s,f,W,YA]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb3 D with s|⟨s,YM,YS⟩|s
   ·linarith only[A,K,E,F,J,I,o,N,O,Q,d,av,cm,B,la,D,y,y2,s]
   ·linarith only[A,F,J,N,O,Q,d,av,cm,B,U,lm,D,y,y2,s,YM,YS]
   ·linarith only[A,K,E,F,N,Q,h.pay.floor,d,av,cm,g,B,U,lm,D,y,y2,s]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[A,K,E,F,J,I,o,x,N,O,Q,av,B,U,la,D,n,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6225 (z:Site74) (J:ℚ) (b:J+2048≤(2*(z.x18-z.x19)+(z.x15-2*z.x19))) (pay:∀ (d:Line53) (C E:ℤ),ule .d .psi 1024 d C E → 0≤d.total 1024 z.db (2*z.dt+z.du) (z.back+z.boost) z.dt z.x14 ((z.x18-z.x19)/2) z.x10 (z.x17+z.x15-z.x19) (z.x15-2*z.x19) (z.x4+z.x5) z.x5 z.x6 (z.x8-z.x27) z.joint z.cr z.xr z.sr+C*z.mix+E*J):F6225 z:=by
 have h:=pay ⟨4000000500,4000000500,-3999999980,1035244370,2215887017,-3251131246,-597108527,0,68370809,4000000010,54411763,809389214,-1323725295,4342779,125748300,8057052,29226522⟩ (88920392) (0) ⟨by decide,by decide,by decide,jet76db183k32⟩
 dsimp only [F6225,holds,coords,R6225,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (4:ℚ)/2*h + (0:ℚ)/2*b
end ProximityPrize.SubmissionBinaryLower.uga.Frame

section
set_option maxHeartbeats 95000000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem cast76xt255k1:Rules53 .g 16 ⟨4000000500,3479520713,-2799416800,784373849,1801064658,-2390182870,-680258489,2,212433850,2016580871,55969110,415192447,-900928180,0,96287867,0,57308536⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨l,P,um,K,uv,av,uk,ur,ue,R,N,U,cm,rb⟩:=h.basics
  have A:=h.q.hv.1
  have B:=h.q.hc
  have C:=h.q.he.1
  have D:=h.q.hL
  have G:=h.bi
  have I:=h.limit
  have S:=h.pay.pos
  have V:=h.q.hi
  have f:=h.b0
  have g:=h.pay.pole.1
  have YA:=h.q.hr
  have YJ:=h.q.hv.2
  have YK:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,m,O,kz,YM,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨E,F,YN,x⟩|⟨E,F⟩|⟨E,F⟩|⟨E,F⟩|⟨E,F⟩
  ·rcases h.ucJ with ⟨J,W⟩|⟨J,W⟩|⟨J,W,s,o⟩|⟨J,W,s,o⟩|⟨J,W,s,o⟩|⟨J,W,s,o⟩|⟨J,W,s,o⟩
   ·linarith only[R,N,U,P,K,B,C,V,G,h.so,S,P,ue,R,O,E,F,x,J]
   ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with M|M
    ·rcases h.noGPay with j|⟨j,YB⟩|j
     ·rcases ubS h.q.hp (by decide) (0) with Q|Q
      ·linarith only[R,N,U,P,K,B,V,G,h.so,S,l,K,R,m,O,E,F,x,J]
      ·linarith only[R,N,U,P,K,B,C,V,G,S,P,K,U,m,E,F,x,W,M,Q]
     ·linarith only[R,N,U,P,K,J,j]
     ·rcases h.vCases with Q|⟨Q,YD,YR,YQ,YP,YO⟩
      ·linarith only[R,N,U,P,K,B,V,h.q.hs,G,S,P,K,ue,R,O,E,F,x,Q]
      ·linarith only[R,N,U,P,K,B,C,V,G,S,g,P,R,m,E,F,x,W,Q,YD]
    ·rcases h.vCases with j|⟨j,YB,YH,YG,YF,YE⟩
     ·linarith only[R,N,U,P,K,B,V,A,G,S,I,l,K,N,O,E,F,x,J,M]
     ·linarith only[R,N,U,P,K,N,M,YB]
   ·linarith only[R,N,U,P,K,B,YK,V,A,G,S,K,N,O,E,F,x,J,W,s]
   ·linarith only[R,N,U,P,K,B,YK,V,A,G,S,K,N,O,E,F,x,J,W,s]
   ·linarith only[R,N,U,P,K,B,YK,V,A,G,S,K,N,O,E,F,x,J,W,s]
   ·linarith only[R,N,U,P,K,B,YK,V,A,G,K,N,O,E,F,x,J,W,s,o]
   ·linarith only[R,N,U,P,K,B,A,G,h.so,K,N,O,az,E,F,x,J,W,s,o]
  ·rcases h.ucJ with ⟨J,W⟩|⟨J,W⟩|⟨J,W,s,o⟩|⟨J,W,s,o⟩|⟨J,W,s,o⟩|⟨J,W,s,o⟩|⟨J,W,s,o⟩
   ·linarith only[R,N,U,P,K,B,D,A,G,S,l,ue,N,m,O,az,hz.hw,E,F,W]
   ·linarith only[R,N,U,P,K,B,D,V,G,h.pay.floor,I,K,N,rb,ez,m,E,F,J,W]
   ·rcases h.ucM with M|M|M|M|⟨M,d⟩|M|M|M
    ·linarith only[R,N,U,P,K,J,M]
    ·linarith only[R,N,U,P,K,W,M]
    ·linarith only[R,N,U,P,K,B,D,C,V,A,YA,G,K,R,O,E,F,J,o,M]
    ·linarith only[R,N,U,P,K,B,D,C,A,f,G,I,K,N,m,O,E,F,J,M]
    ·linarith only[R,N,U,P,K,B,D,C,A,f,G,I,P,K,N,m,O,E,F,d]
    ·linarith only[R,N,U,P,K,B,D,C,A,f,G,K,N,m,O,E,F,J,s,M]
    ·rcases h.vCases with j|⟨j,YB,YH,YG,YF,YE⟩
     ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with Q|Q
      ·linarith only[R,N,U,P,K,B,D,C,V,A,YA,G,K,U,O,E,F,J,M,Q]
      ·linarith only[R,N,U,P,K,B,D,C,A,G,I,l,K,N,O,E,F,J,M,Q]
     ·linarith only[R,N,U,P,K,B,D,C,V,G,g,P,R,m,E,F,s,o,j,YB]
    ·linarith only[R,N,U,P,K,B,D,C,A,f,G,I,P,K,N,m,O,E,F,M]
   ·rcases h.zero67 with M|M|M|⟨M,d⟩|M|M|M
    ·linarith only[R,N,U,P,K,J,M]
    ·linarith only[R,N,U,P,K,W,M]
    ·linarith only[R,N,U,P,K,B,D,C,A,f,G,I,K,N,m,O,E,F,J,M]
    ·linarith only[R,N,U,P,K,B,D,C,A,f,G,I,P,K,N,m,O,E,F,d]
    ·linarith only[R,N,U,P,K,B,D,C,A,G,P,K,N,m,O,az,E,F,o,M]
    ·linarith only[R,N,U,P,K,B,D,C,A,f,G,I,P,K,N,m,O,E,F,M]
    ·linarith only[R,N,U,P,K,B,D,C,A,f,G,I,P,K,N,m,O,E,F,M]
   ·rcases h.ucM with M|M|M|M|⟨M,d⟩|M|M|M
    ·linarith only[R,N,U,P,K,J,M]
    ·linarith only[R,N,U,P,K,W,M]
    ·linarith only[R,N,U,P,K,B,D,C,A,YA,h.q.ha,G,K,R,O,E,F,J,s,o]
    ·linarith only[R,N,U,P,K,B,D,C,A,f,G,K,N,m,O,E,F,J,o,M]
    ·linarith only[R,N,U,P,K,B,D,C,A,f,G,P,K,N,m,O,E,F,o,d]
    ·linarith only[R,N,U,P,K,B,D,C,YA,f,G,K,N,O,hz.hw,E,F,J,s,M]
    ·linarith only[R,N,U,P,K,B,D,C,A,YA,f,G,K,N,O,E,F,J,o,M]
    ·linarith only[R,N,U,P,K,B,D,C,A,YA,f,G,K,N,O,E,F,J,o,M]
   ·rcases h.noGPay with M|⟨M,d⟩|M
    ·rcases h.vCases with j|⟨j,YB,YH,YG,YF,YE⟩
     ·rcases h.neg hz with Q|⟨Q,YD⟩
      ·rcases h.zero67 with n|n|n|⟨n,YL⟩|n|n|n
       ·linarith only[R,N,U,P,K,J,n]
       ·linarith only[R,N,U,P,K,W,n]
       ·linarith only[R,N,U,P,K,B,D,C,A,G,I,l,K,N,O,E,F,J,M,n]
       ·linarith only[R,N,U,P,K,B,D,C,A,G,I,l,K,N,O,E,F,J,M,YL]
       ·linarith only[R,N,U,P,K,B,D,C,V,A,G,l,K,N,O,E,F,J,o,n]
       ·linarith only[R,N,U,P,K,B,D,C,A,G,I,l,K,N,O,E,F,J,M,n]
       ·linarith only[R,N,U,P,K,B,D,C,A,G,I,l,K,N,O,E,F,J,M,n]
      ·linarith only[R,N,U,P,K,B,D,YA,G,S,l,K,N,E,F,J,o,M,j,Q]
     ·linarith only[R,N,U,P,K,C,YJ,O,E,s,M,j,YB]
    ·linarith only[R,N,U,P,K,J,M]
    ·rcases h.vCases with j|⟨j,YB,YH,YG,YF,YE⟩
     ·rcases h.zero67 with Q|Q|Q|⟨Q,YD⟩|Q|Q|Q
      ·linarith only[R,N,U,P,K,J,Q]
      ·linarith only[R,N,U,P,K,W,Q]
      ·linarith only[R,N,U,P,K,B,D,f,G,I,l,K,N,O,hz.hw,E,F,J,j,Q]
      ·rcases h.ucM with n|n|n|n|⟨n,YL⟩|n|n|n
       ·linarith only[R,N,U,P,K,J,n]
       ·linarith only[R,N,U,P,K,W,n]
       ·linarith only[R,N,U,P,K,B,D,C,V,A,YA,G,K,R,O,E,F,J,YD,n]
       ·linarith only[R,N,U,P,K,B,D,f,G,I,l,K,N,O,hz.hw,E,F,J,j,n]
       ·linarith only[R,N,U,P,K,B,D,C,A,f,G,I,l,K,N,O,E,F,J,YL]
       ·linarith only[R,N,U,P,K,B,D,V,G,l,K,N,O,hz.hw,E,F,J,o,j,n]
       ·linarith only[R,N,U,P,K,B,D,f,G,I,l,K,N,O,hz.hw,E,F,J,j,n]
       ·linarith only[R,N,U,P,K,B,D,f,G,I,l,K,N,O,hz.hw,E,F,J,j,n]
      ·linarith only[R,N,U,P,K,B,D,C,V,A,G,l,K,N,O,E,F,J,o,Q]
      ·linarith only[R,N,U,P,K,B,D,C,A,f,G,I,l,K,N,O,E,F,J,Q]
      ·linarith only[R,N,U,P,K,B,D,C,A,f,G,I,l,K,N,O,E,F,J,Q]
     ·linarith only[R,N,U,P,K,B,D,C,V,G,g,P,R,m,E,F,o,M,j,YB]
   ·rcases h.noGPay with M|⟨M,d⟩|M
    ·rcases h.vCases with j|⟨j,YB,YH,YG,YF,YE⟩
     ·rcases h.zero67 with Q|Q|Q|⟨Q,YD⟩|Q|Q|Q
      ·linarith only[R,N,U,P,K,J,Q]
      ·linarith only[R,N,U,P,K,W,Q]
      ·linarith only[R,N,U,P,K,B,D,G,I,l,K,N,O,hz.hw,E,F,J,M,j,Q]
      ·linarith only[R,N,U,P,K,B,D,C,A,G,I,l,K,N,O,E,F,J,M,YD]
      ·linarith only[R,N,U,P,K,B,D,C,A,f,G,l,K,N,O,E,F,J,o,Q]
      ·linarith only[R,N,U,P,K,B,D,C,A,G,I,l,K,N,O,E,F,J,M,Q]
      ·linarith only[R,N,U,P,K,B,D,C,A,G,I,l,K,N,O,E,F,J,M,Q]
     ·linarith only[R,N,U,P,K,C,YJ,O,E,s,M,j,YB]
    ·linarith only[R,N,U,P,K,J,M]
    ·rcases h.vCases with j|⟨j,YB,YH,YG,YF,YE⟩
     ·rcases h.zero67 with Q|Q|Q|⟨Q,YD⟩|Q|Q|Q
      ·linarith only[R,N,U,P,K,J,Q]
      ·linarith only[R,N,U,P,K,W,Q]
      ·linarith only[R,N,U,P,K,B,D,f,G,I,l,K,N,O,hz.hw,E,F,J,j,Q]
      ·linarith only[R,N,U,P,K,B,D,C,A,f,G,I,l,K,N,O,E,F,J,YD]
      ·linarith only[R,N,U,P,K,B,D,C,A,f,G,l,K,N,O,E,F,J,o,Q]
      ·linarith only[R,N,U,P,K,B,D,C,A,f,G,I,l,K,N,O,E,F,J,Q]
      ·linarith only[R,N,U,P,K,B,D,C,A,f,G,I,l,K,N,O,E,F,J,Q]
     ·linarith only[R,N,U,P,K,B,D,C,V,G,g,P,R,m,E,F,s,o,j,YB]
  ·rcases h.noGPay with J|⟨J,W⟩|J
   ·rcases h.ucJ with ⟨M,d⟩|⟨M,d⟩|⟨M,d,YI,YC⟩|⟨M,d,YI,YC⟩|⟨M,d,YI,YC⟩|⟨M,d,YI,YC⟩|⟨M,d,YI,YC⟩
    ·linarith only[R,N,U,P,K,B,D,A,G,S,P,N,m,O,az,hz.hw,E,F,J,d]
    ·linarith only[R,N,U,P,K,B,D,C,A,h.so,S,I,K,N,ez,E,F,J,M,d]
    ·linarith only[R,N,U,P,K,B,D,C,A,YA,G,I,K,N,O,E,F,J,M,YC]
    ·linarith only[R,N,U,P,K,B,D,A,G,I,P,K,N,ez,m,O,E,F,J,YC]
    ·linarith only[R,N,U,P,K,B,D,C,A,G,K,N,m,O,E,F,J,M,YI,YC]
    ·linarith only[R,N,U,P,K,B,D,A,G,I,P,K,N,ez,m,O,E,F,J,YC]
    ·linarith only[R,N,U,P,K,B,D,A,G,I,P,K,N,ez,m,O,E,F,J,YC]
   ·linarith only[R,N,U,P,K,B,D,A,G,S,h.pay.floor,P,N,m,O,az,hz.hw,E,F,W]
   ·linarith only[R,N,U,P,K,B,D,A,YJ,G,l,K,N,m,O,az,hz.hw,E,F,J]
  ·linarith only[R,N,U,P,K,B,D,C,A,YJ,G,h.pay.floor,K,N,rb,m,O,az,E,F]
  ·linarith only[R,N,U,P,K,B,D,V,G,S,g,P,uk,R,ez,kz,YM,E,F]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 W x hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,O,um,M,s,V,uk,ur,ue,N,K,S,R,rb⟩:=h.basics
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have C:=h.q.he.2
  have E:=h.q.hL
  have I:=h.q.hi
  have f:=h.bi
  have o:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside W hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨D,F⟩|⟨D,F⟩|⟨D,F,Q⟩|⟨D,F,Q⟩|⟨D,F⟩
  ·rcases hf with J|J
   ·rcases ubV hb0 (by decide) (-11) with P|P
    ·rcases h.vCases with U|⟨U,n,l,g,d,m⟩
     ·linarith only[N,K,S,O,M,E,C,h.q.hK,f,B,h.pay.floor,M,V,uk,K,R,W,F,J,P,U]
     ·linarith only[N,K,S,O,M,E,C,I,h.q.hv.2,h.q.hK,f,A,h.pay.floor,N,R,W,F,J,P,n,m]
    ·linarith only[N,K,S,O,M,E,C,I,f,B,A,O,V,uk,K,R,W,x,F,J,P]
   ·linarith only[N,K,S,O,M,E,C,I,h.q.hv.1,h.b0,o,B,M,V,N,K,R,W,D,F,J]
  ·rcases hf with J|J
   ·linarith only[N,K,S,O,M,E,C,I,f,o,B,M,s,V,K,R,W,x,D,F,J]
   ·rcases h.far1 W more D with P|P
    ·rcases h.vCases with U|⟨U,n,l,g,d,m⟩
     ·rcases ubS h.q.hp (by decide) (8) with j|j
      ·linarith only[N,K,S,O,M,E,C,h.q.hv.1,h.b0,o,B,A,V,N,K,R,W,D,F,J,j]
      ·linarith only[N,K,S,O,M,E,h.q.he.1,I,h.b0,o,B,A,M,V,K,R,D,F,J,U,j]
     ·linarith only[N,K,S,O,M,E,C,I,h.b0,o,B,A,N,R,W,D,F,J,U,n,m]
    ·linarith only[N,K,S,O,M,E,C,I,h.q.hv.1,h.b0,o,B,A,V,N,K,R,D,F,J,P]
  ·rcases hf with J|J
   ·linarith only[N,K,S,O,M,E,C,I,f,o,B,M,s,V,K,R,W,x,D,Q,J]
   ·linarith only[N,K,S,O,M,E,h.q.he.1,I,f,B,A,M,V,K,R,x,ef,her,D,Q,J]
  ·linarith only[N,K,S,O,M,E,C,I,f,A,h.pay.floor,O,s,V,K,R,hw,gr,her,D,Q]
  ·linarith only[N,K,S,O,M,E,C,I,f,A,h.pay.floor,O,s,V,K,R,hw,gr,her,D,F]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev j s hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,Q,um,N,n,V,l,ur,x,O,J,R,d,rb⟩:=h.basics
  have A:=h.pay.pos
  have B:=h.q.hi
  have C:=h.q.he.2
  have F:=h.q.hc
  have K:=h.bi
  have f:=h.pay.pole.1
  have m:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step j with I|I
  ·specialize eqn I
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨E,P⟩|⟨E,P,U,S⟩|⟨E,P,U,S⟩|⟨E,P,U⟩
   ·rcases nu with D|D
    ·linarith only[O,J,R,Q,N,F,C,B,m,K,A,N,V,O,J,j,hk,hs,hL,E,P,D]
    ·linarith only[O,J,R,Q,N,F,C,B,K,A,N,n,V,J,j,s,hk,hs,hL,E,P,D]
   ·rcases nu with D|D
    ·linarith only[O,J,R,Q,N,F,C,B,m,K,A,N,V,O,J,j,hk,hs,E,P,S,D]
    ·linarith only[O,J,R,Q,N,F,C,B,K,A,N,n,V,J,j,s,hk,hs,E,P,S,D]
   ·rcases nu with D|D
    ·linarith only[O,J,R,Q,N,F,C,B,m,K,A,N,V,O,J,j,hk,hs,E,P,S,D]
    ·rcases h.cash67 with W|⟨W,g⟩
     ·linarith only[O,J,R,Q,N,F,C,B,K,A,Q,N,n,V,J,j,hk,hs,E,P,S,D]
     ·linarith only[O,J,R,Q,N,F,C,B,K,h.so,A,um,n,V,J,j,hk,E,P,S,D,W]
   ·rcases nu with D|D
    ·linarith only[O,J,R,Q,N,F,B,K,A,f,V,l,x,O,J,hk,hs,rv,lmu,I,U,D]
    ·rcases uca nuq with W|⟨W,g⟩
     ·linarith only[O,J,R,Q,N,F,C,B,K,A,N,n,V,J,s,hk,hs,I,E,U,D,W]
     ·rcases h.cash67 with o|⟨o,YA⟩
      ·linarith only[O,J,R,Q,N,F,B,h.q.hr,h.q.hK,K,A,Q,N,x,O,hs,rv,I,E,U]
      ·linarith only[O,J,R,Q,N,F,h.q.he.1,B,h.q.hr,K,h.so,A,x,O,hk,rv,I,E,U,o]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with E|E
   ·linarith only[O,J,R,Q,N,C,B,m,K,h.so,A,f,V,O,J,d,hs,hL,lmu,I,y,E]
   ·rcases uca nuq with D|⟨D,YB⟩
    ·linarith only[O,J,R,Q,N,C,B,K,A,N,n,V,J,d,s,hk,hs,lmu,I,y,E,D]
    ·linarith only[O,J,R,Q,N,B,K,A,f,re,N,V,l,J,d,hk,hs,rv,I,y,E,D]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,m,um,N,uv,av,uk,ur,ue,V,O,W,cm,rb⟩:=h.basics
  have A:=high.eq
  have B:=h.pay.pos
  have C:=h.q.hv.1
  have D:=h.q.hc
  have I:=h.q.hi
  have K:=h.q.hL
  have M:=h.q.he.2
  have P:=h.q.he.1
  have S:=h.bi
  have n:=high.w2
  have d:=h.pay.pole.1
  have g:=h.b0
  have YB:=h.so
  have YC:=h.q.ha
  have YD:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with F|⟨F,YH⟩|⟨F,YH⟩|⟨F,YH⟩
  ·specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨E,Q,f,YL⟩|⟨E,Q,f⟩|⟨E,Q,f⟩|⟨E,Q⟩|⟨E,Q,f,YL⟩|⟨E,Q,f⟩|⟨E,Q,f,_⟩|⟨E,Q⟩
   ·linarith only[V,O,W,m,N,C,YD,YC,g,YB,hg,hw,A,E]
   ·linarith only[V,O,W,m,N,C,YD,YC,g,YB,hg,hw,A,E]
   ·linarith only[V,O,W,m,N,D,C,g,YB,B,N,av,O,hg,ie,hw,A,la,E,Q,f]
   ·rcases ubS h.q.hp (by decide) (6) with R|R
    ·linarith only[V,O,W,m,N,M,C,YD,YC,g,YB,hg,A,E,R]
    ·rcases step53 i (0) with J|J
     ·rcases h.cash67 with j|⟨j,YE⟩
      ·rcases ubS h.q.hp (by decide) (7) with s|s
       ·rcases h.vCases with o|⟨o,YU,YT,YS,Yf,Yd⟩
        ·rcases step53 e (0) with YA|YA
         ·linarith only[V,O,W,m,N,C,YC,g,hg,A,la,E,J,s,YA]
         ·linarith only[V,O,W,m,N,D,K,g,S,YB,B,N,O,A,F,E,Q,R,j,o,YA]
        ·linarith only[V,O,W,m,N,M,hg,A,E,s,YU,YS]
       ·linarith only[V,O,W,m,N,D,K,P,g,S,YB,B,N,O,ie,A,F,E,Q,j,s]
      ·rcases h.fix with s|⟨s,YP,YV⟩
       ·linarith only[V,O,W,m,N,j,s]
       ·rcases ubS h.q.hp (by decide) (7) with o|o
        ·rcases h.uCases with YA|⟨YA,Yx,YW,Ys,Yo⟩
         ·linarith only[V,O,W,m,N,D,K,C,g,S,B,V,O,hg,A,la,E,Q,j,o,YA]
         ·linarith only[V,O,W,m,N,M,C,g,YB,hg,A,E,J,o,YW]
        ·linarith only[V,O,W,m,N,D,K,P,C,g,S,YB,B,av,O,A,F,E,Q,j,o]
     ·linarith only[V,O,W,m,N,D,K,C,g,YB,B,N,av,O,ie,A,F,E,Q,R,J]
   ·rcases ubS h.q.hp (by decide) (6) with R|R
    ·linarith only[V,O,W,m,N,D,I,C,g,B,d,av,V,O,hg,A,la,E,Q,YL,R]
    ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with J|J
     ·linarith only[V,O,W,m,N,D,P,I,S,B,N,av,W,ie,A,F,E,Q,YL,R,J]
     ·linarith only[V,O,W,m,N,D,P,I,g,YB,B,N,av,O,ie,A,F,E,Q,YL,R]
   ·rcases ubS h.q.hp (by decide) (5) with R|R
    ·rcases step53 i (0) with J|J
     ·linarith only[V,O,W,m,N,M,C,YC,g,hg,A,la,E,R,J]
     ·rcases ubS h.q.hp (by decide) (4) with j|j
      ·linarith only[V,O,W,m,N,M,C,YD,YC,hg,lm,j]
      ·linarith only[V,O,W,m,N,D,K,C,g,YB,B,N,av,V,ie,A,F,E,f,J,j]
    ·rcases h.ueM high with ⟨J,U⟩|J|⟨J,U,l,x⟩|⟨J,U,l,x⟩
     ·rcases h.uCases with j|⟨j,YE,YJ,YI,YR⟩
      ·linarith only[V,O,W,m,N,D,K,P,I,S,YB,B,O,ie,A,F,E,f,R,J,j]
      ·linarith only[V,O,W,m,N,D,K,M,I,C,g,YB,B,uv,W,hg,A,E,f,J,YJ]
     ·rcases h.cash67 with j|⟨j,YE⟩
      ·rcases h.vCases with s|⟨s,YP,YV,Yl,Yg,Yj⟩
       ·rcases step53 e (0) with o|o
        ·linarith only[V,O,W,m,N,D,K,I,C,S,B,N,V,ie,A,F,E,f,R,J,j]
        ·linarith only[V,O,W,m,N,D,K,I,S,B,N,V,A,F,E,f,R,J,j,s,o]
       ·linarith only[V,O,W,m,N,D,K,I,S,B,d,V,ie,A,F,E,f,R,J,s,Yj]
      ·rcases h.fix with s|⟨s,YP,YV⟩
       ·linarith only[V,O,W,m,N,j,s]
       ·rcases h.uCases with o|⟨o,YU,YT,YS,Yf⟩
        ·linarith only[V,O,W,m,N,D,K,P,I,S,B,V,A,F,E,f,R,J,j,YP,o]
        ·linarith only[V,O,W,m,N,J,YT]
     ·rcases h.vCases with j|⟨j,YE,YJ,YI,YR,YQ⟩
      ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with s|s
       ·linarith only[V,O,W,m,N,W,U,s]
       ·rcases step53 e (0) with o|o
        ·linarith only[V,O,W,m,N,D,K,I,C,g,YB,B,N,O,hg,A,E,f,J,s,o]
        ·linarith only[V,O,W,m,N,D,K,I,S,B,N,O,A,F,E,f,R,J,l,j,o]
      ·linarith only[V,O,W,m,N,U,YE]
     ·linarith only[V,O,W,m,N,D,K,I,C,g,YB,B,N,W,hg,A,E,f,R,J,l]
   ·rcases h.vCases with R|⟨R,YF,Z22,Yq,Yn,Ym⟩
    ·rcases h.ubv high with ⟨J,U⟩|⟨J,U,l,x⟩|⟨J,U,l,x⟩|⟨J,U,l,x,YK⟩|⟨J,U,l,x,YK⟩
     ·rcases h.cash67 with j|⟨j,YE⟩
      ·linarith only[V,O,W,m,N,J,j]
      ·linarith only[V,O,W,m,N,D,P,I,S,av,V,O,A,lm,F,E,Q,f,R,U,YE]
     ·rcases ubS h.q.hp (by decide) (4) with j|j
      ·linarith only[V,O,W,m,N,M,C,YD,YC,hg,lm,j]
      ·rcases step53 i (0) with s|s
       ·rcases ubS h.q.hp (by decide) (5) with o|o
        ·rcases step53 p (34) with YA|YA
         ·linarith only[V,O,W,m,N,C,YC,E,l,x,s,o,YA]
         ·linarith only[V,O,W,m,N,D,C,S,N,V,O,hg,A,E,Q,f,J,l,s,o,YA]
        ·linarith only[V,O,W,m,N,D,P,g,S,N,O,A,F,E,Q,f,R,J,U,x,o]
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (0) with o|o
        ·rcases ubS h.q.hp (by decide) (5) with YA|YA
         ·linarith only[V,O,W,m,N,D,C,S,B,N,W,ie,A,F,E,Q,f,J,j,s,o]
         ·linarith only[V,O,W,m,N,D,C,S,N,W,ie,A,F,E,Q,f,J,x,s,o,YA]
        ·linarith only[V,O,W,m,N,D,M,YD,S,B,N,O,A,F,E,Q,f,J,U,s,o]
     ·rcases h.ueM high with ⟨j,YE⟩|j|⟨j,YE,YJ,YI⟩|⟨j,YE,YJ,YI⟩
      ·linarith only[V,O,W,m,N,J,j]
      ·rcases ubS h.q.hp (by decide) (4) with s|s
       ·linarith only[V,O,W,m,N,M,YD,YC,hg,lm,U,s]
       ·rcases ubS h.q.hp (by decide) (5) with o|o
        ·rcases step53 i (0) with YA|YA
         ·rcases step53 k (13) with YN|YN
          ·linarith only[V,O,W,m,N,A,n,lm,F,E,U,o,YA,YN]
          ·rcases step53 p (34) with YO|YO
           ·linarith only[V,O,W,m,N,M,hg,A,E,R,x,o,YA,YN,YO]
           ·linarith only[V,O,W,m,N,D,YC,g,S,N,V,A,F,E,Q,f,R,J,s,YN,YO]
         ·linarith only[V,O,W,m,N,M,R,U,YA]
        ·linarith only[V,O,W,m,N,I,A,F,R,U,l,j,o]
      ·linarith only[V,O,W,m,N,D,I,S,N,W,A,F,E,Q,f,R,J,U,YE,YJ,YI]
      ·rcases ubS h.q.hp (by decide) (5) with s|s
       ·linarith only[V,O,W,m,N,M,hg,lm,R,U,YE,s]
       ·rcases ubS (show (a-a%2)%2=0 by omega) (by decide) (1) with o|o
        ·linarith only[V,O,W,m,N,D,I,S,N,W,A,F,E,Q,f,R,J,U,YI,s,o]
        ·rcases step53 e (0) with YA|YA
         ·linarith only[V,O,W,m,N,I,R,U,YA]
         ·linarith only[V,O,W,m,N,D,I,S,B,N,O,A,high.w5,F,E,Q,f,R,J,s,YA]
     ·linarith only[V,O,W,m,N,D,P,C,S,N,O,ie,A,lm,F,E,Q,f,J,U,x]
     ·linarith only[V,O,W,m,N,D,P,C,S,N,O,ie,A,lm,F,E,Q,f,J,U,x]
    ·rcases h.ubv high with ⟨J,U⟩|⟨J,U,l,x⟩|⟨J,U,l,x⟩|⟨J,U,l,x,YK⟩|⟨J,U,l,x,YK⟩
     ·linarith only[V,O,W,m,N,Yn,J]
     ·linarith only[V,O,W,m,N,D,M,I,S,d,V,A,n,F,E,Q,f,R,YF,Ym,x]
     ·linarith only[V,O,W,m,N,M,I,n,R,YF,l]
     ·linarith only[V,O,W,m,N,ie,n,R,YF,U]
     ·linarith only[V,O,W,m,N,ie,n,R,YF,U]
   ·rcases se F E with ⟨R,YF⟩|R
    ·simp only at YF
     rcases h.ubv high with ⟨J,U⟩|⟨J,U,l,x⟩|⟨J,U,l,x⟩|⟨J,U,l,x,YK⟩|⟨J,U,l,x,YK⟩
     ·linarith only[V,O,W,m,N,D,K,S,B,h.pay.floor,uv,av,O,ie,A,n,lm,F,E,YF,U]
     ·linarith only[V,O,W,m,N,D,K,I,S,N,O,A,n,lm,F,E,YF,J,U,l,x]
     ·rcases h.vCases with j|⟨j,YE,YJ,YI,YR,YQ⟩
      ·linarith only[V,O,W,m,N,D,K,M,S,N,V,O,A,lm,F,E,YF,J,U,x,j]
      ·linarith only[V,O,W,m,N,M,I,n,l,j,YE]
     ·linarith only[V,O,W,m,N,D,K,P,C,S,N,O,ie,A,lm,F,E,YF,J,U,x]
     ·linarith only[V,O,W,m,N,D,K,P,C,S,N,O,ie,A,lm,F,E,YF,J,U,x]
    ·rcases h.ubv high with ⟨J,U⟩|⟨J,U,l,x⟩|⟨J,U,l,x⟩|⟨J,U,l,x,YK⟩|⟨J,U,l,x,YK⟩
     ·linarith only[V,O,W,m,N,D,K,M,S,h.pay.floor,uv,av,O,ie,A,n,lm,F,Q,R,U]
     ·linarith only[V,O,W,m,N,D,K,I,S,N,O,A,n,lm,F,Q,R,J,U,l,x]
     ·linarith only[V,O,W,m,N,D,K,M,g,S,m,N,uv,O,A,n,high.w5,F,Q,R,x]
     ·linarith only[V,O,W,m,N,D,K,P,C,S,N,O,ie,A,lm,F,Q,R,J,U,x]
     ·linarith only[V,O,W,m,N,D,K,P,C,S,N,O,ie,A,lm,F,Q,R,J,U,x]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 F with YG|⟨YG,YM⟩|YG
   ·linarith only[V,O,W,m,N,K,P,I,C,g,B,d,N,av,O,A,la,F,YH,y,YG]
   ·linarith only[V,O,W,m,N,P,I,C,g,B,d,N,av,O,A,la,F,YH,y,YG,YM]
   ·rcases h.cash67 with R|⟨R,YF⟩
    ·linarith only[V,O,W,m,N,K,M,I,S,B,m,N,av,O,A,n,lm,F,YH,y,YG]
    ·linarith only[V,O,W,m,N,K,I,S,uv,av,O,ie,A,n,lm,F,YH,y,YG,R,YF]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 F with YG|⟨YG,YM,Z12⟩|YG
   ·linarith only[V,O,W,m,N,K,P,I,C,g,B,d,N,av,O,cm,A,la,F,y,YG]
   ·rcases h.cash67 with R|⟨R,YF⟩
    ·rcases ubS h.q.hp (by decide) (15) with J|J
     ·linarith only[V,O,W,m,N,M,C,YD,YC,lm,F,J]
     ·rcases h.vCases with j|⟨j,YE,YJ,YI,YR,YQ⟩
      ·linarith only[V,O,W,m,N,P,I,S,YB,B,N,V,cm,F,y,YG,YM,R,J,j]
      ·linarith only[V,O,W,m,N,M,I,S,B,d,V,cm,A,n,F,y,YG,YM,j,YE,YQ]
    ·linarith only[V,O,W,m,N,I,g,YB,B,av,O,cm,ie,A,lm,la,F,y,YG,YM,R]
   ·linarith only[V,O,W,m,N,K,I,S,B,d,h.pay.floor,N,av,O,cm,A,n,lm,F,y,YG]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[V,O,W,m,N,K,I,C,g,YB,B,N,av,O,cm,A,n,lm,la,YH,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
namespace ProximityPrize.SubmissionBinaryLower.uga.Frame
open Lean (RArray)
open FQ RationalRows ube.ubf
set_option maxRecDepth 25000
set_option maxHeartbeats 240000000
theorem LF6256 (z:Site74) (pay:∀ (d:Line53),ub6 .g 16 d → 0≤T0 16 z d):F6256 z:=by
 have h:=pay ⟨4000000500,3479520713,-2799416800,784373849,1801064658,-2390182870,-680258489,2,212433850,2016580871,55969110,415192447,-900928180,0,96287867,0,57308536⟩ ⟨by decide,by decide,by decide,cast76xt255k1⟩
 dsimp only [F6256,holds,coords,R6256,qval,coord]
 norm_num [Line53.total,Line53.offset] at h
 linear_combination (2:ℚ)/1*h
end ProximityPrize.SubmissionBinaryLower.uga.Frame
