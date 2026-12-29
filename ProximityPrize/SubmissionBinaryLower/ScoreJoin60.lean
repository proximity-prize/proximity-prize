import ProximityPrize.SubmissionBinaryLower.G5ScoreNative
import ProximityPrize.SubmissionBinaryLower.ShiftNative73
import ProximityPrize.SubmissionBinaryLower.Price72
import ProximityPrize.SubmissionBinaryLower.AuxBill70
import ProximityPrize.SubmissionBinaryLower.Bare69
import ProximityPrize.SubmissionBinaryLower.PriceApply85x0
import ProximityPrize.SubmissionBinaryLower.PriceApply85x1
import ProximityPrize.SubmissionBinaryLower.PriceApply85x2
import ProximityPrize.SubmissionBinaryLower.PriceApply85x3
import ProximityPrize.SubmissionBinaryLower.PriceApply85x4
import ProximityPrize.SubmissionBinaryLower.PriceApply85x5
import ProximityPrize.SubmissionBinaryLower.PriceApply85x6
import ProximityPrize.SubmissionBinaryLower.PriceApply85x7
import ProximityPrize.SubmissionBinaryLower.PriceApply85x8
import ProximityPrize.SubmissionBinaryLower.PriceApply85x9
import ProximityPrize.SubmissionBinaryLower.PriceApply85x10
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucl
open ube ube.ubf BetaKernel.Table uga.Frame
set_option maxRecDepth 16000
set_option maxHeartbeats 90000000
private theorem qVW {x:ℕ->ℚ} {z back:ℚ} (base:Core48 x z) (gate:StableGuard63 x z)
 (riii:upy x) (q:zi8 x z 0 0 back):Fits60 x z:=by
 have row:=base.row
 have disj:=uAAX row
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=row
 unfold terminalSmall.uhg at n0
 unfold terminalSmall.uhV at n1
 unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8
 unfold terminalSmall.uhl at p9
 unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11
 unfold terminalSmall.uhX at p12
 unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14
 unfold terminalSmall.uhi at p15
 unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 unfold sRow qDegree at s
 obtain ⟨top,tier,_,sf,_,_⟩:=q
 unfold uwR qDegree uDegree yDegree at tier sf
 unfold yDegree at top
 unfold upy qDegree uDegree yDegree at riii
 norm_num at tier sf
 have b0:0<=(0:ℚ):=le_rfl
 have d0:=b0
 rcases disj with cc|⟨c,p,bb⟩
 ·constructor
  ·linarith only[n0,n3,p9,p10,p11,p13,p15,p16,p17,odd,cc,gate.crossFour73,top,gate.cross3,b0,d0,tier]
  ·linarith only[n0,n1,p9,p10,p11,p13,p15,p16,p17,odd,cc,gate.crossFour73,top,gate.crossEven73,b0,d0,tier]
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p13,p15,p16,top,cc,gate.crossEven73,sf]
  ·linarith only[n0,n1,p9,p10,p11,p13,p15,p16,p17,odd,cc,gate.crossFour73,top,gate.crossEven73,b0,d0,tier]
  ·linarith only[n0,n1,p9,p10,p11,p13,p15,p16,p17,top,cc,gate.cross3,gate.crossFour73,sf]
  ·linarith only[n0,n1,n3,p9,p10,p11,p13,p15,p16,p17,top,cc,gate.crossEven73,sf]
  ·linarith only[n0,n3,p9,p10,p11,p13,p15,p16,p17,top,cc,gate.cross3,gate.crossEven73,sf]
  ·linarith only[n0,p9,p10,p11,p13,p15,p16,p17,odd,cc,gate.crossFour68,gate.crossPlus73,top,gate.cross15,b0,d0,tier]
  ·linarith only[n0,n1,p9,p10,p11,p13,p15,p16,p17,odd,riii,cc,top,gate.crossEven73,b0,d0,tier]
  ·linarith only[n0,n3,p9,p10,p11,p13,p15,p16,p17,odd,cc,gate.crossFour68,top,gate.cross3,b0,d0,tier]
  ·have pm:0<=max (max 0 (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)):=le_trans (le_max_left _ _) (le_max_left _ _)
   linarith only[n0,n1,p9,p10,p11,p13,p15,p16,p17,odd,cc,gate.crossPlus73,top,gate.wr72,b0,d0,tier,pm]
  ·left;linarith only[n0,n1,p9,p10,p11,p13,p15,p16,p17,odd,riii,cc,top,gate.crossEven73,b0,d0,tier]
 ·unfold terminalSmall.umR at c
  unfold terminalSmall.utU at p
  constructor
  ·linarith only[n0,n3,p9,p10,p11,p13,p15,p16,p17,gate.crossFour73,top,gate.cross3,c,p,bb,b0,d0,tier]
  ·linarith only[n0,n1,p9,p10,p11,p13,p15,p16,p17,gate.crossFour73,top,gate.crossEven73,c,p,bb,b0,d0,tier]
  ·linarith only[n0,n1,n3,p9,p10,p11,p15,p16,p17,top,c,p,bb,gate.crossEven73,sf]
  ·linarith only[n0,n1,p9,p10,p11,p13,p15,p16,p17,gate.crossFour73,top,gate.crossEven73,c,p,bb,b0,d0,tier]
  ·linarith only[n0,n1,p9,p10,p11,p15,p16,p17,top,c,p,bb,gate.cross3,gate.crossFour73,sf]
  ·linarith only[n0,n1,n3,p8,p9,p11,p16,p17,top,c,p,bb,gate.crossEven73,sf]
  ·linarith only[n0,n3,p8,p9,p11,p16,p17,top,c,p,bb,gate.cross3,gate.crossEven73,sf]
  ·linarith only[n0,p9,p10,p11,p13,p15,p16,p17,gate.crossFour68,gate.crossPlus73,top,gate.cross15,c,p,bb,b0,d0,tier]
  ·linarith only[n0,n1,p9,p10,p11,p13,p15,p16,p17,riii,top,gate.crossEven73,c,p,bb,b0,d0,tier]
  ·linarith only[n0,n3,p9,p10,p12,p13,p15,p16,p17,gate.crossFour68,top,gate.cross3,c,p,bb,b0,d0,tier]
  ·have pm:0<=max (max 0 (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)):=le_trans (le_max_left _ _) (le_max_left _ _)
   linarith only[n0,n1,p9,p10,p11,p13,p15,p16,p17,gate.crossPlus73,top,gate.wr72,c,p,bb,b0,d0,tier,pm]
  ·left;linarith only[n0,n1,p9,p10,p11,p13,p15,p16,p17,riii,top,gate.crossEven73,c,p,bb,b0,d0,tier]
private theorem qwl {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ}
 (gate:StableGuard63 x z) (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (ut:du<=db)
 (A0:0<=boost) (paid:zi8 x z db dt back/\Tiny77 x z db (2*dt+du) back):
 Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 obtain ⟨q,tinyA,tinyB⟩:=paid
 unfold uwR qDegree uDegree yDegree at tinyA tinyB
 have row:=mv.core.row
 have disj:=mv.roof.cut row
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=row
 unfold terminalSmall.uhg at n0
 unfold terminalSmall.uhV at n1
 unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8
 unfold terminalSmall.uhl at p9
 unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11
 unfold terminalSmall.uhX at p12
 unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14
 unfold terminalSmall.uhi at p15
 unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 unfold sRow qDegree at s
 obtain ⟨top,tier,care,sf,spanRow,workRow⟩:=q
 unfold uwR qDegree uDegree yDegree at tier care sf spanRow workRow
 unfold yDegree at top
 norm_num at tier care sf spanRow workRow
 have b0:=mv.dn
 have d0:=mv.tn
 have u0:=mv.un
 have i0:=mv.roof.low
 have dx:x 9+2*ix+2<=x 1:=by linarith only[mv.hb,mv.sn]
 rcases disj with roof|⟨c,p,roof⟩
 ·refine ⟨Or.inl ?_,?_,?_,?_⟩
  ·by_contra! bad
   have impossible:(31145092157830440573815:ℚ)<=0:=by
    linear_combination 1418549034461194536*n0+89760165323139756*n3+79037726082322370*p8+410859842539531750*p9+120049816591664550*p10+580346878016329100*p13+120049816591664550*p15-580346878016329100*p16+11314350331065675*odd+7858358664*gate.crossFour73+27141196*gate.g77.gG2tightgaterv10p0f1k24+1814258976018196640*mv.dn+2189795125653398400*mv.un+369211165090486920*mv.roof.ldet+436149545667750380*mv.roof.lk+461570235304069850*top+3017160088284180*spanRow+580346878016329100*roof+21140590719270720*bad+145986341710226560*tinyA
   norm_num at impossible
  ·linarith only[n1,n3,p9,p10,p11,p13,p15,p16,p17,odd,roof,i0,gate.crossFour68,top,gate.cross3,b0,d0,tier]
  ·intro _ _ _ _;left;have nn:0<=wgu (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _;linarith only[nn,n0,n1,p9,p10,p11,p13,p15,p16,p17,odd,roof,i0,gate.crossFour73,top,gate.cross3,b0,fit.size,care]
  ·intro jj ll gg j0 Jd Jm l0 Ln g0 Gb G w77
   have wr:-3279745040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*jj<=whn (x 1) (x 4) (x 5) (x 6) db dt du ix back jj:=le_max_right _ _
   have nn:0<=whn (x 1) (x 4) (x 5) (x 6) db dt du ix back jj:=le_max_left _ _
   constructor
   ·by_contra! fail
    obtain ⟨_,_,_,_,_,w5,_⟩:=fail
    have impossible:(2736179327559510153561031659943999212343964:ℚ)<=0:=by
     linear_combination 14280464851530928553836481352891371079948*n0+1390570536279670899289417979690081005147*n3+2768192862265620194201109846793202322340*p8+3431093350666867576947192437599710674552*p9+2022335101205875380840651986921129542388*p10+4080583588836367699450392316380874720392*p13+2022335101205875380840651986921129542388*p15-4080583588836367699450392316380874720392*p16+699692858005015118296782877957559708844*p17+43286447093894035656866926006309123136*odd+20841772043617162962926342582462768*gate.nqFour76+3790892830883524601428467260*gate.g77.gG2tightgaterv10p0f1k24+32589400046041917526375072471990377104496*mv.dn+10812215817867620768350700075743115001760*mv.un+4808484656683804043926306004983639682536*mv.roof.ldet+3584672033801026718402927497749050474988*top+11597558720492573504358660926058096*workRow+4080583588836367699450392316380874720392*roof+6698887379839945055908313918871520934720*Jd+15358483123430552802756850237423278750000*Ln+21859763197730216291906868992764050000000*g0+323054614334577828451908766635*w5+1035950049292131095537849553965125*w77.uCeN12+990701878237636105441182206772281840*(1000*tinyA+tinyB)
    norm_num at impossible
   ·linarith only[nn,n0,n3,p9,p10,p11,p13,p15,p16,p17,odd,roof,i0,gate.crossFour73,top,gate.cross3,roof,b0,d0,u0,g0,A0,Ln,G,tier,care]
 ·unfold terminalSmall.umR at c
  unfold terminalSmall.utU at p
  refine ⟨Or.inl ?_,?_,?_,?_⟩
  ·by_contra! bad
   have impossible:(996642949050574098362080:ℚ)<=0:=by
    linear_combination 45393569102758225152*n0+2872325290340472192*n3+12785455750670914400*p9+11799816842313359410*p13-16617974014338593740*p16+614503830497867130*p17+251467477248*gate.crossFour73+868518272*gate.g77.gG2tightgaterv10p0f1k24+58056287232582292480*mv.dn+70073444020908748800*mv.un+20470863060076757880*mv.roof.ldet+6261967631750781305*mv.roof.lphi+2842664362195367200*mv.roof.lk+14770247529730235200*top+96549122825093760*spanRow+14570954638920078175*c+2047019375418515565*p+2409078586012617165*roof+676498903016663040*bad+4671562934727249920*tinyA
   norm_num at impossible
  ·linarith only[n1,n3,p9,p10,p13,p14,p15,p16,p17,gate.crossFour68,top,gate.cross3,c,p,roof,i0,b0,d0,tier]
  ·intro _ _ _ _;left;have nn:0<=wgu (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _;linarith only[nn,n0,n1,p9,p10,p11,p13,p15,p16,p17,gate.crossFour73,top,gate.cross3,c,p,roof,i0,b0,fit.size,care]
  ·intro jj ll gg j0 Jd Jm l0 Ln g0 Gb G w77
   have wr:-3279745040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*jj<=whn (x 1) (x 4) (x 5) (x 6) db dt du ix back jj:=le_max_right _ _
   have nn:0<=whn (x 1) (x 4) (x 5) (x 6) db dt du ix back jj:=le_max_left _ _
   constructor
   ·by_contra! fail
    obtain ⟨_,_,_,_,_,w5,_⟩:=fail
    have impossible:(390882761079930021937290237134857030334852:ℚ)<=0:=by
     linear_combination 2040066407361561221976640193270195868564*n0+198652933754238699898488282812868715021*n3+483972414796139077327189358799057364488*p9+11213511173367326730670436503951121578*p13-394392521317869573112432495298973786060*p16+188046340102394489495942625227897099242*p17+2977396006231023280418048940351824*gate.nqFour76+541556118697646371632638180*gate.g77.gG2tightgaterv10p0f1k24+4655628578005988218053581781712911014928*mv.dn+1544602259695374395478671439391873571680*mv.un+214593549988572689809296245011482175056*mv.roof.ldet+11790533742954239887744779110019721237*mv.roof.lphi+119971959416687140365995756478912073392*mv.roof.lk+512096004828718102628989642535578639284*top+1656794102927510500622665846579728*workRow+208986794401889026443961026759506614267*c+185405726915980546668471468539467171793*p+191589505072251123190881029397511332241*roof+956983911405706436558330559838788704960*Jd+2194069017632936114679550033917611250000*Ln+3122823313961459470272409856109150000000*g0+46150659190653975493129823805*w5+147992864184590156505407079137875*w77.uCeN12+141528839748233729348740315253183120*(1000*tinyA+tinyB)
    norm_num at impossible
   ·linarith only[nn,n0,n3,p9,p10,p11,p13,p15,p16,p17,gate.crossFour73,top,gate.cross3,c,p,roof,i0,roof,b0,d0,u0,g0,A0,Ln,G,tier,care]
private theorem xat {x:ℕ->ℚ} {z back:ℚ} (base:Core48 x z) (gate:StableGuard63 x z)
 (q:zbI 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10)
  (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6)):Fits60 x z:=by
 have row:=base.row
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=row
 unfold terminalSmall.uhg at n0
 unfold terminalSmall.uhV at n1
 unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8
 unfold terminalSmall.uhl at p9
 unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11
 unfold terminalSmall.uhX at p12
 unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14
 unfold terminalSmall.uhi at p15
 unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 unfold sRow qDegree at s
 obtain ⟨b0,sm,pay0,payF,_⟩:=q
 constructor
 ·linarith only[gate.short41b,n0,n3,p8,p9,p10,p11,p15,p17,b0,sm,payF]
 ·linarith only[gate.wr72,n0,n1,p8,p9,p10,p11,p15,p17,b0,sm,payF]
 ·linarith only[gate.crossFour68,n0,n3,p8,p9,p10,p11,p15,p17,b0,sm,pay0,payF]
 ·linarith only[gate.wr72,n0,n1,p8,p9,p10,p11,p15,p17,b0,sm,payF]
 ·linarith only[gate.crossPlus73,n0,n1,p8,p9,p10,p11,p15,p17,b0,sm,pay0,payF]
 ·linarith only[gate.crossFour68,n0,n3,p8,p9,p10,p11,p15,p17,b0,sm,pay0,payF]
 ·linarith only[gate.crossFour68,n0,n3,p8,p9,p10,p11,p15,p17,b0,sm,pay0,payF]
 ·linarith only[gate.short41b,n0,n3,p8,p9,p10,p11,p15,p17,b0,sm,payF]
 ·linarith only[gate.wr72,gate.crossPlus73,n0,n1,p9,p10,p15,p17,b0,sm,pay0,payF]
 ·linarith only[gate.short41b,n0,n3,p9,p10,p15,p17,b0,sm,pay0,payF]
 ·have pm:0<=max (max 0 (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)):=le_trans (le_max_left _ _) (le_max_left _ _)
  linarith only[gate.wr72,n0,n1,p8,p9,p10,p11,p15,p17,b0,sm,payF,pm]
 ·left;linarith only[gate.wr72,gate.crossPlus73,n0,n1,p9,p10,p15,p17,b0,sm,pay0,payF]
private theorem qFm {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ}
 (gate:StableGuard63 x z) (mv:Move48 x z ee db dt du ix sl back) (boost0:0<=boost)
 (q:zbI db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10)
  (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6)):
  Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have row:=mv.core.row
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=row
 unfold terminalSmall.uhg at n0
 unfold terminalSmall.uhV at n1
 unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8
 unfold terminalSmall.uhl at p9
 unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11
 unfold terminalSmall.uhX at p12
 unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14
 unfold terminalSmall.uhi at p15
 unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 unfold sRow qDegree at s
 obtain ⟨b0,sm,pay0,payF,payN,g5⟩:=q
 unfold auxRow77 at g5
 have nn:0<=wgu (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
 refine ⟨Or.inl ?_,?_,?_,?_⟩
 ·linarith only[gate.short41b,gate.wr72,n0,n1,p9,p10,p15,p17,b0,sm,pay0,mv.dn,mv.un,mv.sn,mv.ha,mv.hm]
 ·linarith only[gate.short41b,n1,p8,p9,p10,p11,p15,p17,b0,sm,pay0,mv.dn,mv.tn,mv.un,payF]
 ·intro _ _ _ _;left;linarith only[gate.short41b,n1,p8,p9,p10,p11,p15,p17,b0,sm,pay0,mv.dn,mv.tn,mv.un,payF,payN,nn]
 ·intro j l g jn jt jo ln lm gn gm work _w77
  have wr:-3279745040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j<=whn (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_right _ _
  constructor
  ·by_contra! fail
   obtain ⟨_,d1,_,_,_,d5,_⟩:=fail
   have impossible:(39987530482276485793727295679087396223464:ℚ)<=0:=by
    linear_combination 16761058182982464033046153964682808768*n0+24283804972571324176682938215576621248*n3+26837119867936560404619216026039400000*p9+22313955645958151885191868757062400000*p10+27846528092335762209305691748274400000*p15+1215083252704336901500664914241400000*p17+2127511309195182746283273600000*gate.crossFour68+11845670464187278886568247854905826560*mv.dn+205675028305135096814189192006400000*mv.ht+5532572446377610324113822991212000000*mv.roof.lbs+13265529059883719391297712777377600000*mv.roof.lk+3123764778366545546257480147960021875*b0+70591975151257904394838275234491043750*sm+302359776573346177282522500*payN+462279385326755259124485925017600000*boost0+173907172304907412024995957244161498048*jn+3695510436462149925809904943872000000*ln+48759000404828069321731766576640000000*gm+23113969266337762956224296250880*work+10697088301491958923564131456*d1+4951982312753781229815106624*d5+438968574809679833437444772781450000*g5+23113969266337762956224296250880*wr
   norm_num at impossible
  ·linarith only[gate.short41b,n0,n3,p8,p9,p10,p11,p15,p17,b0,sm,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,jn,payF,payN]
theorem uDeF {x:ℕ->ℚ} {z back:ℚ} (base:Core48 x z) (geo:Geo74 x) (gate:StableGuard63 x z)
 (pr:wcc x z 0 0 back 0):Fits60 x z:=by
 have b:=base.uii
 rcases pr with pr|pr
 case inr =>exact xat base gate pr
 rcases or_comm.mp pr with ⟨ri,le,w|w⟩|pr
 ·exact stf16 geo gate b ri le w
 ·exact stp16 geo gate b ri le w
 rcases pr with ⟨ri,le,⟨_,w⟩|⟨m,P,ne,lev,_,g,_,other⟩⟩|⟨ri,le,alt75⟩
 ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
  cases sel with
  | psi =>exact uDfe geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
  | aux =>exact uDfd geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
  | skip =>exact uDff geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
 ·cases m with
  | even =>exact False.elim (ne rfl)
  | g =>
   have w:=(g rfl).2
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi =>exact uDfn geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux =>exact uDfm geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | skip =>exact uDfo geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi =>exact uDft geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux =>exact uDfs geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | skip =>exact uDfu geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi =>exact uDfb geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux =>exact uDfa geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | skip =>exact uDfc geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi =>exact uDfk geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | aux =>exact uDfj geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | skip =>exact uDfl geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi =>exact uDfq geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | aux =>exact uDfp geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | skip =>exact uDfr geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi =>exact uDfY geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | aux =>exact uDfX geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | skip =>exact uDfZ geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi =>exact uDfh geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux =>exact uDfg geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | skip =>exact uDfi geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
  | a =>
   have w:=other (by decide)
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   ·exact sta32 geo gate b ri le w
   ·exact sta64 geo gate b ri le w
   ·exact FMM geo gate b ri le w
   ·exact FHR geo gate b ri le w
   ·exact FlN geo gate b ri le w
   ·exact uDdx geo gate b ri le w
   ·exact uDdy geo gate b ri le w
  | p =>
   have w:=other (by decide)
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   ·exact stp32 geo gate b ri le w
   ·exact stp64 geo gate b ri le w
   ·exact FJc geo gate b ri le w
   ·exact FXX geo gate b ri le w
   ·exact FTz geo gate b ri le w
   ·exact uDgk geo gate b ri le w
   ·exact uDgl geo gate b ri le w
  | f =>
   have w:=other (by decide)
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   ·exact stf32 (fun _ _ _ b => b.joint32_g5 rfl) geo gate b ri le w
   ·exact stf64 geo gate b ri le w
   ·exact xcn geo gate b ri le w
   ·exact FUD geo gate b ri le w
   ·exact Vlz geo gate b ri le w
   ·exact uDfV geo gate b ri le w
   ·exact uDfW geo gate b ri le w
 ·rcases alt75 with rr|⟨P,lev,⟨_,aux⟩,w⟩
  ·exact qVW base gate ri rr
  rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  ·exact uDfS geo gate b ri le aux w
  ·exact uDfU geo gate b ri le aux w
  ·exact uDfP geo gate b ri le aux w
  ·exact uDfR geo gate b ri le w
  ·exact uDfT geo gate b ri le w
  ·exact uDfO geo gate b ri le w
  ·exact uDfQ geo gate b ri le w
theorem uDdD {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ}
 (ex:Extra77 x z ee db dt du ix sl back boost)
 (geo:Geo74 x) (gate:StableGuard63 x z) (fit:Fits60 x z) (low:x 4+x 5<=19610) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<283326868238) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db)
  (boost0:0<=boost) (boostT:boost<=50*dt)
 (pr:wcc77 x z db (2*dt+du) back dt boost):
  Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 rcases pr with pr|pr
 case inr =>exact qFm gate mv boost0 pr
 rcases or_comm.mp pr with ⟨ri,le,w|w⟩|pr
 ·exact FmQ ex geo gate fit mv bound boost0 boostT ri le w
 ·exact FFh ex geo gate fit mv bound boost0 boostT ri le w
 rcases pr with ⟨ri,le,⟨_,w⟩|⟨m,P,ne,lev,_,g,_,other⟩⟩|⟨ri,le,alt75⟩
 ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
  cases sel with
  | psi =>exact uCYR ex geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
  | aux =>exact uCYQ ex geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
  | skip =>exact uCYS ex geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
 ·cases m with
  | even =>exact False.elim (ne rfl)
  | g =>
   have w:=(g rfl).2
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi =>exact uCYa ex geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux =>exact uCYZ ex geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
    | skip =>exact uCYb ex geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi =>exact uCYg ex geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux =>exact uCYf ex geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
    | skip =>exact uCYh ex geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi =>exact uCYO ex geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux =>exact uCYN ex geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
    | skip =>exact uCYP ex geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi =>exact uCYX ex geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux =>exact uCYW ex geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
    | skip =>exact uCYY ex geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi =>exact uCYd ex geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux =>exact uCYc ex geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
    | skip =>exact uCYe ex geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi =>exact uCYL ex geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux =>exact uCYK ex geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
    | skip =>exact uCYM ex geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi =>exact uCYU ex geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux =>exact uCYT ex geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
    | skip =>exact uCYV ex geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
  | a =>
   have w:=other (by decide)
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   ·exact Vhn ex geo gate fit mv bound boost0 boostT ri le w
   ·exact VeQ ex geo gate fit mv bound boost0 boostT ri le w
   ·exact uCXq ex geo gate fit mv bound boost0 boostT ri le w
   ·exact uCXs ex geo gate fit mv bound boost0 boostT ri le w
   ·exact uCXt ex geo gate fit mv bound boost0 boostT ri le w
   ·exact uCXp ex geo gate fit mv bound boost0 boostT ri le w
   ·exact uCXr ex geo gate fit mv bound boost0 boostT ri le w
  | p =>
   have w:=other (by decide)
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   ·exact Vbc ex geo gate fit mv bound boost0 boostT ri le w
   ·exact Fm5 ex geo gate fit mv bound boost0 boostT ri le w
   ·exact uCYt ex geo gate fit mv bound boost0 boostT ri le w
   ·exact uCYv ex geo gate fit mv bound boost0 boostT ri le w
   ·exact uCYw ex geo gate fit mv bound boost0 boostT ri le w
   ·exact uCYs ex geo gate fit mv bound boost0 boostT ri le w
   ·exact uCYu ex geo gate fit mv bound boost0 boostT ri le w
  | f =>
   have w:=other (by decide)
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   ·exact VkK ex geo gate fit mv bound boost0 boostT ri le w
   ·exact FzW ex geo gate fit mv bound boost0 boostT ri le w
   ·exact uCYG ex geo gate fit mv bound boost0 boostT ri le w
   ·exact uCYI ex geo gate fit mv bound boost0 boostT ri le w
   ·exact uCYJ ex geo gate fit mv bound boost0 boostT ri le w
   ·exact uCYF ex geo gate fit mv bound boost0 boostT ri le w
   ·exact uCYH ex geo gate fit mv bound boost0 boostT ri le w
 ·rcases alt75 with rr|⟨P,lev,⟨_,aux⟩,w⟩
  ·exact qwl gate fit mv bound boost0 rr
  rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  ·exact uCYC ex geo gate fit mv bound boost0 boostT ri le w
  ·exact uCYE ex geo gate fit mv bound boost0 boostT ri le aux w
  ·exact uCX9 ex geo gate fit mv bound boost0 boostT ri le aux w
  ·exact uCYB ex geo gate fit mv bound boost0 boostT ri le w
  ·exact uCYD ex geo gate fit mv bound boost0 boostT ri le w
  ·exact uCX8 ex geo gate fit mv bound boost0 boostT ri le w
  ·exact uCYA ex geo gate fit mv bound boost0 boostT ri le w
variable {x:ℕ->ℚ} {z back:ℚ}
theorem uBXe {P:ℤ} (hp:128<=P) (level:uwV P) (geo74:Geo74 x) (gate:StableGuard63 x z) (b:Plain53 x z) (ri:ufj x) (le:lossE x)
 (ep73:P=128) (w:uiR .f P 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):wdA x z:=by
 subst P
 exact (xcn geo74 gate b ri le w).uBPO b.n3
end ProximityPrize.SubmissionBinaryLower.ucl
