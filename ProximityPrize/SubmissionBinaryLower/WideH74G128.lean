import ProximityPrize.SubmissionBinaryLower.Price71
import ProximityPrize.SubmissionBinaryLower.LocalwideB128e
import ProximityPrize.SubmissionBinaryLower.LocalwideB128d
import ProximityPrize.SubmissionBinaryLower.LocalwideB128z
set_option Elab.async false

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 2200000
set_option maxRecDepth 7200

theorem affineBands128 {z y j c x : ℚ} (band : Band53 128 z y j c x) (young : y < 2304) :
    y ≤ 2048 ∧ z+10*j+256 ≤ 3*y ∧ 44*z+100*j+c+7080 ≤ 39*y := by
 rcases band.strong128 rfl with small|⟨a,b,d⟩|⟨a,b,d⟩|⟨a,b,d⟩|⟨a,b,d⟩|⟨a,b,d⟩|⟨a,b,d⟩|⟨a,_,_⟩|a
 ·rcases band.p128 rfl with ⟨a,b,d,e,_⟩|⟨a,_,d,e⟩|⟨a,_⟩|⟨a,_,_⟩|⟨a,_,_,_⟩|a
  ·refine ⟨?_,?_,?_⟩ <;> linarith only[a,b,d,e]
  ·have b:=(band.envelope128 rfl).1 a
   refine ⟨?_,?_,?_⟩ <;> linarith only[a,b,d,e]
  all_goals linarith only[a,small]
 all_goals first | linarith only[young,a] | (refine ⟨?_,?_,?_⟩ <;> linarith only[a,b,d,band.cc])

theorem wideH74G128 {x:ℕ→ℚ} {z ee db dt du ix sl back joint cr xr sr w2 j l g boost:ℚ}
 (b:Base53 x z ee db dt du ix sl back)
 (band:Band53 128 ((x 18 - x 19) / 2) (x 15 - 2 * x 19) joint cr xr)
 (u0:du ≤ db)
 (fee:4 * sr ≤ 21 * (8 * ((x 18 - x 19) / 2) + (x 15 - 2 * x 19 - 4 * ((x 18 - x 19) / 2))) + 12 * (8 * ((x 18 - x 19) / 2) + 2 * x 10 - 4 * (x 17 + x 15 - x 19) - 4 * x 14))
 (mfee:2 * w2 ≤ 28 * ((x 18 - x 19) / 2) + 5 * (x 15 - 2 * x 19 - 4 * ((x 18 - x 19) / 2)) + 2 * (8 * ((x 18 - x 19) / 2) + 2 * x 10 - 4 * (x 17 + x 15 - x 19) - 4 * x 14))
 (jn:0 ≤ j)
 (lm:l ≤ x 4)
 (gn:0 ≤ g)
 (failureB:-340868128000+1100000*(x 1)+20000*(back+boost)+3863250*(x 4)+1413000*(x 5)-1336750*(x 6)-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j-8100000*l+12000000*g≤0)
 (young:x 15-2*x 19<2304)
 (jB72:JWitnessB72 128 .psi db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr w2) :
  1127994428699520-3561182000*(x 1)-98640400*(back+boost)-1813420525*(x 4)-3047282880*(x 5)+4434357795*(x 6)-8904392360*db-3442286400*dt+3659822400*du-7891232000*ix-17253281205*j-12200000000*l+20840000000*g<0 ∨
  1147893392809984-3629052800*(x 1)-97132160*(back+boost)+1369518808*(x 4)-3259896440*(x 5)+4505231208*(x 6)-9538319880*db-3267330560*dt+3726184960*du-7770572800*ix-17407055312*j-17968000000*l+27200000000*g<0:=by
 obtain ⟨yu,bounde,boundd⟩:=affineBands128 band young
 obtain ⟨modeJ,JJ,capJ,payJ⟩:=jB72
 cases modeJ <;> simp only[JFee72] at capJ
 ·have sumJ:=payJ ⟨5372299155456,4963350865920,-5787031967744,1160343557440,3541648992960,-4701992550400,-848047723200,0,201988140055,9403985100800,109413498880,-1122023879680,-1965983154130,0,185902362590,0,37342935070⟩ 99983125590 71597133650 ⟨by decide,by decide,by decide,wideB128e⟩
  norm_num[Line53.total,Line53.offset] at sumJ
  right
  linarith only[u0,b.p9,b.p14,b.p15,b.sn,b.ha,b.hb,b.r4,band.cc,fee,jn,lm,failureB,mfee,sumJ,yu,bounde,capJ]
 ·have sumJ:=payJ ⟨30327891759624478586617128960,30327891759624478586617128960,-35574272000108234429878892544,8105618492873282285834539872,20786400805031908790348704928,-28892019297905191076183244800,-4852385979751417481436056736,0,813044624854599346614904098,45033022369317535979142912000,676033674351216631284367360,-7112810977902223122806452224,-12431071600183353123799067472,1352067348702433262568734720,1210740534312679698256396392,32356991398855002742631248,6059937596724117433784294⟩ 1194916682147682018057661302 133499478739730078647780851 ⟨by decide,by decide,by decide,wideB128d⟩
  norm_num[Line53.total,Line53.offset] at sumJ
  by_cases yes7 : 1127994428699520-3561182000*(x 1)-98640400*(back+boost)-1813420525*(x 4)-3047282880*(x 5)+4434357795*(x 6)-8904392360*db-3442286400*dt+3659822400*du-7891232000*ix-17253281205*j-12200000000*l+20840000000*g<0
  ·exact .inl yes7
  have no7:=le_of_not_gt yes7
  right
  linarith only[u0,b.p9,b.p14,b.p15,b.sn,b.ha,b.hb,b.r4,band.mn,band.cc,band.xx,fee,jn,lm,gn,failureB,mfee,sumJ,no7,boundd,capJ]
 ·have sumJ:=payJ ⟨65139127259904,60180629249280,-70167762608896,12036975405080,44974684268520,-57011659673600,-12314768872680,0,3794333761590,84220738755840,1326638673920,-13604539541120,-22397936172735,0,1153437931395,834090361810,610790645565⟩ 1246320281475 0 ⟨by decide,by decide,by decide,wideB128z⟩
  norm_num[Line53.total,Line53.offset] at sumJ
  right
  linarith only[u0,b.p9,b.p14,b.p15,b.sn,b.ha,b.hb,b.r4,band.mn,band.cc,band.xx,fee,jn,lm,failureB,mfee,sumJ,yu,bounde,capJ]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
