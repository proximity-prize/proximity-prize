import ProximityPrize.SubmissionBinaryLower.Price71
import ProximityPrize.SubmissionBinaryLower.LocalhighB128e
import ProximityPrize.SubmissionBinaryLower.LocalhighB128d
import ProximityPrize.SubmissionBinaryLower.LocalwideB128z
set_option Elab.async false

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 2200000
set_option maxRecDepth 7200

/-- The middle range is constrained by the high-multiplicity branch or the total mass bound. -/
theorem highBands128 {z y j c x : ℚ} (band : Band53 128 z y j c x) (lo : 2304 ≤ y)
    (hi : y < 8448) : 2*j+1370 ≤ y := by
 rcases band.strong128 rfl with a|⟨a,_,_⟩|⟨a,_,_⟩|⟨a,_,_⟩|⟨a,_,_⟩|⟨a,_,_⟩|⟨a,_,_⟩|⟨_,a,_⟩|a
 all_goals first | exact a | linarith only[lo,a] | skip
 rcases (band.envelope128 rfl).2.2 with h|h|h <;> linarith only[a,h,hi]

theorem highH74G128 {x:ℕ→ℚ} {z ee db dt du ix sl back joint cr xr sr w2 j l g boost:ℚ}
 (b:Base53 x z ee db dt du ix sl back)
 (band:Band53 128 ((x 18 - x 19) / 2) (x 15 - 2 * x 19) joint cr xr)
 (u0:du ≤ db)
 (jn:0 ≤ j)
 (lm:l ≤ x 4)
 (gn:0 ≤ g)
 (failureB:-340868128000+1100000*(x 1)+20000*(back+boost)+3863250*(x 4)+1413000*(x 5)-1336750*(x 6)-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j-8100000*l+12000000*g≤0)
 (gm:g≤db) (cg:2*joint+1370≤x 15-2*x 19)
 (range74:(4 * sr ≤ 21 * (8 * ((x 18 - x 19) / 2) + (x 15 - 2 * x 19 - 4 * ((x 18 - x 19) / 2))) + 12 * 0 ∧
   2 * w2 ≤ 28 * ((x 18 - x 19) / 2) + 5 * (x 15 - 2 * x 19 - 4 * ((x 18 - x 19) / 2)) + 2 * 0 ∧ x 15-2*x 19≤6144) ∨
  (4 * sr ≤ 21 * (8 * ((x 18 - x 19) / 2) + (x 15 - 2 * x 19 - 4 * ((x 18 - x 19) / 2))) + 12 * (8 * ((x 18 - x 19) / 2) + 2 * x 10 - 4 * (x 17 + x 15 - x 19) - 4 * x 14) ∧
   2 * w2 ≤ 28 * ((x 18 - x 19) / 2) + 5 * (x 15 - 2 * x 19 - 4 * ((x 18 - x 19) / 2)) + 2 * (8 * ((x 18 - x 19) / 2) + 2 * x 10 - 4 * (x 17 + x 15 - x 19) - 4 * x 14) ∧ x 15-2*x 19≤8448))
 (jB72:JWitnessB72 128 .psi db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr w2) :
  1127994428699520-3561182000*(x 1)-98640400*(back+boost)-1813420525*(x 4)-3047282880*(x 5)+4434357795*(x 6)-8904392360*db-3442286400*dt+3659822400*du-7891232000*ix-17253281205*j-12200000000*l+20840000000*g<0 ∨
  1147893392809984-3629052800*(x 1)-97132160*(back+boost)+1369518808*(x 4)-3259896440*(x 5)+4505231208*(x 6)-9538319880*db-3267330560*dt+3726184960*du-7770572800*ix-17407055312*j-17968000000*l+27200000000*g<0:=by
 by_cases yes7 : 1127994428699520-3561182000*(x 1)-98640400*(back+boost)-1813420525*(x 4)-3047282880*(x 5)+4434357795*(x 6)-8904392360*db-3442286400*dt+3659822400*du-7891232000*ix-17253281205*j-12200000000*l+20840000000*g<0
 ·exact .inl yes7
 have no7:=le_of_not_gt yes7
 right
 obtain ⟨modeJ,JJ,capJ,payJ⟩:=jB72
 cases modeJ <;> simp only[JFee72] at capJ
 ·have sumJ:=payJ ⟨646202789537579825967048743424,570324067408565213451261338112,-677553120676951501136597771776,131540247888180378770672627200,418326685177026403473751257600,-549866933065206782244423884800,-92481796195937383844126118400,0,20894559623767072327378018157,600113993963190401650602393600,13018143602507730030789672960,-63675734783828597284840017920,-236412149065890930526662531034,0,23504766506766579721487334874,0,3092315509145352819235649438⟩ 13843502521548287503324581286 7875307081806677811911214720 ⟨by decide,by decide,by decide,highB128e⟩
  norm_num[Line53.total,Line53.offset] at sumJ
  rcases range74 with ⟨fee,mfee,yr⟩|⟨fee,mfee,yr⟩
  ·linarith only[u0,b.p8,b.p10,b.p14,b.p15,b.p16,b.p17,b.dn,b.sn,b.ha,b.r0,b.r6,band.cc,fee,jn,lm,gm,failureB,mfee,cg,yr,sumJ,no7,capJ]
  ·linarith only[u0,b.p9,b.p15,b.dn,b.sn,b.hb,b.r4,band.mn,band.cc,fee,jn,lm,gm,failureB,mfee,cg,sumJ,no7,capJ]
 ·have sumJ:=payJ ⟨290631746584563062160654508032,249465784567798023151261992192,-293972794298503648383920979968,68187208048181997219282672888,170512708890880909559808271112,-238699916939062906779090944000,-39017498956758899767110927112,0,6072325790927405406766949256,291440917090134506959959022592,5609758061115358066505011200,-39899836561663779142719078400,-103690414301963516090121347246,13794096100168256850427398226,10328590168319477066426411072,477653972436115512198369760,0⟩ 9754374739189724941777731778 1208421638119455818577101505 ⟨by decide,by decide,by decide,highB128d⟩
  norm_num[Line53.total,Line53.offset] at sumJ
  rcases range74 with ⟨fee,mfee,yr⟩|⟨fee,mfee,yr⟩
  ·linarith only[u0,b.p9,b.p11,b.p14,b.p15,b.p16,b.dn,b.sn,b.ha,b.hb,b.r4,b.r6,band.cc,band.xx,jn,lm,gm,failureB,mfee,cg,yr,sumJ,no7,capJ]
  ·linarith only[u0,b.p9,b.p15,b.dn,b.sn,b.hb,b.r4,band.cc,band.xx,jn,lm,gm,failureB,mfee,cg,sumJ,no7,capJ]
 ·have sumJ:=payJ ⟨65139127259904,60180629249280,-70167762608896,12036975405080,44974684268520,-57011659673600,-12314768872680,0,3794333761590,84220738755840,1326638673920,-13604539541120,-22397936172735,0,1153437931395,834090361810,610790645565⟩ 1246320281475 0 ⟨by decide,by decide,by decide,wideB128z⟩
  norm_num[Line53.total,Line53.offset] at sumJ
  rcases range74 with ⟨fee,mfee,yr⟩|⟨fee,mfee,yr⟩
  ·linarith only[u0,b.p9,b.p11,b.p15,b.p16,b.sn,b.ha,b.r3,b.r4,b.r6,band.mn,band.cc,band.xx,fee,jn,lm,failureB,mfee,cg,yr,sumJ,capJ]
  ·linarith only[u0,b.p9,b.p15,b.sn,b.ha,b.hb,b.r4,band.mn,band.cc,band.xx,fee,jn,lm,failureB,mfee,cg,yr,sumJ,capJ]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
