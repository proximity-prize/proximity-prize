import ProximityPrize.SubmissionBinaryLower.Price72
import ProximityPrize.SubmissionBinaryLower.GateRows75
import ProximityPrize.SubmissionBinaryLower.ShiftNative73
import ProximityPrize.SubmissionBinaryLower.TerminalCharge69
import ProximityPrize.SubmissionBinaryLower.PoleBonus72
import ProximityPrize.SubmissionBinaryLower.DropHasse72
import ProximityPrize.SubmissionBinaryLower.Charge32Extra71
import ProximityPrize.SubmissionBinaryLower.FlatJoint71
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthCloseCost47
import ProximityPrize.SubmissionBinaryLower.ExpenseGoal69
import ProximityPrize.SubmissionBinaryLower.GCapsZ47
import ProximityPrize.SubmissionBinaryLower.CollectNative68
import ProximityPrize.SubmissionBinaryLower.FourthJetTCharge49
import ProximityPrize.SubmissionBinaryLower.PackOfFourthTVal47
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ucl
open BetaKernel.Table ube
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
def qHw (x:ℕ->ℚ) (z db pole back dt:ℚ):Prop:=
 Fits60 x z/\ ∀ du ix boost:ℚ,pole=2*dt+du->0<=du->0<=ix->0<=boost →
 x 8+4*ix<=x 1->Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost
theorem qHz {x:ℕ->ℚ} {z j db pole back dt:ℚ} (row:DegreeRows x) (cf:StableGuard63 x z)
 (dn:0<=db) (tn:0<=dt)
 (mid:uwR 9178672 4589904 4415204 2397478 1215826 2613304 1715826 386696 517087 465826 x z (2886696*j))
 (high:uwR 100010 (-11276) 105306 58367 29540 87902 41633 8879 12454 11387 x z (93565*j))
 (pa:uwR 100000 0 117443 57927 29656 87583 42073 11752 13110 11031 x z (98671*j+0*back+(-14463)*db+(-22176)*dt+(0)*(pole-2*dt)))
 (pb:uwR 100000 0 99350 53033 28176 55683 38118 7184 11602 11049 x z (60107*j+354*back+(-43908)*db+(0)*dt+(-16189)*(pole-2*dt)))
 (limit:xKB x<=15232) (caps:ucG.kNA (xKB x) j):qHw x z db pole back dt:=by
 have jy:j<=xKB x:=by
  unfold ucG.kNA at caps
  rcases caps with h|h|h|h|h|h <;> obtain ⟨h1,h2⟩:=h <;> linarith only[h1,h2]
 have cheap:5*j<=4*xKB x+4700:=by
  unfold ucG.kNA at caps
  rcases caps with h|h|h|h|h|h <;> obtain ⟨h1,h2⟩:=h <;> linarith only[h1,h2]
 have disj:=JoX row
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
 unfold uwR x_B x_C xKB at pa pb mid high
 unfold xKB at limit jy cheap
 rcases disj with cc|⟨c,p,bb⟩
 ·have fit:Fits60 x z:=by
   constructor
   ·by_contra! b0;linarith only[p16,p15,p13,n3,p8,n0,p9,p10,p11,odd,cc,mid,cf.cross3,jy,cheap,pa,dn,tn,b0]
   ·by_contra! b0;linarith only[cf.cross3,n1,p8,p9,p10,jy,p11,pa,p15,high,cheap,dn,b0,tn,p16,p13,odd,n0,cc]
   ·by_contra! b0;linarith only[p8,p9,dn,p11,cf.extra400,p13,odd,p15,pa,p10,tn,b0,cc,jy,high,cheap,n0,n3,p16]
   ·by_contra! b0;linarith only[b0,p10,pa,p11,p15,n0,cc,mid,dn,cf.cross3,cheap,p9,jy,n1,p13,p8,tn,p16,odd]
   ·by_contra! b0;linarith only[dn,p15,p10,jy,cheap,p13,n1,odd,tn,cc,p11,mid,p8,b0,cf.extra400,p9,n0,p16,pa]
   ·by_contra! b0;linarith only[odd,pa,cc,cheap,n3,n0,p8,p16,p10,dn,p9,p13,p11,cf.extra400,cf.cross3,tn,mid,p15,b0]
   ·by_contra! b0;linarith only[p9,p15,p13,p8,n0,b0,mid,p11,jy,pa,tn,p16,odd,cc,cf.extra400,cheap,n3,p10,dn]
   ·by_contra! b0;linarith only[n3,cheap,cc,n0,odd,jy,dn,cf.cross3,b0,tn,p11,p15,mid,p13,p8,pa,p10,p9,p16]
   ·by_contra! b0;linarith only[p13,pa,tn,p8,cf.short41b,p16,cf.extra400,cheap,p9,p10,b0,p15,n0,high,odd,p11,n3,cc,dn]
   ·by_contra! b0;linarith only[n1,b0,cc,n3,dn,p13,p15,cheap,high,p8,p9,cf.crossFour73,p10,tn,n0,odd,pa,p11,p16]
   ·apply lt_of_lt_of_le _ (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _)))
    by_contra! b0;linarith only[p16,tn,n0,p15,cf.extra359,odd,pa,dn,cheap,cf.cross3,p10,p11,b0,p13,n1,p8,cc,p9,high]
   ·left;by_contra! b0;linarith only[cf.cross3,cf.crossEven73,p10,tn,n1,p15,high,cc,p9,p8,p11,p16,cheap,b0,p13,n0,odd,pa,dn]
  refine ⟨fit,?_⟩
  intro du ix boost eq un i0 boost0 ha
  rw[eq] at pb pa
  have den:=fit.den
  refine ⟨?_,?_,?_,?_⟩
  ·by_contra! bad;linarith only[p15,n1,p10,pa,p16,n3,p11,n0,cheap,cf.cross3,p13,high,odd,p8,p9,cc,jy,dn,ha,bad]
  ·by_contra! bad;linarith only[p15,cheap,p16,p11,n1,cf.cross18,bad,odd,p13,p8,mid,high,cf.cross3,cc,p9,p10,cf.cross15]
  ·intro _ _ _ _;left;by_contra! bad;linarith only[p10,cheap,cf.cross3,p16,p13,pb,pa,p9,p15,un,odd,n3,jy,p8,tn,p11,n1,dn,n0,cc,bad]
  intro jx l g jn jt jo ln lm gn gm f
  constructor
  ·right;right;right;left;by_contra! w3;linarith only[n3,odd,un,p13,p8,cf.cross3,p10,i0,p15,jn,boost0,n0,pb,cf.crossFour73,cheap,jy,gm,ln,p9,cc,pa,p11,tn,p16,f,w3]
  ·by_contra! bad;linarith only[jy,p13,p8,p9,cf.extra400,jn,n0,cheap,n3,odd,cf.short41b,ha,p15,pa,dn,un,tn,p10,bad,p11,p16,cc,pb]
 ·unfold terminalSmall.umR at c
  unfold terminalSmall.utU at p
  have fit:Fits60 x z:=by
   constructor
   ·by_contra! b0;linarith only[mid,p11,p13,jy,p8,p12,cheap,p9,dn,b0,n0,tn,p16,pa,p,n3,c,cf.cross3,bb]
   ·by_contra! b0;linarith only[p13,p11,tn,bb,jy,n0,mid,p8,c,p12,cheap,p9,pa,p,p16,n1,dn,cf.cross3,b0]
   ·by_contra! b0;linarith only[c,p16,b0,p9,high,jy,pa,tn,cheap,p13,n3,p,dn,p8,n0,cf.cross3,bb,p12,p11]
   ·by_contra! b0;linarith only[p8,p,p13,b0,jy,c,bb,n1,dn,cf.cross3,cheap,n0,p16,tn,p9,p11,p12,mid,pa]
   ·by_contra! b0;linarith only[b0,jy,cheap,dn,tn,p,p8,n1,n0,cf.extra400,p12,c,p16,bb,mid,p11,p13,p9,pa]
   ·by_contra! b0;linarith only[cheap,p9,c,b0,p8,p13,p12,jy,high,cf.extra400,p16,p11,p,pa,n3,bb,tn,dn,n0]
   ·by_contra! b0;linarith only[p16,b0,p9,cf.extra400,bb,c,p13,jy,p11,p12,p,pa,tn,high,n3,dn,p8,cheap,n0]
   ·by_contra! b0;linarith only[n0,p16,p14,pa,cf.cross3,n3,p10,p12,dn,cheap,mid,b0,p13,bb,p9,p11,tn,p15,p17,c]
   ·by_contra! b0;linarith only[cf.cross3,dn,tn,p13,bb,jy,n0,p8,p12,pa,p9,p,b0,cheap,p16,p11,high,c,n1]
   ·by_contra! b0;linarith only[p12,p9,pa,n0,p15,p10,p11,tn,n3,dn,high,cheap,p16,b0,cf.cross3,bb,p13,n1,c,p14]
   ·apply lt_of_lt_of_le _ (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _)))
    by_contra! b0;linarith only[cf.crossFour73,p13,n1,n0,n3,p8,high,p,dn,p16,p11,p9,tn,cheap,pa,c,b0,p12,bb]
   ·left;by_contra! b0;linarith only[bb,pa,high,n0,p11,c,p9,p8,cf.short41b,cf.extra400,cheap,p13,p12,tn,p16,dn,n3,p,b0]
  refine ⟨fit,?_⟩
  intro du ix boost eq un i0 boost0 ha
  rw[eq] at pb pa
  have den:=fit.den
  refine ⟨?_,?_,?_,?_⟩
  ·by_contra! bad;linarith only[c,p8,pa,p10,p14,cheap,bad,n3,dn,p11,n0,den,cf.cross3,p13,p15,n1,p9,p12,ha,bb,p16]
  ·by_contra! bad;linarith only[p13,p16,cheap,cf.cross18,bad,p12,p9,p11,high,mid,cf.cross15,p10,p,n1,bb,cf.cross3,c,p15]
  ·intro _ _ _ _;left;by_contra! bad;linarith only[cheap,bad,cf.crossFour73,cf.cross3,pb,n1,p14,den,bb,p9,dn,c,p12,p10,n0,p15,un,p,p13,p16,p11]
  intro jx l g jn jt jo ln lm gn gm f
  constructor
  ·right;right;right;left;by_contra! w3;linarith only[p,f,ln,w3,cf.crossFour73,jn,boost0,gm,c,p12,p13,p11,bb,dn,p16,cheap,p9,un,i0,n0,n3,pa,jy,p8,pb,den]
  ·by_contra! bad;linarith only[ha,cheap,p16,c,p12,p11,pa,bb,n0,cf.short41b,p,jn,tn,jy,pb,n3,cf.extra400,dn,p8,un,bad,p9,p13]
theorem qHA {x:ℕ->ℚ} {z db pole back dt:ℚ} (dn:0<=db) (tn:0<=dt) (row:DegreeRows x)
  (hz:z<=x 8)
  (short39:1000*x 1+1300*(2*x 4+x 5)<=317102000+1197*x 6)
  (tight42:1000*x 1+1317*(x 4+x 5)<=320563000+1145*x 6)
  (cf:StableGuard63 x z) (e8:kOY x z) (nx:0<=x 20)
  (cases:(upy x/\uo1 x/\url x/\u9W x z db pole back dt)):
  Jao x z\/qHw x z db pole back dt:=by
 by_cases stop:qHw x z db pole back dt
 ·exact Or.inr stop
 left
 have skip (j:ℚ):=qHz (j:=j) (back:=back) (pole:=pole) row cf dn tn
 have c4:=cf.crossFour68
 unfold kOY at e8
 have disj:=JoX row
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
 unfold Jaq x_B at s
 have r:524288+4*x 6-x 14-x 10-3*(x 4+x 5)<=0:=by linarith only[s,p14,n1]
 have hzt:z<=x 1:=hz.trans p9
 unfold Jao J4w J4o uhL
 obtain ⟨riii,le,mass,row⟩:=cases
 ·unfold upy x_B x_C xKB at riii
  unfold url x_B x_C xKB at mass
  unfold uo1 x_B x_C xKB at le
  by_contra fail
  push Not at fail
  obtain ⟨objD,objL,objE⟩:=fail
  rcases disj with cc|⟨c,p,bb⟩
  ·unfold u9W uwR x_B x_C xKB at row
   rcases row with hrow|⟨j,cap,md,third,pa,pb,limit⟩|⟨hy,hrow⟩|⟨hy,hrow⟩
   ·linarith only[n0,n1,n3,p9,p10,p11,p13,p15,p16,odd,short39,riii,cc,hrow]
   ·exact stop (skip j md third pa pb limit cap)
   ·linarith only[tight42,n0,n3,p9,p10,p11,p13,p15,p16,p17,odd,s,cc,hy,hrow,cf.extra359]
   ·linarith only[hz,short39,p15,p13,p16,c4,p17,p9,n1,p11,p14,n0,hrow,hy,cc,p10]
  ·unfold terminalSmall.umR at c
   unfold terminalSmall.utU at p
   unfold u9W uwR x_B x_C xKB at row
   rcases row with hrow|⟨j,cap,md,third,pa,pb,limit⟩|⟨hy,hrow⟩|⟨hy,hrow⟩
   ·linarith only[p13,p10,c,p16,p15,s,n1,p9,short39,p11,p12,mass,p8,p14,bb,hrow]
   ·exact stop (skip j md third pa pb limit cap)
   ·linarith only[n0,p9,s,hy,p13,cf.extra359,c,p15,p14,p16,c4,hrow,p10,bb,hz,p11,p12]
   ·linarith only[hy,p8,c,c4,n1,p11,short39,p12,p9,p15,hrow,p13,p10,n0,hz,p14,p16]
end ProximityPrize.SubmissionBinaryLower.ucl
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
open ucl
open uby (denominator)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
section
private theorem a7 {D:ubN} (miss:¬ujH D):
  ((ucu.nativeExceptional D:ℤ)+3*(D.n3:ℤ)<=279038/\1790421374<((D.W_F:ℤ)-5242874)+3288*((uby.denominator (D.gj 2)).natDegree:ℤ)+2770*((D.n0:ℤ)+(D.n1:ℤ))+66*(D.n3:ℤ)+2770*(ucu.nativeExceptional D:ℤ))\/1000000*((D.W_F:ℤ)-5242874)+2438450*(D.n0:ℤ)+1219161*(D.n1:ℤ)-1153087*(D.n3:ℤ)-81240*((uby.denominator (D.gj 2)).natDegree:ℤ)<292683000000:=by
 by_cases small:1000000*((D.W_F:ℤ)-5242874)+2438450*(D.n0:ℤ)+1219161*(D.n1:ℤ)-1153087*(D.n3:ℤ)-81240*((uby.denominator (D.gj 2)).natDegree:ℤ)<292683000000
 ·exact Or.inr small
 left
 by_contra unpaid
 apply miss
 unfold ujH
 iterate 16 right
 left
 constructor
 ·intro low
  clear * - low unpaid
  omega
 ·clear * - small
  omega
theorem K3T {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (r:K[X]) (h:¬kOY (yR2 A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ)):
  ujH D:=by
 unfold ujH
 iterate 12 right
 unfold kOY at h
 simp only[yR2] at h
 by_contra hx
 apply h
 refine ⟨?_,?_,?_⟩
 ·by_contra! bad
  apply hx
  left
  apply (Int.cast_le (R:=ℚ)).mp
  push_cast at bad ⊢
  linarith only[bad]
 ·by_contra! bad
  apply hx
  right;left
  apply (Int.cast_le (R:=ℚ)).mp
  push_cast at bad ⊢
  linarith only[bad]
 constructor
 ·intro small YTv w
  by_contra! bad
  apply hx
  right;right;left
  refine ⟨?_,?_,?_,?_⟩
  ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at small ⊢;exact small
  ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at YTv ⊢;linarith only[YTv]
  ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at w ⊢;linarith only[w]
  ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at bad ⊢;linarith only[bad]
 ·intro small w
  by_contra! bad
  apply hx
  right;right;right;left
  refine ⟨?_,?_,?_⟩
  ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at small ⊢;exact small
  ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at w ⊢;linarith only[w]
  ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at bad ⊢;linarith only[bad]
theorem K3W [ProximityPrize.SubmissionBinaryLower.ucl.ExpenseProof69] {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (r:K[X]) (input:NativeInputs A r)
  (On:xvp (udN D)≠0)
  (gate:1000*((D.W_F:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<332187001+1053*(D.n3:ℤ))
  (short39:1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))<=317102000+1197*(D.n3:ℤ))
  (a9:StableGuard63 (yR2 A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ))
  (eft:1000000*((D.W_F:ℤ)-5242874)+1970753*(D.n0:ℤ)+985132*(D.n1:ℤ)-984249*(D.n3:ℤ)-163073*((uby.denominator (D.gj 2)).natDegree:ℤ)<273235000000)
  (qat:1000000*((D.W_F:ℤ)-5242874)+2231880*(D.n0:ℤ)+1115773*(D.n1:ℤ)-1113741*(D.n3:ℤ)-115585*((uby.denominator (D.gj 2)).natDegree:ℤ)<281878000000)
  (tight42:1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))<=320563000+1145*(D.n3:ℤ))
  (aj:(0<= -1242905901+((D.W_F:ℤ)-5242874)+530*(D.n3:ℤ)+1576*(ucu.nativeExceptional D:ℤ)+2510*((uby.denominator (D.gj 2)).natDegree:ℤ)+2238*(D.n0:ℤ)+2238*(D.n1:ℤ)\/0<=287342001897969+(-1000000000)*((D.W_F:ℤ)-5242874)+(-2312719502)*(D.n0:ℤ)+(-1156215172)*(D.n1:ℤ)+1097861733*(D.n3:ℤ)+(-19751316)*(ucu.nativeExceptional D:ℤ)+91522952*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (ab:0<=316149223844+(-1000000)*((D.W_F:ℤ)-5242874)+(-2546147)*(D.n0:ℤ)+(-1272982)*(D.n1:ℤ)+1212220*(D.n3:ℤ))
  (ai:(0<= -1326327427+((D.W_F:ℤ)-5242874)+2726*(D.n0:ℤ)+2726*(D.n1:ℤ)+1954*(D.n3:ℤ)+2722*(ucu.nativeExceptional D:ℤ)+3384*((uby.denominator (D.gj 2)).natDegree:ℤ)\/0<=0xf7caf89d4374+(-1000000000)*((D.W_F:ℤ)-5242874)+(-1965775620)*(D.n0:ℤ)+(-982725655)*(D.n1:ℤ)+986565722*(D.n3:ℤ)+(-82757)*(ucu.nativeExceptional D:ℤ)+163585566*((uby.denominator (D.gj 2)).natDegree:ℤ))):
  ujH D\/(A.secondPhi B=0/\((Core48 (yR2 A B r) ((denominator (D.gj 2)).natDegree:ℚ)/\ ¬T60.uoJ A B r)\/(BareCore69 (yR2 A B r) ((denominator (D.gj 2)).natDegree:ℚ)/\T60.uoJ A B r))):=by
 by_cases h:A.secondPhi B=0
 ·by_cases e8gate:kOY (yR2 A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ)
  swap
  ·exact Or.inl (K3T A B r e8gate)
  by_cases obj:Jao (yR2 A B r) ((denominator (D.gj 2)).natDegree:ℚ)
  swap
  ·by_cases hp:T60.uoJ A B r
   ·exact Or.inr ⟨h,.inr ⟨kXu input h short39 tight42 obj,hp⟩⟩
   exact Or.inr ⟨h,.inl ⟨kXv input h hp short39 tight42 a9 e8gate obj,hp⟩⟩
  left
  unfold Jao J4w J4o uhL at obj
  simp only[yR2] at obj
  unfold ujH
  rcases obj with h₁ | h₂ | h₃
  ·left
   apply (Int.cast_le (R:=ℚ)).mp
   push_cast at h₁ ⊢
   linarith only[h₁]
  ·right;left
   apply (Int.cast_le (R:=ℚ)).mp
   push_cast at h₂ ⊢
   linarith only[h₂]
  ·iterate 10 right
   left
   apply (Int.cast_le (R:=ℚ)).mp
   push_cast at h₃ ⊢
   linarith only[h₃]
 ·left
  have a4:1000000*((D.W_F:ℤ)-5242874)+2294668*(D.n0:ℤ)+1147192*(D.n1:ℤ)-1103801*(D.n3:ℤ)-96674*((uby.denominator (D.gj 2)).natDegree:ℤ)<285933000000:=by
   have ht:=a9.crossFour68
   simp only[yR2] at ht
   apply (Int.cast_lt (R:=ℚ)).mp
   push_cast at ht ⊢
   exact ht
  by_cases paid73:ujH D
  ·exact paid73
  have ak:=KcY s input.p0 p q r input.qn input.p2 input.q2 input.r2
   On R T input.Tn input.norm A B h input.width gate short39 a4 eft qat (a7 paid73) aj ab ai input.cap input.primitive
  unfold ujH
  exact Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_right
   (Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_right Or.inl)))))))) ak
end
end
end
end ProximityPrize.SubmissionBinaryLower.ubQ
section UnitGroupOfFourthMoveGlobal47
section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProximityPrize.SubmissionBinaryLower.ube.ubf
namespace ProximityPrize.SubmissionBinaryLower.ube
section
open Polynomial ubl ubY ucB ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000
section GlobalBridge
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
local notation "SL48" => Finset.subset_union_left
local notation "SR48" => Finset.subset_union_right
private lemma nzK (f:K[X]) (h:f≠0):planeMap f≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
attribute [local irreducible] uhB ujD Ndom
theorem qHB
  (data:A.TerminalData B r) (cut pole T₀:K[X]) (tn:T₀≠0) (cn:cut≠0) (pn:pole≠0) (moved:um0 data cut pole T₀) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p ^ 2=(D.gj 2*D.gj 0).derivative)
  (q2:q ^ 2=(D.gj 2*D.gj 1).derivative) (r2:r ^ 2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<525067)
  (cap:∀ i,D.k i<=3)
  (primitive:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0\/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ) (level:4<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J ^ (2 ^ j)) (dPow:B.den=e ^ (2 ^ j))
  (C₄ root:EL) (cPow:C₄ ^ 4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
  (ratioPow:upA A B j e C₄=root ^ (2 ^ (j-4)))
  (dI:xmE root≠0)
  (cw:YRr (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom≠0)
  (t:ubf.Window) (range:t.bound ((2^j:ℕ):ℤ))
  (tnsp:t≠.sp)
  (hrange:t=.h512->((2^j:ℕ):ℤ)=512\/1024<=((2^j:ℕ):ℤ))
  (cN:¬ FifthJet.Trial.Zero45 (J.map jK) (e.map jK) root) :
  let degR:ℚ:=xdc R
  let zDen:ℚ:=(B.den.natDegree:ℤ)
  let degK:ℚ:=xdc (udG p q r)
  let degY:ℚ:=((k3t (C A.eta) B.num B.den).natDegree:ℤ)
  let degU:ℚ:=(xdc A.P:ℚ)+(xdc B.next:ℚ)+degY
  let nLow:ℚ:=((D.n0+D.n1:ℕ):ℤ)
  let nOne:ℚ:=(D.n1:ℤ)
  let nThree:ℚ:=(D.n3:ℤ)
  ubf.K4u (cut.natDegree:ℚ) (pole.natDegree:ℚ) (ujD D cut pole:ℚ) (T₀.natDegree:ℚ) degR zDen degK degU degY nLow nOne nThree (((D.gj 2).natDegree:ℚ)-((uby.denominator (D.gj 2)).natDegree:ℚ)) (ukG T₀) (ucl.uqW A B):=by
 let H:ℤ:=((2 ^ j:ℕ):ℤ)
 let JL:=J.map jK
 let eL:=e.map jK
 let P:=(ratModel root).num
 let Q:=(ratModel root).denom
 let Rexpr:=YRr JL eL P Q
 let log:=xmE root/root
 have cs:Function.Injective jK:=(algebraMap K L).injective
 have aW:JL≠0:=(Polynomial.map_ne_zero_iff cs).mpr Jn
 have lift (w:E) (wn:w≠0):ext w≠0:=(_root_.map_ne_zero ext).mpr wn
 have rn:root≠0:=fun hz => dI (by
  rw[hz,← map_zero (algebraMap L[X] EL),ufU,derivative_zero,map_zero])
 have dj:root+1≠0:=fun hz => dI (by
  have h1:root=1:=(eq_neg_of_add_eq_zero_left hz).trans (CharTwo.neg_eq _)
  rw[h1,← map_one (algebraMap L[X] EL),ufU,derivative_one,map_zero])
 obtain ⟨cy,cx,aK,ai,dC,_,rootPlus⟩:=utr root rn
 obtain ⟨e9,b9⟩:=dC dI
 let gV:=ext (planeMap (A.secondG B))
 let rV:=ext R
 let kV:=ext A.terminalK
 let dV:=ext (A.terminalD B)
 let yV:=ext (A.terminalY B)
 let zV:=ext (planeMap B.den)
 have a9:0<H:=by unfold H;positivity
 have dP:eL≠0:=(Polynomial.map_ne_zero_iff cs).mpr en
 have dfL:(JL*eL).derivative≠0:=by
  unfold JL eL
  rw[← Polynomial.map_mul,derivative_map]
  exact (Polynomial.map_ne_zero_iff cs).mpr df
 have copL (x:L) (hx:(JL.rootMultiplicity x:ℤ)=1):(eL.rootMultiplicity x:ℤ)=0:=by
  obtain ⟨kind,atSite⟩:=ujT D cap x
  obtain ⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
  have hg:(data.pointNumbers x m).secondNumerator=H*(JL.rootMultiplicity x:ℤ):=by
   change ord x (ext (planeMap (A.secondG B)))=_
   rw[gPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ Jn)),ucj]
  have he:(data.pointNumbers x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
   change ord x (ext (planeMap B.den))=_
   rw[dPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ en)),ucj]
  rw[hx,mul_one] at hg
  have nz:(data.pointNumbers x m).secondNumerator≠0:=by rw[hg];exact a9.ne'
  have h0:(data.pointNumbers x m).secondDenominator=0:=by
   exact pr.coprime_second.resolve_left nz
  rw[h0] at he
  exact (mul_eq_zero.mp he.symm).resolve_left a9.ne'
 have denL:(B.den.natDegree:ℤ)=H*(eL.natDegree:ℤ):=by
  unfold eL H
  rw[dPow,natDegree_pow,natDegree_map_eq_of_injective cs,Nat.cast_mul]
 have bl:2*2^j+4*B.den.natDegree<=(k3t (C A.eta) B.num B.den).natDegree:=by
  have hj:=A.uAA8 B bn width j J e gPow dPow
  obtain ⟨low,high,ld,_,split⟩:=kz2 j hj
  have deg:=A.u0d B j J e gPow dPow low high ld split
  rw[deg]
  exact le_max_left _ _
 have minY:4*B.den.natDegree<=(k3t (C A.eta) B.num B.den).natDegree:=
  (Nat.le_add_left _ _).trans bl
 let aT:=((k3t (C A.eta) B.num B.den).natDegree:ℤ)-4*(B.den.natDegree:ℤ)
 have Y41n:0<=aT:=by clear * - minY aT;unfold aT;omega
 have capsL (i:ℕ) :
   4*H*((eL*hasseDeriv i JL+JL*hasseDeriv i eL).natDegree:ℤ)<=
   8*(B.den.natDegree:ℤ)+aT-2*H:=by
  change 4*H*((hasseD i (J.map jK) (e.map jK)).natDegree:ℤ)<=_
  rw[YRv,natDegree_map_eq_of_injective cs]
  have h:=Int.ofNat_le.mpr (Kcv A B j J e gPow dPow i bl)
  simp only[Nat.cast_add,Nat.cast_mul] at h
  unfold H aT
  norm_num only [Nat.cast_ofNat] at h
  linarith only[h]
 obtain ⟨aN,cv,dH,cg,cQ,bt,e6⟩:=ubf.K9U _
    ((k3t (C A.eta) B.num B.den).natDegree:ℤ) (B.den.natDegree:ℤ) (2*H)
    (by clear * - a9;omega) (by unfold H;clear * - bl;omega)
    (fun i=>by simpa only[add_sub_assoc,aT] using capsL i)
 have cZ:eL.natDegree<=JL.natDegree:=by
  unfold eL JL
  rw[natDegree_map_eq_of_injective cs,natDegree_map_eq_of_injective cs]
  have dg:=(A.uln B bn width).2
  rw[gPow,dPow,natDegree_pow,natDegree_pow] at dg
  apply Nat.le_of_mul_le_mul_left _ (by positivity:0<2 ^ j)
  clear * - dg
  omega
 obtain ⟨mode,jet,jetNZ,bo,jetLocal,bD,sel,W,Wn,cB,capW,atW,R2,R2nz,dK,el⟩:=
  FifthJet.Trial.uCZU JL eL aW dP dfL copL root rn dj dI H (B.den.natDegree:ℤ)
   (aT-aN) a9 denL dH cg cZ
 obtain ⟨Wg,Wgn,capG,atG⟩:=
  (FifthJet.Trial.uCZu JL eL aW dP dfL copL root rn dj H (B.den.natDegree:ℤ)
   (aT-aN) a9 denL dH cg cZ).resolve_left cN
 have jetCap:H*xdc jet<=FifthJet.kp6 mode (B.den.natDegree:ℤ)
   ((k3t (C A.eta) B.num B.den).natDegree:ℤ):=by
  refine bo.trans ?_
  clear * - mode aT cv
  unfold aT
  cases mode<;>simp only[FifthJet.kp6]<;>omega
 have cap2:4*H*xdc R2<=3*(8*(B.den.natDegree:ℤ)+
   ((k3t (C A.eta) B.num B.den).natDegree:ℤ)):=by
  refine dK.trans ?_
  clear * - aT cv
  unfold aT
  omega
 let dp:=ext (planeMap pole)
 let dc:=ext (planeMap cut)
 let ds:=ext (planeMap T₀)
 let lead:=planeMap (D.gj 2)
 let sites:Finset L:=((((((YKJ dp ∪ (YKJ (ext lead) ∪ ((D.gj 2).map jK).roots.toFinset)) ∪ YKJ dc) ∪ YKJ ds) ∪ (YKJ Wg ∪ YKJ R2)) ∪ ((YKJ W ∪ YKJ zV) ∪ (YKJ gV ∪ YKJ rV))) ∪ (((YKJ kV ∪ YKJ dV) ∪ (YKJ yV ∪ YKJ log)) ∪ ((YKJ Rexpr ∪ YKJ root) ∪ (uil D ∪ (YKJ jet ∪ ui8 D)))))
 have aI:YKJ ds ⊆ sites:=((((SR48).trans SL48).trans SL48).trans SL48)
 have cP:xdc ds=(T₀.natDegree:ℤ):=by
  unfold ds
  rw[uec _ _ (nzK _ tn),spatialDegree_algebraMap]
 have aw:YKJ dp ⊆ sites:=(((((SL48).trans SL48).trans SL48).trans SL48).trans SL48).trans SL48
 have cF:xdc dp=(pole.natDegree:ℤ):=by
  unfold dp
  rw[uec _ _ (nzK _ pn),spatialDegree_algebraMap]
 have aB:YKJ dc ⊆ sites:=(((((((SR48).trans SL48)).trans SL48)).trans SL48)).trans SL48
 have cH:xdc dc=(cut.natDegree:ℤ):=by
  unfold dc
  rw[uec _ _ (nzK _ cn),spatialDegree_algebraMap]
 have ap:YKJ Wg ⊆ sites:=((((((SL48).trans SR48)).trans SL48)).trans SL48)
 have dN:YKJ R2 ⊆ sites:=((((((SR48).trans SR48)).trans SL48)).trans SL48)
 have aX:YKJ W ⊆ sites:=((((((SL48).trans SL48)).trans SR48)).trans SL48)
 have aH:YKJ zV ⊆ sites:=((((((SR48).trans SL48)).trans SR48)).trans SL48)
 have am:YKJ gV ⊆ sites:=((((((SL48).trans SR48)).trans SR48)).trans SL48)
 have aF:YKJ rV ⊆ sites:=((((((SR48).trans SR48)).trans SR48)).trans SL48)
 have aC:YKJ kV ⊆ sites:=((((((SL48).trans SL48)).trans SL48)).trans SR48)
 have aG:YKJ dV ⊆ sites:=((((((SR48).trans SL48)).trans SL48)).trans SR48)
 have aD:YKJ yV ⊆ sites:=((((((SL48).trans SR48)).trans SL48)).trans SR48)
 have al:YKJ log ⊆ sites:=((((((SR48).trans SR48)).trans SL48)).trans SR48)
 have dL:YKJ Rexpr ⊆ sites:=((((((SL48).trans SL48)).trans SR48)).trans SR48)
 have bm:YKJ root ⊆ sites:=((((((SR48).trans SL48)).trans SR48)).trans SR48)
 have dD:uil D ⊆ sites:=((((((SL48).trans SR48)).trans SR48)).trans SR48)
 have aS:YKJ jet ⊆ sites:=((((((((SL48).trans SR48)).trans SR48)).trans SR48)).trans SR48)
 have dk:ui8 D ⊆ sites:=((((((((SR48).trans SR48)).trans SR48)).trans SR48)).trans SR48)
 have sa:YKJ (ext lead) ⊆ sites:=by intro x hx;simp[sites,hx]
 let odd (x:L):=ord x (ext lead)%2
 have osum:(∑ x∈sites,odd x)=((uby.denominator (D.gj 2)).natDegree:ℤ):=by
  have h:=unq jK (D.gj 2) D.ucc sites (by intro x hx;simp[sites,hx])
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[odd,lead]
  rw[ucj];omega
 have asum:(∑ x∈sites,ord x (ext lead))=((D.gj 2).natDegree:ℤ):=by
  rw[ucW (ext lead) sites sa,uec jK lead (nzK _ D.ucc)]
  exact spatialDegree_algebraMap _
 have aL:∀ x∈sites,
   ((∀(p':ℤ) (d':ubf.Line53),ubf.ubJ p' H->ubf.ub6 .g p' d' →
    0<=d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext lead)-odd x-d'.offset*ord x dp) (ord x gV) (uf0 j J x)
     (uem D x) (udQ D x) (ucY D x) (uhB D cut pole x:ℤ)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Rexpr-|ord x root|)) (H*ord x Wg)
     (if 0<ord x gV then ord x yV else 0))/\
   (((∀(p':ℤ) (d':ubf.Line53) (C':ℤ),ubf.ubJ p' H->ubf.udV sel p' d' C' →
    0<=d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext lead)-odd x-d'.offset*ord x dp) (ord x gV) (uf0 j J x)
     (uem D x) (udQ D x) (ucY D x) (uhB D cut pole x:ℤ)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Rexpr-|ord x root|)) (H*ord x Wg)
     (if 0<ord x gV then ord x yV else 0)+C'*(H*ord x W))/\
   (∀(p':ℤ) (d':ubf.Line53) (C' u74:ℤ),ubf.ubJ p' H->ubf.uiA sel p' d' C' u74 →
    0<=d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext lead)-odd x-d'.offset*ord x dp) (ord x gV) (uf0 j J x)
     (uem D x) (udQ D x) (ucY D x) (uhB D cut pole x:ℤ)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Rexpr-|ord x root|)) (H*ord x Wg)
     (if 0<ord x gV then ord x yV else 0)+C'*(H*ord x W)+u74*ucl.upo A B x))/\
   ((∀(p':ℤ) (d':ubf.Line53) (C' E':ℤ),ubf.ubJ p' H->ubf.klO mode sel p' d' C' E' →
    0<=d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext lead)-odd x-d'.offset*ord x dp) (ord x gV) (uf0 j J x)
     (uem D x) (udQ D x) (ucY D x) (uhB D cut pole x:ℤ)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Rexpr-|ord x root|)) (H*ord x Wg)
     (if 0<ord x gV then ord x yV else 0)+C'*(H*ord x W)+E'*(H*ord x jet))/\
   (mode=.e->sel=.skip-> ∀(p':ℤ) (d':ubf.Line53) (C' E':ℤ),ubf.ubJ p' H->ubf.u9u sel p' d' C' E' →
    0<=d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext lead)-odd x-d'.offset*ord x dp) (ord x gV) (uf0 j J x)
     (uem D x) (udQ D x) (ucY D x) (uhB D cut pole x:ℤ)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Rexpr-|ord x root|)) (H*ord x Wg)
     (if 0<ord x gV then ord x yV else 0)+C'*(H*ord x W)+E'*(H*ord x R2)))/\
   (∀(p':ℤ) (d':ubf.Line53) (C' E':ℤ),ubf.ubJ p' H->ubf.ule mode sel p' d' C' E' →
    0<=d'.val (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds)
     (ord x yV) (ord x gV-ord x rV+ord x dc-ord x ds) (ord x (ext lead)-odd x-d'.offset*ord x dp) (ord x gV) (uf0 j J x)
     (uem D x) (udQ D x) (ucY D x) ((uhB D cut pole x:ℤ)+25*max (2*ord x ds-2) 0)
     (2*ord x ds) (ord x zV) (H*ord x log) (H*(ord x Rexpr-|ord x root|)) (H*ord x Wg)
     (if 0<ord x gV then ord x yV else 0)+C'*(H*ord x W)+E'*(H*ord x jet))))/\
   (∀ (t':ℤ) (P':ubf.Weight) (Q':ℤ),0<=Q'->ubf.ufo t' H->(t'= -512->(B.den.natDegree:ℤ)=0) →
    P'.V=0->0<=P'.A/\0<=P'.B/\P'.C+4*Q'<=P'.B->ubf.Valid49 t' ubf.ubL P' Q' →
   0<=P'.score (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp) (ord x gV-ord x rV+ord x dc)
    (ord x gV) (ord x yV) (uf0 j J x) (H*ord x log)
    (H*(ord x Rexpr - |ord x root|)) (H*ord x jet) (ord x zV) (udQ D x)
    (ucY D x) (uem D x) (if 0< ord x gV then ord x yV else 0) (H*ord x Wg)+Q'*(uhB D cut pole x:ℤ))/\
   (∀ (t':ℤ) (P':ubf.Weight) (Q':ℤ),0<=Q'->ubf.ufo t' H->(t'= -512->(B.den.natDegree:ℤ)=0) →
    P'.V=0->0<=P'.A/\0<=P'.B/\P'.C+4*Q'<=P'.B->ubf.Valid51 t' ubf.ubL P' Q' →
   0<=P'.score (ord x kV-2*ord x dc-ord x dp) (2*ord x dV+ord x yV-ord x dc-ord x dp-ord x ds) (ord x gV-ord x rV+ord x dc-ord x ds)
    (ord x gV) (ord x yV) (uf0 j J x) (H*ord x log)
    (H*(ord x Rexpr - |ord x root|)) (H*ord x jet) (ord x zV) (udQ D x)
    (ucY D x) (uem D x) (if 0< ord x gV then ord x yV else 0) (H*ord x Wg)+Q'*((uhB D cut pole x:ℤ)+4*ord x ds+8*ord x dp)):=by
  intro x _
  obtain ⟨kind,atSite⟩:=ujT D cap x
  obtain ⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
  obtain ⟨_,hδ_eq,cO⟩:=atSite.site_values
  rw[hδ_eq,cO]
  have bZ:=uk9 j J Jn x
  have cT:=uk9 j e en x
  dsimp only at bZ cT
  rw[← gPow] at bZ
  rw[← dPow] at cT
  have aJ:H∣(data.pointNumbers x m).secondNumerator:=
   Int.dvd_iff_emod_eq_zero.mpr bZ.2.1
  have aR:H∣(data.pointNumbers x m).secondDenominator:=
   Int.dvd_iff_emod_eq_zero.mpr cT.2.1
  have aQ:uf0 j J x =
    (data.pointNumbers x m).secondNumerator-H*((data.pointNumbers x m).secondNumerator/H % 2):=by
   change uf0 j J x =
    ord x (ext (planeMap (A.secondG B)))-H*(ord x (ext (planeMap (A.secondG B)))/H % 2)
   have aJ':((2 ^ j:ℕ):ℤ)∣ord x (ext (planeMap (A.secondG B))):=aJ
   dsimp only[H]
   rw[bZ.2.2.1,mul_sub,Int.mul_ediv_cancel' aJ']
  have aP:=u1K data j level e en dPow C₄ root cPow ratioPow rn x m pr
  have aZ:=YRI x cy cx aK e9
  have hΛ_lo : -H<=H*ord x log:=by
   rw[b9 x,ai x]
   have h1:=aZ.1;nlinarith only[h1,a9]
  have hΛ_ev:ord x root % 2=0->0<=H*ord x log:=by
   intro hev
   rw[b9 x,ai x]
   have h2:=aZ.2 (by rwa [← ai x]);nlinarith only[h2,a9]
  have aO : -2<=ord x Rexpr - |ord x root|:=by
   rw[ai x];exact YRD x aW cy cx aK cw
  have ab:(data.pointNumbers x m).secondNumerator=H*(JL.rootMultiplicity x:ℤ):=by
   change ord x (ext (planeMap (A.secondG B)))=_
   rw[gPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ Jn)),ucj]
  have ao:(data.pointNumbers x m).secondNumerator=0->4∣ord x root →
    0<=ord x Rexpr - |ord x root|:=by
   intro hG0 h4b
   have e7:JL.rootMultiplicity x=0:=by
    rw[hG0] at ab
    have:(JL.rootMultiplicity x:ℤ)=0:=by nlinarith only[ab,a9]
    clear * - this
    omega
   rw[ai x] at h4b ⊢
   exact (u0Q x aW cy cx aK cw h4b).2 e7
  have aM:(data.pointNumbers x m).secondNumerator=0->ord x root = -1 →
    -1<=ord x Rexpr - |ord x root|:=by
   intro hG0 hb
   have e7:JL.rootMultiplicity x=0:=by
    rw[hG0] at ab
    have:(JL.rootMultiplicity x:ℤ)=0:=by nlinarith only[ab,a9]
    clear * - this
    omega
   rw[ai x] at hb ⊢
   exact K0j x aW cy cx aK cw e7 hb
  have bf:4∣ord x root-> -1<=ord x Rexpr - |ord x root|:=by
   intro h4b
   rw[ai x] at h4b ⊢
   exact (u0Q x aW cy cx aK cw h4b).1
  have av:(data.pointNumbers x m).secondNumerator=H->0<ord x root →
    ord x root % 4=1->0<=ord x Rexpr - |ord x root|:=by
   intro hGH hbpos hbmod1
   have ei:JL.rootMultiplicity x=1:=by
    rw[hGH] at ab
    have:(JL.rootMultiplicity x:ℤ)=1:=by nlinarith only[ab,a9]
    clear * - this
    omega
   rw[ai x] at hbpos hbmod1 ⊢
   exact YRE x aW cy cx aK cw ei hbpos hbmod1
  have jloc:FifthJet.Local mode ((data.pointNumbers x m).secondNumerator/H)
    (ord x root) (ord x (root+1)) ((H*ord x log)/H) (ord x jet):=by
   rw[ab,Int.mul_ediv_cancel_left _ a9.ne',Int.mul_ediv_cancel_left _ a9.ne']
   exact (jetLocal x).1
  have poleJ:0<(data.pointNumbers x m).secondDenominator->0<=ord x jet:=by
   intro hx
   apply (jetLocal x).2
   have he:(data.pointNumbers x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
    change ord x (ext (planeMap B.den))=_
    rw[dPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ en)),ucj]
   by_contra ht
   have ht':(eL.rootMultiplicity x:ℤ)=0:=by clear * - ht;omega
   rw[ht',mul_zero] at he
   exact hx.ne' he
  have gloc:FifthJet.Trial.un2 ((data.pointNumbers x m).secondNumerator/H)
    ((data.pointNumbers x m).secondDenominator/H) (ord x root) (ord x (root+1)) (ord x Wg):=by
   have he:(data.pointNumbers x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
    change ord x (ext (planeMap B.den))=_
    rw[dPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ en)),ucj]
   rw[ab,he,Int.mul_ediv_cancel_left _ a9.ne',Int.mul_ediv_cancel_left _ a9.ne']
   exact atG x
  have lowg:min 0 (ord x root)<=ord x (root+1):=by
   rw[min_comm]
   have hv:=(FifthJet.finite x).add rn one_ne_zero dj
   rw[FifthJet.Trial.one_zero] at hv
   exact hv
  have wloc:FifthJet.Trial.upE sel ((data.pointNumbers x m).secondNumerator/H)
    (ord x root) (ord x (root+1)) (ord x W):=by
   rw[ab,Int.mul_ediv_cancel_left _ a9.ne']
   exact (atW x).1
  have strongPole:sel=.psi->(data.pointNumbers x m).secondNumerator/H=0 →
    0<(data.pointNumbers x m).secondDenominator->min 0 (ord x root)<=ord x W:=by
   rw[ab,Int.mul_ediv_cancel_left _ a9.ne']
   intro hsel dY hpole
   refine (atW x).2 hsel dY ?_
   have he:(data.pointNumbers x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
    change ord x (ext (planeMap B.den))=_
    rw[dPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ en)),ucj]
   by_contra ht
   have ht':(eL.rootMultiplicity x:ℤ)=0:=by clear * - ht;omega
   rw[ht',mul_zero] at he
   exact hpole.ne' he
  have tloc (hm:mode≠.z) (hk:sel=.skip) :
    FifthJet.Trial.k4x ((data.pointNumbers x m).secondNumerator/H)
     (ord x root) (ord x (root+1)) (ord x R2):=by
   rw[ab,Int.mul_ediv_cancel_left _ a9.ne']
   exact el hm hk x
  have aj:0<(data.pointNumbers x m).secondNumerator →
    0<(data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
     ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
     (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource) →
    0<(data.pointNumbers x m).secondNumerator+(data.pointNumbers x m).firstDenominator -
     (data.pointNumbers x m).crossPolynomial →
    ord x root=0/\∃ ν:ℤ,0<ν /\
     4*min ((data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
       ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
       (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource))
      ((data.pointNumbers x m).secondNumerator+(data.pointNumbers x m).firstDenominator -
       (data.pointNumbers x m).crossPolynomial)<=H*ν /\
     H*(ν-ν % 2)<=H*ord x log/\ν-2<=ord x Rexpr - |ord x root| /\
     (4<=ν ->3<=ord x Rexpr - |ord x root|)/\
     FifthJet.Local mode ((data.pointNumbers x m).secondNumerator/H) (ord x root)
      ν ((H*ord x log)/H) (ord x jet)/\
     FifthJet.Trial.upE sel ((data.pointNumbers x m).secondNumerator/H) (ord x root) ν (ord x W)/\
     FifthJet.Trial.un2 ((data.pointNumbers x m).secondNumerator/H)
       ((data.pointNumbers x m).secondDenominator/H) (ord x root) ν (ord x Wg)/\
     (mode≠.z->sel=.skip->FifthJet.Trial.k4x ((data.pointNumbers x m).secondNumerator/H)
       (ord x root) ν (ord x R2)):=by
   intro hGpos hLF hLS
   have dY:(data.pointNumbers x m).secondDenominator=0:=by
    exact pr.coprime_second.resolve_left hGpos.ne'
   obtain ⟨bj,hνpos,hHν⟩:=
    YRL data j level e en dPow C₄ root cPow ratioPow rn dj x m dY hLF hLS
   have hνpos':0<(P+Q).rootMultiplicity x:=hνpos
   refine ⟨bj,((P+Q).rootMultiplicity x:ℤ),by exact_mod_cast hνpos',hHν,?_,?_,?_,?_⟩
   ·rw[b9 x,bj,abs_zero,sub_zero]
    have ep:=YRJ x e9
    nlinarith only[ep,a9]
   ·rw[bj,abs_zero,sub_zero]
    have bj':(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=0:=by
     rw[← ai x];exact bj
    exact (u2H x aW cy cx aK cw bj').1 (Nat.succ_le_of_lt hνpos')
   ·intro hν4
    rw[bj,abs_zero,sub_zero]
    have bj':(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=0:=by
     rw[← ai x];exact bj
    exact (u2H x aW cy cx aK cw bj').2 (by exact_mod_cast hν4)
   ·rw[rootPlus dj x bj] at jloc wloc gloc
    refine ⟨jloc,wloc,gloc,?_⟩
    intro hm hk
    have h:=tloc hm hk
    rw[rootPlus dj x bj] at h
    exact h
  have hnear:0<(data.pointNumbers x m).secondNumerator →
    0<(data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
     ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
     (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource) →
    0<(data.pointNumbers x m).secondNumerator+(data.pointNumbers x m).firstDenominator -
     (data.pointNumbers x m).crossPolynomial →
    ord x root=0/\∃ ν:ℤ,0<ν /\
     4*min ((data.pointNumbers x m).leading+2*(data.pointNumbers x m).secondNumerator -
       ((data.pointNumbers x m).secondNumerator-(data.pointNumbers x m).firstDirection) -
       (2*(data.pointNumbers x m).terminalDenominator+(data.pointNumbers x m).finalSource))
      ((data.pointNumbers x m).secondNumerator+(data.pointNumbers x m).firstDenominator -
       (data.pointNumbers x m).crossPolynomial)<=H*ν /\
     H*(ν-ν % 2)<=H*ord x log/\ν-2<=ord x Rexpr - |ord x root| /\
     (4<=ν ->3<=ord x Rexpr - |ord x root|)/\
     FifthJet.Local mode ((data.pointNumbers x m).secondNumerator/H) (ord x root)
      ν ((H*ord x log)/H) (ord x jet)/\
     FifthJet.Trial.upE sel ((data.pointNumbers x m).secondNumerator/H) (ord x root) ν (ord x W):=by
   intro a b c
   obtain ⟨w,z,wt,jt,yt,xt,uv,ww,jj,_⟩:=aj a b c
   exact ⟨w,z,wt,jt,yt,xt,uv,ww,jj⟩
  have one:=kz8 (D:=D) x
  have be:0<=uem D x:=by unfold uem;split<;>decide
  have hs:=data.S_order_lower A B p0 bn qn p2 q2 r2 Tn norm cap primitive x
  rw[hδ_eq] at one
  rw[hδ_eq,cO] at hs
  have zd:t=.sp->(data.pointNumbers x m).secondDenominator=0:=
   fun h => (tnsp h).elim
  constructor
  ·constructor
   ·intro p' d' lev eligible
    have valid:=eligible.2.2.2
    have ne:(.g:ubf.Mode53)≠.even:=by decide
    rw[ite_eq_right ne] at valid
    have direct:=data.uso p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite cut pole pr
    have ticket:=data.utH p2 q2 r2 cut pole x atSite pr bn qn direct
    obtain ⟨hH,h16,_,_⟩:=YRf j level
    have value:=(moved x m kind atSite pr).utj (m:=.g) (S:=ord x Wg) pr
     be one (fun eq => up1 (eq ▸ atSite)) hs (Int.natCast_nonneg _) ticket
     hH h16 aJ aR aQ aP hΛ_lo hΛ_ev aO ao bf av
     (ubf.u33 gloc lowg) (fun _ => aM) (fun _ => ucl.uy8 data x m pr)
     (by
      intro h1 h2 h3
      obtain ⟨w,z,wt,jt,yt,xt,uv,_,_,fresh,_⟩:=aj h1 h2 h3
      exact ⟨w,z,wt,jt,yt,xt,uv,fresh⟩)
     lev valid
    unfold ubf.Line53.atSite at value
    exact value
   ·constructor
    ·constructor
     ·intro p' d' C' lev eligible
      have valid:=eligible.2.2.2
      have direct:=data.uso p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite cut pole pr
      have ticket:=data.utH p2 q2 r2 cut pole x atSite pr bn qn direct
      obtain ⟨hH,h16,_,_⟩:=YRf j level
      have value:=(moved x m kind atSite pr).uCTW (sel:=sel) (S:=ord x Wg) pr (ucl.uy8 data x m pr)
       be one (fun eq => up1 (eq ▸ atSite)) hs (Int.natCast_nonneg _) ticket
       hH h16 (by
        by_cases hj:j<=11
        ·left
         exact_mod_cast (show 2^j<=2048 from Nat.pow_le_pow_right (by decide:0<2) hj)
        ·right
         exact_mod_cast (show 4096<=2^j from Nat.pow_le_pow_right (by decide:0<2) (by omega:12<=j))) aJ aR aQ aP hΛ_lo hΛ_ev aO ao bf av
       (ubf.u33 gloc lowg) aM (ubf.u0R wloc.forget strongPole)
       (by
        intro h1 h2 h3
        obtain ⟨w,z,wt,jt,yt,xt,uv,_,aY,fresh,_⟩:=aj h1 h2 h3
        exact ⟨w,z,wt,jt,yt,xt,uv,fresh,ubf.u0R aY strongPole⟩)
       lev valid
      unfold ubf.Line53.atSite at value
      exact value
     ·intro p' d' C' u74 lev eligible
      have valid:=eligible.2.2.2
      have direct:=data.uso p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite cut pole pr
      have ticket:=data.utH p2 q2 r2 cut pole x atSite pr bn qn direct
      obtain ⟨hH,h16,_,_⟩:=YRf j level
      have value:=(moved x m kind atSite pr).uCTX (sel:=sel) (S:=ord x Wg) pr (ucl.uy8 data x m pr)
       be one (fun eq => up1 (eq ▸ atSite)) hs (Int.natCast_nonneg _) ticket
       hH h16 aJ aR aQ aP hΛ_lo hΛ_ev aO ao bf av
       (ubf.u33 gloc lowg) aM (ubf.u0R wloc.forget strongPole)
       (by
        intro h1 h2 h3
        obtain ⟨w,z,wt,jt,yt,xt,uv,_,aY,fresh,_⟩:=aj h1 h2 h3
        exact ⟨w,z,wt,jt,yt,xt,uv,fresh,ubf.u0R aY strongPole⟩)
       (by rw[ucj];omega) (by rw[ucj];omega)
       (by rw[ucj];omega) lev valid
      unfold ubf.Line53.atSite at value
      unfold ucl.upo
      rw[hδ_eq,cO]
      exact value
    ·constructor
     ·constructor
      ·intro p' d' C' E' lev eligible
       have valid:=eligible.2.2.2
       have direct:=data.uso p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite cut pole pr
       have ticket:=data.utH p2 q2 r2 cut pole x atSite pr bn qn direct
       obtain ⟨hH,h16,_,_⟩:=YRf j level
       have value:=(moved x m kind atSite pr).uA32 (mode:=mode) (profile73:=ubf.urn mode) (J:=ord x jet) (sel:=sel) (S:=ord x Wg) pr (ucl.uy8 data x m pr)
        be one (fun eq => up1 (eq ▸ atSite)) hs (Int.natCast_nonneg _) ticket
        hH h16 aJ aR aQ aP hΛ_lo hΛ_ev aO ao bf av
        (ubf.u33 gloc lowg) aM (ubf.u0R wloc.forget strongPole)
        (fun _=>rfl) (by cases mode <;> rfl)
        (ubf.klW (ubf.klL jloc poleJ))
        (by
         intro hd h0 h1
         have he:(data.pointNumbers x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
          change ord x (ext (planeMap B.den))=_
          rw[dPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ en)),ucj]
         have hj:(JL.rootMultiplicity x:ℤ)=0:=by rw[h0] at ab;exact (mul_eq_zero.mp ab.symm).resolve_left a9.ne'
         have hz:(eL.rootMultiplicity x:ℤ)=0:=by rw[h1] at he;exact (mul_eq_zero.mp he.symm).resolve_left a9.ne'
         have dv:=bD x hd
         rw[hj,hz,sub_zero,add_zero] at dv
         exact dv)
        (ubf.klI hH jloc)
        (by
         intro h1 h2 h3
         obtain ⟨w,z,wt,jt,yt,xt,uv,fine,aY,fresh,_⟩:=aj h1 h2 h3
         exact ⟨w,z,wt,jt,yt,xt,uv,fresh,ubf.u0R aY strongPole,ubf.klL fine poleJ⟩)
        lev valid
       unfold ubf.Line53.atSite at value
       exact value
      ·intro em73 sk73 p' d' C' E' lev eligible
       have valid:=eligible.2.2.2
       have direct:=data.uso p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite cut pole pr
       have ticket:=data.utH p2 q2 r2 cut pole x atSite pr bn qn direct
       obtain ⟨hH,h16,_,_⟩:=YRf j level
       have value:=(moved x m kind atSite pr).uA32 (mode:=.e) (profile73:=ubf.urj) (J:=ord x R2) (sel:=sel) (S:=ord x Wg) pr (ucl.uy8 data x m pr)
        be one (fun eq => up1 (eq ▸ atSite)) hs (Int.natCast_nonneg _) ticket
        hH h16 aJ aR aQ aP hΛ_lo hΛ_ev aO ao bf av
        (ubf.u33 gloc lowg) aM (ubf.u0R wloc.forget strongPole)
        (fun h=>by cases h) rfl
        (ubf.klY (tloc (by rw[em73];intro h;cases h) sk73))
        (fun h=>by cases h) (fun h=>by cases h)
        (by
         intro h1 h2 h3
         obtain ⟨w,z,wt,jt,yt,xt,uv,fine,aY,fresh,sk⟩:=aj h1 h2 h3
         exact ⟨w,z,wt,jt,yt,xt,uv,fresh,ubf.u0R aY strongPole,
           ubf.klX (sk (by rw[em73];intro h;cases h) sk73)⟩)
        lev valid
       unfold ubf.Line53.atSite at value
       exact value
     ·intro p' d' C' E' lev eligible
      have valid:=eligible.2.2.2
      have direct:=data.uso p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite cut pole pr
      have ticket:=data.utH p2 q2 r2 cut pole x atSite pr bn qn direct
      obtain ⟨hH,h16,_,_⟩:=YRf j level
      have value:=(moved x m kind atSite pr).uCTV (mode:=mode) (J:=ord x jet) (sel:=sel) (S:=ord x Wg) pr (ucl.uy8 data x m pr)
       be one (fun eq => up1 (eq ▸ atSite)) hs (Int.natCast_nonneg _) ticket
       hH h16 aJ aR aQ aP hΛ_lo hΛ_ev aO ao bf av
       (ubf.u33 gloc lowg) aM (ubf.u0R wloc.forget strongPole)
       (ubf.klW (ubf.klL jloc poleJ))
       (by
        intro hd h0 h1
        have he:(data.pointNumbers x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
         change ord x (ext (planeMap B.den))=_
         rw[dPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ en)),ucj]
        have hj:(JL.rootMultiplicity x:ℤ)=0:=by rw[h0] at ab;exact (mul_eq_zero.mp ab.symm).resolve_left a9.ne'
        have hz:(eL.rootMultiplicity x:ℤ)=0:=by rw[h1] at he;exact (mul_eq_zero.mp he.symm).resolve_left a9.ne'
        have dv:=bD x hd
        rw[hj,hz,sub_zero,add_zero] at dv
        exact dv)
       (by
        intro hsel h0 h1 h2
        have he:(data.pointNumbers x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
         change ord x (ext (planeMap B.den))=_
         rw[dPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ en)),ucj]
        have hj:(JL.rootMultiplicity x:ℤ)=0:=by rw[h0] at ab;exact (mul_eq_zero.mp ab.symm).resolve_left a9.ne'
        have hz:(eL.rootMultiplicity x:ℤ)=0:=by rw[h1] at he;exact (mul_eq_zero.mp he.symm).resolve_left a9.ne'
        exact (cB hsel x).1 hj hz h2)
       (by
        intro hsel md h0 h3
        have hj:(JL.rootMultiplicity x:ℤ)=1:=by
         apply mul_left_cancel₀ a9.ne'
         rw[mul_one,←ab,h0]
        exact (cB hsel x).2 md hj h3)
       (ubf.klI hH jloc)
       (by
        intro h1 h2 h3
        obtain ⟨w,z,wt,jt,yt,xt,uv,fine,aY,fresh,_⟩:=aj h1 h2 h3
        exact ⟨w,z,wt,jt,yt,xt,uv,fresh,ubf.u0R aY strongPole,ubf.klL fine poleJ⟩)
       lev valid
      unfold ubf.Line53.atSite at value
      exact value
  constructor
  ·intro t' P' Q' qp rg sp vz plus val
   have zv:t'= -512->(data.pointNumbers x m).secondDenominator=0:=by
    intro h
    exact kz5 x B.den (by exact_mod_cast sp h)
   refine (moved x m kind atSite pr).old.u99 pr j level (ord x root) (H*ord x log)
    (ord x Rexpr - |ord x root|) (uf0 j J x) t' (uem D x)
    (ord x jet) (ord x Wg) P' vz Q' qp val plus rg be one (fun eq => up1 (eq ▸ atSite)) hs zv aJ aR aQ aP hΛ_lo hΛ_ev
    aO ao bf av (ubf.u33 gloc lowg) ?_ (uhB D cut pole x:ℤ) (Int.natCast_nonneg _) (data.u7y p2 q2 r2 cut pole x atSite pr)
   intro h1 h2 h3
   obtain ⟨w,z,wt,jt,yt,xt,uv,_,_,fresh,_⟩:=aj h1 h2 h3
   exact ⟨w,z,wt,jt,yt,xt,uv,fresh⟩
  intro t' P' Q' qp rg sp vz plus val
  have zv:t'= -512->(data.pointNumbers x m).secondDenominator=0:=by
   intro h
   exact kz5 x B.den (by exact_mod_cast sp h)
  refine (moved x m kind atSite pr).charge pr j level (ord x root) (H*ord x log)
   (ord x Rexpr - |ord x root|) (uf0 j J x) t' (uem D x)
   (ord x jet) (ord x Wg) P' vz Q' qp val plus rg be one (fun eq => up1 (eq ▸ atSite)) hs zv aJ aR aQ aP hΛ_lo hΛ_ev
   aO ao bf av (ubf.u33 gloc lowg) ?_ (uhB D cut pole x:ℤ) (Int.natCast_nonneg _) (data.u7y p2 q2 r2 cut pole x atSite pr)
   (data.uAV5 p2 q2 r2 cut pole x atSite pr bn (moved x m kind atSite pr).old)
  intro h1 h2 h3
  obtain ⟨w,z,wt,jt,yt,xt,uv,_,_,fresh,_⟩:=aj h1 h2 h3
  exact ⟨w,z,wt,jt,yt,xt,uv,fresh⟩
 have ak:=urE D sites dk
 have aq:=uo9 D cap sites dD
 have bu:=umP D sites
 have di:=u09 A B j J e Jn en df gPow dPow sites
 have dM:=YRy A B j J e Jn gPow dPow root rn cw sites dL bm
 have dB:xdc log<= -1:=utG rn dI
 have bx:H*xdc log<= -H:=by nlinarith only[dB,a9]
 obtain ⟨bN,dZ,cq,bH,c9⟩:=utx data bn qn q2 width
 have ba :
   4*(H*(∑ x∈sites,ord x Rexpr - ∑ x∈sites,|ord x root|))<=
    8*(B.den.natDegree:ℤ)+((k3t (C A.eta) B.num B.den).natDegree:ℤ):=by
  rw[← Finset.sum_sub_distrib]
  simpa only [mul_assoc] using dM
 have cj:xdc zV=(B.den.natDegree:ℤ):=by
  unfold zV
  rw[uec _ _ (nzK _ B.den_ne),spatialDegree_algebraMap]
 have bq :
   H*xdc root=4*((B.den.natDegree:ℤ)+xdc kV -
    (2*xdc dV+xdc yV)+(xdc gV-xdc rV)):=by
  have hx:∀ x∈sites,H*ord x root=4*(ord x zV+ord x kV -
    (2*ord x dV+ord x yV)+(ord x gV-ord x rV)):=by
   intro x _
   obtain ⟨kind,site⟩:=ujT D cap x
   obtain ⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x site
   exact u1K data j level e en dPow C₄ root cPow ratioPow rn x m pr
  have eq:=Finset.sum_congr (rfl:sites=sites) hx
  simpa only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
   ucW root sites bm,ucW zV sites aH,cj,
   ucW kV sites aC,ucW dV sites aG,
   ucW gV sites am,ucW yV sites aD,
   ucW rV sites aF] using eq
 have numL:H*(JL.natDegree:ℤ)=524288+(B.den.natDegree:ℤ):=by
  have dg:=(A.uln B bn width).2
  rw[gPow,natDegree_pow] at dg
  unfold H JL
  rw[natDegree_map_eq_of_injective cs]
  exact_mod_cast dg
 let U:ℤ:=xdc A.P+xdc B.next+((k3t (C A.eta) B.num B.den).natDegree:ℤ)
 have ee:H*(xdc root-4*((JL.natDegree:ℤ)-(eL.natDegree:ℤ))) =
   8*(B.den.natDegree:ℤ)+2*xdc (udG p q r)-4*U-4*xdc R:=by
  unfold U
  unfold kV dV yV gV rV at bq
  linarith only[bq,numL,denL,dZ,c9,bH,cq,bN]
 rw[ee] at capG
 rw[mul_assoc] at capG
 rw[ee,mul_assoc] at capW
 have ch:=capG
 have ci:=capW
 obtain ⟨capG,capW⟩:=ubf.kRU (sel:=sel) cv ch ci
 have aU:2^j*J.natDegree=524288+B.den.natDegree:=by
  have d:=(A.uln B bn width).2
  rw[gPow,natDegree_pow] at d
  exact d
 have caps44:=ucG.k4o A B j J e Jn en gPow dPow aU sites
 have e5:4*(B.den.natDegree:ℤ)+2*H<=((k3t (C A.eta) B.num B.den).natDegree:ℤ):=by
  unfold H
  rw[add_comm]
  exact_mod_cast bl
 have additional:=ubf.K5z t (cut.natDegree:ℤ) (pole.natDegree:ℤ) (ujD D cut pole:ℤ) (T₀.natDegree:ℤ) H (xdc R) (B.den.natDegree:ℤ)
   (xdc (udG p q r)) U ((k3t (C A.eta) B.num B.den).natDegree:ℤ)
   ((D.n0+D.n1:ℕ):ℤ) (D.n1:ℤ) (D.n3:ℤ) _ _ _ _ _ _ _ _ dZ di bx ba bu
   capG range e5
   (fun t' P' Q' qp rg sp vz plus val => by
    have aV:=Finset.sum_le_sum (fun x hx => (aL x hx).2.1 t' P' Q' qp rg sp vz plus val)
    simp only[ubf.Weight.score,Finset.sum_const_zero,Finset.sum_sub_distrib,
     Finset.sum_add_distrib,← Finset.mul_sum,
     ucW zV sites aH,ucW gV sites am,ucW rV sites aF,
     ucW kV sites aC,ucW dV sites aG,ucW yV sites aD,
     ucW jet sites aS,ucW log sites al,ucW Wg sites ap,ucW dc sites aB,cH,ucW dp sites aw,cF,
     ak,aq,cj] at aV
    rw[bN,cq,bH,c9] at aV
    have b7:(∑x∈sites,(uhB D cut pole x:ℤ))<=(ujD D cut pole:ℤ):=by
     exact_mod_cast usT D cut pole sites
    exact aV.trans (add_le_add_right (mul_le_mul_of_nonneg_left b7 qp) _))
   (fun t' P' Q' qp rg sp vz plus val => by
    have aV:=Finset.sum_le_sum (fun x hx => (aL x hx).2.2 t' P' Q' qp rg sp vz plus val)
    simp only[ubf.Weight.score,Finset.sum_const_zero,Finset.sum_sub_distrib,
     Finset.sum_add_distrib,← Finset.mul_sum,
     ucW zV sites aH,ucW gV sites am,ucW rV sites aF,
     ucW kV sites aC,ucW dV sites aG,ucW yV sites aD,
     ucW jet sites aS,ucW log sites al,ucW Wg sites ap,ucW dc sites aB,cH,ucW dp sites aw,cF,ucW ds sites aI,cP,
     ak,aq,cj] at aV
    rw[bN,cq,bH,c9] at aV
    have b7:(∑x∈sites,(uhB D cut pole x:ℤ))<=(ujD D cut pole:ℤ):=by
     exact_mod_cast usT D cut pole sites
    have grow:=add_le_add_left (add_le_add_left b7 (4*(T₀.natDegree:ℤ))) (8*(pole.natDegree:ℤ))
    exact aV.trans (add_le_add_right (mul_le_mul_of_nonneg_left grow qp) _))
 dsimp only
 obtain ⟨mn,dz,dy,dc'⟩:=klN A B bn width j J e gPow dPow sites
 have caps:=ucG.usJ A B j J e Jn en gPow dPow aU sites
 have cm:=ucG.Ka4
   (fun f h y=>ucG.uADG.Ka9 (algebraMap BF64 _) f h y)
   A B j J e Jn en df gPow dPow aU sites
 have b7:(∑x∈sites,(uhB D cut pole x:ℤ))<=(ujD D cut pole:ℤ):=by
  exact_mod_cast usT D cut pole sites
 have bsum:(∑x∈sites,(uhB D cut pole x:ℤ))+25*(∑x∈sites,max (2*ord x ds-2) 0)<=
    (ujD D cut pole:ℤ)+(ukG T₀:ℤ):=by
  exact add_le_add b7 (by rw[Finset.mul_sum];exact K6t T₀ tn sites)
 have claim:=ubf.km1 bsum (sp:=ucl.uqW A B) (T73:=H*xdc R2) (mode:=mode) (J:=H*xdc jet) (sel:=sel) (W:=H*xdc W) (db:=(cut.natDegree:ℤ)) (dt:=(pole.natDegree:ℤ))
  (δ:=(T₀.natDegree:ℤ)) (R:=xdc R) (U:=U) (b:=(D.n1:ℤ)) (v:=(D.n3:ℤ))
  (a:=(((D.gj 2).natDegree:ℤ)-((uby.denominator (D.gj 2)).natDegree:ℤ))) (S:=H*xdc Wg) caps cm (by positivity) mn di ba dz dy dc'
  (dvd_mul_right _ _) dZ bu b7 bx (by
  simp only[ubf.klB]
  have cast:=(Int.cast_le (R:=ℚ)).mpr capG
  unfold aT at cast
  push_cast at cast ⊢
  exact cast) (by
   intro p' d' lev eligible
   have total:=Finset.sum_nonneg (s:=sites) (fun x hx=>(aL x hx).1.1 p' d' lev eligible)
   simp only[ubf.Line53.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ucW zV sites aH,ucW gV sites am,ucW rV sites aF,
    ucW kV sites aC,ucW dV sites aG,ucW yV sites aD,
    ucW log sites al,ucW Wg sites ap,ucW dc sites aB,
    cH,ucW dp sites aw,cF,ucW ds sites aI,cP,ak,aq,cj,
    osum,asum] at total
   rw[bN,cq,bH,c9] at total
   exact total) (by
   have cast:=(Int.cast_le (R:=ℚ)).mpr capW
   unfold aT at cast
   cases sel <;> simp only[FifthJet.Trial.umu,ubf.klR] at cast ⊢ <;>
    push_cast at cast ⊢ <;> exact cast) (by
   have dF:=ucG.umB.K4X A B j J e Jn en gPow dPow aU sites aN cQ
   have cU:=ubf.kRT (sel:=sel) (z:=(B.den.natDegree:ℤ))
     (y:=((k3t (C A.eta) B.num B.den).natDegree:ℤ)) (d:=aN) ch ci ((mul_le_mul_of_nonneg_left (min_le_left H 2048) (by decide:(0:ℤ)<=2)).trans bt) dF
   push_cast at cU ⊢
   exact cU) (by
   have cast:=(Int.cast_le (R:=ℚ)).mpr bo
   have dn:=(Int.cast_le (R:=ℚ)).mpr cv
   unfold aT at cast
   cases mode <;>simp only[ubf.klE,FifthJet.kp6] at cast ⊢ <;>push_cast at cast dn ⊢ <;>linarith only[cast,dn]) (by
   have dJ:4*(B.den.natDegree:ℤ)+aN<=((k3t (C A.eta) B.num B.den).natDegree:ℤ):=by
    clear * - dH
    omega
   have dU:=ucG.umB.K4W A B j J e Jn en gPow dPow aU sites aN cQ
   have dQ:=ucG.umB.K4X A B j J e Jn en gPow dPow aU sites aN cQ
   have dW:=ucG.umB.K9T A B j J e Jn en gPow dPow aU sites aN bt dJ cg e6
   have ef:=ubf.km0 (mode:=mode) bt dJ ch bo (sel:=sel) ci dQ dW dU
   push_cast at ef ⊢
   exact ef) (by
   have cW:=dK
   unfold aT at cW
   rw [← mul_assoc]
   clear * - cW cv
   omega) (by
   intro em73 sk73 p' d' C' E' lev eligible
   have total:=Finset.sum_nonneg (s:=sites) (fun x hx=>(aL x hx).1.2.2.1.2 em73 sk73 p' d' C' E' lev eligible)
   simp only[ubf.Line53.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ucW zV sites aH,ucW gV sites am,ucW rV sites aF,
    ucW kV sites aC,ucW dV sites aG,ucW yV sites aD,
    ucW log sites al,ucW Wg sites ap,ucW W sites aX,ucW R2 sites dN,ucW dc sites aB,
    cH,ucW dp sites aw,cF,ucW ds sites aI,cP,ak,aq,cj,
    osum,asum] at total
   rw[bN,cq,bH,c9] at total
   exact total) (by
   intro p' d' C' E' lev eligible
   have total:=Finset.sum_nonneg (s:=sites) (fun x hx=>(aL x hx).1.2.2.1.1 p' d' C' E' lev eligible)
   simp only[ubf.Line53.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ucW zV sites aH,ucW gV sites am,ucW rV sites aF,
    ucW kV sites aC,ucW dV sites aG,ucW yV sites aD,
    ucW log sites al,ucW Wg sites ap,ucW W sites aX,ucW jet sites aS,ucW dc sites aB,
    cH,ucW dp sites aw,cF,ucW ds sites aI,cP,ak,aq,cj,
    osum,asum] at total
   rw[bN,cq,bH,c9] at total
   exact total) (by
   intro p' d' C' E' lev eligible
   have total:=Finset.sum_nonneg (s:=sites) (fun x hx=>(aL x hx).1.2.2.2 p' d' C' E' lev eligible)
   simp only[ubf.Line53.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ucW zV sites aH,ucW gV sites am,ucW rV sites aF,
    ucW kV sites aC,ucW dV sites aG,ucW yV sites aD,
    ucW log sites al,ucW Wg sites ap,ucW W sites aX,ucW jet sites aS,ucW dc sites aB,
    cH,ucW dp sites aw,cF,ucW ds sites aI,cP,ak,aq,cj,
    osum,asum] at total
   rw[bN,cq,bH,c9] at total
   exact total) (by
   intro p' d' C' lev eligible
   have total:=Finset.sum_nonneg (s:=sites) (fun x hx=>(aL x hx).1.2.1.1 p' d' C' lev eligible)
   simp only[ubf.Line53.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ucW zV sites aH,ucW gV sites am,ucW rV sites aF,
    ucW kV sites aC,ucW dV sites aG,ucW yV sites aD,
    ucW log sites al,ucW Wg sites ap,ucW W sites aX,ucW dc sites aB,
    cH,ucW dp sites aw,cF,ucW ds sites aI,cP,ak,aq,cj,
    osum,asum] at total
   rw[bN,cq,bH,c9] at total
   exact total) (by
   intro p' d' C' u74 lev eligible
   have total:=Finset.sum_nonneg (s:=sites) (fun x hx=>(aL x hx).1.2.1.2 p' d' C' u74 lev eligible)
   simp only[ubf.Line53.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ucW zV sites aH,ucW gV sites am,ucW rV sites aF,
    ucW kV sites aC,ucW dV sites aG,ucW yV sites aD,
    ucW log sites al,ucW Wg sites ap,ucW W sites aX,ucW dc sites aB,
    cH,ucW dp sites aw,cF,ucW ds sites aI,cP,ak,aq,cj,
    osum,asum,ucl.VSE A B sites am] at total
   rw[bN,cq,bH,c9] at total
   exact total)
 rcases additional with ⟨h16,early⟩|⟨lo,guard⟩
 ·left
  rw[show min H 2048=16 by omega] at claim
  unfold U at early claim
  push_cast at early claim ⊢
  exact ⟨early,claim⟩
 have levels:=(ubf.klM j H rfl lo).1
 right
 unfold U at claim guard
 push_cast at claim guard ⊢
 refine ⟨.g,min H 2048,by decide,levels,(fun h=>by cases h),(fun _=>⟨guard,claim⟩),?_,fun h => (h rfl).elim⟩
 obtain ⟨_,j',c',x',S',_,band,fee,total,_⟩:=claim
 exact ⟨j',c',x',S',band,fee,total⟩
end GlobalBridge
end
end ProximityPrize.SubmissionBinaryLower.ube
end
end UnitGroupOfFourthMoveGlobal47
namespace ProximityPrize.SubmissionBinaryLower.ube
def u9g (K97:Prop) (db dt back δ boost:ℚ) (_count:ℕ) (a degR zDen degK degU degY nLow nOne nThree sp:ℚ):Prop:=
 (ubf.K4u db dt back δ degR zDen degK degU degY nLow nOne nThree a boost sp\/K97)\/
 ubf.uiR .f 16 db dt back δ degR zDen degK degU degY nLow nOne nThree a boost sp\/
 DirectCaps70 degR zDen degK degU degY nLow nOne nThree a\/
 ubf.uiR .p 16 db dt back δ degR zDen degK degU degY nLow nOne nThree a boost sp
def qHx (K97:Prop) (db dt back δ boost:ℚ) (count:ℕ) (a:ℚ) (x:ℕ -> ℚ):Prop:=
 u9g K97 db dt back δ boost count a (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19)
  (x 4+x 5) (x 5) (x 6) (x 23)
end ProximityPrize.SubmissionBinaryLower.ube
namespace ProximityPrize.SubmissionBinaryLower.ube
open Polynomial ubl ubY ucB ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
section GlobalBridge
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
attribute [local irreducible] Ndom
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
theorem qHC
  (data:A.TerminalData B r) (cut pole T₀:K[X]) (tn:T₀≠0) (cn:cut≠0) (pn:pole≠0) (moved:um0 data cut pole T₀) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p ^ 2=(D.gj 2*D.gj 0).derivative)
  (q2:q ^ 2=(D.gj 2*D.gj 1).derivative) (r2:r ^ 2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<525067)
  (cap:∀ i,D.k i<=3)
  (primitive:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0\/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ) (level:4<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J ^ (2 ^ j)) (dPow:B.den=e ^ (2 ^ j))
  (C₄ root:EL) (cPow:C₄ ^ 4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
  (ratioPow:upA A B j e C₄=root ^ (2 ^ (j-4)))
  (ai:xmE root≠0)
  (ab:YRr (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom≠0) :
  let degR:ℚ:=xdc R
  let zDen:ℚ:=(B.den.natDegree:ℤ)
  let degK:ℚ:=xdc (udG p q r)
  let degY:ℚ:=((k3t (C A.eta) B.num B.den).natDegree:ℤ)
  let degU:ℚ:=(xdc A.P:ℚ)+(xdc B.next:ℚ)+degY
  let nLow:ℚ:=((D.n0+D.n1:ℕ):ℤ)
  let nOne:ℚ:=(D.n1:ℤ)
  let nThree:ℚ:=(D.n3:ℤ)
  u9g (T60.u54 A B r) (cut.natDegree:ℚ) (pole.natDegree:ℚ) (ujD D cut pole:ℚ) (T₀.natDegree:ℚ) (ukG T₀) (uqb.Y9h D) (((D.gj 2).natDegree:ℚ)-((uby.denominator (D.gj 2)).natDegree:ℚ)) degR zDen degK degU degY nLow nOne nThree (ucl.uqW A B):=by
 have all (t:ubf.Window) (range:t.bound ((2^j:ℕ):ℤ))
   (tnsp:t≠.sp)
   (a9:t=.h512->((2^j:ℕ):ℤ)=512\/1024<=((2^j:ℕ):ℤ)) :
   let degR:ℚ:=xdc R
   let zDen:ℚ:=(B.den.natDegree:ℤ)
   let degK:ℚ:=xdc (udG p q r)
   let degY:ℚ:=((k3t (C A.eta) B.num B.den).natDegree:ℤ)
   let degU:ℚ:=(xdc A.P:ℚ)+(xdc B.next:ℚ)+degY
   let nLow:ℚ:=((D.n0+D.n1:ℕ):ℤ)
   let nOne:ℚ:=(D.n1:ℤ)
   let nThree:ℚ:=(D.n3:ℤ)
   u9g (T60.u54 A B r) (cut.natDegree:ℚ) (pole.natDegree:ℚ) (ujD D cut pole:ℚ) (T₀.natDegree:ℚ) (ukG T₀) (uqb.Y9h D) (((D.gj 2).natDegree:ℚ)-((uby.denominator (D.gj 2)).natDegree:ℚ)) degR zDen degK degU degY nLow nOne nThree (ucl.uqW A B):=by
  unfold u9g
  by_cases g45:FifthJet.Trial.Zero45 (J.map jK) (e.map jK) root
  ·by_cases s45:FifthJet.Trial.uADh (J.map jK) (e.map jK) root
   ·rcases K9V
     data cut pole T₀ tn cn pn moved p0 bn qn p2 q2 r2 Tn norm width cap primitive j level J e Jn en df gPow dPow
     C₄ root cPow ratioPow ai ab t range tnsp a9 s45 with hp48|hg48
    ·exact Or.inr (Or.inr hp48)
    ·exact Or.inl (Or.inl hg48)
   by_cases p73:((2^j:ℕ):ℤ)=128
   ·left;right
    intro cut73 pole73 T73 tn73 cn73 pn73 moved73
    have offer:=(K1C data cut73 pole73 T73 tn73 cn73 pn73 (moved73 data) p0 bn qn p2 q2 r2 Tn norm
     width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow ai ab t range tnsp a9 g45 s45).1 p73
    try dsimp only at offer
    push_cast at offer
    rw[ucl.uqq (A:=A) (B:=B) (r:=r),ucl.umx (A:=A) (B:=B) (r:=r),ucl.u5t (A:=A) (B:=B) (r:=r)] at offer
    exact offer
   rcases (K1C data cut pole T₀ tn cn pn moved p0 bn qn p2 q2 r2 Tn norm
    width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow ai ab
    t range tnsp a9 g45 s45).2 p73 with hp48|hg48
   ·exact Or.inr (Or.inl hp48)
   ·exact Or.inl (Or.inl hg48)
  exact Or.inl (Or.inl (qHB data cut pole T₀ tn cn pn moved p0 bn qn p2 q2 r2 Tn norm
   width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow ai ab
   t range tnsp a9 g45))
 by_cases hj4:j=4
 ·subst j
  exact all .h16 (by simp[ubf.Window.bound]) (fun h => by cases h) (fun h => by cases h)
 by_cases hj5:j=5
 ·subst j
  exact all .h32 (by simp[ubf.Window.bound]) (fun h => by cases h) (fun h => by cases h)
 by_cases hj6:j=6
 ·subst j
  exact all .h64 (by simp[ubf.Window.bound]) (fun h => by cases h) (fun h => by cases h)
 by_cases mid:j<=8
 ·have range:ubf.Window.h128.bound ((2^j:ℕ):ℤ):=by
   have h:j=7\/j=8:=by omega
   rcases h with rfl|rfl<;>simp[ubf.Window.bound]
  exact all _ range (fun h => by cases h) (fun h => by cases h)
 have h9:9<=j:=by omega
 have h512:(512:ℕ)<=2^j:=Nat.pow_le_pow_right (by decide:0<2) h9
 have range:ubf.Window.h512.bound ((2^j:ℕ):ℤ):=by
  unfold ubf.Window.bound
  exact_mod_cast h512
 refine all _ range (fun h => by cases h) ?_
 intro _
 by_cases hj9:j=9
 ·left;subst j;norm_num
 right
 have aj:(1024:ℕ)<=2^j:=Nat.pow_le_pow_right (by decide:0<2) (by omega:10<=j)
 exact_mod_cast aj
end GlobalBridge
end ProximityPrize.SubmissionBinaryLower.ube
namespace ProximityPrize.SubmissionBinaryLower.u50
open Polynomial ubl ubY ucB ubQ
open ufC ube
open ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 4000
section GlobalBridgeCuts
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
theorem qHD
  (data:A.TerminalData B r) (cut pole T₀:K[X]) (tn:T₀≠0) (cn:cut≠0) (pn:pole≠0) (moved:um0 data cut pole T₀) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p ^ 2=(D.gj 2*D.gj 0).derivative)
  (q2:q ^ 2=(D.gj 2*D.gj 1).derivative) (r2:r ^ 2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<525067)
  (cap:∀ i,D.k i<=3)
  (primitive:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0\/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ) (level:4<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J ^ (2 ^ j)) (dPow:B.den=e ^ (2 ^ j))
  (C₄ root:EL) (cPow:C₄ ^ 4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
  (ratioPow:upA A B j e C₄=root ^ (2 ^ (j-4))) :
  let degR:ℚ:=xdc R
  let zDen:ℚ:=(B.den.natDegree:ℤ)
  let degK:ℚ:=xdc (udG p q r)
  let degY:ℚ:=((k3t (C A.eta) B.num B.den).natDegree:ℤ)
  let degU:ℚ:=(xdc A.P:ℚ)+(xdc B.next:ℚ)+degY
  let nLow:ℚ:=((D.n0+D.n1:ℕ):ℤ)
  let nThree:ℚ:=(D.n3:ℤ)
  (u9w degR zDen degK degU degY nLow nThree/\
   u9g (T60.u54 A B r) (cut.natDegree:ℚ) (pole.natDegree:ℚ) (ujD D cut pole:ℚ) (T₀.natDegree:ℚ) (ukG T₀) (uqb.Y9h D) (((D.gj 2).natDegree:ℚ)-((uby.denominator (D.gj 2)).natDegree:ℚ)) degR zDen degK degU degY nLow ((D.n1:ℤ):ℚ) nThree (ucl.uqW A B))\/
  (xmE root≠0/\YRr (J.map jK) (e.map jK)
   (ratModel root).num (ratModel root).denom=0)\/
  (u9x degR zDen degK degU degY nLow nThree ((D.n1:ℤ):ℚ)/\
   u9y degR zDen degK degU degY nLow nThree/\
   K1S degR zDen degK degU degY nLow nThree/\xmE root=0):=by
 by_cases hdr:xmE root=0
 ·exact Or.inr (Or.inr ⟨
   VU5 data p0 bn qn p2 q2 r2 Tn norm
    width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr,
   kXr data p0 bn qn p2 q2 r2 Tn norm
    width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr,
   K1U data p0 bn qn p2 q2 r2 Tn norm
    width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow,hdr⟩)
 ·by_cases hR:YRr (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom=0
  ·exact Or.inr (Or.inl ⟨hdr,hR⟩)
  ·exact Or.inl ⟨K1W data p0 bn qn p2 q2 r2 Tn norm
    width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr hR,
    qHC data cut pole T₀ tn cn pn moved p0 bn qn p2 q2 r2 Tn norm
     width cap primitive j level J e Jn en df gPow dPow C₄ root cPow ratioPow hdr hR⟩
end GlobalBridgeCuts
end ProximityPrize.SubmissionBinaryLower.u50
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl ubY ucB ubQ
open ube u50 BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
open ufC
private theorem a8 (data:A.TerminalData B r) (cut pole T₀:K[X]) (tn:T₀≠0) (cn:cut≠0) (pn:pole≠0) (moved:um0 data cut pole T₀) (input:NativeInputs A r)
  (j:ℕ) (j4:4<=j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (f:EL) (hf:rho data=f^(2^(j-2))) :
  let x:=yR2 A B r
  (ufj x/\url x/\J4M x/\qHx (T60.u54 A B r) (cut.natDegree:ℚ) (pole.natDegree:ℚ) (ujD D cut pole:ℚ) (T₀.natDegree:ℚ) (ukG T₀) (uqb.Y9h D) (((D.gj 2).natDegree:ℚ)-((uby.denominator (D.gj 2)).natDegree:ℚ)) x)\/T60.uoJ A B r\/(upy x/\uo1 x/\url x/\(u9W x ((uby.denominator (D.gj 2)).natDegree:ℚ) (cut.natDegree:ℚ) (pole.natDegree:ℚ) (ujD D cut pole) (T₀.natDegree:ℚ)\/u9V x ((uby.denominator (D.gj 2)).natDegree:ℚ) (cut.natDegree:ℚ) (pole.natDegree:ℚ) (ujD D cut pole) (T₀.natDegree:ℚ))):=by
 have native:=input
 obtain ⟨C₄,cp,rp⟩:=YKY data j j4 e dPow f hf
 obtain ⟨p0,bn,qn,p2,q2,r2,Tn,norm,width,cap,primitive⟩:=input
 have hw:=qHD data cut pole T₀ tn cn pn moved p0 bn qn p2 q2 r2 Tn norm width
  cap primitive j j4 J e Jn en df gPow dPow C₄ f cp rp
 let x:=yR2 A B r
 dsimp only at hw
 push_cast at hw
 rw[uqq (A:=A) (B:=B) (r:=r),
  umx (A:=A) (B:=B) (r:=r),
  u5t (A:=A) (B:=B) (r:=r)] at hw
 change (kXn x/\qHx (T60.u54 A B r) (cut.natDegree:ℚ) (pole.natDegree:ℚ) (ujD D cut pole:ℚ) (T₀.natDegree:ℚ) (ukG T₀) (uqb.Y9h D) (((D.gj 2).natDegree:ℚ)-((uby.denominator (D.gj 2)).natDegree:ℚ)) x)\/(xmE f≠0/\YRr (J.map (algebraMap K L)) (e.map (algebraMap K L)) (ratModel f).num (ratModel f).denom=0)\/(kXo x/\kXp x/\kXs x/\xmE f=0) at hw
 have qeq:x_B x-524288=(x 18-x 19)/2:=by unfold x_B;ring
 change (ufj x/\url x/\J4M x/\qHx (T60.u54 A B r) (cut.natDegree:ℚ) (pole.natDegree:ℚ) (ujD D cut pole:ℚ) (T₀.natDegree:ℚ) (ukG T₀) (uqb.Y9h D) (((D.gj 2).natDegree:ℚ)-((uby.denominator (D.gj 2)).natDegree:ℚ)) x)\/T60.uoJ A B r\/(upy x/\uo1 x/\url x/\(u9W x ((uby.denominator (D.gj 2)).natDegree:ℚ) (cut.natDegree:ℚ) (pole.natDegree:ℚ) (ujD D cut pole) (T₀.natDegree:ℚ)\/u9V x ((uby.denominator (D.gj 2)).natDegree:ℚ) (cut.natDegree:ℚ) (pole.natDegree:ℚ) (ujD D cut pole) (T₀.natDegree:ℚ)))
 rcases hw with ⟨hI,ar⟩|hII|⟨hIII,h72,mass,hdr⟩
 ·left
  unfold kXn u9w at hI
  obtain ⟨hI,cor⟩:=hI
  refine ⟨?_,?_,?_,ar⟩
  ·unfold K0k at hI
   unfold ufj x_C xKB
   rw[qeq]
   linarith only[hI]
  ·unfold url x_B x_C xKB
   linarith only[cor]
  ·exact kXt data p0 bn qn p2 q2 r2 Tn norm width cap primitive
    j j4 J e Jn en df gPow dPow C₄ f cp rp
 ·right
  left
  exact T60.Kcw data native j j4 J e Jn en df gPow dPow f hf hII.1 hII.2
 ·right
  right
  unfold kXo u9x at hIII
  unfold kXp u9y at h72
  unfold upy uo1 x_C xKB
  rw[qeq]
  have n1:0<=x 5:=by change 0<=(D.n1:ℚ);positivity
  have n3:0<=x 6:=by change 0<=(D.n3:ℚ);positivity
  exact ⟨by linarith only[hIII,n1,n3],by linarith only[h72],mass,
   K6i data ⟨p0,bn,qn,p2,q2,r2,Tn,norm,width,cap,primitive⟩ cut pole T₀ cn pn tn moved
    j j4 J e Jn en df gPow dPow f hf hdr⟩
theorem K3V [ProximityPrize.SubmissionBinaryLower.ucl.ExpenseProof69] (cut pole T₀:K[X]) (tn:T₀≠0) (cn:cut≠0) (pn:pole≠0) (moved:∀data:A.TerminalData B r,um0 data cut pole T₀) (input:NativeInputs A r) (zero:A.secondPhi B=0) (nb:¬T60.uoJ A B r)
  (short39:1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))<=317102000+1197*(D.n3:ℤ))
  (tight42:1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))<=320563000+1145*(D.n3:ℤ))
  (a9:StableGuard63 (yR2 A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ))
  (aj:kOY (yR2 A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ)) :
  Jao (yR2 A B r)
   ((uby.denominator (D.gj 2)).natDegree:ℚ)\/
   (let x:=yR2 A B r
    url x/\(K4v x ((uby.denominator (D.gj 2)).natDegree:ℚ) (cut.natDegree:ℚ) (pole.natDegree:ℚ) (ujD D cut pole) (T₀.natDegree:ℚ) (ukG T₀)\/T60.u9Z A B r\/qHw x ((uby.denominator (D.gj 2)).natDegree:ℚ) (cut.natDegree:ℚ) (pole.natDegree:ℚ) (ujD D cut pole) (T₀.natDegree:ℚ))):=by
 obtain ⟨data⟩:=A.u4y B input.p0 input.bn r input.p2 input.q2 input.r2
  input.Tn zero input.norm input.width
 have rows:=u7r data input
 have hz:=VSP (A:=A) (B:=B) (r:=r)
 have ai:let x:=yR2 A B r
        1000*x 1+1300*(2*x 4+x 5)<=317102000+1197*x 6:=by
  have c:=Int.cast_le (R:=ℚ).mpr short39
  simp only[yR2]
  push_cast at c ⊢
  exact c
 have ab:let x:=yR2 A B r
        1000*x 1+1317*(x 4+x 5)<=320563000+1145*x 6:=by
  have c:=Int.cast_le (R:=ℚ).mpr tight42
  simp only[yR2]
  push_cast at c ⊢
  exact c
 have finish:=ExpenseProof69.settle rows hz ai ab a9 aj
 have even:=qHA (db:=(cut.natDegree:ℚ)) (pole:=(pole.natDegree:ℚ)) (back:=(ujD D cut pole:ℚ)) (dt:=(T₀.natDegree:ℚ)) (by positivity) (by positivity) rows hz ai ab a9 aj (by simp only[yR2];positivity)
 obtain ⟨j,J,e,_,Jn,en,_,gPow,dPow,df⟩:=A.uBFf B input.bn input.width
 rcases T60.alternatives data input j J e Jn en gPow dPow df with bill|⟨j4,f,hf⟩
 ·exact Or.inl (finish (bill.resolve_right nb))
 ·rcases a8 data cut pole T₀ tn cn pn (moved data) input j j4 J e Jn en df gPow dPow f hf with h|h | h
  ·obtain ⟨ri,cor,le,ar⟩:=h
   unfold qHx u9g at ar
   rcases ar with (g|fast)|p|e|f
   ·have ag:=g
    rw[show ((D.gj 2).natDegree:ℚ)=(yR2 A B r) 8 by simp[yR2]] at ag
    exact Or.inr ⟨cor,.inl (.inl (.inl ⟨ri,le,ag⟩))⟩
   ·exact Or.inr ⟨cor,.inr (.inl ⟨ri,le,fast⟩)⟩
   ·rw[show ((D.gj 2).natDegree:ℚ)=(yR2 A B r) 8 by simp[yR2]] at p
    exact Or.inr ⟨cor,.inl (.inr ⟨ri,le,.inl p⟩)⟩
   ·rw[show ((D.gj 2).natDegree:ℚ)=(yR2 A B r) 8 by simp[yR2]] at e
    exact Or.inl (Kfz rows hz ai ab a9 ri cor le e)
   ·rw[show ((D.gj 2).natDegree:ℚ)=(yR2 A B r) 8 by simp[yR2]] at f
    exact Or.inr ⟨cor,.inl (.inr ⟨ri,le,.inr f⟩)⟩
  ·exact (nb h).elim
  ·rcases h with ⟨ri,le,cor,h|h⟩
   ·rcases even ⟨ri,le,cor,h⟩ with ok|paid
    ·exact .inl ok
    exact .inr ⟨cor,.inr (.inr paid)⟩
   exact Or.inr ⟨cor,.inl (.inl (.inr ⟨ri,le,h⟩))⟩
end ProximityPrize.SubmissionBinaryLower.ucl
