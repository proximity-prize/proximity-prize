import ProximityPrize.SubmissionBinaryLower.PriceLift85y10
import ProximityPrize.SubmissionBinaryLower.PriceLift85y4
import ProximityPrize.SubmissionBinaryLower.PriceLift85y2
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x11
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x13
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x14
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x15
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x16
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x18
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x19
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x20
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x4
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x5
import ProximityPrize.SubmissionBinaryLower.EvenStation74
import ProximityPrize.SubmissionBinaryLower.Geo74
import ProximityPrize.SubmissionBinaryLower.PriceLift85x0
import ProximityPrize.SubmissionBinaryLower.PriceLift85x1
import ProximityPrize.SubmissionBinaryLower.PriceLift85x10
import ProximityPrize.SubmissionBinaryLower.PriceLift85x11
import ProximityPrize.SubmissionBinaryLower.PriceLift85x2
import ProximityPrize.SubmissionBinaryLower.PriceLift85x3
import ProximityPrize.SubmissionBinaryLower.PriceLift85x4
import ProximityPrize.SubmissionBinaryLower.PriceLift85x5
import ProximityPrize.SubmissionBinaryLower.PriceLift85x6
import ProximityPrize.SubmissionBinaryLower.PriceLift85x7
import ProximityPrize.SubmissionBinaryLower.PriceLift85x8
import ProximityPrize.SubmissionBinaryLower.PriceLift85x9
import ProximityPrize.SubmissionBinaryLower.SpGlobalF73
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ucl
open ube ube.ubf BetaKernel.Table uga.Frame
set_option maxRecDepth 16000
set_option maxHeartbeats 90000000
private theorem useAtom78x5003 (q:Site74) (h:q.x1+3*(q.x4+q.x5)≤348200) : F5003 q:=by
 change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))≤0
 linarith only[h]
private theorem useAtom78x5043 (q:Site74) (h:q.x4+q.x5≤20272) : F5043 q:=by
 change ((-20272)+(q.x4+q.x5))≤0
 linarith only[h]
private theorem useAtom78x5156 (q:Site74) (h:6*q.x6+(q.x6+q.x23-(q.x15-2*q.x19))≤2*q.x10+4*(q.x17+q.x15-q.x19)+q.x14-5*(524288+(q.x18-q.x19)/2)+4*((q.x18-q.x19)/2)+10*(q.x4+q.x5)) (nn:0≤q.x6) : F5156 q:=by
 change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))≤0
 linarith only[h,nn]
private theorem shift76 (d:Line53) (g:ℤ): d.total g 0 0 = d.total g 0 (2*0+0):=by norm_num
theorem uDdx {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .a 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,pay78,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have a9:=atom9 q gate.crossPlus73
 have a11:=atom11 q gate.crossFour73
 have a12:=atom12 q gate.cross3
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a140:=uiz q b.r3
 have a189:=um4 q cut
 have a190:=unM q mn
 have a264:=u1h q b.cor
 have a293:=uej q band.cc
 have a294:=udW q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a317:=um6 q fee
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a331:=ud3 q b.p8
 have a333:=uhS q b.p13
 have a341:=ueC q b.p14
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a403:=give57 q (by simpa only [q,shift76] using prices)
 have a511:=uATp q (by simpa only [q,shift76] using prices)
 have a517:=uCJN q (by simpa only [q,shift76] using prices) rfl
 have a541:=uCJd q (by simpa only [q,shift76] using prices) rfl
 have a753:=uAxq q (by simpa only [q,shift76] using prices)
 have a796:=uCLm q (by simpa only [q,shift76] using prices)
 constructor
 ·by_contra! bad
  exact uBzp (z:=q) (half77 q band) (atom8 q gate.cross15) a293 (uqA q b.hz) (uCFb q band) (LF6070 q (by simpa only [q,shift76] using prices)) (LF6062 q (by simpa only [q,shift76] using prices)) a19 a115 a118 a127 a130 a189 a190 (ugS q bad) a294 a300 a302 a317 a320 a331 a341 a350 a403 a511 a753
 ·by_contra! bad
  exact uBzq (z:=q) (atom18 q gate.short63) (LF6062 q (by simpa only [q,shift76] using prices)) a20 a753 (BF9010 q band) a511 (uCJe q (by simpa only [q,shift76] using prices)) (LF5155 q (by simpa only [q,shift76] using prices)) a9 a115 a118 a127 a130 a189 a190 (uf9 q bad) a294 a300 a302 a317 a320 a331 a341 a346 a348 a349 a403 a517 a541
 ·by_contra! bad
  exact uBzr (z:=q) a12 a13 (atom34 q bad) a115 a118 a127 a130 a189 a293 a294 a300 a302 a317 a320 a331 a348 a350 a403 a511 a796
 ·by_contra! bad
  exact uBzs (z:=q) (rate78i6x186288 q prices) (guard77x9640 q gate.nqFour76) a293 (uqA q b.hz) (guard77x9642 q gate.cross22) (boost77x25542 q (by simpa only [q,shift76] using prices)) (atom18 q gate.short63) a348 a349 (LF6062 q (by simpa only [q,shift76] using prices)) (LF5155 q (by simpa only [q,shift76] using prices)) (BF9010 q band) (uCJe q (by simpa only [q,shift76] using prices)) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.he.1 | done)⟩;norm_num [Line53.total] at h;change (-1)*q.joint≤0;dsimp only [q];linarith only [h]) a9 a20 a115 a118 a127 a130 a189 a190 (ugA q bad) a294 a300 a302 a317 a320 a331 a341 a346 a403 a511 a541 a753
 ·by_contra! bad
  exact uBzt (z:=q) (atom11130 q gate.crossEven73x77) (atom140972 q gate.crossRear9) a293 (LF6062 q (by simpa only [q,shift76] using prices)) (uCFb q band) (LF5155 q (by simpa only [q,shift76] using prices)) a12 (by change ((-1048576)+(1024*q.joint+((-1)*q.x18+q.x19)))≤0;dsimp only [q];linarith only [band.fine512 (by decide)]) (atom11 q gate.crossFour73) a13 a115 a118 a127 a130 a189 a190 (ugL q bad) a294 a300 a302 a317 a320 a331 a341 a348 a349 a403 a511
 ·by_contra! bad
  exact uBzu (z:=q) (uf5 q (le_refl 0)) a350 (LF5155 q (by simpa only [q,shift76] using prices)) (LF6062 q (by simpa only [q,shift76] using prices)) (rate78i6x186288 q (by simpa only [q,shift76] using prices)) (uCFt q band) (half77 q band) (BF18176 q gate.crossEven75x77) (gridBand791153 q band) (LF6070 q (by simpa only [q,shift76] using prices)) (atom11130 q gate.crossEven73x77) a13 a115 a118 a127 a130 a189 (ugK q bad) a293 a294 a300 a302 a317 a320 a331 a341 a348 a349 a511 a753 a796
 ·by_contra! bad
  exact uBzv (z:=q) a190 a293 (rate78i6x186288 q (by simpa only [q,shift76] using prices)) (boost77x241055 q (by simpa only [q,shift76] using prices)) (half77 q band) (gridBand791153 q band) (atom11130 q gate.crossEven73x77) (LF6062 q (by simpa only [q,shift76] using prices)) (LF6070 q (by simpa only [q,shift76] using prices)) a12 a115 a118 a127 a130 a189 (ugJ q bad) a294 a300 a302 a317 a320 a331 a341 a348 a350 a403 a511 a753 a796
 ·by_contra! bad
  exact uBzw (z:=q) (atom18 q gate.short63) a293 (rate78i6x186288 q (by simpa only [q,shift76] using prices)) (boost77x241055 q (by simpa only [q,shift76] using prices)) (half77 q band) (LF6062 q (by simpa only [q,shift76] using prices)) (BF9010 q band) a19 a20 a115 a118 a127 a130 a189 a190 (ugC q bad) a294 a300 a302 a317 a320 a331 a341 a348 a403 a511
 ·by_contra! bad
  exact uBzx (z:=q) a13 a127 a130 a134 a140 a189 a190 a264 (ugE q bad) a294 a300 a302 a317 a320 a327 a333 a348 a349 a403 a511 a796
 ·by_contra! bad
  exact uBtA (z:=q) a19 (LF6070 q (by simpa only [q,shift76] using prices)) (atom11 q gate.crossFour73) a349 (uCJe q (by simpa only [q,shift76] using prices)) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.he.1 | done)⟩;norm_num [Line53.total] at h;change (-1)*q.joint≤0;dsimp only [q];linarith only [h]) a12 a13 a127 a130 a134 a140 a189 a190 (ugB q bad) a294 a300 a302 a317 a320 a327 a333 a346 a348 a350 a403 a511 a541
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  exact uBzy (z:=q) a293 (uqA q b.hz) (atom4822 q badx23) (atom4824 q bad75) (guard77x9640 q gate.nqFour76) (boost77x25542 q (by simpa only [q,mul_zero,add_zero] using prices)) (LF5155 q (by simpa only [q,shift76] using prices)) (LF6062 q (by simpa only [q,shift76] using prices)) (atom18 q gate.short63) (uCJe q (by simpa only [q,shift76] using prices)) (useAtom78x5156 q bad75 b.n3) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.he.1 | done)⟩;norm_num [Line53.total] at h;change (-1)*q.joint≤0;dsimp only [q];linarith only [h]) (LF5157 q (by simpa only [q,shift76] using spprices)) a9 a115 a118 a127 a130 a189 a190 (uhRWide q b.n3 badx6) a294 a300 a302 a317 a320 a331 a341 a346 a348 a349 a403 a517 a541
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  exact uBzz (z:=q) a13 a127 a130 a134 a140 a189 a190 (ugj q badL) a294 a300 a302 a317 a320 a327 a333 a348 a349 a350 a403 a511 a796
theorem uCXp {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .a 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,pay78,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have a19:=atom19 q gate.short41b
 have a30:=atom30 q fine512
 have a43:=atom43 q fit.area
 have a46:=atom46 q fit.high
 have a115:=udf q b.p15
 have a117:=ue8 q r.r3
 have a118:=udr q b.p10
 have a125:=ud8 q r.r0
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a189:=um4 q cut
 have a190:=unM q mn
 have a294:=udW q r.dn
 have a301:=ugu q r.ht
 have a302:=udy q r.un
 have a305:=ufd q r.ha
 have a313:=ufe q r.sn
 have a317:=um6 q fee
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a331:=ud3 q b.p8
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a403:=give57 q prices
 have a511:=uATp q prices
 have a542:=uCJe q prices
 have a653:=uAxG q prices
 have a662:=uAf0 q prices
 have a679:=uAxQ q prices
 have a753:=uAxq q prices
 have a805:=uAgC q prices
 constructor
 ·by_contra! bad
  exact done0 (z:=q) (boost77x241318 q spprices) (guard77x9640 q gate.nqFour76) (boost77x162574 q prices) (atom11 q gate.crossFour73) (udt q b.n3) (LF6070 q prices) (LF6062 q prices) (LF5155 q prices) (atom10 q gate.crossFour68) a19 a511 (LF5247 q prices) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.he.1 | done)⟩;norm_num [Line53.total] at h;change (-1)*q.joint≤0;dsimp only [q];linarith only [h]) (BF8033 q band) a9 a46 a115 a117 a125 a126 a133 a189 a190 (ugDOld77 q mv.dn mv.tn bad) a301 a302 a305 a313 a317 a320 a327 a341 a348 a349 a542 a679
 ·by_contra! bad
  exact done1 (z:=q) a8 a19 a30 a43 a115 a118 a127 a130 a189 a190 (ugb q bad) a294 a302 a317 a320 a331 a341 a349 a679 a753
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done2 (z:=q) (LF6062 q prices) (LF6064 q prices) (ug9 q b.p12) (uiN q b.p16) (ujf q b.p13) (LF6063 q prices) (uiy q b.r0) a327 (LF6070 q prices) (BF9002 q geo.tr.1) a130 (udt q b.n3) (uCLm q prices) (LF5247 q prices) (ui6 q ht) (uf5 q mv.tn) (LF5155 q prices) (BF8033 q band) a30 a115 a118 a127 a189 a190 a294 a302 a317 a320 a331 a337 a341 a348 a349 a403 a511 a653 a662 a753 a805 (uhm q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have a17:=atom17 q failB
   have a30:=atom30 q fine512
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a122:=ug9 q b.p12
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a189:=um4 q cut
   have a190:=unM q mn
   have a285:=uft q boost0
   have a295:=uiY q bound
   have a296:=uid q gm
   have a306:=ug3 q jn
   have a311:=umJ q ln
   have a317:=um6 q fee
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a330:=uiN q b.p16
   have a331:=ud3 q b.p8
   have a332:=ujf q b.p13
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a511:=uATp q prices
   have a653:=uAxG q prices
   have a662:=uAf0 q prices
   have a805:=uAgC q prices
   have a966:=uml q geo.tr.1
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   exact done3 (z:=q) (lift78x181003 q prices) (atom2 q bad3) (atom4817 q failB) (ueh q b.n1) (LF6061 q prices) (LF6062 q prices) (LF6063 q prices) (LF6064 q prices) (udW q r.dn) (uge q lm) (uiE q gn) (atom6 q bad6) (atom7 q bad7) (LF5155 q prices) (ufd q r.ha) (ufe q r.sn) (BF8033 q band) (atom3 q bad4) a17 a30 a115 a117 a118 a122 a125 a126 a133 a189 a190 a285 a295 a296 a306 a311 a317 a320 a327 a330 a331 a332 a337 a341 a348 a350 a511 a653 a662 a805 a966
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a10:=atom10 q gate.crossFour68
   have a43:=atom43 q fit.area
   have a115:=udf q b.p15
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a127:=ueo q b.p11
   have a130:=ueR q b.p17
   have a189:=um4 q cut
   have a190:=unM q mn
   have a294:=udW q r.dn
   have a301:=ugu q r.ht
   have a302:=udy q r.un
   have a306:=ug3 q jn
   have a317:=um6 q fee
   have a320:=udX q b.p9
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a511:=uATp q prices
   have a662:=uAf0 q prices
   have a679:=uAxQ q prices
   have a805:=uAgC q prices
   by_contra! bad
   exact done4 (z:=q) (ue8 q r.r3) (uen q r.r4) (ueE q r.r6) (uft q boost0) (udY q b.p16) (udt q b.n3) (useAtom78x5003 q fit.range) (uge q lm) (uiE q gn) (atom17 q failB) (LF6064 q prices) a10 a43 a115 a118 a125 a127 a130 a189 a190 (ugM q bad) a294 a301 a302 a306 a317 a320 a331 a337 a341 a348 a511 a662 a679 a805
theorem sta128 {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .a 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,pay78,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine128:=band.fine (by decide)
 have a9:=atom9 q gate.crossPlus73
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a18:=atom18 q gate.short63
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a28:=atom28 q fine128
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a139:=uoP q b.r1
 have a140:=uiz q b.r3
 have a151:=umS q cut
 have a152:=uoQ q mn
 have a293:=uej q band.cc
 have a294:=udW q (le_refl 0)
 have a298:=uf5 q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a307:=ueb q band.cap
 have a317:=um6 q fee
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a330:=uiN q b.p16
 have a331:=ud3 q b.p8
 have a332:=ujf q b.p13
 have a333:=uhS q b.p13
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a357:=give8 q (by simpa only [q,shift76] using prices)
 have a359:=give10 q (by simpa only [q,shift76] using prices)
 have a365:=give16 q (by simpa only [q,shift76] using prices)
 have a395:=give49 q (by simpa only [q,shift76] using prices)
 have a593:=uCKG q (by simpa only [q,shift76] using spprices) rfl
 have a793:=uCLj q (by simpa only [q,shift76] using prices)
 have a994:=uww q geo.tr.2
 have a1013:=u2A q geo.tr.1
 have a1078:=uCFX q band
 have a1079:=uAvb q band
 have a1080:=uAAm q band
 have a1081:=uAet q band
 have a1082:=uAvc q band
 have a1083:=uCFY q band
 have a1084:=uAvd q band
 constructor
 ·by_contra! bad
  exact uBz0 (z:=q) a19 a28 a115 a118 a127 a130 a151 (ugS q bad) a293 a294 a298 a302 a307 a317 a320 a331 a348 a350 a357
 ·by_contra! bad
  exact uBz1 (z:=q) (uAve q band) a18 a1081 (BF9050 q band) (BF9020 q band) a20 a28 a115 a118 a122 a127 a130 a134 a139 a151 a152 (uf9 q bad) a293 a294 a298 a300 a302 a317 a320 a327 a330 a331 a332 a341 a348 a349 a357 a359 a365 a395 a1078 a1079 a1080 a1081 a1013 a994
 ·by_contra! bad
  exact uBz2 (z:=q) a13 a28 (atom34 q bad) a115 a118 a127 a130 a151 a293 a294 a300 a302 a307 a317 a320 a331 a348 a350 a357 a793
 ·by_contra! bad
  exact uBz3 (z:=q) a300 a307 (rate78i8x149250 q (by simpa only [q,shift76] using prices)) (uCGA q band) (BF8048 q band) a18 a20 a28 a115 a118 a127 a130 a151 (ugA q bad) a293 a294 a298 a302 a317 a320 a331 a341 a348 a349 a357 a359 a365 a395 a1082 a1080
 ·by_contra! bad
  exact uBz4 (z:=q) (u0O q band) (BF8048 q band) (split145014 q gate.cross145014) (atom11130 q gate.crossEven73x77) (atom140972 q gate.crossRear9) a1080 (atom12 q gate.cross3) a28 a298 a341 a349 a365 a1078 (atom11 q gate.crossFour73) a13 a115 a118 a127 a130 a151 (ugL q bad) a293 a294 a300 a302 a307 a317 a320 a331 a348 a357 a359 a395
 ·by_contra! bad
  exact uBz5 (z:=q) a134 a327 a341 (atom140972 q gate.crossRear9) (boost77x241148 q (by simpa only [q,shift76] using spprices)) a359 (atom11130 q gate.crossEven73x77) a13 a28 a115 a118 a127 a130 a151 (ugK q bad) a293 a294 a300 a302 a307 a317 a320 a331 a348 a349 a357 a793
 ·by_contra! bad
  exact uBz6 (z:=q) a134 a327 a365 (rate78i8x149250 q (by simpa only [q,shift76] using prices)) (uCGA q band) (u0O q band) (BF8048 q band) (BF9039 q band) (lift78x231909 q (by simpa only [q,mul_zero,add_zero] using prices)) (atom11130 q gate.crossEven73x77) a13 a28 a115 a118 a127 a130 a151 (ugJ q bad) a293 a294 a300 a302 a307 a317 a320 a331 a348 a350 a357 a793
 ·by_contra! bad
  exact uBz7 (z:=q) a300 (boost77x241271 q (by simpa only [q,shift76] using spprices)) (uAez q band) (BF8048 q band) a19 (rate78i8x149250 q (by simpa only [q,mul_zero,add_zero] using prices)) (guard77x9642 q gate.cross22) (BF9058 q band) (rate78i6x186286 q prices) (uqA q b.hz) (guard77x9640 q gate.nqFour76) (BF9028 q band) (BF9039 q band) (BF9048 q band) (row68950 q band) a359 a1083 a18 a20 a28 a115 a118 a127 a130 a151 a152 (ugC q bad) a293 a294 a298 a302 a317 a320 a331 a341 a348 a349 a357 a365 a395 a1083 a1080
 ·by_contra! bad
  exact uBz8 (z:=q) a13 a28 a127 a130 a134 a140 a151 a152 (ugE q bad) a294 a300 a302 a317 a320 a327 a333 a348 a349 a350 a357 a793
 ·by_contra! bad
  exact uBtB (z:=q) a19 a28 a115 a118 a127 a130 a134 a151 a152 (ugB q bad) a294 a302 a317 a320 a327 a348 a349 a350 a357 a395
 ·by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  exact uBz9 (z:=q) (guard77x9642 q gate.cross22) (atom4822 q badx23) (atom4824 q bad75) a28 (BF9050 q band) (useAtom78x5156 q bad75 b.n3) a18 a9 a20 a115 a118 a127 a130 a151 (ulDWide q b.n3 badx23) a293 a294 a298 a300 a302 a317 a320 a331 a337 a341 a346 a348 a349 a357 a359 a365 a395 a593 a1084 a1080 a1081
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  exact uB0A (z:=q) a337 (atom11130 q gate.crossEven73x77) (boost77x241148 q (by simpa only [q,shift76] using spprices)) (boost77x241322 q (by simpa only [q,shift76] using spprices)) a395 (LF5248 q (by simpa only [q,shift76] using prices)) a13 a28 a127 a130 a134 a140 a151 a152 (ugj q badL) a294 a300 a302 a317 a320 a327 a333 a348 a349 a350 a357 a793
theorem uCXq {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .a 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,pay78,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine128:=band.fine (by decide)
 have hoff:x 8-z-(2*dt+du)≤x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a9:=atom9 q gate.crossPlus73
 have a19:=atom19 q gate.short41b
 have a28:=atom28 q fine128
 have a115:=udf q b.p15
 have a117:=ue8 q r.r3
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a125:=ud8 q r.r0
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a151:=umS q cut
 have a152:=uoQ q mn
 have a293:=uej q band.cc
 have a294:=udW q r.dn
 have a297:=ujr q hoff
 have a298:=uf5 q r.tn
 have a301:=ugu q r.ht
 have a302:=udy q r.un
 have a305:=ufd q r.ha
 have a307:=ueb q band.cap
 have a313:=ufe q r.sn
 have a317:=um6 q fee
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a330:=uiN q b.p16
 have a331:=ud3 q b.p8
 have a332:=ujf q b.p13
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a357:=give8 q prices
 have a359:=give10 q prices
 have a365:=give16 q prices
 have a395:=give49 q prices
 have a570:=uAfp q prices
 have a620:=uCKY q prices
 have a735:=uAxk q prices
 have a915:=uAy1 q prices
 have a966:=uml q geo.tr.1
 have a967:=uCGA q band
 have a968:=uAez q band
 have a969:=uAFF q band
 have a970:=u0O q band
 constructor
 ·by_contra! bad
  exact done5 (z:=q) (atom10 q gate.crossFour68) (boost77x241157 q spprices) (uAFF q band) (uAvb q band) (BF8011 q band) (BF9039 q band) (BF9057 q band) (span128x77 q band) (row68950 q band) (BF208008 q band) (gridBand791111 q band) (gridBand791120 q band) (BF9018 q band) (BF9020 q band) (BF9028 q band) (BF9055 q band) (guard77x9640 q gate.nqFour76) a341 a970 (atom11 q gate.crossFour73) a294 a350 a365 (LF5248 q prices) a28 a968 a9 a19 a115 a117 a125 a126 a133 a151 (ugDOld77 q mv.dn mv.tn bad) a293 a301 a302 a305 a307 a313 a317 a320 a327 a348 a349 a357 a359 a620
 ·by_contra! bad
  exact done6 (z:=q) a19 a28 a115 a118 a127 a130 a151 (ugb q bad) a293 a294 a297 a307 a317 a320 a331 a346 a349 a350 a359
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done7 (z:=q) (lift78x181008 q prices) (uCEl q band) (BF9002 q geo.tr.1) (LF6190 q prices) (LF6044 q prices) (uhS q b.p13) a966 (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9055 q band) (BF9020 q band) (LF5249 q prices) (uoP q b.r1) (uiy q b.r0) a327 (LF5248 q prices) (ui6 q ht) (LF5250 q prices) a19 a28 a115 a118 a122 a127 a130 a151 a152 a293 a294 a297 a298 a302 a307 a317 a320 a330 a331 a332 a337 a341 a346 a348 a349 a350 a357 a359 a365 a395 a570 a735 a915 a967 a968 a969 a970 a966 (uhm q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine128:=band.fine (by decide)
   have a17:=atom17 q failB
   have a28:=atom28 q fine128
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a121:=uz4 q r.r5
   have a122:=ug9 q b.p12
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a151:=umS q cut
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a295:=uiY q bound
   have a296:=uid q gm
   have a303:=uiE q gn
   have a305:=ufd q r.ha
   have a306:=ug3 q jn
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a317:=um6 q fee
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a330:=uiN q b.p16
   have a331:=ud3 q b.p8
   have a332:=ujf q b.p13
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a349:=ueh q b.n1
   have a350:=udt q b.n3
   have a357:=give8 q prices
   have a359:=give10 q prices
   have a365:=give16 q prices
   have a447:=uCIf q prices
   have a570:=uAfp q prices
   have a608:=uCKR q prices
   have a735:=uAxk q prices
   have a915:=uAy1 q prices
   have a966:=uml q geo.tr.1
   have a970:=u0O q band
   have a971:=uCGB q band
   have a972:=uAvi q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   exact done8 (z:=q) (ueR q b.p17) (LF6190 q prices) (atom180567 q failB) (atom180591 q failB) (boost77x241071 q prices) (boost77x241180 q spprices) (uCGA q band) (BF8010 q band) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (lift78x181008 q prices) (lift78x183008 q prices) (lift78x187008 q prices) (BF208008 q band) (BF9039 q band) (BF9057 q band)  (atom2 q bad3) (uADr q r.r1) (uk5 q r.r7) (uf5 q r.tn) (atom4817 q failB) (atom4818 q bad8) (LF6044 q prices) a966 (BF9020 q band) (LF5249 q prices) (uoQ q (by have v75:=band.mn;norm_num at v75;exact v75)) (LF5250 q prices) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr≤0;dsimp only [q];linarith only [h]) (ueb q band.cap) a966 (atom3 q bad4) (atom6 q bad6) (atom7 q bad7) a17 a28 a115 a117 a118 a121 a122 a125 a126 a133 a151 a285 a293 a294 a295 a296 a303 a305 a306 a312 a313 a317 a320 a327 a330 a331 a332 a337 a341 a348 a349 a350 a357 a359 a365 a447 a570 a608 a735 a915 a971 a972 a970 a966
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine128:=band.fine (by decide)
   have a17:=atom17 q failB
   have a19:=atom19 q gate.short41b
   have a28:=atom28 q fine128
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a151:=umS q cut
   have a284:=unh q r.bn
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a299:=ulq q jt
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a305:=ufd q r.ha
   have a307:=ueb q band.cap
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a317:=um6 q fee
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a348:=udh q b.n0
   have a357:=give8 q prices
   have a570:=uAfp q prices
   by_contra! bad
   exact done9 (z:=q) (udt q b.n3) (useAtom78x5003 q fit.range) (LF5249 q prices) a17 a19 a28 a115 a117 a125 a126 a133 a151 (ugM q bad) a284 a285 a293 a294 a299 a302 a303 a305 a307 a312 a313 a317 a320 a327 a348 a357 a570
theorem uDdy {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .a 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,pay78,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine2048:=band.fine2048 (by decide)
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have a11:=atom11 q gate.crossFour73
 have a12:=atom12 q gate.cross3
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a31:=atom31 q fine2048
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a140:=uiz q b.r3
 have a204:=um5 q cut
 have a205:=unN q mn
 have a293:=uej q band.cc
 have a294:=udW q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a317:=um6 q fee
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a331:=ud3 q b.p8
 have a333:=uhS q b.p13
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a404:=give58 q (by simpa only [q,shift76] using prices)
 have a417:=give71 q (by simpa only [q,shift76] using prices)
 have a492:=uCI6 q (by simpa only [q,shift76] using prices) rfl
 have a725:=uCLN q (by simpa only [q,shift76] using prices) rfl
 have a755:=uAxr q (by simpa only [q,shift76] using prices)
 have a797:=uCLn q (by simpa only [q,shift76] using prices)
 constructor
 ·by_contra! bad
  exact uB0B (z:=q) a348 a350 (uf5 q le_rfl) (LF6069 q (by simpa only [q,shift76] using prices)) a8 a19 a31 a115 a118 a127 a130 a204 a205 (ugS q bad) a294 a300 a302 a317 a320 a331 a337 a341 a346 a417 a725 a755
 ·by_contra! bad
  exact uB0C (z:=q) a417 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr≤0;dsimp only [q];linarith only [h]) a9 a20 a31 a115 a118 a127 a130 a204 a205 (uf9 q bad) a294 a300 a302 a317 a320 a331 a337 a341 a346 a404 a492 a755
 ·by_contra! bad
  exact uB0D (z:=q) a12 a13 (atom34 q bad) a115 a118 a127 a130 a204 a293 a294 a300 a302 a317 a320 a331 a337 a348 a350 a755 a797
 ·by_contra! bad
  exact uB0E (z:=q) (atom18 q gate.short63) a348 a349 (uf5 q le_rfl) (LF6069 q (by simpa only [q,shift76] using prices)) a20 a31 a115 a118 a127 a130 a204 a205 (ugA q bad) a294 a300 a302 a317 a320 a331 a337 a341 a404 a417 a755
 ·by_contra! bad
  exact uB0F (z:=q) a12 a349 (LF6069 q (by simpa only [q,shift76] using prices)) (atom11 q gate.crossFour73) a13 a31 a115 a118 a127 a130 a204 a205 (ugL q bad) a294 a300 a302 a317 a320 a331 a337 a341 a348 a404 a755
 ·by_contra! bad
  exact uB0G (z:=q) a31 a404 (LF6069 q (by simpa only [q,shift76] using prices)) a13 a115 a118 a127 a130 a204 (ugK q bad) a293 a294 a300 a302 a317 a320 a331 a337 a341 a348 a349 a755 a797
 ·by_contra! bad
  exact uB0H (z:=q) a13 a31 a350 (LF6069 q (by simpa only [q,shift76] using prices)) a12 a115 a118 a127 a130 a204 a205 (ugJ q bad) a294 a300 a302 a317 a320 a331 a337 a341 a346 a348 a404 a725 a755 a797
 ·by_contra! bad
  exact uB0I (z:=q) (atom18 q gate.short63) a205 a348 a349 (uf5 q le_rfl) (LF6069 q (by simpa only [q,shift76] using prices)) (BF9022 q band) a31 a9 a20 a115 a118 a127 a130 a204 (ugC q bad) a293 a294 a300 a302 a317 a320 a331 a337 a341 a346 a404 a417 a492 a755
 ·by_contra! bad
  exact uB0J (z:=q) a13 a127 a130 a134 a140 a204 a205 (ugE q bad) a294 a300 a302 a317 a320 a327 a333 a337 a348 a349 a350 a755 a797
 ·by_contra! bad
  exact uBtC (z:=q) a19 a127 a130 a134 a140 a204 a205 (ugB q bad) a294 a300 a302 a317 a320 a327 a333 a337 a348 a349 a350 a755
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  exact uB0K (z:=q) (atom4823 q badx6) (atom18 q gate.short63) (LF6069 q (by simpa only [q,shift76] using prices)) a19 a293 (BF8013 q band) a20 a31 a115 a118 a127 a130 a204 a205 (uhRWide q b.n3 badx6) a294 a300 a302 a317 a320 a331 a341 a348 a349 a404
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  exact uB0L (z:=q) a31 a404 (LF6069 q (by simpa only [q,shift76] using prices)) (atom11130 q gate.crossEven73x77) a13 a127 a130 a134 a140 a204 a205 (ugj q badL) a294 a300 a302 a317 a320 a327 a333 a337 a348 a349 a350 a755 a797
theorem uCXr {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .a 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,pay78,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine2048:=band.fine2048 (by decide)
 have hoff:x 8-z-(2*dt+du)≤x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a19:=atom19 q gate.short41b
 have a31:=atom31 q fine2048
 have a115:=udf q b.p15
 have a117:=ue8 q r.r3
 have a118:=udr q b.p10
 have a125:=ud8 q r.r0
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a204:=um5 q cut
 have a205:=unN q mn
 have a294:=udW q r.dn
 have a297:=ujr q hoff
 have a302:=udy q r.un
 have a305:=ufd q r.ha
 have a313:=ufe q r.sn
 have a317:=um6 q fee
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a331:=ud3 q b.p8
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a628:=uCKc q prices
 have a755:=uAxr q prices
 have a773:=uAx2 q prices
 have a830:=uAgJ q prices
 have a864:=uCL0 q prices
 constructor
 ·by_contra! bad
  exact done10 (z:=q) (boost77x241088 q spprices) (uej q band.cc) a294 (BF8013 q band) (atom11 q gate.crossFour73) a205 a350 (LF6069 q prices) a31 (by change (4*q.dt+(q.x27+(-1)*q.x8))≤0;dsimp only [q];linarith only [mv.ht]) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr≤0;dsimp only [q];linarith only [h]) (LF5251 q prices) a9 a10 a19 a115 a117 a125 a126 a133 a204 (ugDOld77 q mv.dn mv.tn bad) a302 a305 a313 a317 a320 a327 a337 a341 a348 a349 a628 a755 a864
 ·by_contra! bad
  exact done11 (z:=q) a19 a115 a118 a127 a130 a204 a205 (ugb q bad) a294 a302 a317 a320 a331 a337 a341 a349 a350 a755 a864
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done12 (z:=q) (ug9 q b.p12) (uiy q b.r0) a327 (uiN q b.p16) (ujf q b.p13) (BF9002 q geo.tr.1) (LF5253 q prices) (uAyz q prices) (uf5 q mv.tn) (LF6069 q prices) (LF6250 q prices) (BF9003 q geo.tr.2) (BF9022 q band) a8 a19 a31 a115 a118 a127 a130 a204 a205 a294 a297 a302 a317 a320 a331 a337 a341 a346 a349 a350 a755 a773 a830 a864 (uhm q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine2048:=band.fine2048 (by decide)
   have a17:=atom17 q failB
   have a27:=atom27 q fit.size
   have a31:=atom31 q fine2048
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a133:=ueE q r.r6
   have a204:=um5 q cut
   have a205:=unN q mn
   have a285:=uft q boost0
   have a294:=udW q r.dn
   have a295:=uiY q bound
   have a296:=uid q gm
   have a306:=ug3 q jn
   have a312:=uge q lm
   have a317:=um6 q fee
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a349:=ueh q b.n1
   have a773:=uAx2 q prices
   have a830:=uAgJ q prices
   have a911:=uAyz q prices
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   exact done13 (z:=q) (atom7 q bad7) (uen q r.r4) (uf5 q r.tn) (udt q b.n3) (atom4817 q failB) (ug9 q b.p12) (ueo q b.p11) (udy q r.un) (ufd q r.ha) (ufe q r.sn) (atom3 q bad4) (atom6 q bad6) (uCLn q prices) (ujf q b.p13) (uiN q b.p16) (by change ((-1)*q.ix+q.sl)≤0;dsimp only [q];linarith only [mv.si]) (uiE q gn) (LF5253 q prices) (uiy q b.r0) (BF8003 q geo.tr.1) (atom2 q bad3) a17 a27 a31 a115 a117 a118 a125 a133 a204 a205 a285 a294 a295 a296 a306 a312 a317 a320 a327 a331 a337 a341 a348 a349 a773 a830 a911
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a8:=atom8 q gate.cross15
   have a17:=atom17 q failB
   have a19:=atom19 q gate.short41b
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a204:=um5 q cut
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a299:=ulq q jt
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a305:=ufd q r.ha
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a317:=um6 q fee
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a726:=uCLO q prices
   have a830:=uAgJ q prices
   have a911:=uAyz q prices
   by_contra! bad
   exact done14 (z:=q) (atom10 q gate.crossFour68) (atom11 q gate.crossFour73) (atom31 q fine2048) (useAtom78x5043 q fit.low) (useAtom78x5003 q fit.range) a8 a17 a19 a115 a117 a125 a126 a133 a204 (ugM q bad) a285 a293 a294 a299 a302 a303 a305 a312 a313 a317 a320 a327 a337 a341 a348 a350 a726 a830 a911
theorem sta256 {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .a 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,pay78,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have shift:x 11+4≤x 1+x 13∨x 11+2≤2*x 12+2*x 13:=by
  rcases geo.degrees.shifted with e|e
  ·left
   unfold terminalSmall.ut8 at e
   linear_combination e
  ·right
   unfold terminalSmall.umR at e
   linear_combination e
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine256:=band.fine256 (by decide)
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a29:=atom29 q fine256
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a140:=uiz q b.r3
 have a160:=um2 q cut
 have a161:=upi q mn
 have a293:=uej q band.cc
 have a294:=udW q (le_refl 0)
 have a298:=uf5 q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a307:=ueb q band.cap
 have a317:=um6 q fee
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a330:=uiN q b.p16
 have a331:=ud3 q b.p8
 have a332:=ujf q b.p13
 have a333:=uhS q b.p13
 have a341:=ueC q b.p14
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a724:=uAxh q (by simpa only [q,shift76] using prices)
 have a794:=uCLk q (by simpa only [q,shift76] using prices)
 have a950:=uAzH q (by simpa only [q,shift76] using prices)
 have a981:=uwv q shift
 have a1013:=u2A q geo.tr.1
 have a1085:=uAeu q geo.tr.1
 have a1086:=uCFZ q band
 have a1087:=uAFE q band
 have a1088:=uAev q geo.tr.2
 constructor
 ·by_contra! bad
  exact uB0M (z:=q) a19 a115 a118 a127 a130 a160 (ugS q bad) a293 a294 a298 a302 a317 a320 a331 a341 a348 a350 a950
 ·by_contra! bad
  exact uB0N (z:=q) (atom18 q gate.short63) (LF6234 q (by simpa only [q,shift76] using prices)) a20 a29 a115 a118 a122 a127 a130 a134 a160 a161 (uf9 q bad) a293 a294 a298 a302 a317 a320 a327 a330 a331 a332 a333 a341 a348 a349 a724 a981 a1085 a1086 a1087 a1013 a1088
 ·by_contra! bad
  exact uB0O (z:=q) a13 (atom34 q bad) a115 a118 a127 a130 a160 a293 a294 a300 a302 a317 a320 a331 a341 a348 a350 a794 a950
 ·by_contra! bad
  exact uB0P (z:=q) (atom18 q gate.short63) a300 a341 (LF6234 q (by simpa only [q,shift76] using prices)) (boost77x241057 q (by simpa only [q,shift76] using prices)) (uAFG q band) a20 a29 a115 a118 a127 a130 a160 (ugA q bad) a293 a294 a298 a302 a307 a317 a320 a331 a348 a724 a950
 ·by_contra! bad
  exact uB0Q (z:=q) (boost77x241057 q (by simpa only [q,shift76] using prices)) (uAFG q band) a794 (atom11130 q gate.crossEven73x77) (atom140972 q gate.crossRear9) (atom12 q gate.cross3) a161 a341 (LF6234 q (by simpa only [q,shift76] using prices)) (uCFE q band) (atom11 q gate.crossFour73) a13 a29 a115 a118 a127 a130 a160 (ugL q bad) a293 a294 a298 a302 a307 a317 a320 a331 a348 a349 a724
 ·by_contra! bad
  exact uB0R (z:=q) a122 a134 a161 a298 a327 a330 a332 a333 a341 a350 (LF6234 q (by simpa only [q,shift76] using prices)) (atom140972 q gate.crossRear9) (boost77x241151 q (by simpa only [q,shift76] using spprices)) (uAFG q band) a981 a1013 (uAFE q band) a1088 (BF18176 q gate.crossEven75x77) (atom11130 q gate.crossEven73x77) a13 a29 a115 a118 a127 a130 a160 (ugK q bad) a293 a294 a300 a302 a307 a317 a320 a331 a348 a349 a724 a794
 ·by_contra! bad
  exact uB0S (z:=q) a29 a134 a327 a349 a724 (atom11130 q gate.crossEven73x77) (boost77x241151 q (by simpa only [q,shift76] using spprices)) a13 a115 a118 a127 a130 a160 (ugJ q bad) a293 a294 a300 a302 a317 a320 a331 a341 a348 a350 a794 a950
 ·by_contra! bad
  exact uB0T (z:=q) (atom18 q gate.short63) a300 a341 (boost77x241057 q (by simpa only [q,shift76] using prices)) (uAFG q band) (gridBand791129 q band) (bandU791414 q band) a20 a29 a115 a118 a127 a130 a160 (ugC q bad) a293 a294 a298 a302 a307 a317 a320 a331 a348 a724 a950
 ·by_contra! bad
  exact uB0U (z:=q) a13 a29 a127 a130 a134 a140 a160 a161 (ugE q bad) a294 a300 a302 a317 a320 a327 a333 a348 a349 a350 a724 a794
 ·by_contra! bad
  exact uBtD (z:=q) a19 a29 a115 a118 a127 a130 a134 a160 a161 (ugB q bad) a294 a298 a302 a317 a320 a327 a348 a349 a350 a724
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  exact uB0V (z:=q) (uqA q b.hz) (atom4822 q badx23) (atom4824 q bad75) (guard77x9640 q gate.nqFour76) (LF6234 q (by simpa only [q,shift76] using prices)) (ulDWide q b.n3 badx23) (atom9 q gate.crossPlus73) (LF5158 q (by simpa only [q,shift76] using spprices)) (atom18 q gate.short63) (useAtom78x5156 q bad75 b.n3) a20 a29 a115 a118 a127 a130 a160 a161 (uhRWide q b.n3 badx6) a293 a294 a298 a302 a317 a320 a331 a341 a348 a349 a724 a1086 a1087
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  exact uB0W (z:=q) a13 a29 a127 a130 a134 a140 a160 a161 (ugj q badL) a294 a300 a302 a317 a320 a327 a333 a348 a349 a350 a724 a794
theorem uCXs {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .a 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,pay78,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine256:=band.fine256 (by decide)
 have hoff:x 8-z-(2*dt+du)≤x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a11:=atom11 q gate.crossFour73
 have a19:=atom19 q gate.short41b
 have a29:=atom29 q fine256
 have a115:=udf q b.p15
 have a117:=ue8 q r.r3
 have a118:=udr q b.p10
 have a125:=ud8 q r.r0
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a160:=um2 q cut
 have a293:=uej q band.cc
 have a294:=udW q r.dn
 have a297:=ujr q hoff
 have a298:=uf5 q r.tn
 have a301:=ugu q r.ht
 have a302:=udy q r.un
 have a305:=ufd q r.ha
 have a307:=ueb q band.cap
 have a313:=ufe q r.sn
 have a317:=um6 q fee
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a331:=ud3 q b.p8
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a416:=give70 q prices
 have a724:=uAxh q prices
 have a814:=uAgE q prices
 have a959:=uAgu q prices
 have a973:=uAFG q band
 constructor
 ·by_contra! bad
  exact done15 (z:=q) (atom10 q gate.crossFour68) a19 (ugD147 q bad) (boost77x241319 q spprices) (boost77x241324 q spprices) (cash796621 q (pay78.1.2.2 rfl rfl)) (BF9065 q band) (BF9066 q band) (gridBand791126 q band) (bandU791414 q band) (shapeU791835 q band) (ugD78a q mv.dn mv.tn bad) (lift78x231603 q prices) (lift78x231604 q prices) (BF9062 q band) (guard77x9640 q gate.nqFour76) (LF6234 q prices) a341 a973 (atom11 q gate.crossFour73) a29 a115 a117 a125 a126 a133 a160 (ugDOld77 q mv.dn mv.tn bad) a293 a294 a301 a302 a305 a307 a313 a317 a320 a327 a348 a349 a350 a724
 ·by_contra! bad
  exact done16 (z:=q) a19 a29 a115 a118 a127 a130 a160 (ugb q bad) a293 a294 a298 a302 a307 a317 a320 a331 a349 a350 a724
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done17 (z:=q) (ug9 q b.p12) (ujf q b.p13) (uiN q b.p16) (LF6234 q prices) (uiy q b.r0) (upi q (by have hv:=band.mn;norm_num at hv;exact hv)) a327 (LF6247 q prices) (LF6255 q prices) (BF9002 q geo.tr.1) (BF9033 q band) (LF5254 q prices) a29 a115 a118 a127 a130 a160 a293 a294 a297 a298 a302 a307 a317 a320 a331 a337 a341 a346 a348 a349 a350 a416 a724 a814 a959 a973 (uhm q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a17:=atom17 q failB
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a160:=um2 q cut
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a295:=uiY q bound
   have a296:=uid q gm
   have a306:=ug3 q jn
   have a311:=umJ q ln
   have a312:=uge q lm
   have a317:=um6 q fee
   have a320:=udX q b.p9
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a349:=ueh q b.n1
   have a350:=udt q b.n3
   have a416:=give70 q prices
   have a618:=uCKX q prices
   have a702:=uCLD q prices
   have a814:=uAgE q prices
   have a959:=uAgu q prices
   have a973:=uAFG q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   exact done18 (z:=q) (atom180567 q failB) (atom180591 q failB) (boost77x241057 q prices) (boost77x241119 q spprices) (uCEi q band) (BF9062 q band) (gridBand791129 q band) (gridBand791138 q band) (lift20x230576 q prices) (atom4817 q failB) (BF9003 q geo.tr.2) (ueR q b.p17) (uAAn q geo.tr.2) (uAFE q band) (LF6247 q prices) (BF9002 q geo.tr.1) (ug9 q b.p12) (atom3 q bad4) (uAxh q prices) (ujf q b.p13) (uiN q b.p16) (LF5254 q prices) (ueE q r.r6) (upi q (by have v75:=band.mn;norm_num at v75;exact v75)) (udY q b.p16) (atom29 q fine256) (uf5 q r.tn) (LF5255 q prices) (uAzH q prices) (ujr q hoff) (udy q r.un) (ufd q r.ha) (ufe q r.sn) (ug5 q rfl) (by change ((-1)*q.ix+q.sl)≤0;dsimp only [q];linarith only [mv.si]) (urv q mv.roof.ldeg) (BF8003 q geo.tr.1) (atom2 q bad3) (atom6 q bad6) (atom7 q bad7) a17 a115 a117 a118 a125 a126 a160 a285 a293 a294 a295 a296 a306 a311 a312 a317 a320 a331 a337 a341 a348 a349 a350 a416 a618 a702 a814 a959 a973
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a17:=atom17 q failB
   have a19:=atom19 q gate.short41b
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a160:=um2 q cut
   have a161:=upi q mn
   have a285:=uft q boost0
   have a294:=udW q r.dn
   have a299:=ulq q jt
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a305:=ufd q r.ha
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a317:=um6 q fee
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a814:=uAgE q prices
   have a950:=uAzH q prices
   have a959:=uAgu q prices
   by_contra! bad
   exact done19 (z:=q) a17 a19 a115 a117 a125 a126 a133 a160 a161 (ugM q bad) a285 a294 a299 a302 a303 a305 a312 a313 a317 a320 a327 a337 a341 a348 a350 a814 a950 a959
theorem sta32 {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .a 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,pay78,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut32x73 rfl).2
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a18:=atom18 q gate.short63
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a136:=umC q cut
 have a137:=uon q mn
 have a139:=uoP q b.r1
 have a140:=uiz q b.r3
 have a149:=upJ q cutX
 have a293:=uej q band.cc
 have a294:=udW q (le_refl 0)
 have a298:=uf5 q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a307:=ueb q band.cap
 have a317:=um6 q fee
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a331:=ud3 q b.p8
 have a332:=ujf q b.p13
 have a333:=uhS q b.p13
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a352:=give3 q (by simpa only [q,shift76] using prices)
 have a382:=give36 q (by simpa only [q,shift76] using prices)
 have a480:=uCIw q (by simpa only [q,shift76] using prices) rfl
 have a494:=uCI7 q (by simpa only [q,shift76] using spprices) rfl
 have a534:=uCJY q (by simpa only [q,shift76] using prices)
 have a611:=uAw0 q (by simpa only [q,shift76] using prices)
 have a631:=uAfu q (by simpa only [q,shift76] using prices)
 have a789:=uAx8 q (by simpa only [q,shift76] using prices)
 have a941:=uAgs q (by simpa only [q,shift76] using prices)
 have a966:=uml q geo.tr.1
 have a1001:=uqG q geo.tr.1
 have a1089:=uATa q band
 have a1090:=u7N q band
 constructor
 ·by_contra! bad
  exact uB0X (z:=q) (LF6028 q (by simpa only [q,shift76] using prices)) a8 a19 a115 a118 a127 a130 a136 (ugS q bad) a293 a294 a300 a302 a307 a317 a320 a331 a337 a346 a350 a480 a631 a941
 ·by_contra! bad
  exact uB0Y (z:=q) (LF6262 q (by simpa only [q,shift76] using prices)) (LF6028 q (by simpa only [q,shift76] using prices)) a9 a18 a115 a118 a122 a127 a130 a134 a136 a139 (uf9 q bad) a293 a294 a298 a300 a302 a307 a317 a320 a327 a331 a332 a337 a341 a346 a348 a349 a352 a480 a941 a1089 a966
 ·by_contra! bad
  exact uB0Z (z:=q) (atom12 q gate.cross3) (LF6028 q (by simpa only [q,shift76] using prices)) a13 (atom34 q bad) a115 a118 a127 a130 a136 a293 a294 a300 a302 a307 a317 a320 a331 a346 a348 a350 a480 a631 a789
 ·by_contra! bad
  exact uB0a (z:=q) (uAfi q (by simpa only [q,shift76] using prices)) (uwt q band) a307 a341 a348 a352 a298 a631 (LF6028 q (by simpa only [q,shift76] using prices)) a11 (BF9014 q band) a9 a19 a20 a115 a118 a127 a130 a136 (ugA q bad) a293 a294 a300 a302 a317 a320 a331 a337 a346 a382 a480 a534 a941
 ·by_contra! bad
  exact uB0b (z:=q) a382 a789 (LF6262 q (by simpa only [q,shift76] using prices)) (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) (atom140972 q gate.crossRear9) a631 (LF6028 q (by simpa only [q,shift76] using prices)) (BF9027 q band) (atom12 q gate.cross3) a298 a341 a149 (uAfi q (by simpa only [q,shift76] using prices)) a1089 (atom11 q gate.crossFour73) a13 a115 a118 a127 a130 a136 (ugL q bad) a293 a294 a300 a302 a307 a317 a320 a331 a337 a348 a349 a534 a941
 ·by_contra! bad
  exact uB0c (z:=q) (atom12 q gate.cross3) a337 a941 (LF6028 q (by simpa only [q,shift76] using prices)) a13 a115 a118 a127 a130 a136 (ugK q bad) a293 a294 a300 a302 a307 a317 a320 a331 a346 a348 a480 a534 a631 a789
 ·by_contra! bad
  exact uB0d (z:=q) a298 a337 a349 (uAfi q (by simpa only [q,shift76] using prices)) a611 a941 (LF6262 q (by simpa only [q,shift76] using prices)) (atom11130 q gate.crossEven73x77) (uwt q band) (u4S q band) (BF9051 q band) (atom12 q gate.cross3) (LF6028 q (by simpa only [q,shift76] using prices)) a13 a115 a118 a127 a130 a136 (ugJ q bad) a293 a294 a300 a302 a307 a317 a320 a331 a346 a348 a350 a480 a631 a789
 ·by_contra! bad
  exact uB0e (z:=q) a611 (LF6028 q (by simpa only [q,shift76] using prices)) a9 (atom11 q gate.crossFour73) a19 a20 a115 a118 a127 a130 a136 (ugC q bad) a293 a294 a298 a300 a302 a307 a317 a320 a331 a337 a346 a348 a352 a382 a480 a534 a631 a941 a1090
 ·by_contra! bad
  exact uB0f (z:=q) a149 a307 a631 a941 (LF6028 q (by simpa only [q,shift76] using prices)) a13 a127 a130 a134 a136 a137 a140 (ugE q bad) a294 a300 a302 a317 a320 a327 a333 a346 a348 a349 a350 a480 a789
 ·by_contra! bad
  exact uBtE (z:=q) a139 a149 a298 a631 a941 (LF6028 q (by simpa only [q,shift76] using prices)) a10 a19 a127 a130 a134 a136 a137 a140 (ugB q bad) a294 a300 a302 a317 a320 a327 a333 a346 a348 a349 a350 a480
 ·by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  exact uB0g (z:=q) a18 (uAfi q (by simpa only [q,shift76] using prices)) (atom4822 q badx23) (atom4824 q bad75) (guard77x9642 q gate.cross22) (LF6262 q (by simpa only [q,shift76] using prices)) (LF6263 q (by simpa only [q,shift76] using prices)) a611 (LF6028 q (by simpa only [q,shift76] using prices)) (BF9027 q band) (BF9014 q band) (BF9026 q band) (useAtom78x5156 q bad75 b.n3) a137 a9 a20 a115 a118 a122 a127 a130 a134 a136 a139 a149 (ulDWide q b.n3 badx23) (uhRWide q b.n3 badx6) a293 a294 a298 a300 a302 a307 a317 a320 a327 a331 a332 a337 a341 a346 a348 a349 a352 a480 a494 a941 a1090 a1001
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  exact uB0h (z:=q) (rectPrice77 q band) a293 a298 a341 (guard77x9640 q gate.nqFour76) (atom140972 q gate.crossRear9) (BF9026 q band) (BF9061 q band) a337 a631 (LF6262 q (by simpa only [q,shift76] using prices)) (atom11130 q gate.crossEven73x77) (LF6028 q (by simpa only [q,shift76] using prices)) (BF9014 q band) a307 (atom12 q gate.cross3) a349 a350 (uAfi q (by simpa only [q,shift76] using prices)) a1089 a13 a127 a130 a134 a136 a137 a140 a149 (ugj q badL) a294 a300 a302 a317 a320 a327 a333 a346 a348 a480 a534 a611 a789 a941
theorem mova32 {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .a 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,pay78,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ex32:(x 15-2*x 19)<2048∨2048<(x 15-2*x 19)∨((x 18-x 19)/2)<0∨0<((x 18-x 19)/2)∨joint≤1800∨cr≤0:=by
  rcases lt_trichotomy (x 15-2*x 19) 2048 with h|h|h
  ·exact .inl h
  ·rcases lt_trichotomy ((x 18-x 19)/2) 0 with z0|z0|z0
   ·exact .inr (.inr (.inl z0))
   ·exact .inr (.inr (.inr (.inr (band.extra32x71 rfl h z0))))
   ·exact .inr (.inr (.inr (.inl z0)))
  ·exact .inr (.inl h)
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have hoff:x 8-z-(2*dt+du)≤x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a19:=atom19 q gate.short41b
 have a115:=udf q b.p15
 have a117:=ue8 q r.r3
 have a118:=udr q b.p10
 have a125:=ud8 q r.r0
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a136:=umC q cut
 have a284:=unh q r.bn
 have a293:=uej q band.cc
 have a294:=udW q r.dn
 have a297:=ujr q hoff
 have a298:=uf5 q r.tn
 have a301:=ugu q r.ht
 have a302:=udy q r.un
 have a305:=ufd q r.ha
 have a307:=ueb q band.cap
 have a313:=ufe q r.sn
 have a317:=um6 q fee
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a331:=ud3 q b.p8
 have a337:=ueI q band.xx
 have a341:=ueC q b.p14
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a352:=give3 q prices
 have a413:=give67 q prices
 have a481:=uAfi q prices
 have a611:=uAw0 q prices
 have a631:=uAfu q prices
 have a632:=uAw8 q prices
 have a789:=uAx8 q prices
 have a838:=uCLr q prices
 have a914:=uAgm q prices
 have a940:=uAzF q prices
 have a941:=uAgs q prices
 have a974:=uwt q band
 have a975:=u4R q ex32
 have a976:=u4S q band
 constructor
 ·by_contra! bad
  exact done20 (z:=q) a11 a337 a352 a941 a294 a341 (LF6028 q prices) a974 a10 a19 a115 a117 a125 a126 a133 a136 (ugDOld77 q mv.dn mv.tn bad) a293 a301 a302 a305 a307 a313 a317 a320 a327 a348 a349 a350 a481 a838
 ·by_contra! bad
  exact done21 (z:=q) a298 a341 (LF6028 q prices) a8 a19 a115 a118 a127 a130 (ugb q bad) a293 a294 a302 a307 a317 a320 a331 a337 a349 a350 a481 a611 a838 a941
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done22 (z:=q) (LF5256 q prices) (LF6262 q prices) (step77x32 q band) a8 a9 a10 (atom11 q gate.crossFour73) a19 a115 a118 a127 a130 a136 a284 a293 a294 a297 a298 a302 a307 a317 a320 a331 a337 a341 a346 a348 a349 a350 a352 a413 a481 a611 a631 a632 a789 a914 a940 a941 a974 a975 a976 (uhm q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a9:=atom9 q gate.crossPlus73
   have a17:=atom17 q failB
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a136:=umC q cut
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a295:=uiY q bound
   have a296:=uid q gm
   have a301:=ugu q r.ht
   have a303:=uiE q gn
   have a306:=ug3 q jn
   have a307:=ueb q band.cap
   have a312:=uge q lm
   have a317:=um6 q fee
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a413:=give67 q prices
   have a481:=uAfi q prices
   have a632:=uAw8 q prices
   have a914:=uAgm q prices
   have a940:=uAzF q prices
   have a941:=uAgs q prices
   have a974:=uwt q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   exact done23 (z:=q) (atom11 q gate.crossFour73) (ueR q b.p17) (atom180567 q failB) (contour77 q band) (uADr q r.r1) (ug9 q b.p12) (uk5 q r.r7) (ufd q r.ha) (ufe q r.sn) (twinPrice77 q band) (BF9002 q geo.tr.1) (atom1 q bad1) (umJ q ln) (atom4817 q failB) (atom4819 q bad9) (atom4821 q bad11) (LF6028 q prices) (guard77x9642 q gate.cross22) (BF9025 q band) (BF9061 q band) (BF9026 q band) (atom19 q gate.short41b) (LF5256 q prices) (BF8002 q band) (atom0 q bad5) (atom2 q bad3) (atom5 q bad0) a9 a17 a115 a117 a118 a125 a126 a133 a136 a285 a293 a294 a295 a296 a301 a303 a306 a307 a312 a317 a320 a327 a331 a337 a341 a348 a350 a413 a481 a632 a914 a940 a941 a974
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a8:=atom8 q gate.cross15
   have a17:=atom17 q failB
   have a115:=udf q b.p15
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a127:=ueo q b.p11
   have a130:=ueR q b.p17
   have a136:=umC q cut
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a301:=ugu q r.ht
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a306:=ug3 q jn
   have a307:=ueb q band.cap
   have a312:=uge q lm
   have a317:=um6 q fee
   have a320:=udX q b.p9
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a348:=udh q b.n0
   have a352:=give3 q prices
   have a481:=uAfi q prices
   have a631:=uAfu q prices
   have a914:=uAgm q prices
   by_contra! bad
   exact done24 (z:=q) (ue8 q r.r3) (uAzF q prices) (atom11 q gate.crossFour73) (uen q r.r4) (ueE q r.r6) (udY q b.p16) (uCJY q prices) (useAtom78x5003 q fit.range) a8 a17 a115 a118 a125 a127 a130 a136 (ugM q bad) a285 a293 a294 a301 a302 a303 a306 a307 a312 a317 a320 a331 a337 a348 a352 a481 a631 a914
end ProximityPrize.SubmissionBinaryLower.ucl
