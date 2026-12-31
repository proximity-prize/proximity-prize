import ProximityPrize.SubmissionBinaryLower.PriceLift85y7
import ProximityPrize.SubmissionBinaryLower.PriceLift85y10
import ProximityPrize.SubmissionBinaryLower.PriceLift85y11
import ProximityPrize.SubmissionBinaryLower.PriceLift85y9
import ProximityPrize.SubmissionBinaryLower.PriceLift85y1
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
private theorem useAtom78x5237 (q:Site74) (h:2*q.x1+4*(q.x4+q.x5)<3*q.x27+32500) : F5237 q:=by
 change ((-32500)+(2*q.x1+((-3)*q.x27+(4*q.x4+4*q.x5))))<0
 linarith only[h]
private theorem shift76 (d:Line53) (g:ℤ): d.total g 0 0 = d.total g 0 (2*0+0):=by norm_num
theorem sta512 {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .a 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,pay78,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a18:=atom18 q gate.short63
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a140:=uiz q b.r3
 have a174:=um3 q cut
 have a175:=un3 q mn
 have a293:=uej q band.cc
 have a294:=udW q (le_refl 0)
 have a298:=uf5 q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a317:=um6 q fee
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a331:=ud3 q b.p8
 have a333:=uhS q b.p13
 have a341:=ueC q b.p14
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a402:=give56 q (by simpa only [q,shift76] using prices)
 have a538:=uAwl q (by simpa only [q,shift76] using prices)
 have a539:=uAwm q (by simpa only [q,shift76] using prices)
 have a795:=uCLl q (by simpa only [q,shift76] using prices)
 have a942:=uAT9 q (by simpa only [q,shift76] using prices)
 have a1091:=uCFa q band
 constructor
 ·by_contra! bad
  exact uB0i (z:=q) a19 a115 a118 a127 a130 a174 a175 (ugS q bad) a294 a298 a302 a317 a320 a331 a341 a348 a350 a402 a942
 ·by_contra! bad
  exact uB0j (z:=q) (BF9046 q band) a18 a298 (LF5159 q (by simpa only [q,shift76] using prices)) a293 a20 a115 a118 a127 a130 a174 a175 (uf9 q bad) a294 a300 a302 a317 a320 a331 a341 a348 a349 a402 a538 a539 a942 a1091
 ·by_contra! bad
  exact uB0k (z:=q) a13 (atom34 q bad) a115 a118 a127 a130 a174 a293 a294 a300 a302 a317 a320 a331 a341 a348 a350 a402 a795 a942
 ·by_contra! bad
  exact uB0l (z:=q) a293 (uATb q band) a349 (LF5159 q (by simpa only [q,shift76] using prices)) a18 a115 a118 a127 a130 a174 a175 (ugA q bad) a294 a298 a302 a317 a320 a331 a341 a348 a402 a538 a942
 ·by_contra! bad
  exact uB0m (z:=q) (atom11130 q gate.crossEven73x77) (atom140972 q gate.crossRear9) a293 (uCFL q band) (atom12 q gate.cross3) a298 a349 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr≤0;dsimp only [q];linarith only [h]) (LF5159 q (by simpa only [q,shift76] using prices)) (atom11 q gate.crossFour73) a13 a115 a118 a127 a130 a174 a175 (ugL q bad) a294 a300 a302 a317 a320 a331 a341 a348 a402 a538 a942
 ·by_contra! bad
  exact uB0n (z:=q) a298 a350 (boost77x241058 q (by simpa only [q,shift76] using prices)) (boost77x241154 q (by simpa only [q,shift76] using spprices)) (uATb q band) (BF18176 q gate.crossEven75x77) (atom11130 q gate.crossEven73x77) a349 (LF5159 q (by simpa only [q,shift76] using prices)) a13 a115 a118 a127 a130 a174 (ugK q bad) a293 a294 a300 a302 a317 a320 a331 a341 a348 a402 a539 a795 a942
 ·by_contra! bad
  exact uB0o (z:=q) a293 (ueb q band.cap) (atom11130 q gate.crossEven73x77) (boost77x241058 q (by simpa only [q,shift76] using prices)) a13 a115 a118 a127 a130 a174 a175 (ugJ q bad) a294 a300 a302 a317 a320 a331 a341 a348 a350 a402 a795 a942
 ·by_contra! bad
  exact uB0p (z:=q) a349 (LF5159 q (by simpa only [q,shift76] using prices)) a18 a115 a118 a127 a130 a174 a175 (ugC q bad) a294 a298 a302 a317 a320 a331 a341 a348 a402 a538 a942
 ·by_contra! bad
  exact uB0q (z:=q) a13 a127 a130 a134 a140 a174 a175 (ugE q bad) a294 a300 a302 a317 a320 a327 a333 a348 a349 a350 a402 a795 a942
 ·by_contra! bad
  exact uBtF (z:=q) a298 (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.he.1 | done)⟩;norm_num [Line53.total] at h;change (-1)*q.joint≤0;dsimp only [q];linarith only [h]) a19 a115 a118 a127 a130 a134 a174 a175 (ugB q bad) a294 a302 a317 a320 a327 a348 a349 a350 a402 a539 a942
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  exact uB0r (z:=q) a293 (uqA q b.hz) a402 (atom4822 q badx23) (atom4824 q bad75) (guard77x9640 q gate.nqFour76) a18 a298 a341 a942 (by change ((-1048576)+(1024*q.joint+((-1)*q.x18+q.x19)))≤0;dsimp only [q];linarith only [band.fine512 (by decide)]) (by change (q.joint+((-1)*q.x15+2*q.x19))≤0;dsimp only [q];linarith only [band.cap]) (LF5160 q (by simpa only [q,shift76] using spprices)) (useAtom78x5156 q bad75 b.n3) a20 a115 a118 a127 a130 a174 a175 (uhRWide q b.n3 badx6) a294 a300 a302 a317 a320 a331 a348 a349 a538 a539
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  exact uB0s (z:=q) a13 a127 a130 a134 a140 a174 a175 (ugj q badL) a294 a300 a302 a317 a320 a327 a333 a348 a349 a350 a402 a795 a942
theorem uCXt {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .a 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,pay78,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have hoff:x 8-z-(2*dt+du)≤x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a11:=atom11 q gate.crossFour73
 have a19:=atom19 q gate.short41b
 have a30:=atom30 q fine512
 have a115:=udf q b.p15
 have a117:=ue8 q r.r3
 have a118:=udr q b.p10
 have a125:=ud8 q r.r0
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a174:=um3 q cut
 have a175:=un3 q mn
 have a293:=uej q band.cc
 have a294:=udW q r.dn
 have a297:=ujr q hoff
 have a298:=uf5 q r.tn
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
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a402:=give56 q prices
 have a538:=uAwl q prices
 have a539:=uAwm q prices
 have a893:=uAgc q prices
 have a919:=uAy4 q prices
 have a942:=uAT9 q prices
 have a977:=uATb q band
 have a978:=uAvj q
 constructor
 ·by_contra! bad
  exact done25 (z:=q) (atom10 q gate.crossFour68) a19 (ugD147 q bad) (BF8051 q band) (ugD78a q mv.dn mv.tn bad) (guard77x9640 q gate.nqFour76) (LF5159 q prices) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.he.1 | done)⟩;norm_num [Line53.total] at h;change (-1)*q.joint≤0;dsimp only [q];linarith only [h]) a293 a977 (atom11 q gate.crossFour73) a115 a117 a125 a126 a133 a174 a175 (ugDOld77 q mv.dn mv.tn bad) a294 a301 a302 a305 a313 a317 a320 a327 a341 a348 a349 a350 a402 a942
 ·by_contra! bad
  exact done26 (z:=q) a19 a115 a118 a127 a130 a174 a175 (ugb q bad) a294 a298 a302 a317 a320 a331 a341 a349 a350 a402 a942
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done27 (z:=q) (lift78x231803 q prices) a19 (ug9 q b.p12) (LF6106 q prices) (ujf q b.p13) (uiN q b.p16) (LF6108 q prices) (BF9002 q geo.tr.1) (BF9041 q band) a348 (LF5257 q prices) (LF5159 q prices) (LF5258 q prices) (uiy q b.r0) (uiY q bound) a327 a30 a115 a118 a127 a130 a174 a175 a293 a294 a297 a298 a302 a317 a320 a331 a337 a341 a346 a349 a350 a402 a538 a539 a893 a919 a942 a977 a978 (uhm q ⟨ht,bad⟩)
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
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a174:=um3 q cut
   have a175:=un3 q mn
   have a275:=ury q ri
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
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a460:=uAwU q prices
   have a893:=uAgc q prices
   have a919:=uAy4 q prices
   have a942:=uAT9 q prices
   have a977:=uATb q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   exact done28 (z:=q) (uf5 q r.tn) (atom180567 q failB) (atom180591 q failB) (uCFI q band) (lift78x231802 q prices) (lift78x231803 q prices) (ueR q b.p17) (BF9003 q geo.tr.2) (atom4817 q failB) (LF6106 q prices) (LF6107 q prices) (LF6108 q prices) (BF9002 q geo.tr.1) (BF9041 q band) (udr q b.p10) (ug9 q b.p12) (ueh q b.n1) (ujf q b.p13) (uiN q b.p16) (LF5257 q prices) (ufd q r.ha) (ufe q r.sn) (atom3 q bad4) (uiE q gn) (LF5258 q prices) (LF5159 q prices) (BF8003 q geo.tr.1) (atom2 q bad3) (atom6 q bad6) (atom7 q bad7) a17 a30 a115 a117 a125 a126 a133 a174 a175 a275 a285 a293 a294 a295 a296 a306 a311 a312 a317 a320 a327 a331 a337 a341 a348 a350 a460 a893 a919 a942 a977
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have a17:=atom17 q failB
   have a20:=atom20 q gate.wr72
   have a30:=atom30 q fine512
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a174:=um3 q cut
   have a285:=uft q boost0
   have a294:=udW q r.dn
   have a298:=uf5 q r.tn
   have a299:=ulq q jt
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a307:=ueb q band.cap
   have a312:=uge q lm
   have a317:=um6 q fee
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a337:=ueI q band.xx
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a460:=uAwU q prices
   have a893:=uAgc q prices
   have a942:=uAT9 q prices
   by_contra! bad
   exact done29 (z:=q) (un3 q (by have v75:=band.mn;norm_num at v75;exact v75)) (atom19 q gate.short41b) (ufd q r.ha) (ufe q r.sn) (udt q b.n3) (useAtom78x5003 q fit.range) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.he.1 | done)⟩;norm_num [Line53.total] at h;change (-1)*q.joint≤0;dsimp only [q];linarith only [h]) a17 a20 a30 a115 a117 a125 a126 a133 a174 (ugM q bad) a285 a294 a298 a299 a302 a303 a307 a312 a317 a320 a327 a337 a341 a348 a460 a893 a942
theorem sta64 {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .a 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,pay78,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut64x73 rfl).2
 have triple:=band.triple64x73 rfl
 have a9:=atom9 q gate.crossPlus73
 have a11:=atom11 q gate.crossFour73
 have a12:=atom12 q gate.cross3
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a65:=atom65 q triple
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a140:=uiz q b.r3
 have a143:=ume q cut
 have a144:=uph q mn
 have a159:=usm q cutX
 have a264:=u1h q b.cor
 have a293:=uej q band.cc
 have a294:=udW q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a307:=ueb q band.cap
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
 have a373:=give24 q (by simpa only [q,shift76] using prices)
 have a453:=uCIi q (by simpa only [q,shift76] using prices)
 have a573:=uCJ0 q (by simpa only [q,shift76] using prices) rfl
 have a625:=uAw5 q (by simpa only [q,shift76] using prices)
 have a752:=uAxp q (by simpa only [q,shift76] using prices)
 have a800:=uAyE q (by simpa only [q,shift76] using prices)
 constructor
 ·by_contra! bad
  exact uB0t (z:=q) a19 a65 a115 a118 a127 a130 a143 (ugS q bad) a293 a294 a300 a302 a307 a317 a320 a331 a348 a350 a373
 ·by_contra! bad
  exact uB0u (z:=q) a9 a65 a115 a118 a127 a130 a143 (uf9 q bad) a293 a294 a300 a302 a307 a317 a320 a331 a337 a348 a453 a625 a752
 ·by_contra! bad
  exact uB0v (z:=q) a134 a307 a327 a337 a341 a349 (LF6140 q (by simpa only [q,shift76] using prices)) (lift20x248336 q (by simpa only [q,shift76] using prices)) a65 (LF6027 q (by simpa only [q,shift76] using prices)) (atom11130 q gate.crossEven73x77) a12 a13 (atom34 q bad) a115 a118 a127 a130 a143 a293 a294 a300 a302 a317 a320 a331 a348 a350 a752 a800
 ·by_contra! bad
  exact uB0w (z:=q) (BF8022 q band) (stairPrice77 q band) a19 a341 a350 a752 (fourGrid78 q band) (guard77x9642 q gate.cross22) (uqA q b.hz) (guard77x9640 q gate.nqFour76) a9 a20 a65 a115 a118 a127 a130 a143 (ugA q bad) a293 a294 a300 a302 a307 a317 a320 a331 a348 a373 a625
 ·by_contra! bad
  exact uB0x (z:=q) (LF6140 q (by simpa only [q,shift76] using prices)) a144 (LF6027 q (by simpa only [q,shift76] using prices)) (BF9015 q band) (BF9016 q band) (BF9008 q band) a12 a293 a65 a373 (atom11 q gate.crossFour73) a13 a115 a118 a127 a130 a143 a159 (ugL q bad) a294 a300 a302 a307 a317 a320 a331 a337 a341 a348 a453 a752
 ·by_contra! bad
  exact uB0y (z:=q) (uf5 q (le_refl 0)) a349 (lift20x248336 q (by simpa only [q,shift76] using prices)) a337 (LF6140 q (by simpa only [q,shift76] using prices)) (back77x140397 q (by simpa only [q,mul_zero,add_zero] using prices)) (rate78i8x149370 q (by simpa only [q,mul_zero,add_zero] using spprices)) (atom11130 q gate.crossEven73x77) a134 a327 a65 (LF6027 q (by simpa only [q,shift76] using prices)) a350 a373 (BF9017 q gate.crossEven75) a12 a13 a115 a118 a127 a130 a143 (ugK q bad) a293 a294 a300 a302 a317 a320 a331 a341 a348 a752 a800
 ·by_contra! bad
  exact uB0z (z:=q) a134 (uf5 q (le_refl 0)) a327 a337 a453 (lift20x248336 q (by simpa only [q,mul_zero,add_zero] using prices)) (atom11130 q gate.crossEven73x77) a65 (LF6027 q (by simpa only [q,shift76] using prices)) a12 a115 a118 a127 a130 a143 (ugJ q bad) a293 a294 a300 a302 a307 a317 a320 a331 a348 a350 a373 a752 a800
 ·by_contra! bad
  exact uB00 (z:=q) a337 a341 (back77x140397 q (by simpa only [q,mul_zero,add_zero] using prices)) (boost77x241155 q (by simpa only [q,shift76] using spprices)) (boost77x241156 q (by simpa only [q,shift76] using spprices)) (BF9005 q band) (quadPrice76 q band) (stairPrice77 q band) (octPrice77 q band) (gridBand791102 q band) a19 a350 a752 (BF9015 q band) (BF9016 q band) a9 a20 a65 a115 a118 a127 a130 a143 (ugC q bad) a293 a294 a300 a302 a307 a317 a320 a331 a348 a373 a625
 ·by_contra! bad
  exact uB01 (z:=q) a13 a127 a130 a134 a140 a143 a144 a264 (ugE q bad) a294 a300 a302 a317 a320 a327 a333 a348 a349 a752 a800
 ·by_contra! bad
  exact uBtH (z:=q) a373 (guard77x9642 q gate.cross22) (back77x140397 q (by simpa only [q,shift76] using prices)) a140 a333 (uqA q b.hz) (uCJ1 q (by simpa only [q,shift76] using prices)) (LF6027 q (by simpa only [q,shift76] using prices)) a293 a337 (atom10 q gate.crossFour68) (BF9019 q band) a19 a65 a115 a118 a127 a130 a134 a143 a144 a159 (ugB q bad) a294 a300 a302 a317 a320 a327 a348 a350 a453 a752
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  exact uB02 (z:=q) (atom4822 q badx23) (guard77x9642 q gate.cross22) a19 a752 (uiN q b.p16) (LF6139 q (by simpa only [q,shift76] using prices)) (LF6140 q (by simpa only [q,shift76] using prices)) a143 a144 a159 (uf5 q le_rfl) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9005 q band) (ulDWide q b.n3 badx23) a341 a349 (uCJ1 q (by simpa only [q,shift76] using prices)) (LF5161 q (by simpa only [q,shift76] using spprices)) a9 a20 a65 a115 a118 a127 a130 (uhRWide q b.n3 badx6) a293 a294 a300 a302 a317 a320 a331 a337 a346 a348 a373 a453 a573 a625
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  exact uB03 (z:=q) a115 a118 (boost77x241155 q (by simpa only [q,shift76] using spprices)) (boost77x241156 q (by simpa only [q,shift76] using spprices)) (quadPrice76 q band) (fourGrid78 q band) (back77x140397 q (by simpa only [q,mul_zero,add_zero] using prices)) (atom140972 q gate.crossRear9) (guard77x9640 q gate.nqFour76) (lift78x181577 q (by simpa only [q,mul_zero,add_zero] using prices)) (umf q badR) (LF6140 q (by simpa only [q,shift76] using prices)) (atom11130 q gate.crossEven73x77) a12 a349 (LF6027 q (by simpa only [q,shift76] using prices)) a293 a337 a373 (BF9019 q band) a13 a65 a127 a130 a134 a140 a143 a144 a159 (ugj q badL) a294 a300 a302 a317 a320 a327 a333 a348 a350 a453 a752 a800
theorem mova64 {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .a 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,pay78,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have triple:=band.triple64x73 rfl
 have a8:=atom8 q gate.cross15
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a35:=atom35 q fit.volume
 have a65:=atom65 q triple
 have a115:=udf q b.p15
 have a117:=ue8 q r.r3
 have a118:=udr q b.p10
 have a125:=ud8 q r.r0
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a143:=ume q cut
 have a293:=uej q band.cc
 have a294:=udW q r.dn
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
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a574:=uCJ1 q prices
 have a625:=uAw5 q prices
 have a647:=uCKi q prices
 have a752:=uAxp q prices
 have a800:=uAyE q prices
 have a829:=uAyU q prices
 have a917:=uAy3 q prices
 have a953:=uAzI q prices
 constructor
 ·by_contra! bad
  exact done30 (z:=q) (atom9 q gate.crossPlus73) (back77x140397 q prices) (BF8024 q band) (quadPrice76 q band) (stairPrice77 q band) (ugD78a q mv.dn mv.tn bad) (lift78x231605 q prices) (LF6139 q prices) (LF6140 q prices) (guard77x9640 q gate.nqFour76) (useAtom78x5003 q fit.range) (LF6032 q prices) (LF6027 q prices) (atom19 q gate.short41b) a294 a331 (ueC q b.p14) a350 a752 (useAtom78x5043 q fit.low) (LF5259 q prices) a8 (BF8022 q band) (BF8030 q band) a10 (atom11 q gate.crossFour73) a35 a65 a115 a117 a125 a126 a133 a143 (ugDOld77 q mv.dn mv.tn bad) a293 a301 a302 a305 a313 a317 a320 a327 a337 a348 a349 a574 a647
 ·by_contra! bad
  exact done31 (z:=q) a307 (lift78x181577 q prices) (lift78x231605 q prices) (LF6140 q prices) (guard77x9642 q gate.cross22) (payJX501558 q prices) a301 (ueC q b.p14) (BF9005 q band) (guard77x9640 q gate.nqFour76) (atom19 q gate.short41b) (LF6139 q prices) (uCFM q band) (BF8018 q band) (BF8021 q band) (BF8022 q band) (stairPrice77 q band) a8 a65 a115 a118 a127 a130 a143 (ugb q bad) a293 a294 a302 a317 a320 a331 a337 a349 a350 a625 a647 a752 a800
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done32 (z:=q) (uf5 q r.tn) (lift78x181577 q prices) (quadPrice76 q band) (ueC q b.p14) (LF6033 q prices) (ug9 q b.p12) (uoP q b.r1) a327 (LF6032 q prices) (LF6035 q prices) (uwd q b.r2) (uiy q b.r0) (by change (384+((-3)*q.x15+(6*q.x19+4*q.xr)))≤0;dsimp only [q];linarith only [(band.cut64x73 rfl).2]) (uiN q b.p16) (by have mn75:=band.mn;norm_num at mn75;change (128+((-1)*q.x15+2*q.x18))≤0;dsimp only [q];linarith only [mn75]) (ujf q b.p13) (uhS q b.p13) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9015 q band) (BF9016 q band) (BF9008 q band) (BF9021 q band) (BF9004 q band) a625 (uCIi q prices) a65 a115 a118 a127 a130 a143 a293 a294 a302 a307 a317 a320 a331 a337 a348 a349 a350 a574 a647 a752 a800 a829 a917 a953 (utf q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have triple:=band.triple64x73 rfl
   have a17:=atom17 q failB
   have a65:=atom65 q triple
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a143:=ume q cut
   have a275:=ury q ri
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a295:=uiY q bound
   have a296:=uid q gm
   have a306:=ug3 q jn
   have a312:=uge q lm
   have a317:=um6 q fee
   have a320:=udX q b.p9
   have a331:=ud3 q b.p8
   have a337:=ueI q band.xx
   have a348:=udh q b.n0
   have a349:=ueh q b.n1
   have a350:=udt q b.n3
   have a917:=uAy3 q prices
   have a953:=uAzI q prices
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   exact done33 (z:=q) (atom180567 q failB) (atom180591 q failB) (lift78x181577 q prices) (lift78x231605 q prices) (boost77x241043 q prices) (atom792416 q failB) (stairPrice77 q band) (fourGrid78 q band) (ueb q band.cap) (quadPrice76 q band) (BF9005 q band) (BF9003 q geo.tr.2) (BF8020 q mv.roof.sh) (uk5 q r.r7) (uf5 q r.tn) (uCIi q prices) (LF6140 q prices) (LF6032 q prices) (LF6027 q prices) (LF6033 q prices) (uhS q b.p13) (LF6034 q prices) (ueR q b.p17) (LF6035 q prices) (atom4817 q failB) (atom4818 q bad8) (uAyU q prices) (ueC q b.p14) (uiE q gn) (atom4819 q bad9) (atom0 q bad5) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9016 q band) (BF9008 q band) (BF9021 q band) (BF9004 q band) (BF9019 q band) (udr q b.p10) (ueE q r.r6) (udY q b.p16) (atom6 q bad6) (LF5260 q prices) (ug9 q b.p12) (ujf q b.p13) (uiN q b.p16) (umJ q ln) (LF5261 q prices) (ufd q r.ha) (ufe q r.sn) (by have mn75:=band.mn;norm_num at mn75;change (128+((-1)*q.x15+2*q.x18))≤0;dsimp only [q];linarith only [mn75]) (by change (384+((-3)*q.x15+(6*q.x19+4*q.xr)))≤0;dsimp only [q];linarith only [(band.cut64x73 rfl).2]) (BF8003 q geo.tr.1) (BF8023 q band) (atom2 q bad3) (atom7 q bad7) a17 a65 a115 a117 a125 a126 a143 a275 a285 a293 a294 a295 a296 a306 a312 a317 a320 a331 a337 a348 a349 a350 a917 a953
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have triple:=band.triple64x73 rfl
   have a8:=atom8 q gate.cross15
   have a17:=atom17 q failB
   have a35:=atom35 q fit.volume
   have a43:=atom43 q fit.area
   have a65:=atom65 q triple
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a143:=ume q cut
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a299:=ulq q jt
   have a301:=ugu q r.ht
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a305:=ufd q r.ha
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a317:=um6 q fee
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a829:=uAyU q prices
   by_contra! bad
   exact done34 (z:=q) a8 a17 a35 a43 a65 a115 a117 a125 a126 a133 a143 (ugM q bad) a285 a293 a294 a299 a301 a302 a303 a305 a312 a313 a317 a320 a327 a348 a350 a829
theorem uDfO {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:upy x) (le:uo1 x)
 (aux:T60.uAYk 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) z (x 15) (x 16) (x 17) (x 19)) (w:upH .even 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
 obtain ⟨joint,cr,band,⟨flat,bill⟩,prices⟩:=aux.2.2 (by decide)
 let xr:ℚ:=0
 let sr:ℚ:=0
 have fee:Fee53 .even ((x 18-x 19)/2) (x 15-2*x 19) 0 sr:=rfl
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
 have fine512:=band.fine512 (by decide)
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a12:=atom12 q gate.cross3
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a30:=atom30 q fine512
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a139:=uoP q b.r1
 have a140:=uiz q b.r3
 have a189:=um4 q cut
 have a190:=unM q mn
 have a272:=uAZo q le
 have a293:=uej q band.cc
 have a294:=udW q (le_refl 0)
 have a298:=uf5 q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a333:=uhS q b.p13
 have a341:=ueC q b.p14
 have a345:=uuE q rfl
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a350:=udt q b.n3
 have a378:=give29 q (by simpa only [q,shift76] using prices)
 have a406:=give60 q (by simpa only [q,shift76] using prices)
 have a422:=give76 q (by simpa only [q,shift76] using prices)
 have a495:=uCI8 q (by simpa only [q,shift76] using prices) rfl (by norm_num [q])
 have a521:=uCJQ q (by simpa only [q,shift76] using prices) rfl
 have a530:=uCJU q (by simpa only [q,shift76] using prices) rfl
 have a603:=uAwv q (by simpa only [q,shift76] using prices)
 have a840:=uAyZ q (by simpa only [q,shift76] using prices)
 have a900:=uAyu q (by simpa only [q,shift76] using prices)
 have a958:=uAzL q (by simpa only [q,shift76] using prices)
 have a981:=uwv q shift
 have a986:=u4T q geo.tr.1
 have a991:=uyj q geo.tr.1
 have a1092:=uCFb q band
 constructor
 ·by_contra! bad
  exact uB04 (z:=q) a840 a8 a10 a30 a127 a130 a134 a140 a189 (ugS q bad) a293 a294 a300 a302 a320 a327 a333 a346 a350 a378 a422 a521
 ·by_contra! bad
  exact uB05 (z:=q) (LF6068 q (by simpa only [q,shift76] using prices)) (LF6269 q (by simpa only [q,shift76] using prices)) a298 a348 (ueh q b.n1) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨rfl,rfl,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩⟩;norm_num [Line53.total] at h;change (-1)*q.cr≤0;dsimp only [q];linarith only [h]) (LF5162 q (by simpa only [q,shift76] using prices)) (LF5163 q (by simpa only [q,shift76] using prices)) a9 a30 a127 a130 a134 a140 a189 a190 (uf9 q bad) a294 a300 a302 a320 a327 a333 a341 a346 a406 a422 a521 a530
 ·by_contra! bad
  exact uB06 (z:=q) (lift78x181584 q (by simpa only [q,shift76] using prices)) (uCFt q band) a118 a293 (atom11130 q gate.crossEven73x77) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (ueh q b.n1) (LF6068 q (by simpa only [q,shift76] using prices)) a1092 a13 a348 a840 (LF5165 q (by simpa only [q,shift76] using prices)) a12 a30 (atom34 q bad) a127 a130 a134 a139 a140 a189 a190 a294 a300 a302 a327 a333 a341 a350 a422 a603 a900
 ·by_contra! bad
  exact uB07 (z:=q) a293 (LF6068 q (by simpa only [q,shift76] using prices)) (LF6269 q (by simpa only [q,shift76] using prices)) (uCFt q band) a30 a378 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨rfl,rfl,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩⟩;norm_num [Line53.total] at h;change (-1)*q.cr≤0;dsimp only [q];linarith only [h]) (LF5162 q (by simpa only [q,shift76] using prices)) (LF5164 q (by simpa only [q,shift76] using prices)) a9 a20 a127 a130 a134 a140 a189 a190 (ugA q bad) a294 a300 a302 a320 a327 a333 a341 a346 a348 a422 a521 a900
 ·by_contra! bad
  exact uB08 (z:=q) a293 (uCFt q band) (half77 q band) (LF6136 q (by simpa only [q,shift76] using prices)) (atom140972 q gate.crossRear9) (LF6068 q (by simpa only [q,shift76] using prices)) a12 a13 a30 a320 a603 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨rfl,rfl,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩⟩;norm_num [Line53.total] at h;change (-1)*q.cr≤0;dsimp only [q];linarith only [h]) (LF5162 q (by simpa only [q,shift76] using prices)) (LF5165 q (by simpa only [q,shift76] using prices)) a9 (atom11 q gate.crossFour73) a127 a130 a134 a139 a140 a189 a190 (ugL q bad) a294 a300 a302 a327 a333 a341 a345 a348 a422 a495 a900
 ·by_contra! bad
  exact uB09 (z:=q) a115 a118 a122 (uwd q b.r2) (u3r q ri) a293 a320 (ujf q b.p13) a900 (LF6136 q (by simpa only [q,shift76] using prices)) (LF6270 q (by simpa only [q,shift76] using prices)) (atom140972 q gate.crossRear9) (lift78x181584 q (by simpa only [q,shift76] using prices)) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (half77 q band) (by cases flat with | false => right;exact (by have e:=bill ⟨-32800000,-100400000,400000,50000000,-400000,-400000,600000000,100000000,-49600000,49600000,49600000,-99200000⟩ ⟨(by intro hh;decide),Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))⟩;norm_num [T60.EvenLine74.total] at e;change (131072248+((-3000)*q.cr+((-500)*q.joint+((-1)*q.x10+((-2)*q.x14+((-496)*q.x15+((-248)*q.x16+((-374)*q.x17+(249*q.x18+(121*q.x19+((-248)*q.x27+((-500)*q.x4+((-336)*q.x5+(502*q.x6+248*q.x8))))))))))))))≤0;dsimp only [q];linarith only [e]) | true => left;exact (by have e:=bill ⟨-100000000,-100000000,25000000,25000000,0,-25000000,600000000,0,0,0,-50000000,0⟩ ⟨(by intro hh;cases hh),Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))⟩;norm_num [T60.EvenLine74.total] at e;change (1048576+((-48)*q.cr+((-1)*q.x10+((-2)*q.x14+((-2)*q.x15+((-2)*q.x17+(1*q.x18+(1*q.x19+(4*q.x27+((-8)*q.x4+8*q.x6))))))))))≤0;dsimp only [q];linarith only [e])) a840 (atom11130 q gate.crossEven73x77) (LF6068 q (by simpa only [q,shift76] using prices)) (ueh q b.n1) (LF5162 q (by simpa only [q,shift76] using prices)) (LF5165 q (by simpa only [q,shift76] using prices)) a1092 a12 a13 a30 a127 a130 a134 a139 a140 a189 a190 (ugK q bad) a294 a300 a302 a327 a333 a341 a348 a350 a603
 ·by_contra! bad
  exact uB1A (z:=q) a840 (LF5162 q (by simpa only [q,shift76] using prices)) (uCFt q band) (half77 q band) (lift78x181584 q (by simpa only [q,mul_zero,add_zero] using prices)) (atom11130 q gate.crossEven73x77) (boost77x151043 q (by simpa only [q,mul_zero,add_zero] using prices)) (LF6068 q (by simpa only [q,shift76] using prices)) a139 a293 a348 (LF5165 q (by simpa only [q,shift76] using prices)) a12 a30 a127 a130 a134 a140 a189 a190 (ugJ q bad) a294 a300 a302 a320 a327 a333 a341 a350 a422 a603 a900
 ·by_contra! bad
  exact uB1B (z:=q) a11 a190 a341 (LF6068 q (by simpa only [q,shift76] using prices)) (by have e:=bill ⟨-100000000,-175000000,50000000,37500000,-87500000,-50000000,12500000,175000000,0,0,0,37500000⟩ (by exact ⟨by intro h;decide,Or.inl rfl⟩);norm_num [T60.EvenLine74.total] at e;change (4194304+((-2)*q.cr+((-28)*q.joint+((-4)*q.x10+((-8)*q.x14+(8*q.x15+((-6)*q.x17+(4*q.x18+((-26)*q.x19+(3*q.x27+((-16)*q.x4+(28*q.x6+(-3)*q.x8))))))))))))≤0;dsimp only [q];linarith only [e]) (by have e:=bill ⟨-54400000,-161600000,46800000,34000000,-34800000,-46000000,11600000,62800000,0,0,0,-7200000⟩ (by exact ⟨by intro h;decide,Or.inr (Or.inl rfl)⟩);norm_num [T60.EvenLine74.total] at e;change (120586240+((-58)*q.cr+((-314)*q.joint+((-117)*q.x10+((-230)*q.x14+(4*q.x15+((-170)*q.x17+(115*q.x18+((-293)*q.x19+((-18)*q.x27+((-500)*q.x4+((-228)*q.x5+(808*q.x6+18*q.x8)))))))))))))≤0;dsimp only [q];linarith only [e]) a8 (LF5164 q (by simpa only [q,shift76] using prices)) a9 a19 a30 a127 a130 a134 a140 a189 (ugC q bad) a293 a294 a300 a302 a320 a327 a333 a346 a348 a378 a422 a521
 ·by_contra! bad
  exact uB1C (z:=q) a12 a30 a350 (LF5162 q (by simpa only [q,shift76] using prices)) (LF5165 q (by simpa only [q,shift76] using prices)) a272 a986 a9 a10 a13 a19 a122 a127 a130 a134 a139 a140 a189 a190 (ugE q bad) a293 a294 a298 a300 a302 a320 a327 a333 a341 a346 a348 a495 a521 a840 a900 a1092 a991
 ·by_contra! bad
  exact uBtI (z:=q) a134 a30 a422 a8 (LF5164 q (by simpa only [q,shift76] using prices)) a293 a10 (atom11 q gate.crossFour73) a12 a13 a19 a122 a127 a130 a139 a140 a189 a190 (ugB q bad) a272 a294 a300 a302 a320 a327 a333 a341 a346 a348 a350 a521 a530 a840 a900 a958 a981 a986
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  exact uB1D (z:=q) (atom4823 q badx6) (LF6268 q (by simpa only [q,shift76] using prices)) (atom18 q gate.short63) (ud3 q b.p8) (LF6068 q (by simpa only [q,shift76] using prices)) (LF6269 q (by simpa only [q,shift76] using prices)) (LF6270 q (by simpa only [q,shift76] using prices)) a406 (LF6271 q (by simpa only [q,shift76] using prices)) a20 a298 a30 (LF5163 q (by simpa only [q,shift76] using prices)) (ueh q b.n1) (LF5164 q (by simpa only [q,shift76] using prices)) a1092 a9 a115 a118 a127 a130 a134 a189 a190 (uhRWide q b.n3 badx6) a294 a300 a302 a320 a327 a341 a346 a348 a422 a521 a530 a900
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  exact uB1E (z:=q) a122 a127 a134 a139 a189 a190 (LF5162 q (by simpa only [q,shift76] using prices)) (LF6068 q (by simpa only [q,shift76] using prices)) (atom11130 q gate.crossEven73x77) (atom140972 q gate.crossRear9) (lift78x181584 q (by simpa only [q,shift76] using prices)) a986 a13 a350 a12 a30 a130 a140 (umf q badR) (ugj q badL) a293 a294 a300 a302 a320 a327 a333 a341 a346 a348 a521 a603 a840 a900
theorem uCX8 {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have shift:x 11+4≤x 1+x 13∨x 11+2≤2*x 12+2*x 13:=by
  rcases geo.degrees.shifted with e|e
  ·left
   unfold terminalSmall.ut8 at e
   linear_combination e
  ·right
   unfold terminalSmall.umR at e
   linear_combination e
 have fst:2*(x 17+x 14)≤2*x 16+x 1-4∨4*(x 17+x 14)≤4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
  rcases mv.roof.fst with e|e
  ·left
   linear_combination e+mv.roof.low
  ·right
   linear_combination e+3*mv.roof.low
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have a8:=atom8 q gate.cross15
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a21:=atom21 q fit.spread
 have a30:=atom30 q fine512
 have a35:=atom35 q fit.volume
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a125:=ud8 q r.r0
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a138:=uk5 q r.r7
 have a189:=um4 q cut
 have a190:=unM q mn
 have a274:=u3r q ri
 have a294:=udW q r.dn
 have a301:=ugu q r.ht
 have a302:=udy q r.un
 have a304:=ujs q r.ixn
 have a305:=ufd q r.ha
 have a313:=ufe q r.sn
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a333:=uhS q b.p13
 have a341:=ueC q b.p14
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a378:=give29 q prices
 have a522:=uAwh q prices
 have a603:=uAwv q prices
 have a701:=uCLC q prices
 have a825:=uAyR q prices
 have a840:=uAyZ q prices
 have a900:=uAyu q prices
 have a958:=uAzL q prices
 have a980:=uwu q fst
 have a981:=uwv q shift
 have a982:=uCGC q geo.tr.1
 constructor
 ·by_contra! bad
  exact done35 (z:=q) a378 (LF6136 q prices) (LF6269 q prices) (uADr q r.r1) (ugD78a q mv.dn mv.tn bad) (BF9002 q geo.tr.1) a349 (guard77x9640 q gate.nqFour76) (ugD77a q mv.dn mv.tn bad) a320 a350 (LF5162 q prices) (LF6272 q prices) (LF6068 q prices) (BF9010 q band) a10 (atom11 q gate.crossFour73) a30 a125 a126 a130 a133 a138 a189 a190 (ugDOld77 q mv.dn mv.tn bad) a294 a301 a302 a305 a313 a327 a333 a341 a348 a840 a958
 ·by_contra! bad
  exact done36 (z:=q) (uiy q b.r0) (uiz q b.r3) a30 a349 (uf5 q mv.tn) (LF5162 q prices) a8 a19 a127 a130 a133 a138 a189 a190 (ugb q bad) a274 a294 a301 a302 a304 a320 a327 a333 a341 a350 a522 a900
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done37 (z:=q) (atom12 q gate.cross3) (uf5 q r.tn) (give76 q prices) (atom11130 q gate.crossEven73x77) (LF5165 q prices) (LF5263 q prices) (uej q band.cc) (LF5262 q prices) (LF6068 q prices) (uiy q b.r0) (uiz q b.r3) (by change ((-108829)+(q.x1+((-1)*q.x27+(q.x4+q.x5))))≤0;dsimp only [q];linarith only [fit.gap]) (ue8 q r.r3) a126 (uft q boost0) (uiY q bound) a305 a313 (u3s q boostT) a125 (uADr q r.r1) (BF8033 q band) a10 a13 a21 a30 a35 a115 a118 a122 a127 a130 a133 a138 a189 a190 a294 a302 a304 a320 a327 a333 a341 a348 a349 a350 a378 a603 a701 a825 a900 a980 a981 a982 (uhm q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have fst:2*(x 17+x 14)≤2*x 16+x 1-4∨4*(x 17+x 14)≤4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
    rcases mv.roof.fst with e|e
    ·left
     linear_combination e+mv.roof.low
    ·right
     linear_combination e+3*mv.roof.low
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a12:=atom12 q gate.cross3
   have a13:=atom13 q gate.crossEven73
   have a17:=atom17 q failB
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a120:=uADr q r.r1
   have a122:=ug9 q b.p12
   have a125:=ud8 q r.r0
   have a127:=ueo q b.p11
   have a130:=ueR q b.p17
   have a133:=ueE q r.r6
   have a138:=uk5 q r.r7
   have a189:=um4 q cut
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a295:=uiY q bound
   have a296:=uid q gm
   have a302:=udy q r.un
   have a305:=ufd q r.ha
   have a306:=ug3 q jn
   have a311:=umJ q ln
   have a313:=ufe q r.sn
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a349:=ueh q b.n1
   have a350:=udt q b.n3
   have a370:=give21 q prices
   have a710:=uCLE q prices
   have a825:=uAyR q prices
   have a980:=uwu q fst
   have a983:=uCGD q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   exact done38 (z:=q) (atom180591 q failB) (half1024Top79 q band) (uwd q b.r2) (uiE q gn) (atom11130 q gate.crossEven73x77) (atom180607 q failB) (lift78x191038 q prices) (uge q lm) (atom140972 q gate.crossRear9) (boost77x158327 q prices) (half77 q band) (atom4817 q failB) (LF6068 q prices) (uiy q b.r0) (atom30 q fine512) (LF5262 q prices) (unM q (by have v75:=band.mn;norm_num at v75;exact v75)) (atom3 q bad4) (LF5263 q prices) (LF5165 q prices) (atom2 q bad3) (atom6 q bad6) (atom7 q bad7) a12 a13 a17 a117 a118 a120 a122 a125 a127 a130 a133 a138 a189 a285 a293 a294 a295 a296 a302 a305 a306 a311 a313 a320 a327 a341 a348 a349 a350 a370 a710 a825 a980 a983
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a9:=atom9 q gate.crossPlus73
   have a10:=atom10 q gate.crossFour68
   have a17:=atom17 q failB
   have a43:=atom43 q fit.area
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a138:=uk5 q r.r7
   have a189:=um4 q cut
   have a190:=unM q mn
   have a285:=uft q boost0
   have a294:=udW q r.dn
   have a299:=ulq q jt
   have a301:=ugu q r.ht
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a305:=ufd q r.ha
   have a311:=umJ q ln
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a327:=udY q b.p16
   have a333:=uhS q b.p13
   have a341:=ueC q b.p14
   have a370:=give21 q prices
   have a522:=uAwh q prices
   have a690:=uCK5 q prices
   by_contra! bad
   exact done39 (z:=q) (boost77x158327 q prices) (lift78x181584 q prices) (uz4 q r.r5) (atom4817 q failB) (guard77x9640 q gate.nqFour76) (half77 q band) (atom12 q gate.cross3) (udh q b.n0) (give76 q prices) (LF6068 q prices) (LF6136 q prices) (uADr q r.r1) (uej q band.cc) (ujf q b.p13) (LF5263 q prices) (ue8 q r.r3) (uwu q fst) (uwv q shift) (uCGD q band) (uwd q b.r2) (uiY q bound) (atom30 q fine512) (uAyR q prices) (useAtom78x5043 q fit.low) (useAtom78x5003 q fit.range) (LF5162 q prices) (LF5165 q prices) (ug3 q jn) a9 a10 a17 a43 a125 a126 a133 a138 a189 a190 (ugM q bad) a285 a294 a299 a301 a302 a303 a305 a311 a312 a313 a327 a333 a341 a370 a522 a690
theorem uDfP {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:upy x) (le:uo1 x)
 (aux:T60.uAYk 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) z (x 15) (x 16) (x 17) (x 19))
 (w:upH .even 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
 obtain ⟨joint,cr,band,⟨flat,bill⟩,prices⟩:=aux.2.1 (by decide)
 let xr:ℚ:=0
 let sr:ℚ:=0
 have fee:Fee53 .even ((x 18-x 19)/2) (x 15-2*x 19) 0 sr:=rfl
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have eb76:F9045 q:=by cases flat with | false => right;have e:=bill ⟨0,0,0,50000000,0,0,0,0,-50000000,50000000,50000000,-100000000⟩ (by exact ⟨by intro h;first | contradiction | decide,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (1048578+((-4)*q.x15+((-2)*q.x16+((-3)*q.x17+(2*q.x18+(q.x19+((-2)*q.x27+((-4)*q.x4+((-4)*q.x5+2*q.x8)))))))))≤0;dsimp only [q];linarith only [e] | true => left;have e:=bill ⟨-100000000,0,25000000,25000000,0,-25000000,25000000,0,0,0,-50000000,0⟩ (by exact ⟨by intro h;first | contradiction | decide,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (1048576+((-2)*q.cr+((-1)*q.x10+((-2)*q.x14+((-2)*q.x15+((-2)*q.x17+(q.x18+(q.x19+(4*q.x27+(-8)*q.x4)))))))))≤0;dsimp only [q];linarith only [e]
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
 have fine128:=band.fine (by decide)
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a12:=atom12 q gate.cross3
 have a13:=atom13 q gate.crossEven73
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
 have a274:=u3r q ri
 have a293:=uej q band.cc
 have a294:=udW q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a307:=ueb q band.cap
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a333:=uhS q b.p13
 have a341:=ueC q b.p14
 have a347:=uqA q b.hz
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a421:=give75 q (by simpa only [q,shift76] using prices)
 have a448:=uAwQ q (by simpa only [q,shift76] using prices)
 have a721:=uCLK q (by simpa only [q,shift76] using prices)
 have a766:=uAxx q (by simpa only [q,shift76] using prices)
 have a790:=uAx9 q (by simpa only [q,shift76] using prices)
 have a839:=uCLs q (by simpa only [q,shift76] using prices)
 have a937:=uAzD q (by simpa only [q,shift76] using prices)
 have a981:=uwv q shift
 have a986:=u4T q geo.tr.1
 have a991:=uyj q geo.tr.1
 have a1080:=uAAm q band
 have a1093:=uCFc q band
 constructor
 ·by_contra! bad
  exact uB1F (z:=q) a10 a19 a28 a127 a130 a134 a140 a151 (ugS q bad) a293 a294 a300 a302 a320 a327 a333 a348 a350 a421 a790
 ·by_contra! bad
  exact uB1G (z:=q) (atom18 q gate.short63) (uf5 q (le_refl 0)) (LF6207 q (by simpa only [q,shift76] using prices)) a348 (LF5166 q (by simpa only [q,shift76] using prices)) a341 a790 a349 (BF9028 q band) a9 a20 a28 a127 a130 a134 a140 a151 (uf9 q bad) a293 a294 a300 a302 a307 a320 a327 a333 a421 a448 a721
 ·by_contra! bad
  exact uB1H (z:=q) a721 (uiN q b.p16) (uuE q rfl) (LF6207 q (by simpa only [q,shift76] using prices)) (atom11130 q gate.crossEven73x77) (boost77x20933 q (by simpa only [q,mul_zero,add_zero] using prices) rfl (by norm_num [q])) (usA q geo.tr.2) (u2A q geo.tr.1) (uCEl q band) (uCEm q band) (uAvb q band) a1080 (uAeu q geo.tr.1) (BF8048 q band) (BF9039 q band) (uf5 q le_rfl) (LF6145 q (by simpa only [q,shift76] using prices)) (LF6144 q (by simpa only [q,shift76] using prices)) a349 a274 a115 a118 (ud3 q b.p8) (LF6204 q (by simpa only [q,shift76] using prices)) a937 (LF6205 q (by simpa only [q,shift76] using prices)) (BF9017 q gate.crossEven75) eb76 a12 a152 a320 (LF5036 q (by simpa only [q,shift76] using prices)) (LF5035 q (by simpa only [q,shift76] using prices)) a307 (LF5038 q (by simpa only [q,shift76] using prices)) a122 a341 a421 a981 a1093 a13 a28 (atom34 q bad) a127 a130 a134 a139 a140 a151 a293 a294 a300 a302 a327 a333 a348 a350 a448 a766 a839
 ·by_contra! bad
  exact uB1I (z:=q) (atom8 q gate.cross15) a19 a28 a152 a341 (LF6207 q (by simpa only [q,shift76] using prices)) (uCGA q band) (uAez q band) a9 a20 a127 a130 a134 a140 a151 (ugA q bad) a293 a294 a300 a302 a307 a320 a327 a333 a348 a421 a721 a790
 ·by_contra! bad
  exact uB1J (z:=q) a28 a139 a293 a421 (atom140972 q gate.crossRear9) (atom11 q gate.crossFour73) a12 a127 a130 a134 a140 a151 a152 (ugL q bad) a294 a300 a302 a307 a320 a327 a333 a341 a348 a448 a790
 ·by_contra! bad
  exact uB1K (z:=q) (atom11130 q gate.crossEven73x77) (LF6144 q (by simpa only [q,shift76] using prices)) a274 a421 (LF6145 q (by simpa only [q,shift76] using prices)) (BF9017 q gate.crossEven75) eb76 a118 a12 a152 (uiN q b.p16) (LF5035 q (by simpa only [q,shift76] using prices)) a307 (uf5 q le_rfl) (LF5038 q (by simpa only [q,shift76] using prices)) (LF5036 q (by simpa only [q,shift76] using prices)) a122 (LF5039 q (by simpa only [q,shift76] using prices)) a115 a320 (ud3 q b.p8) a349 a341 (uwd q b.r2) a981 a1093 (BF8003 q geo.tr.1) (BF8004 q geo.tr.2) (BF8034 q band) (BF8039 q band) (BF8037 q band) a13 a28 a127 a130 a134 a139 a140 a151 (ugK q bad) a293 a294 a300 a302 a327 a333 a348 a350 a448 a766 a839
 ·by_contra! bad
  exact uB1L (z:=q) a152 (atom140972 q gate.crossRear9) (BF9003 q geo.tr.2) (ud3 q b.p8) (uuE q rfl) (boost77x20933 q (by simpa only [q,mul_zero,add_zero] using prices) rfl (by norm_num [q])) a115 a118 a981 a274 a320 a349 (LF6205 q (by simpa only [q,shift76] using prices)) (LF6144 q (by simpa only [q,shift76] using prices)) a122 a307 a341 a421 a448 a937 (ujf q b.p13) eb76 a12 a13 a28 a127 a130 a134 a139 a140 a151 (ugJ q bad) a293 a294 a300 a302 a327 a333 a348 a350 a766 a839
 ·by_contra! bad
  have he596:F378502 q:=by
   have e:=bill ⟨-100000000,-168000000,50000000,34000000,-12000000,-48000000,12000000,52000000,0,0,0,28000000⟩ ⟨by intro;decide,by exact ⟨rfl,rfl⟩⟩
   dsimp only [F378502,RationalRows.holds,coords,R378502,RationalRows.qval,RationalRows.coord,q]
   norm_num [T60.EvenLine74.total] at e
   linear_combination (1/2000000:ℚ)*e
  exact uB1M (z:=q) a11 (atom18 q gate.short63) (uf5 q (le_refl 0)) a341 (LF6207 q (by simpa only [q,shift76] using prices)) (by have e:=bill ⟨-65000000,-167500000,48750000,35000000,-51250000,-47500000,11250000,65000000,0,0,0,-2500000⟩ (by exact ⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.EvenLine74.total] at e;change (39845888+((-18)*q.cr+((-104)*q.joint+((-39)*q.x10+((-76)*q.x14+(26*q.x15+((-56)*q.x17+(38*q.x18+((-146)*q.x19+((-2)*q.x27+((-160)*q.x4+((-56)*q.x5+(268*q.x6+2*q.x8)))))))))))))≤0;dsimp only [q];linarith only [e]) (by have e:=bill ⟨-100000000,-175000000,50000000,37500000,-87500000,-50000000,12500000,175000000,0,0,0,37500000⟩ (by exact ⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.EvenLine74.total] at e;change (4194304+((-2)*q.cr+((-28)*q.joint+((-4)*q.x10+((-8)*q.x14+(8*q.x15+((-6)*q.x17+(4*q.x18+((-26)*q.x19+(3*q.x27+((-16)*q.x4+(28*q.x6+(-3)*q.x8))))))))))))≤0;dsimp only [q];linarith only [e]) (by have e:=bill ⟨-54400000,-161600000,46800000,34000000,-34800000,-46000000,11600000,62800000,0,0,0,-7200000⟩ (by exact ⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.EvenLine74.total] at e;change (120586240+((-58)*q.cr+((-314)*q.joint+((-117)*q.x10+((-230)*q.x14+(4*q.x15+((-170)*q.x17+(115*q.x18+((-293)*q.x19+((-18)*q.x27+((-500)*q.x4+((-228)*q.x5+(808*q.x6+18*q.x8)))))))))))))≤0;dsimp only [q];linarith only [e]) (uAez q band) (u0O q band) a9 a20 a307 (guard77x9642 q gate.cross22) he596 a347 (guard77x9640 q gate.nqFour76) a10 a19 a28 a127 a130 a134 a140 a151 (ugC q bad) a293 a294 a300 a302 a320 a327 a333 a348 a350 a421 a790
 ·by_contra! bad
  exact uB1N (z:=q) a13 a28 a122 a127 a130 a134 a140 a151 a152 (ugE q bad) a274 a293 a294 a300 a302 a320 a327 a341 a348 a766 a790 a937 a991
 ·by_contra! bad
  exact uBtJ (z:=q) a10 a13 a19 a28 a122 a127 a130 a134 a139 a151 a152 (ugB q bad) a293 a294 a300 a302 a320 a327 a333 a341 a347 a348 a350 a766 a790 a937 a981 a986
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  exact uB1O (z:=q) a307 (guard77x9642 q gate.cross22) (LF6207 q (by simpa only [q,shift76] using prices)) a13 (LF5038 q (by simpa only [q,shift76] using prices)) (uiN q b.p16) a333 (atom4823 q badx6) (atom18 q gate.short63) a790 (LF6208 q (by simpa only [q,shift76] using prices)) a981 a986 (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9028 q band) (BF9048 q band) (BF9044 q band) (BF9018 q band) eb76 a448 (uf5 q le_rfl) (LF5166 q (by simpa only [q,shift76] using prices)) (ud3 q b.p8) a293 a1093 (BF8039 q band) a9 a20 a28 a115 a118 a127 a130 a134 a151 a152 (uhRWide q b.n3 badx6) a294 a300 a302 a320 a327 a341 a348 a349 a721 a1093 a1080
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  have he599:F378505 q:=by
   have e:=bill ⟨0,-175000000,50000000,37500000,-62500000,-50000000,12500000,50000000,0,0,0,0⟩ ⟨by intro;decide,by exact ⟨rfl,rfl⟩⟩
   dsimp only [F378505,RationalRows.holds,coords,R378505,RationalRows.qval,RationalRows.coord,q]
   norm_num [T60.EvenLine74.total] at e
   linear_combination (1/12500000:ℚ)*e
  exact uB1P (z:=q) a139 (uiN q b.p16) he599 a118 (atom140972 q gate.crossRear9) (split145014 q gate.cross145014) (BF9003 q geo.tr.2) (uuE q rfl) (atom11130 q gate.crossEven73x77) (boost77x20933 q (by simpa only [q,mul_zero,add_zero] using prices) rfl (by norm_num [q])) a12 a127 a134 a151 a152 a790 (LF5036 q (by simpa only [q,shift76] using prices)) a122 a986 a13 a28 a130 a140 (umf q badR) (ugj q badL) a293 a294 a300 a302 a320 a327 a333 a341 a348 a350 a448 a766 a839
theorem uCX9 {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:upy x) (le:uo1 x)
 (aux:T60.uAYk 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) z (x 15) (x 16) (x 17) (x 19))
 (w:upH .even 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,band,⟨flat,bill⟩,prices⟩:=aux.2.1 (by decide)
 let xr:ℚ:=0
 let sr:ℚ:=0
 have fee:Fee53 .even ((x 18-x 19)/2) (x 15-2*x 19) 0 sr:=rfl
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have eb76:F9045 q:=by cases flat with | false => right;have e:=bill ⟨0,0,0,50000000,0,0,0,0,-50000000,50000000,50000000,-100000000⟩ (by exact ⟨by intro h;first | contradiction | decide,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (1048578+((-4)*q.x15+((-2)*q.x16+((-3)*q.x17+(2*q.x18+(q.x19+((-2)*q.x27+((-4)*q.x4+((-4)*q.x5+2*q.x8)))))))))≤0;dsimp only [q];linarith only [e] | true => left;have e:=bill ⟨-100000000,0,25000000,25000000,0,-25000000,25000000,0,0,0,-50000000,0⟩ (by exact ⟨by intro h;first | contradiction | decide,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (1048576+((-2)*q.cr+((-1)*q.x10+((-2)*q.x14+((-2)*q.x15+((-2)*q.x17+(q.x18+(q.x19+(4*q.x27+(-8)*q.x4)))))))))≤0;dsimp only [q];linarith only [e]
 have shift:x 11+4≤x 1+x 13∨x 11+2≤2*x 12+2*x 13:=by
  rcases geo.degrees.shifted with e|e
  ·left
   unfold terminalSmall.ut8 at e
   linear_combination e
  ·right
   unfold terminalSmall.umR at e
   linear_combination e
 have fst:2*(x 17+x 14)≤2*x 16+x 1-4∨4*(x 17+x 14)≤4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
  rcases mv.roof.fst with e|e
  ·left
   linear_combination e+mv.roof.low
  ·right
   linear_combination e+3*mv.roof.low
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine128:=band.fine (by decide)
 have a8:=atom8 q gate.cross15
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a12:=atom12 q gate.cross3
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a21:=atom21 q fit.spread
 have a28:=atom28 q fine128
 have a35:=atom35 q fit.volume
 have a43:=atom43 q fit.area
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a125:=ud8 q r.r0
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a138:=uk5 q r.r7
 have a151:=umS q cut
 have a152:=uoQ q mn
 have a274:=u3r q ri
 have a293:=uej q band.cc
 have a294:=udW q r.dn
 have a298:=uf5 q r.tn
 have a301:=ugu q r.ht
 have a302:=udy q r.un
 have a304:=ujs q r.ixn
 have a305:=ufd q r.ha
 have a307:=ueb q band.cap
 have a313:=ufe q r.sn
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a332:=ujf q b.p13
 have a333:=uhS q b.p13
 have a341:=ueC q b.p14
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a448:=uAwQ q prices
 have a472:=uAwY q prices
 have a473:=uAfh q prices
 have a590:=uAwt q prices
 have a742:=uAxm q prices
 have a766:=uAxx q prices
 have a937:=uAzD q prices
 have a968:=uAez q band
 have a970:=u0O q band
 have a980:=uwu q fst
 have a981:=uwv q shift
 have a984:=uCGE q band
 have a985:=uCGF q band
 have a986:=u4T q geo.tr.1
 have a987:=uAAn q geo.tr.2
 constructor
 ·by_contra! bad
  exact done40 (z:=q) (ugD78a q mv.dn mv.tn bad) (guard77x9640 q gate.nqFour76) a350 (LF6205 q prices) (LF6204 q prices) (LF6260 q prices) (BF9028 q band) a152 a349 (LF5264 q prices) (LF5265 q prices) (LF5266 q prices) (uADr q r.r1) (atom9 q gate.crossPlus73) (by change (3+(7*q.ix+((-2)*q.x1+2*q.x13)))≤0;dsimp only [q];linarith only [mv.roof.lq]) (LF5036 q prices) a341 (ue8 q r.r3) a968 a980 a981 a984 (BF8037 q band) a10 (atom11 q gate.crossFour73) a28 a35 a43 a125 a126 a130 a133 a138 a151 (ugDOld77 q mv.dn mv.tn bad) a293 a294 a301 a302 a305 a313 a327 a333 a348 a937
 ·by_contra! bad
  exact done41 (z:=q) a298 a341 (LF6145 q prices) (LF6207 q prices) (uCEl q band) (uiy q b.r0) (uiz q b.r3) a151 a28 a293 a294 a302 a307 a349 a766 a8 (LF5265 q prices) a19 a43 a127 a130 a133 a138 a152 (ugb q bad) a274 a304 a320 a327 a333 a350
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done42 (z:=q) (uuE q rfl) (LF5036 q prices) (LF6245 q prices) (boost77x20933 q prices rfl (by norm_num [q,ht,hu])) (boost77x39601 q prices) (boost77x160522 q prices) (lift78x191043 q prices) (lift78x231982 q prices) (LF6145 q prices) (LF6207 q prices) (guard77x9640 q gate.nqFour76) (guard77x9642 q gate.cross22) (atom11130 q gate.crossEven73x77) a152 (uiz q b.r3) (uiy q b.r0) (by change ((-108829)+(q.x1+((-1)*q.x27+(q.x4+q.x5))))≤0;dsimp only [q];linarith only [fit.gap]) (LF5035 q prices) a8 a10 (atom11 q gate.crossFour73) a12 a13 a21 a28 a35 a115 a118 a122 a127 a130 a133 a138 a151 a274 a293 a294 a298 a302 a304 a307 a320 a327 a332 a333 a341 a348 a349 a350 a448 a472 a473 a590 a742 a766 a980 a981 a984 a968 a985 a970 a986 a987 (utf q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have fst:2*(x 17+x 14)≤2*x 16+x 1-4∨4*(x 17+x 14)≤4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
    rcases mv.roof.fst with e|e
    ·left
     linear_combination e+mv.roof.low
    ·right
     linear_combination e+3*mv.roof.low
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine128:=band.fine (by decide)
   have a11:=atom11 q gate.crossFour73
   have a13:=atom13 q gate.crossEven73
   have a17:=atom17 q failB
   have a21:=atom21 q fit.spread
   have a28:=atom28 q fine128
   have a35:=atom35 q fit.volume
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a120:=uADr q r.r1
   have a122:=ug9 q b.p12
   have a125:=ud8 q r.r0
   have a127:=ueo q b.p11
   have a130:=ueR q b.p17
   have a133:=ueE q r.r6
   have a138:=uk5 q r.r7
   have a151:=umS q cut
   have a152:=uoQ q mn
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a296:=uid q gm
   have a302:=udy q r.un
   have a305:=ufd q r.ha
   have a306:=ug3 q jn
   have a311:=umJ q ln
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a333:=uhS q b.p13
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a349:=ueh q b.n1
   have a350:=udt q b.n3
   have a472:=uAwY q prices
   have a473:=uAfh q prices
   have a590:=uAwt q prices
   have a742:=uAxm q prices
   have a970:=u0O q band
   have a980:=uwu q fst
   have a988:=uAvk q band
   have a989:=uAvl q band
   have a990:=uCGG q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   exact done43 (z:=q) (LF6145 q prices) (atom180567 q failB) (lift78x231982 q prices) (uiE q gn) (lift78x191043 q prices) (atom180591 q failB) (uwd q b.r2) (atom4818 q bad8) (LF5035 q prices) (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) (boost77x20425 q prices) (boost77x25472 q prices) (boost77x39601 q prices) (atom140972 q gate.crossRear9) (boost77x160522 q prices) (uAet q band) (span128x77 q band) (LF6244 q prices) (atom4817 q failB) (LF6245 q prices) (udf q b.p15) (atom43 q fit.area) (by change ((-108829)+(q.x1+((-1)*q.x27+(q.x4+q.x5))))≤0;dsimp only [q];linarith only [fit.gap]) (useAtom78x5237 q fit.width) (ugu q r.ht) (BF9039 q band) (BF9060 q band) (BF9057 q band) (BF9020 q band) eb76 (atom12 q gate.cross3) (uiy q b.r0) (uiz q b.r3) (ujs q r.ixn) (by change ((-1)*q.db+q.du)≤0;dsimp only [q];linarith only [bound]) (LF5036 q prices) (LF5037 q prices) (atom3 q bad4) (atom0 q bad5) (LF5038 q prices) (LF5039 q prices) (BF8004 q geo.tr.2) (BF8009 q band) (BF8010 q band) (BF8011 q band) (atom2 q bad3) (atom5 q bad0) (atom6 q bad6) (atom7 q bad7) (atom11 q gate.crossFour73) a13 a17 a21 a28 a35 a117 a118 a120 a122 a125 a127 a130 a133 a138 a151 a152 a285 a293 a294 a296 a302 a305 a306 a311 a312 a313 a320 a327 a333 a341 a348 a349 a350 a472 a473 a590 a742 a980 a988 a989 a990 a970
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a10:=atom10 q gate.crossFour68
   have a17:=atom17 q failB
   have a43:=atom43 q fit.area
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a138:=uk5 q r.r7
   have a151:=umS q cut
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a301:=ugu q r.ht
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a305:=ufd q r.ha
   have a306:=ug3 q jn
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a327:=udY q b.p16
   have a333:=uhS q b.p13
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a464:=uCIm q prices
   have a473:=uAfh q prices
   have a790:=uAx9 q prices
   by_contra! bad
   exact done44 (z:=q) (ueR q b.p17) (uiz q b.r3) (atom28 q fine128) (ueb q band.cap) (udX q b.p9) (useAtom78x5043 q fit.low) (useAtom78x5003 q fit.range) (LF5036 q prices) a10 a17 a43 a125 a126 a133 a138 a151 (ugM q bad) a285 a293 a294 a301 a302 a303 a305 a306 a312 a313 a327 a333 a341 a348 a350 a464 a473 a790
theorem uDfQ {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:upy x) (le:uo1 x)
 (aux:T60.uAYk 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) z (x 15) (x 16) (x 17) (x 19)) (w:upH .even 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
 obtain ⟨joint,cr,band,⟨flat,bill⟩,prices⟩:=aux.2.2 (by decide)
 let xr:ℚ:=0
 let sr:ℚ:=0
 have fee:Fee53 .even ((x 18-x 19)/2) (x 15-2*x 19) 0 sr:=rfl
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine2048:=band.fine2048 (by decide)
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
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
 have a139:=uoP q b.r1
 have a140:=uiz q b.r3
 have a204:=um5 q cut
 have a205:=unN q mn
 have a293:=uej q band.cc
 have a294:=udW q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a333:=uhS q b.p13
 have a341:=ueC q b.p14
 have a346:=ug5 q rfl
 have a347:=uqA q b.hz
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a378:=give30 q (by simpa only [q,shift76] using prices)
 have a392:=give46 q (by simpa only [q,shift76] using prices)
 have a431:=give85 q (by simpa only [q,shift76] using prices) rfl
 have a603:=uAww q (by simpa only [q,shift76] using prices)
 have a732:=uCLQ q (by simpa only [q,shift76] using prices)
 have a790:=uAyA q (by simpa only [q,shift76] using prices)
 constructor
 ·by_contra! bad
  exact uB1Q (z:=q) a10 a19 a31 a127 a130 a134 a140 a204 (ugS q bad) a293 a294 a300 a302 a320 a327 a333 a348 a350 a378 a790
 ·by_contra! bad
  exact uB1R (z:=q) (atom18 q gate.short63) a349 (uf5 q le_rfl) (LF6017 q (by simpa only [q,shift76] using prices)) (atom11 q gate.crossFour73) a31 a127 a130 a134 a140 a204 a205 (uf9 q bad) a294 a300 a302 a320 a327 a333 a341 a346 a348 a431 a603 a790
 ·by_contra! bad
  exact uB1S (z:=q) a348 a349 (LF6017 q (by simpa only [q,shift76] using prices)) (LF6143 q (by simpa only [q,shift76] using prices)) a13 a139 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨rfl,rfl,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩⟩;norm_num [Line53.total] at h;change (-1)*q.cr≤0;dsimp only [q];linarith only [h]) (LF5045 q (by simpa only [q,shift76] using prices)) a12 a31 (atom34 q bad) a127 a130 a134 a140 a204 a205 a294 a300 a302 a320 a327 a333 a341 a350 a392 a603 a732
 ·by_contra! bad
  exact uB1T (z:=q) a20 a348 (LF6017 q (by simpa only [q,shift76] using prices)) a9 a19 a31 a127 a130 a134 a140 a204 a205 (ugA q bad) a294 a300 a302 a320 a327 a333 a341 a378 a732 a790
 ·by_contra! bad
  exact uB1U (z:=q) a12 a13 a350 (uf5 q le_rfl) (LF5045 q (by simpa only [q,shift76] using prices)) a9 a31 a127 a130 a134 a140 a204 a205 (ugL q bad) a294 a300 a302 a320 a327 a333 a341 a346 a348 a431 a603 a790
 ·by_contra! bad
  exact uB1V (z:=q) (atom11130 q gate.crossEven73x77) (LF6017 q (by simpa only [q,shift76] using prices)) (LF6143 q (by simpa only [q,shift76] using prices)) a12 a13 a31 a127 a130 a134 a139 a140 a204 a205 (ugK q bad) a294 a300 a302 a327 a333 a341 a348 a350 a603
 ·by_contra! bad
  exact uB1W (z:=q) (uiN q b.p16) (LF6017 q (by simpa only [q,shift76] using prices)) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (gridBand793612 q band) (gridBand793618 q band) a118 (ug9 q b.p12) a349 (atom11130 q gate.crossEven73x77) (usA q geo.tr.2) (u2A q geo.tr.1) (uAeu q geo.tr.1) (BF8012 q band) a139 a293 a348 (LF6143 q (by simpa only [q,shift76] using prices)) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨rfl,rfl,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩⟩;norm_num [Line53.total] at h;change (-1)*q.cr≤0;dsimp only [q];linarith only [h]) (LF5045 q (by simpa only [q,shift76] using prices)) a12 a31 a127 a130 a134 a140 a204 a205 (ugJ q bad) a294 a300 a302 a320 a327 a333 a341 a350 a378 a603 a732
 ·by_contra! bad
  exact uB1X (z:=q) a11 (by have e:=bill ⟨-100000000,-175000000,50000000,37500000,-87500000,-50000000,12500000,175000000,0,0,0,37500000⟩ (by exact ⟨by intro h;decide,Or.inl rfl⟩);norm_num [T60.EvenLine74.total] at e;change (4194304+((-2)*q.cr+((-28)*q.joint+((-4)*q.x10+((-8)*q.x14+(8*q.x15+((-6)*q.x17+(4*q.x18+((-26)*q.x19+(3*q.x27+((-16)*q.x4+(28*q.x6+(-3)*q.x8))))))))))))≤0;dsimp only [q];linarith only [e]) (by have e:=bill ⟨-54400000,-161600000,46800000,34000000,-34800000,-46000000,11600000,62800000,0,0,0,-7200000⟩ (by exact ⟨by intro h;decide,Or.inr (Or.inl rfl)⟩);norm_num [T60.EvenLine74.total] at e;change (120586240+((-58)*q.cr+((-314)*q.joint+((-117)*q.x10+((-230)*q.x14+(4*q.x15+((-170)*q.x17+(115*q.x18+((-293)*q.x19+((-18)*q.x27+((-500)*q.x4+((-228)*q.x5+(808*q.x6+18*q.x8)))))))))))))≤0;dsimp only [q];linarith only [e]) a9 a20 a31 a127 a130 a134 a140 a204 a205 (ugC q bad) a294 a300 a302 a320 a327 a333 a341 a346 a348 a378 a431
 ·by_contra! bad
  exact uB1Y (z:=q) a12 (ug9 q b.p12) a127 a134 a293 a790 (LF6017 q (by simpa only [q,shift76] using prices)) (LF6143 q (by simpa only [q,shift76] using prices)) (BF9002 q geo.tr.1) a603 (atom11 q gate.crossFour73) a31 a130 a140 a204 a205 (ugE q bad) a294 a300 a302 a320 a327 a333 a341 a348 a349 a350 a392 a732
 ·by_contra! bad
  exact uBtK (z:=q) a12 (ug9 q b.p12) a127 a139 a293 a346 a431 a790 (LF6017 q (by simpa only [q,shift76] using prices)) (BF9002 q geo.tr.1) a10 a19 a31 a130 a140 a204 a205 (ugB q bad) a294 a300 a302 a327 a333 a341 a347 a348 a349 a350 a732
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  exact uB1Z (z:=q) (atom4823 q badx6) (atom18 q gate.short63) (LF6017 q (by simpa only [q,shift76] using prices)) a31 (uf5 q le_rfl) (LF5045 q (by simpa only [q,shift76] using prices)) (ud3 q b.p8) (BF8013 q band) a9 a20 a115 a118 a127 a130 a134 a204 a205 (uhRWide q b.n3 badx6) a294 a300 a302 a320 a327 a341 a346 a348 a349 a431
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  exact uB1a (z:=q) (ug9 q b.p12) a127 a134 a732 (LF6017 q (by simpa only [q,shift76] using prices)) (LF6143 q (by simpa only [q,shift76] using prices)) (atom11130 q gate.crossEven73x77) (BF9002 q geo.tr.1) (gridBand793612 q band) (gridBand793618 q band) (gridBand793624 q band) a12 a13 a31 a130 a140 a204 (umf q badR) a293 a294 a300 a302 a320 a327 a333 a341 a348 a350 a392 a603
theorem uCYA {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine2048:=band.fine2048 (by decide)
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a27:=atom27 q fit.size
 have a31:=atom31 q fine2048
 have a43:=atom43 q fit.area
 have a122:=ug9 q b.p12
 have a125:=ud8 q r.r0
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a138:=uk5 q r.r7
 have a204:=um5 q cut
 have a205:=unN q mn
 have a274:=u3r q ri
 have a294:=udW q r.dn
 have a301:=ugu q r.ht
 have a302:=udy q r.un
 have a304:=ujs q r.ixn
 have a305:=ufd q r.ha
 have a313:=ufe q r.sn
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a333:=uhS q b.p13
 have a341:=ueC q b.p14
 have a348:=udh q b.n0
 have a350:=udt q b.n3
 have a392:=give46 q prices
 have a603:=uAww q prices
 have a622:=uAfs q prices
 have a736:=uAf4 q prices
 have a878:=uAyo q prices
 have a978:=uAvj q
 have a991:=uyj q geo.tr.1
 constructor
 ·by_contra! bad
  exact done45 (z:=q) (ue8 q r.r3) (udr q b.p10) (uiN q b.p16) (ugD147 q bad) (BF9003 q geo.tr.2) (uADr q r.r1) (uej q band.cc) a320 (BF8020 q mv.roof.sh) (BF9002 q geo.tr.1) (BF9022 q band) (guard77x9640 q gate.nqFour76) (ueh q b.n1) a350 (LF6017 q prices) a10 (atom11 q gate.crossFour73) a31 a43 a125 a126 a130 a133 a138 a204 a205 (ugDOld77 q mv.dn mv.tn bad) a294 a301 a302 a305 a313 a327 a333 a341 a348 a392
 ·by_contra! bad
  exact done46 (z:=q) (uiy q b.r0) (uiz q b.r3) a204 a294 a302 a31 a341 (ueh q b.n1) (uf5 q mv.tn) (LF6017 q prices) a19 a43 a127 a130 a133 a138 a205 (ugb q bad) a274 a304 a320 a327 a333 a350
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done47 (z:=q) a10 (uej q band.cc) a348 a350 (atom140972 q gate.crossRear9) (lift78x231720 q prices) (BF8012 q band) (BF8013 q band) (atom12 q gate.cross3) (uiy q b.r0) (uiz q b.r3) (uf5 q r.tn) a333 (ueh q b.n1) (LF5044 q prices) (LF6017 q prices) (LF6143 q prices) (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) a13 a27 a31 a122 a127 a130 a133 a138 a204 a205 a274 a294 a302 a304 a320 a327 a341 a603 a622 a736 a878 a991 a978 (uhm q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have shift:x 11+4≤x 1+x 13∨x 11+2≤2*x 12+2*x 13:=by
    rcases geo.degrees.shifted with e|e
    ·left
     unfold terminalSmall.ut8 at e
     linear_combination e
    ·right
     unfold terminalSmall.umR at e
     linear_combination e
   have fst:2*(x 17+x 14)≤2*x 16+x 1-4∨4*(x 17+x 14)≤4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
    rcases mv.roof.fst with e|e
    ·left
     linear_combination e+mv.roof.low
    ·right
     linear_combination e+3*mv.roof.low
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a11:=atom11 q gate.crossFour73
   have a12:=atom12 q gate.cross3
   have a17:=atom17 q failB
   have a115:=udf q b.p15
   have a116:=uADq q r.hb
   have a120:=uADr q r.r1
   have a126:=uen q r.r4
   have a127:=ueo q b.p11
   have a133:=ueE q r.r6
   have a204:=um5 q cut
   have a205:=unN q mn
   have a285:=uft q boost0
   have a294:=udW q r.dn
   have a296:=uid q gm
   have a302:=udy q r.un
   have a304:=ujs q r.ixn
   have a305:=ufd q r.ha
   have a306:=ug3 q jn
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a333:=uhS q b.p13
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a622:=uAfs q prices
   have a736:=uAf4 q prices
   have a878:=uAyo q prices
   have a980:=uwu q fst
   have a981:=uwv q shift
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   exact done48 (z:=q) (uiy q b.r0) (uiY q bound) (LF6017 q prices) (LF6143 q prices) (atom791719 q failB) (liftEven4879 q prices) (lift78x231720 q prices) (atom140972 q gate.crossRear9) (atom180567 q failB) (atom4820 q bad10) (uiz q b.r3) (atom4817 q failB) (atom4818 q bad8) (atom4821 q bad11) (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) (udt q b.n3) (atom7 q bad7) (umJ q ln) (BF9022 q band) (ud8 q r.r0) (ueR q b.p17) (atom27 q fit.size) (atom31 q fine2048) (LF5044 q prices) (uiE q gn) (uk5 q r.r7) (ueh q b.n1) (ug9 q b.p12) (uej q band.cc) (by change (2+(2*q.ix+((-1)*q.x1+q.x9)))≤0;dsimp only [q];linarith only [mv.roof.lbs]) (BF8012 q band) (BF8013 q band) (atom0 q bad5) (atom2 q bad3) (atom11 q gate.crossFour73) a12 a17 a115 a116 a120 a126 a127 a133 a204 a205 a285 a294 a296 a302 a304 a305 a306 a312 a313 a320 a327 a333 a341 a348 a622 a736 a878 a980 a981
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a9:=atom9 q gate.crossPlus73
   have a17:=atom17 q failB
   have a43:=atom43 q fit.area
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a138:=uk5 q r.r7
   have a204:=um5 q cut
   have a205:=unN q mn
   have a285:=uft q boost0
   have a294:=udW q r.dn
   have a301:=ugu q r.ht
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a305:=ufd q r.ha
   have a306:=ug3 q jn
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a327:=udY q b.p16
   have a333:=uhS q b.p13
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a622:=uAfs q prices
   have a686:=uCK3 q prices
   have a736:=uAf4 q prices
   have a790:=uAyA q prices
   by_contra! bad
   exact done49 (z:=q) (atom12 q gate.cross3) (uwd q b.r2) (atom31 q fine2048) (useAtom78x5043 q fit.low) (useAtom78x5003 q fit.range) (uf5 q mv.tn) (LF5045 q prices) a9 a17 a43 a125 a126 a133 a138 a204 a205 (ugM q bad) a285 a294 a301 a302 a303 a305 a306 a312 a313 a327 a333 a341 a348 a622 a686 a736 a790
end ProximityPrize.SubmissionBinaryLower.ucl
