import ProximityPrize.SubmissionBinaryLower.PriceLift85y4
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
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x17
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x18
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x19
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x20
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x4
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x5
import ProximityPrize.SubmissionBinaryLower.EvenStation74
import ProximityPrize.SubmissionBinaryLower.Geo74
import ProximityPrize.SubmissionBinaryLower.Price72
import ProximityPrize.SubmissionBinaryLower.PriceAtom85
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
private theorem shift76 (d:Line53) (g:ℤ): d.total g 0 0 = d.total g 0 (2*0+0):=by norm_num
theorem sta512 {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .a 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _s:=by simpa only [q,shift76] using prices
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have e2:=atom11 q gate.crossFour73
 have d1:=atom13 q gate.crossEven73
 have d6:=atom18 q gate.short63
 have e0:=atom19 q gate.short41b
 have e1:=atom20 q gate.wr72
 have c0:=udf q b.p15
 have c1:=udr q b.p10
 have b0:=ueo q b.p11
 have b1:=ueR q b.p17
 have d4:=uiy q b.r0
 have d7:=uiz q b.r3
 have b2:=um3 q cut
 have c2:=un3 q mn
 have d2:=uej q band.cc
 have b3:=udW q (le_refl 0)
 have c7:=uf5 q (le_refl 0)
 have c6:=ui6 q ht
 have b4:=udy q (le_refl 0)
 have b5:=um6 q fee
 have b6:=udX q b.p9
 have d5:=udY q b.p16
 have c3:=ud3 q b.p8
 have d8:=uhS q b.p13
 have c4:=ueC q b.p14
 have b7:=udh q b.n0
 have c5:=ueh q b.n1
 have c8:=udt q b.n3
 have b9:=give56 q _s
 have c9:=uAwl q _s
 have d3:=uAwm q _s
 have d0:=uCLl q _s
 have b8:=uAT9 q _s
 have d9:=uCFa q band
 constructor
 .by_contra! bad
  exact uB0i (z:=q) e0 c0 c1 b0 b1 b2 c2 (ugS q bad) b3 c7 b4 b5 b6 c3 c4 b7 c8 b9 b8
 .by_contra! bad
  exact uB0j (z:=q) (BF9046 q band) d6 c7 (LF5159 q _s) d2 e1 c0 c1 b0 b1 b2 c2 (uf9 q bad) b3 c6 b4 b5 b6 c3 c4 b7 c5 b9 c9 d3 b8 d9
 .by_contra! bad
  exact uB0k (z:=q) d1 (atom34 q bad) c0 c1 b0 b1 b2 d2 b3 c6 b4 b5 b6 c3 c4 b7 c8 b9 d0 b8
 .by_contra! bad
  exact uB0l (z:=q) c5 (LF5159 q _s) d6 c0 c1 b0 b1 b2 c2 (ugA q bad) b3 c7 b4 b5 b6 c3 c4 b7 b9 c9 b8
 .by_contra! bad
  exact uB0m (z:=q) d2 (uCFL q band) (atom12 q gate.cross3) c7 c5 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (LF5159 q _s) (atom11 q gate.crossFour73) d1 c0 c1 b0 b1 b2 c2 (ugL q bad) b3 c6 b4 b5 b6 c3 c4 b7 b9 c9 b8
 .by_contra! bad
  exact uB0n (z:=q) (atom11130 q gate.crossEven73x77) c5 (LF5159 q _s) d1 c0 c1 b0 b1 b2 (ugK q bad) d2 b3 c6 b4 b5 b6 c3 c4 b7 b9 d3 d0 b8
 .by_contra! bad
  exact uB0o (z:=q) d1 c0 c1 b0 b1 b2 c2 (ugJ q bad) b3 c6 b4 b5 b6 c3 c4 b7 c8 b9 d0 b8
 .by_contra! bad
  exact uB0p (z:=q) c5 (LF5159 q _s) d6 c0 c1 b0 b1 b2 c2 (ugC q bad) b3 c7 b4 b5 b6 c3 c4 b7 b9 c9 b8
 .by_contra! bad
  exact uB0q (z:=q) d1 b0 b1 d4 d7 b2 c2 (ugE q bad) b3 c6 b4 b5 b6 d5 d8 b7 c5 c8 b9 d0 b8
 .by_contra! bad
  exact uBtF (z:=q) c7 (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.he.1 | done)⟩;norm_num [Line53.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) e0 c0 c1 b0 b1 d4 b2 c2 (ugB q bad) b3 b4 b5 b6 d5 b7 c5 c8 b9 d3 b8
 .by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  exact uB0r (z:=q) (uej q band.cc) (give56 q _s) (BF9041 q band) (BF9046 q band) d6 c7 c4 b8 (by change ((-1048576)+(1024*q.joint+((-1)*q.x18+q.x19)))<=0;dsimp only [q];linarith only [band.fine512 (by decide)]) (by change (q.joint+((-1)*q.x15+2*q.x19))<=0;dsimp only [q];linarith only [band.cap]) (LF5160 q (by simpa only [q,shift76] using spprices)) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) e1 c0 c1 b0 b1 b2 c2 (uhRWide q b.n3 badx6) b3 c6 b4 b5 b6 c3 b7 c5 c9 d3
 .by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  exact uB0s (z:=q) d1 b0 b1 d4 d7 b2 c2 (ugj q badL) b3 c6 b4 b5 b6 d5 d8 b7 c5 c8 b9 d0 b8
theorem uCXt {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .a 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have g1:=atom11 q gate.crossFour73
 have e3:=atom19 q gate.short41b
 have d2:=atom30 q fine512
 have b0:=udf q b.p15
 have b9:=ue8 q r.r3
 have e0:=udr q b.p10
 have c0:=ud8 q r.r0
 have c1:=uen q r.r4
 have e1:=ueo q b.p11
 have e2:=ueR q b.p17
 have c2:=ueE q r.r6
 have b1:=um3 q cut
 have c3:=un3 q mn
 have c8:=uej q band.cc
 have b2:=udW q r.dn
 have e7:=ujr q hoff
 have c9:=uf5 q r.tn
 have e9:=ugu q r.ht
 have c4:=udy q r.un
 have f1:=ufd q r.ha
 have f5:=ufe q r.sn
 have b3:=um6 q fee
 have b4:=udX q b.p9
 have b7:=udY q b.p16
 have d0:=ud3 q b.p8
 have c5:=ueI q band.xx
 have b5:=ueC q b.p14
 have f6:=ug5 q rfl
 have b8:=udh q b.n0
 have d5:=ueh q b.n1
 have c6:=udt q b.n3
 have d6:=give56 q prices
 have f7:=uAwl q prices
 have f8:=uAwm q prices
 have c7:=uAgc q prices
 have d8:=uAy4 q prices
 have b6:=uAT9 q prices
 have d1:=uATb q band
 have f9:=uAvj q
 constructor
 .by_contra! bad
  exact done25 (z:=q) (payR1045920 q prices) (payR950011 q gate.ex78x11) (guard77x9640 q gate.nqFour76) (LF5159 q prices) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.he.1 | done)⟩;norm_num [Line53.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) c8 d1 (atom11 q gate.crossFour73) b0 b9 c0 c1 c2 b1 c3 (ugDOld77 q mv.tn bad) b2 e9 c4 f1 f5 b3 b4 b7 b5 b8 d5 c6 d6 b6
 .by_contra! bad
  exact done26 (z:=q) e3 b0 e0 e1 e2 b1 c3 (ugb q bad) b2 c9 c4 b3 b4 d0 b5 d5 c6 d6 b6
 .intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done27 (z:=q) e3 (ug9 q b.p12) (LF6106 q prices) (by change ((-1)*q.x13+(q.x15+2*q.x16))<=0;dsimp only [q];linarith only [b.p13]) (by change (q.x11+((-2)*q.x14+((-2)*q.x15+((-2)*q.x16+((-1)*q.x17+q.x18)))))<=0;dsimp only [q];linarith only [b.p16]) (LF6108 q prices) (BF9002 q geo.tr.1) (BF9041 q band) b8 (LF5257 q prices) (LF5159 q prices) (LF5258 q prices) (uiy q b.r0) (uiY q bound) b7 d2 b0 e0 e1 e2 b1 c3 c8 b2 e7 c9 c4 b3 b4 d0 c5 b5 f6 d5 c6 d6 f7 f8 c7 d8 b6 d1 f9 (uhm q ⟨ht,bad⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have d9:=atom17 q failB
   have d2:=atom30 q fine512
   have b0:=udf q b.p15
   have b9:=ue8 q r.r3
   have c0:=ud8 q r.r0
   have c1:=uen q r.r4
   have c2:=ueE q r.r6
   have b1:=um3 q cut
   have c3:=un3 q mn
   have e4:=ury q ri
   have d3:=uft q boost0
   have c8:=uej q band.cc
   have b2:=udW q r.dn
   have e5:=uiY q bound
   have e6:=uid q gm
   have f2:=ug3 q jn
   have f4:=umJ q ln
   have d4:=uge q lm
   have b3:=um6 q fee
   have b4:=udX q b.p9
   have b7:=udY q b.p16
   have d0:=ud3 q b.p8
   have c5:=ueI q band.xx
   have b5:=ueC q b.p14
   have b8:=udh q b.n0
   have c6:=udt q b.n3
   have d7:=uAwU q prices
   have c7:=uAgc q prices
   have d8:=uAy4 q prices
   have b6:=uAT9 q prices
   have d1:=uATb q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   exact done28 (z:=q) (payR1005470 q prices) (payR1500019 q failB) (atom4817 q failB) (LF6106 q prices) (LF6107 q prices) (LF6108 q prices) (BF9002 q geo.tr.1) (BF9041 q band) (udr q b.p10) (ug9 q b.p12) (ueh q b.n1) (by change ((-1)*q.x13+(q.x15+2*q.x16))<=0;dsimp only [q];linarith only [b.p13]) (by change (q.x11+((-2)*q.x14+((-2)*q.x15+((-2)*q.x16+((-1)*q.x17+q.x18)))))<=0;dsimp only [q];linarith only [b.p16]) (LF5257 q prices) (ufd q r.ha) (ufe q r.sn) (atom3 q bad4) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (LF5258 q prices) (LF5159 q prices) (BF8003 q geo.tr.1) (atom2 q bad3) (atom6 q bad6) (atom7 q bad7) d9 d2 b0 b9 c0 c1 c2 b1 c3 e4 d3 c8 b2 e5 e6 f2 f4 d4 b3 b4 b7 d0 c5 b5 b8 c6 d7 c7 d8 b6 d1
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have d9:=atom17 q failB
   have g0:=atom20 q gate.wr72
   have d2:=atom30 q fine512
   have b0:=udf q b.p15
   have b9:=ue8 q r.r3
   have c0:=ud8 q r.r0
   have c1:=uen q r.r4
   have c2:=ueE q r.r6
   have b1:=um3 q cut
   have d3:=uft q boost0
   have b2:=udW q r.dn
   have c9:=uf5 q r.tn
   have e8:=ulq q jt
   have c4:=udy q r.un
   have f0:=uiE q gn
   have f3:=ueb q band.cap
   have d4:=uge q lm
   have b3:=um6 q fee
   have b4:=udX q b.p9
   have b7:=udY q b.p16
   have c5:=ueI q band.xx
   have b5:=ueC q b.p14
   have b8:=udh q b.n0
   have d7:=uAwU q prices
   have c7:=uAgc q prices
   have b6:=uAT9 q prices
   by_contra! bad
   exact done29 (z:=q) (un3 q (by have v75:=band.mn;norm_num at v75;exact v75)) (atom19 q gate.short41b) (ufd q r.ha) (ufe q r.sn) (udt q b.n3) (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.he.1 | done)⟩;norm_num [Line53.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) d9 g0 d2 b0 b9 c0 c1 c2 b1 (ugM q bad) d3 b2 c9 e8 c4 f0 f3 d4 b3 b4 b7 c5 b5 b8 d7 c7 b6
theorem sta64 {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .a 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _s:=by simpa only [q,shift76] using prices
 have _g:=atom11130 q gate.crossEven73x77
 have _g0:=guard77x9642 q gate.cross22
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut64x73 rfl).2
 have triple:=band.triple64x73 rfl
 have a9:=atom9 q gate.crossPlus73
 have e7:=atom11 q gate.crossFour73
 have d6:=atom12 q gate.cross3
 have d7:=atom13 q gate.crossEven73
 have e2:=atom19 q gate.short41b
 have e3:=atom20 q gate.wr72
 have c5:=atom65 q triple
 have c0:=udf q b.p15
 have c1:=udr q b.p10
 have b0:=ueo q b.p11
 have b1:=ueR q b.p17
 have d2:=uiy q b.r0
 have d8:=uiz q b.r3
 have b2:=ume q cut
 have c8:=uph q mn
 have d3:=usm q cutX
 have e4:=u1h q b.cor
 have b9:=uej q band.cc
 have b3:=udW q (le_refl 0)
 have b4:=ui6 q ht
 have b5:=udy q (le_refl 0)
 have c7:=ueb q band.cap
 have b6:=um6 q fee
 have b7:=udX q b.p9
 have d4:=udY q b.p16
 have c3:=ud3 q b.p8
 have d9:=uhS q b.p13
 have c9:=ueI q band.xx
 have e0:=ueC q b.p14
 have e5:=ug5 q rfl
 have b8:=udh q b.n0
 have e1:=ueh q b.n1
 have c6:=udt q b.n3
 have c4:=give24 q _s
 have d0:=uCIi q _s
 have e6:=uCJ0 q _s rfl
 have d5:=uAw5 q _s
 have c2:=uAxp q _s
 have d1:=uAyE q _s
 constructor
 .by_contra! bad
  exact uB0t (z:=q) e2 c5 c0 c1 b0 b1 b2 (ugS q bad) b9 b3 b4 b5 c7 b6 b7 c3 b8 c6 c4
 .by_contra! bad
  exact uB0u (z:=q) a9 c5 c0 c1 b0 b1 b2 (uf9 q bad) b9 b3 b4 b5 c7 b6 b7 c3 c9 b8 d0 d5 c2
 .by_contra! bad
  exact uB0v (z:=q) (payR701764 q _s) (payR703362 q _s) (payR950000 q gate.ex78x0) c5 (LF6027 q _s) _g d6 d7 (atom34 q bad) c0 c1 b0 b1 b2 b9 b3 b4 b5 b6 b7 c3 b8 c6 c2 d1
 .by_contra! bad
  exact uB0w (z:=q) (payR701503 q _s) a9 e3 c5 c0 c1 b0 b1 b2 (ugA q bad) b9 b3 b4 b5 c7 b6 b7 c3 b8 c4 d5
 .by_contra! bad
  exact uB0x (z:=q) (LF6140 q _s) c8 (LF6027 q _s) (BF9015 q band) (BF9016 q band) (BF9008 q band) d6 b9 c5 c4 (atom11 q gate.crossFour73) d7 c0 c1 b0 b1 b2 d3 (ugL q bad) b3 b4 b5 c7 b6 b7 c3 c9 e0 b8 d0 c2
 .by_contra! bad
  exact uB0y (z:=q) (payR701764 q _s) (payR703362 q _s) (payR950000 q gate.ex78x0) _g d2 d4 c5 (LF6027 q _s) c6 c4 (BF9017 q gate.crossEven75) d6 d7 c0 c1 b0 b1 b2 (ugK q bad) b9 b3 b4 b5 b6 b7 c3 e0 b8 c2 d1
 .by_contra! bad
  exact uB0z (z:=q) (payR703362 q _s) _g c5 (LF6027 q _s) d6 c0 c1 b0 b1 b2 (ugJ q bad) b9 b3 b4 b5 c7 b6 b7 c3 b8 c6 c4 c2 d1
 .by_contra! bad
  exact uB00 (z:=q) e2 c6 c2 (BF9015 q band) (BF9016 q band) a9 e3 c5 c0 c1 b0 b1 b2 (ugC q bad) b9 b3 b4 b5 c7 b6 b7 c3 b8 c4 d5
 .by_contra! bad
  exact uB01 (z:=q) d7 b0 b1 d2 d8 b2 c8 e4 (ugE q bad) b3 b4 b5 b6 b7 d4 d9 b8 e1 c2 d1
 .by_contra! bad
  exact uBtH (z:=q) (payR950015 q gate.ex78x15) c4 _g0 (back77x140397 q _s) d8 d9 (uqA q b.hz) (uCJ1 q _s) (LF6027 q _s) b9 c9 (atom10 q gate.crossFour68) (BF9019 q band) e2 c5 c0 c1 b0 b1 d2 b2 c8 d3 (ugB q bad) b3 b4 b5 b6 b7 d4 b8 c6 d0 c2
 .by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  exact uB02 (z:=q) (atom4822 q badx23) _g0 e2 c2 (by change (q.x11+((-2)*q.x14+((-2)*q.x15+((-2)*q.x16+((-1)*q.x17+q.x18)))))<=0;dsimp only [q];linarith only [b.p16]) (LF6139 q _s) (LF6140 q _s) b2 c8 d3 (by change (-1)*q.dt<=0;norm_num[q]) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9005 q band) (ulDWide q b.n3 badx23) e0 e1 (uCJ1 q _s) (LF5161 q (by simpa only [q,shift76] using spprices)) a9 e3 c5 c0 c1 b0 b1 (uhRWide q b.n3 badx6) b9 b3 b4 b5 b6 b7 c3 c9 e5 b8 c4 d0 e6 d5
 .by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  exact uB03 (z:=q) (payR700316 q _s) (umf q badR) (LF6140 q _s) _g d6 e1 (LF6027 q _s) b9 c9 c4 (BF9019 q band) d7 c5 b0 b1 d2 d8 b2 c8 d3 (ugj q badL) b3 b4 b5 b6 b7 d4 d9 b8 c6 d0 c2 d1
theorem mova64 {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .a 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _g:=atom19 q gate.short41b
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have triple:=band.triple64x73 rfl
 have a8:=atom8 q gate.cross15
 have f3:=atom10 q gate.crossFour68
 have f5:=atom11 q gate.crossFour73
 have d9:=atom35 q fit.volume
 have b8:=atom65 q triple
 have b0:=udf q b.p15
 have b9:=ue8 q r.r3
 have e0:=udr q b.p10
 have c0:=ud8 q r.r0
 have c1:=uen q r.r4
 have e1:=ueo q b.p11
 have e2:=ueR q b.p17
 have c7:=ueE q r.r6
 have b1:=ume q cut
 have b2:=uej q band.cc
 have b3:=udW q r.dn
 have c9:=ugu q r.ht
 have c2:=udy q r.un
 have d0:=ufd q r.ha
 have f2:=ueb q band.cap
 have d2:=ufe q r.sn
 have b4:=um6 q fee
 have b5:=udX q b.p9
 have c6:=udY q b.p16
 have c3:=ud3 q b.p8
 have c4:=ueI q band.xx
 have b7:=udh q b.n0
 have c5:=ueh q b.n1
 have b6:=udt q b.n3
 have e3:=uCJ1 q prices
 have e4:=uAw5 q prices
 have d3:=uCKi q prices
 have d4:=uAxp q prices
 have e5:=uAyE q prices
 have d5:=uAyU q prices
 have d6:=uAy3 q prices
 have d7:=uAzI q prices
 constructor
 .by_contra! bad
  exact done30 (z:=q) (payR701764 q prices) (LF6139 q prices) (LF6140 q prices) (guard77x9640 q gate.nqFour76) (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (LF6032 q prices) (LF6027 q prices) _g b3 c3 (ueC q b.p14) b6 d4 (by change ((-20272)+(q.x4+q.x5))<=0;dsimp only [q];linarith only [fit.low]) (LF5259 q prices) a8 (BF8022 q band) (BF8030 q band) f3 (atom11 q gate.crossFour73) d9 b8 b0 b9 c0 c1 c7 b1 (ugDOld77 q mv.tn bad) b2 c9 c2 d0 d2 b4 b5 c6 c4 b7 c5 e3 d3
 .by_contra! bad
  exact done31 (z:=q) (payR701503 q prices) (payR701764 q prices) (payR950015 q gate.ex78x15) _g (LF6139 q prices) (uCFM q band) (BF8018 q band) (BF8021 q band) (BF8022 q band) (stairPrice77 q band) a8 b8 b0 e0 e1 e2 b1 (ugb q bad) b2 b3 c2 b4 b5 c3 c4 c5 b6 e4 d3 d4 e5
 .intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done32 (z:=q) (ueC q b.p14) (LF6033 q prices) (ug9 q b.p12) (uoP q b.r1) c6 (LF6032 q prices) (LF6035 q prices) (uwd q b.r2) (uiy q b.r0) (by change (384+((-3)*q.x15+(6*q.x19+4*q.xr)))<=0;dsimp only [q];linarith only [(band.cut64x73 rfl).2]) (by change (q.x11+((-2)*q.x14+((-2)*q.x15+((-2)*q.x16+((-1)*q.x17+q.x18)))))<=0;dsimp only [q];linarith only [b.p16]) (by have mn75:=band.mn;norm_num at mn75;change (128+((-1)*q.x15+2*q.x18))<=0;dsimp only [q];linarith only [mn75]) (by change ((-1)*q.x13+(q.x15+2*q.x16))<=0;dsimp only [q];linarith only [b.p13]) (by change (q.x13+((-1)*q.x15+(-2)*q.x16))<=0;dsimp only [q];linarith only [b.p13]) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9015 q band) (BF9016 q band) (BF9008 q band) (BF9021 q band) (BF9004 q band) e4 (uCIi q prices) b8 b0 e0 e1 e2 b1 b2 b3 c2 f2 b4 b5 c3 c4 b7 c5 b6 e3 d3 d4 e5 d5 d6 d7 (utf q ⟨ht,bad⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have triple:=band.triple64x73 rfl
   have d8:=atom17 q failB
   have b8:=atom65 q triple
   have b0:=udf q b.p15
   have b9:=ue8 q r.r3
   have c0:=ud8 q r.r0
   have c1:=uen q r.r4
   have b1:=ume q cut
   have e6:=ury q ri
   have c8:=uft q boost0
   have b2:=uej q band.cc
   have b3:=udW q r.dn
   have e7:=uiY q bound
   have e8:=uid q gm
   have f1:=ug3 q jn
   have d1:=uge q lm
   have b4:=um6 q fee
   have b5:=udX q b.p9
   have c3:=ud3 q b.p8
   have c4:=ueI q band.xx
   have b7:=udh q b.n0
   have c5:=ueh q b.n1
   have b6:=udt q b.n3
   have d6:=uAy3 q prices
   have d7:=uAzI q prices
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   exact done33 (z:=q) (payR1500019 q failB) (payR1601160 q prices) (uCJ1 q prices) (payR700107 q prices) (payR700113 q prices) (payR700114 q prices) (payR700316 q prices) (uk5 q r.r7) (uf5 q r.tn) (uCIi q prices) (LF6140 q prices) (LF6032 q prices) (LF6027 q prices) (LF6033 q prices) (by change (q.x13+((-1)*q.x15+(-2)*q.x16))<=0;dsimp only [q];linarith only [b.p13]) (LF6034 q prices) (ueR q b.p17) (LF6035 q prices) (atom4817 q failB) (atom4818 q bad8) (uAyU q prices) (ueC q b.p14) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (atom4819 q bad9) (atom0 q bad5) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9016 q band) (BF9008 q band) (BF9021 q band) (BF9004 q band) (BF9019 q band) (udr q b.p10) (ueE q r.r6) (udY q b.p16) (atom6 q bad6) (LF5260 q prices) (ug9 q b.p12) (by change ((-1)*q.x13+(q.x15+2*q.x16))<=0;dsimp only [q];linarith only [b.p13]) (by change (q.x11+((-2)*q.x14+((-2)*q.x15+((-2)*q.x16+((-1)*q.x17+q.x18)))))<=0;dsimp only [q];linarith only [b.p16]) (by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]) (LF5261 q prices) (ufd q r.ha) (ufe q r.sn) (by have mn75:=band.mn;norm_num at mn75;change (128+((-1)*q.x15+2*q.x18))<=0;dsimp only [q];linarith only [mn75]) (by change (384+((-3)*q.x15+(6*q.x19+4*q.xr)))<=0;dsimp only [q];linarith only [(band.cut64x73 rfl).2]) (BF8003 q geo.tr.1) (BF8023 q band) (atom2 q bad3) (atom7 q bad7) d8 b8 b0 b9 c0 c1 b1 e6 c8 b2 b3 e7 e8 f1 d1 b4 b5 c3 c4 b7 c5 b6 d6 d7
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have triple:=band.triple64x73 rfl
   have a8:=atom8 q gate.cross15
   have d8:=atom17 q failB
   have d9:=atom35 q fit.volume
   have f4:=atom43 q fit.area
   have b8:=atom65 q triple
   have b0:=udf q b.p15
   have b9:=ue8 q r.r3
   have c0:=ud8 q r.r0
   have c1:=uen q r.r4
   have c7:=ueE q r.r6
   have b1:=ume q cut
   have c8:=uft q boost0
   have b2:=uej q band.cc
   have b3:=udW q r.dn
   have e9:=ulq q jt
   have c9:=ugu q r.ht
   have c2:=udy q r.un
   have f0:=uiE q gn
   have d0:=ufd q r.ha
   have d1:=uge q lm
   have d2:=ufe q r.sn
   have b4:=um6 q fee
   have b5:=udX q b.p9
   have c6:=udY q b.p16
   have b7:=udh q b.n0
   have b6:=udt q b.n3
   have d5:=uAyU q prices
   by_contra! bad
   exact done34 (z:=q) a8 d8 d9 f4 b8 b0 b9 c0 c1 c7 b1 (ugM q bad) c8 b2 b3 e9 c9 c2 f0 d0 d1 d2 b4 b5 c6 b7 b6 d5
theorem uDfO {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _s:=by simpa only [q,shift76] using prices
 have _g:=atom11130 q gate.crossEven73x77
 have _g0:=atom11 q gate.crossFour73
 have ht:(0:ℚ)=0:=rfl
 have shift:x 11+4<=x 1+x 13\/x 11+2<=2*x 12+2*x 13:=by
  rcases geo.degrees.shifted with e|e
  .left
   unfold terminalSmall.ut8 at e
   linear_combination e
  .right
   unfold terminalSmall.umR at e
   linear_combination e
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have e0:=atom10 q gate.crossFour68
 have f4:=atom11 q gate.crossFour73
 have d4:=atom12 q gate.cross3
 have d6:=atom13 q gate.crossEven73
 have e1:=atom19 q gate.short41b
 have e7:=atom20 q gate.wr72
 have c5:=atom30 q fine512
 have e8:=udf q b.p15
 have e9:=udr q b.p10
 have e2:=ug9 q b.p12
 have b5:=ueo q b.p11
 have b0:=ueR q b.p17
 have b6:=uiy q b.r0
 have d0:=uoP q b.r1
 have b7:=uiz q b.r3
 have b8:=um4 q cut
 have c3:=unM q mn
 have e3:=uAZo q le
 have d1:=uej q band.cc
 have b1:=udW q (le_refl 0)
 have d7:=uf5 q (le_refl 0)
 have b2:=ui6 q ht
 have b3:=udy q (le_refl 0)
 have c1:=udX q b.p9
 have b4:=udY q b.p16
 have b9:=uhS q b.p13
 have c2:=ueC q b.p14
 have f0:=uuE q rfl
 have c6:=ug5 q rfl
 have c0:=udh q b.n0
 have c9:=udt q b.n3
 have d8:=give29 q _s
 have e4:=give60 q _s
 have c4:=give76 q _s
 have e5:=uCI8 q _s rfl (by norm_num [q])
 have c7:=uCJQ q _s rfl
 have d9:=uCJU q _s rfl
 have d5:=uAwv q _s
 have d2:=uAyZ q _s
 have c8:=uAyu q _s
 have f1:=uAzL q _s
 have f2:=uwv q shift
 have e6:=u4T q geo.tr.1
 have f3:=uyj q geo.tr.1
 have d3:=uCFb q band
 constructor
 .by_contra! bad
  exact uB04 (z:=q) d2 a8 e0 c5 b5 b0 b6 b7 b8 (ugS q bad) d1 b1 b2 b3 c1 b4 b9 c6 c9 d8 c4 c7
 .by_contra! bad
  exact uB05 (z:=q) (LF6068 q _s) (LF6269 q _s) d7 c0 (ueh q b.n1) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨rfl,rfl,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (LF5162 q _s) (LF5163 q _s) a9 c5 b5 b0 b6 b7 b8 c3 (uf9 q bad) b1 b2 b3 c1 b4 b9 c2 c6 e4 c4 c7 d9
 .by_contra! bad
  exact uB06 (z:=q) (payR1003150 q _s) (ueh q b.n1) (LF6068 q _s) d3 d6 c0 d2 (LF5165 q _s) d4 c5 (atom34 q bad) b5 b0 b6 d0 b7 b8 c3 b1 b2 b3 b4 b9 c2 c9 c4 d5 c8
 .by_contra! bad
  exact uB07 (z:=q) (payR950017 q gate.ex78x17) c5 d8 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨rfl,rfl,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (LF5162 q _s) (LF5164 q _s) a9 e7 b5 b0 b6 b7 b8 c3 (ugA q bad) b1 b2 b3 c1 b4 b9 c2 c6 c0 c4 c7 c8
 .by_contra! bad
  exact uB08 (z:=q) (payR950010 q gate.ex78x10) (LF6068 q _s) d4 d6 c5 c1 d5 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨rfl,rfl,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (LF5162 q _s) (LF5165 q _s) a9 _g0 b5 b0 b6 d0 b7 b8 c3 (ugL q bad) b1 b2 b3 b4 b9 c2 f0 c0 c4 e5 c8
 .by_contra! bad
  exact uB09 (z:=q) (payR1003150 q _s) d2 _g (LF6068 q _s) (ueh q b.n1) (LF5162 q _s) (LF5165 q _s) d3 d4 d6 c5 b5 b0 b6 d0 b7 b8 c3 (ugK q bad) b1 b2 b3 b4 b9 c2 c0 c9 d5
 .by_contra! bad
  exact uB1A (z:=q) (payR1003150 q _s) (payR950000 q gate.ex78x0) _g (boost77x151043 q (by simpa only [q,mul_zero,add_zero] using prices)) (LF6068 q _s) d0 d1 c0 (LF5165 q _s) d4 c5 b5 b0 b6 b7 b8 c3 (ugJ q bad) b1 b2 b3 c1 b4 b9 c2 c9 c4 d5 c8
 .by_contra! bad
  exact uB1B (z:=q) a8 (LF5164 q _s) a9 e1 c5 b5 b0 b6 b7 b8 (ugC q bad) d1 b1 b2 b3 c1 b4 b9 c6 c0 d8 c4 c7
 .by_contra! bad
  exact uB1C (z:=q) d4 c5 c9 (LF5162 q _s) (LF5165 q _s) e3 e6 a9 e0 d6 e1 e2 b5 b0 b6 d0 b7 b8 c3 (ugE q bad) d1 b1 d7 b2 b3 c1 b4 b9 c2 c6 c0 e5 c7 d2 c8 d3 f3
 .by_contra! bad
  exact uBtI (z:=q) b6 c5 c4 a8 (LF5164 q _s) d1 e0 _g0 d4 d6 e1 e2 b5 b0 d0 b7 b8 c3 (ugB q bad) e3 b1 b2 b3 c1 b4 b9 c2 c6 c0 c9 c7 d9 d2 c8 f1 f2 e6
 .by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  exact uB1D (z:=q) (atom4823 q badx6) (LF6268 q _s) (atom18 q gate.short63) (ud3 q b.p8) (LF6068 q _s) (LF6269 q _s) (LF6270 q _s) e4 (LF6271 q _s) e7 d7 c5 (LF5163 q _s) (ueh q b.n1) (LF5164 q _s) d3 a9 e8 e9 b5 b0 b6 b8 c3 (uhRWide q b.n3 badx6) b1 b2 b3 c1 b4 c2 c6 c0 c4 c7 d9 c8
 .by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  exact uB1E (z:=q) d6 c9 d4 c5 b0 b7 (umf q badR) (ugj q badL) d1 b1 b2 b3 c1 b4 b9 c2 c6 c0 c7 d5 d2 c8
theorem uCX8 {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have shift:x 11+4<=x 1+x 13\/x 11+2<=2*x 12+2*x 13:=by
  rcases geo.degrees.shifted with e|e
  .left
   unfold terminalSmall.ut8 at e
   linear_combination e
  .right
   unfold terminalSmall.umR at e
   linear_combination e
 have fst:2*(x 17+x 14)<=2*x 16+x 1-4\/4*(x 17+x 14)<=4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
  rcases mv.roof.fst with e|e
  .left
   linear_combination e+mv.roof.low
  .right
   linear_combination e+3*mv.roof.low
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have a8:=atom8 q gate.cross15
 have d8:=atom10 q gate.crossFour68
 have h0:=atom11 q gate.crossFour73
 have d9:=atom13 q gate.crossEven73
 have g6:=atom19 q gate.short41b
 have g7:=atom21 q fit.spread
 have e1:=atom30 q fine512
 have g8:=atom35 q fit.volume
 have e4:=udf q b.p15
 have d0:=udr q b.p10
 have d1:=ug9 q b.p12
 have b7:=ud8 q r.r0
 have c6:=uen q r.r4
 have c7:=ueo q b.p11
 have c0:=ueR q b.p17
 have b0:=ueE q r.r6
 have b1:=uk5 q r.r7
 have b2:=um4 q cut
 have c1:=unM q mn
 have e7:=u3r q ri
 have b3:=udW q r.dn
 have c8:=ugu q r.ht
 have b4:=udy q r.un
 have e2:=ujs q r.ixn
 have b8:=ufd q r.ha
 have b9:=ufe q r.sn
 have c2:=udX q b.p9
 have b5:=udY q b.p16
 have c3:=uhS q b.p13
 have b6:=ueC q b.p14
 have c9:=udh q b.n0
 have c4:=ueh q b.n1
 have c5:=udt q b.n3
 have f5:=give29 q prices
 have d5:=uAwh q prices
 have f6:=uAwv q prices
 have f8:=uCLC q prices
 have d6:=uAyR q prices
 have g0:=uAyZ q prices
 have e3:=uAyu q prices
 have g1:=uAzL q prices
 have d7:=uwu q fst
 have g2:=uwv q shift
 have g3:=uCGC q geo.tr.1
 constructor
 .by_contra! bad
  exact done35 (z:=q) (payR1646020 q prices) (payR950013 q gate.ex78x13) c4 (guard77x9640 q gate.nqFour76) (ugD77 q mv.tn bad) c2 c5 (LF5162 q prices) (LF6272 q prices) (LF6068 q prices) (BF9010 q band) d8 (atom11 q gate.crossFour73) e1 b7 c6 c0 b0 b1 b2 c1 (ugDOld77 q mv.tn bad) b3 c8 b4 b8 b9 b5 c3 b6 c9 g0 g1
 .by_contra! bad
  exact done36 (z:=q) (uiy q b.r0) (uiz q b.r3) e1 c4 (by change (-1)*q.dt<=0;dsimp only [q];linarith only [mv.tn]) (LF5162 q prices) a8 g6 c7 c0 b0 b1 b2 c1 (ugb q bad) e7 b3 c8 b4 e2 c2 b5 c3 b6 c5 d5 e3
 .intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done37 (z:=q) (atom12 q gate.cross3) (uf5 q r.tn) (give76 q prices) (atom11130 q gate.crossEven73x77) (LF5165 q prices) (LF5263 q prices) (uej q band.cc) (LF5262 q prices) (LF6068 q prices) (uiy q b.r0) (uiz q b.r3) (by change ((-108829)+(q.x1+((-1)*q.x27+(q.x4+q.x5))))<=0;dsimp only [q];linarith only [fit.gap]) (ue8 q r.r3) c6 (uft q boost0) (uiY q bound) b8 b9 (by change (q.boost+(-50)*q.dt)<=0;dsimp only [q];linarith only [boostT]) b7 (uADr q r.r1) (BF8033 q band) d8 d9 g7 e1 g8 e4 d0 d1 c7 c0 b0 b1 b2 c1 b3 b4 e2 c2 b5 c3 b6 c9 c4 c5 f5 f6 f8 d6 e3 d7 g2 g3 (uhm q ⟨ht,bad⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have fst:2*(x 17+x 14)<=2*x 16+x 1-4\/4*(x 17+x 14)<=4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
    rcases mv.roof.fst with e|e
    .left
     linear_combination e+mv.roof.low
    .right
     linear_combination e+3*mv.roof.low
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have g5:=atom12 q gate.cross3
   have d9:=atom13 q gate.crossEven73
   have e0:=atom17 q failB
   have e5:=ue8 q r.r3
   have d0:=udr q b.p10
   have e6:=uADr q r.r1
   have d1:=ug9 q b.p12
   have b7:=ud8 q r.r0
   have c7:=ueo q b.p11
   have c0:=ueR q b.p17
   have b0:=ueE q r.r6
   have b1:=uk5 q r.r7
   have b2:=um4 q cut
   have d2:=uft q boost0
   have e8:=uej q band.cc
   have b3:=udW q r.dn
   have e9:=uiY q bound
   have f0:=uid q gm
   have b4:=udy q r.un
   have b8:=ufd q r.ha
   have f3:=ug3 q jn
   have d3:=umJ q ln
   have b9:=ufe q r.sn
   have c2:=udX q b.p9
   have b5:=udY q b.p16
   have b6:=ueC q b.p14
   have c9:=udh q b.n0
   have c4:=ueh q b.n1
   have c5:=udt q b.n3
   have d4:=give21 q prices
   have f9:=uCLE q prices
   have d6:=uAyR q prices
   have d7:=uwu q fst
   have g4:=uCGD q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   exact done38 (z:=q) (payR1006960 q prices) (payR1500019 q failB) (payR2314650 q prices) (ugu q r.ht) (uge q lm) (atom140972 q gate.crossRear9) (boost77x158327 q prices) (half77 q band) (atom4817 q failB) (LF6068 q prices) (uiy q b.r0) (atom30 q fine512) (LF5262 q prices) (unM q (by have v75:=band.mn;norm_num at v75;exact v75)) (atom3 q bad4) (LF5263 q prices) (LF5165 q prices) (atom2 q bad3) (atom6 q bad6) (atom7 q bad7) g5 d9 e0 e5 d0 e6 d1 b7 c7 c0 b0 b1 b2 d2 e8 b3 e9 f0 b4 b8 f3 d3 b9 c2 b5 b6 c9 c4 c5 d4 f9 d6 d7 g4
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a9:=atom9 q gate.crossPlus73
   have d8:=atom10 q gate.crossFour68
   have e0:=atom17 q failB
   have g9:=atom43 q fit.area
   have b7:=ud8 q r.r0
   have c6:=uen q r.r4
   have b0:=ueE q r.r6
   have b1:=uk5 q r.r7
   have b2:=um4 q cut
   have c1:=unM q mn
   have d2:=uft q boost0
   have b3:=udW q r.dn
   have f1:=ulq q jt
   have c8:=ugu q r.ht
   have b4:=udy q r.un
   have f2:=uiE q gn
   have b8:=ufd q r.ha
   have d3:=umJ q ln
   have f4:=uge q lm
   have b9:=ufe q r.sn
   have b5:=udY q b.p16
   have c3:=uhS q b.p13
   have b6:=ueC q b.p14
   have d4:=give21 q prices
   have d5:=uAwh q prices
   have f7:=uCK5 q prices
   by_contra! bad
   exact done39 (z:=q) (payR1006960 q prices) (ueR q b.p17) (payR2314650 q prices) (udX q b.p9) (payR950014 q gate.ex78x14) (payR950015 q gate.ex78x15) (uz4 q r.r5) (atom4817 q failB) (guard77x9640 q gate.nqFour76) (half77 q band) (atom12 q gate.cross3) (udh q b.n0) (give76 q prices) (LF6068 q prices) (LF6136 q prices) (uADr q r.r1) (uej q band.cc) (by change ((-1)*q.x13+(q.x15+2*q.x16))<=0;dsimp only [q];linarith only [b.p13]) (LF5263 q prices) (ue8 q r.r3) (uwu q fst) (uwv q shift) (uCGD q band) (uwd q b.r2) (uiY q bound) (atom30 q fine512) (uAyR q prices) (by change ((-20272)+(q.x4+q.x5))<=0;dsimp only [q];linarith only [fit.low]) (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (LF5162 q prices) (LF5165 q prices) (by change (-1)*q.j<=0;dsimp only [q];linarith only [jn]) a9 d8 e0 g9 b7 c6 b0 b1 b2 c1 (ugM q bad) d2 b3 f1 c8 b4 f2 b8 d3 f4 b9 b5 c3 b6 d4 d5 f7
theorem uDfP {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:upy x) (le:uo1 x)
 (aux:T60.uAYk 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) z (x 15) (x 16) (x 17) (x 19))
 (w:upH .even 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
 obtain ⟨joint,cr,band,⟨flat,bill⟩,prices⟩:=aux.2 (by decide)
 let xr:ℚ:=0
 let sr:ℚ:=0
 have fee:Fee53 .even ((x 18-x 19)/2) (x 15-2*x 19) 0 sr:=rfl
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _s:=by simpa only [q,shift76] using prices
 have _g:=atom11130 q gate.crossEven73x77
 have _g0:=BF9017 q gate.crossEven75
 have _g1:=atom18 q gate.short63
 have eb76:F9045 q:=by cases flat with | false => right;have e:=bill ⟨0,0,0,50000000,0,0,0,0,-50000000,50000000,50000000,-100000000⟩ (by exact ⟨by intro h;first | contradiction | decide,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (1048578+((-4)*q.x15+((-2)*q.x16+((-3)*q.x17+(2*q.x18+(q.x19+((-2)*q.x27+((-4)*q.x4+((-4)*q.x5+2*q.x8)))))))))<=0;dsimp only [q];linarith only [e] | true => left;have e:=bill ⟨-100000000,0,25000000,25000000,0,-25000000,25000000,0,0,0,-50000000,0⟩ (by exact ⟨by intro h;first | contradiction | decide,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (1048576+((-2)*q.cr+((-1)*q.x10+((-2)*q.x14+((-2)*q.x15+((-2)*q.x17+(q.x18+(q.x19+(4*q.x27+(-8)*q.x4)))))))))<=0;dsimp only [q];linarith only [e]
 have ht:(0:ℚ)=0:=rfl
 have shift:x 11+4<=x 1+x 13\/x 11+2<=2*x 12+2*x 13:=by
  rcases geo.degrees.shifted with e|e
  .left
   unfold terminalSmall.ut8 at e
   linear_combination e
  .right
   unfold terminalSmall.umR at e
   linear_combination e
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine128:=band.fine (by decide)
 have a9:=atom9 q gate.crossPlus73
 have e7:=atom10 q gate.crossFour68
 have f2:=atom11 q gate.crossFour73
 have e3:=atom12 q gate.cross3
 have d4:=atom13 q gate.crossEven73
 have e8:=atom19 q gate.short41b
 have e9:=atom20 q gate.wr72
 have c5:=atom28 q fine128
 have d7:=udf q b.p15
 have d8:=udr q b.p10
 have d1:=ug9 q b.p12
 have b0:=ueo q b.p11
 have b1:=ueR q b.p17
 have b2:=uiy q b.r0
 have d9:=uoP q b.r1
 have c2:=uiz q b.r3
 have b3:=umS q cut
 have c6:=uoQ q mn
 have e0:=u3r q ri
 have c0:=uej q band.cc
 have b4:=udW q (le_refl 0)
 have b5:=ui6 q ht
 have b6:=udy q (le_refl 0)
 have c7:=ueb q band.cap
 have b7:=udX q b.p9
 have b8:=udY q b.p16
 have c1:=uhS q b.p13
 have c3:=ueC q b.p14
 have f0:=uqA q b.hz
 have b9:=udh q b.n0
 have d5:=ueh q b.n1
 have c8:=udt q b.n3
 have c9:=give75 q _s
 have d0:=uAwQ q _s
 have e4:=uCLK q _s
 have d2:=uAxx q _s
 have c4:=uAx9 q _s
 have e1:=uCLs q _s
 have e2:=uAzD q _s
 have d6:=uwv q shift
 have e5:=u4T q geo.tr.1
 have f1:=uyj q geo.tr.1
 have e6:=uAAm q band
 have d3:=uCFc q band
 constructor
 .by_contra! bad
  exact uB1F (z:=q) e7 e8 c5 b0 b1 b2 c2 b3 (ugS q bad) c0 b4 b5 b6 b7 b8 c1 b9 c8 c9 c4
 .by_contra! bad
  exact uB1G (z:=q) _g1 (uf5 q (le_refl 0)) (LF6207 q _s) b9 (LF5166 q _s) c3 c4 d5 (BF9028 q band) a9 e9 c5 b0 b1 b2 c2 b3 (uf9 q bad) c0 b4 b5 b6 c7 b7 b8 c1 c9 d0 e4
 .by_contra! bad
  exact uB1H (z:=q) (payR902120 q _s) (uiN q b.p16) (uuE q rfl) (LF6207 q _s) _g (boost77x20933 q (by simpa only [q,mul_zero,add_zero] using prices) rfl (by norm_num [q])) (usA q geo.tr.2) (u2A q geo.tr.1) (uCEl q band) (uCEm q band) (uAvb q band) e6 (uAeu q geo.tr.1) (BF8048 q band) (BF9039 q band) (by change (-1)*q.dt<=0;norm_num[q]) (LF6145 q _s) (LF6144 q _s) d5 e0 d7 d8 (ud3 q b.p8) (LF6204 q _s) e2 (LF6205 q _s) _g0 eb76 e3 c6 b7 (LF5036 q _s) (LF5035 q _s) c7 (LF5038 q _s) d1 c3 c9 d6 d3 d4 c5 (atom34 q bad) b0 b1 b2 d9 c2 b3 c0 b4 b5 b6 b8 c1 b9 c8 d0 d2 e1
 .by_contra! bad
  exact uB1I (z:=q) (payR1400003 q gate.short63) (payR950017 q gate.ex78x17) a9 e9 b0 b1 b2 c2 b3 (ugA q bad) c0 b4 b5 b6 c7 b7 b8 c1 b9 c9 e4 c4
 .by_contra! bad
  exact uB1J (z:=q) (payR1649410 q _s) (payR950012 q gate.ex78x12) (payR950013 q gate.ex78x13) (atom11 q gate.crossFour73) e3 b0 b1 b2 c2 b3 c6 (ugL q bad) b4 b5 b6 c7 b7 b8 c1 c3 b9 d0 c4
 .by_contra! bad
  exact uB1K (z:=q) (payR902120 q _s) (payR950000 q gate.ex78x0) (payR950005 q gate.ex78x5) (payR950006 q gate.ex78x6) _g (LF6144 q _s) e0 c9 (LF6145 q _s) _g0 eb76 d8 e3 c6 (by change (q.x11+((-2)*q.x14+((-2)*q.x15+((-2)*q.x16+((-1)*q.x17+q.x18)))))<=0;dsimp only [q];linarith only [b.p16]) (LF5035 q _s) c7 (by change (-1)*q.dt<=0;norm_num[q]) (LF5038 q _s) (LF5036 q _s) d1 (LF5039 q _s) d7 b7 (ud3 q b.p8) d5 c3 (uwd q b.r2) d6 d3 (BF8003 q geo.tr.1) (BF8004 q geo.tr.2) (BF8034 q band) (BF8039 q band) (BF8037 q band) d4 c5 b0 b1 b2 d9 c2 b3 (ugK q bad) c0 b4 b5 b6 b8 c1 b9 c8 d0 d2 e1
 .by_contra! bad
  exact uB1L (z:=q) (payR902120 q _s) (payR950005 q gate.ex78x5) d7 d8 d6 e0 b7 d5 (LF6205 q _s) (LF6144 q _s) d1 c7 c3 c9 d0 e2 (by change ((-1)*q.x13+(q.x15+2*q.x16))<=0;dsimp only [q];linarith only [b.p13]) eb76 e3 d4 c5 b0 b1 b2 d9 c2 b3 (ugJ q bad) c0 b4 b5 b6 b8 c1 b9 c8 d2 e1
 .by_contra! bad
  exact uB1M (z:=q) (payR1400001 q gate.wr72) (payR1649410 q _s) (payR950017 q gate.ex78x17) e7 e8 c5 b0 b1 b2 c2 b3 (ugC q bad) c0 b4 b5 b6 b7 b8 c1 b9 c8 c9 c4
 .by_contra! bad
  exact uB1N (z:=q) d4 c5 d1 b0 b1 b2 c2 b3 c6 (ugE q bad) e0 c0 b4 b5 b6 b7 b8 c3 b9 d2 c4 e2 f1
 .by_contra! bad
  exact uBtJ (z:=q) e7 d4 e8 c5 d1 b0 b1 b2 d9 b3 c6 (ugB q bad) c0 b4 b5 b6 b7 b8 c1 c3 f0 b9 c8 d2 c4 e2 d6 e5
 .by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  exact uB1O (z:=q) c7 (guard77x9642 q gate.cross22) (LF6207 q _s) d4 (LF5038 q _s) (by change (q.x11+((-2)*q.x14+((-2)*q.x15+((-2)*q.x16+((-1)*q.x17+q.x18)))))<=0;dsimp only [q];linarith only [b.p16]) c1 (atom4823 q badx6) _g1 c4 (LF6208 q _s) d6 e5 (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9028 q band) (BF9048 q band) (BF9044 q band) (BF9018 q band) eb76 d0 (by change (-1)*q.dt<=0;norm_num[q]) (LF5166 q _s) (ud3 q b.p8) c0 d3 (BF8039 q band) a9 e9 c5 d7 d8 b0 b1 b2 b3 c6 (uhRWide q b.n3 badx6) b4 b5 b6 b7 b8 c3 b9 d5 e4 d3 e6
 .by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  exact uB1P (z:=q) (payR902120 q _s) (uuE q rfl) _g (boost77x20933 q (by simpa only [q,mul_zero,add_zero] using prices) rfl (by norm_num [q])) e3 b0 b2 b3 c6 c4 (LF5036 q _s) d1 e5 d4 c5 b1 c2 (umf q badR) (ugj q badL) c0 b4 b5 b6 b7 b8 c1 c3 b9 c8 d0 d2 e1
theorem uCX9 {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:upy x) (le:uo1 x)
 (aux:T60.uAYk 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) z (x 15) (x 16) (x 17) (x 19))
 (w:upH .even 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,band,⟨flat,bill⟩,prices⟩:=aux.2 (by decide)
 let xr:ℚ:=0
 let sr:ℚ:=0
 have fee:Fee53 .even ((x 18-x 19)/2) (x 15-2*x 19) 0 sr:=rfl
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _g:=guard77x9640 q gate.nqFour76
 have _g0:=atom11 q gate.crossFour73
 have eb76:F9045 q:=by cases flat with | false => right;have e:=bill ⟨0,0,0,50000000,0,0,0,0,-50000000,50000000,50000000,-100000000⟩ (by exact ⟨by intro h;first | contradiction | decide,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (1048578+((-4)*q.x15+((-2)*q.x16+((-3)*q.x17+(2*q.x18+(q.x19+((-2)*q.x27+((-4)*q.x4+((-4)*q.x5+2*q.x8)))))))))<=0;dsimp only [q];linarith only [e] | true => left;have e:=bill ⟨-100000000,0,25000000,25000000,0,-25000000,25000000,0,0,0,-50000000,0⟩ (by exact ⟨by intro h;first | contradiction | decide,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (1048576+((-2)*q.cr+((-1)*q.x10+((-2)*q.x14+((-2)*q.x15+((-2)*q.x17+(q.x18+(q.x19+(4*q.x27+(-8)*q.x4)))))))))<=0;dsimp only [q];linarith only [e]
 have shift:x 11+4<=x 1+x 13\/x 11+2<=2*x 12+2*x 13:=by
  rcases geo.degrees.shifted with e|e
  .left
   unfold terminalSmall.ut8 at e
   linear_combination e
  .right
   unfold terminalSmall.umR at e
   linear_combination e
 have fst:2*(x 17+x 14)<=2*x 16+x 1-4\/4*(x 17+x 14)<=4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
  rcases mv.roof.fst with e|e
  .left
   linear_combination e+mv.roof.low
  .right
   linear_combination e+3*mv.roof.low
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine128:=band.fine (by decide)
 have a8:=atom8 q gate.cross15
 have e3:=atom10 q gate.crossFour68
 have h6:=atom11 q gate.crossFour73
 have h7:=atom12 q gate.cross3
 have e6:=atom13 q gate.crossEven73
 have h8:=atom19 q gate.short41b
 have e8:=atom21 q fit.spread
 have d1:=atom28 q fine128
 have e4:=atom35 q fit.volume
 have e5:=atom43 q fit.area
 have f7:=udf q b.p15
 have d2:=udr q b.p10
 have d3:=ug9 q b.p12
 have c1:=ud8 q r.r0
 have d4:=uen q r.r4
 have c8:=ueo q b.p11
 have c2:=ueR q b.p17
 have b0:=ueE q r.r6
 have b1:=uk5 q r.r7
 have b2:=umS q cut
 have c3:=uoQ q mn
 have e9:=u3r q ri
 have b3:=uej q band.cc
 have b4:=udW q r.dn
 have f0:=uf5 q r.tn
 have d6:=ugu q r.ht
 have b5:=udy q r.un
 have f1:=ujs q r.ixn
 have c4:=ufd q r.ha
 have f2:=ueb q band.cap
 have c5:=ufe q r.sn
 have c9:=udX q b.p9
 have b6:=udY q b.p16
 have g3:=ujf q b.p13
 have b7:=uhS q b.p13
 have b8:=ueC q b.p14
 have c0:=udh q b.n0
 have c6:=ueh q b.n1
 have b9:=udt q b.n3
 have g4:=uAwQ q prices
 have d9:=uAwY q prices
 have c7:=uAfh q prices
 have e0:=uAwt q prices
 have e1:=uAxm q prices
 have f3:=uAxx q prices
 have g7:=uAzD q prices
 have f4:=uAez q band
 have e2:=u0O q band
 have d0:=uwu q fst
 have f5:=uwv q shift
 have f6:=uCGE q band
 have g8:=uCGF q band
 have g9:=u4T q geo.tr.1
 have h0:=uAAn q geo.tr.2
 constructor
 .by_contra! bad
  exact done40 (z:=q) (payR904104 q prices) _g b9 (LF6205 q prices) (LF6204 q prices) (LF6260 q prices) (BF9028 q band) c3 c6 (LF5264 q prices) (LF5265 q prices) (LF5266 q prices) (uADr q r.r1) (atom9 q gate.crossPlus73) (by change (3+(7*q.ix+((-2)*q.x1+2*q.x13)))<=0;dsimp only [q];linarith only [mv.roof.lq]) (LF5036 q prices) b8 (ue8 q r.r3) f4 d0 f5 f6 (BF8037 q band) e3 _g0 d1 e4 e5 c1 d4 c2 b0 b1 b2 (ugDOld77 q mv.tn bad) b3 b4 d6 b5 c4 c5 b6 b7 c0 g7
 .by_contra! bad
  exact done41 (z:=q) f0 b8 (LF6145 q prices) (LF6207 q prices) (uCEl q band) (uiy q b.r0) (uiz q b.r3) b2 d1 b3 b4 b5 f2 c6 f3 a8 (LF5265 q prices) h8 e5 c8 c2 b0 b1 c3 (ugb q bad) e9 f1 c9 b6 b7 b9
 .intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done42 (z:=q) (LF6145 q prices) (LF6207 q prices) _g (guard77x9642 q gate.cross22) (atom11130 q gate.crossEven73x77) c3 (uiz q b.r3) (uiy q b.r0) (by change ((-108829)+(q.x1+((-1)*q.x27+(q.x4+q.x5))))<=0;dsimp only [q];linarith only [fit.gap]) (LF5035 q prices) a8 e3 _g0 h7 e6 e8 d1 e4 f7 d2 d3 c8 c2 b0 b1 b2 e9 b3 b4 f0 b5 f1 f2 c9 b6 g3 b7 b8 c0 c6 b9 g4 d9 c7 e0 e1 f3 d0 f5 f6 f4 g8 e2 g9 h0 (utf q ⟨ht,bad⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have fst:2*(x 17+x 14)<=2*x 16+x 1-4\/4*(x 17+x 14)<=4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
    rcases mv.roof.fst with e|e
    .left
     linear_combination e+mv.roof.low
    .right
     linear_combination e+3*mv.roof.low
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine128:=band.fine (by decide)
   have h6:=atom11 q gate.crossFour73
   have e6:=atom13 q gate.crossEven73
   have e7:=atom17 q failB
   have e8:=atom21 q fit.spread
   have d1:=atom28 q fine128
   have e4:=atom35 q fit.volume
   have f8:=ue8 q r.r3
   have d2:=udr q b.p10
   have f9:=uADr q r.r1
   have d3:=ug9 q b.p12
   have c1:=ud8 q r.r0
   have c8:=ueo q b.p11
   have c2:=ueR q b.p17
   have b0:=ueE q r.r6
   have b1:=uk5 q r.r7
   have b2:=umS q cut
   have c3:=uoQ q mn
   have d5:=uft q boost0
   have b3:=uej q band.cc
   have b4:=udW q r.dn
   have g0:=uid q gm
   have b5:=udy q r.un
   have c4:=ufd q r.ha
   have d7:=ug3 q jn
   have g2:=umJ q ln
   have d8:=uge q lm
   have c5:=ufe q r.sn
   have c9:=udX q b.p9
   have b6:=udY q b.p16
   have b7:=uhS q b.p13
   have b8:=ueC q b.p14
   have c0:=udh q b.n0
   have c6:=ueh q b.n1
   have b9:=udt q b.n3
   have d9:=uAwY q prices
   have c7:=uAfh q prices
   have e0:=uAwt q prices
   have e1:=uAxm q prices
   have e2:=u0O q band
   have d0:=uwu q fst
   have h3:=uAvk q band
   have h4:=uAvl q band
   have h5:=uCGG q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   exact done43 (z:=q) (payR1227160 q prices) (payR1500019 q failB) (payR950001 q gate.ex78x1) (payR950013 q gate.ex78x13) (uwd q b.r2) (atom4818 q bad8) (LF5035 q prices) (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) (boost77x20425 q prices) (boost77x25472 q prices) (boost77x39601 q prices) (atom140972 q gate.crossRear9) (boost77x160522 q prices) (uAet q band) (span128x77 q band) (LF6244 q prices) (atom4817 q failB) (LF6245 q prices) (udf q b.p15) (atom43 q fit.area) (by change ((-108829)+(q.x1+((-1)*q.x27+(q.x4+q.x5))))<=0;dsimp only [q];linarith only [fit.gap]) (by change ((-32500)+(2*q.x1+((-3)*q.x27+(4*q.x4+4*q.x5))))<0;dsimp only [q];linarith only [fit.width]) (ugu q r.ht) (BF9039 q band) (BF9060 q band) (BF9057 q band) (BF9020 q band) eb76 (atom12 q gate.cross3) (uiy q b.r0) (uiz q b.r3) (ujs q r.ixn) (by change ((-1)*q.db+q.du)<=0;dsimp only [q];linarith only [bound]) (LF5036 q prices) (LF5037 q prices) (atom3 q bad4) (atom0 q bad5) (LF5038 q prices) (LF5039 q prices) (BF8004 q geo.tr.2) (BF8009 q band) (BF8010 q band) (BF8011 q band) (atom2 q bad3) (atom5 q bad0) (atom6 q bad6) (atom7 q bad7) (atom11 q gate.crossFour73) e6 e7 e8 d1 e4 f8 d2 f9 d3 c1 c8 c2 b0 b1 b2 c3 d5 b3 b4 g0 b5 c4 d7 g2 d8 c5 c9 b6 b7 b8 c0 c6 b9 d9 c7 e0 e1 d0 h3 h4 h5 e2
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have e3:=atom10 q gate.crossFour68
   have e7:=atom17 q failB
   have e5:=atom43 q fit.area
   have c1:=ud8 q r.r0
   have d4:=uen q r.r4
   have b0:=ueE q r.r6
   have b1:=uk5 q r.r7
   have b2:=umS q cut
   have d5:=uft q boost0
   have b3:=uej q band.cc
   have b4:=udW q r.dn
   have d6:=ugu q r.ht
   have b5:=udy q r.un
   have g1:=uiE q gn
   have c4:=ufd q r.ha
   have d7:=ug3 q jn
   have d8:=uge q lm
   have c5:=ufe q r.sn
   have b6:=udY q b.p16
   have b7:=uhS q b.p13
   have b8:=ueC q b.p14
   have c0:=udh q b.n0
   have b9:=udt q b.n3
   have g5:=uCIm q prices
   have c7:=uAfh q prices
   have g6:=uAx9 q prices
   by_contra! bad
   exact done44 (z:=q) (ueR q b.p17) (uiz q b.r3) (atom28 q fine128) (ueb q band.cap) (udX q b.p9) (by change ((-20272)+(q.x4+q.x5))<=0;dsimp only [q];linarith only [fit.low]) (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (LF5036 q prices) e3 e7 e5 c1 d4 b0 b1 b2 (ugM q bad) d5 b3 b4 d6 b5 g1 c4 d7 d8 c5 b6 b7 b8 c0 b9 g5 c7 g6
theorem uDfQ {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _s:=by simpa only [q,shift76] using prices
 have _g:=atom11 q gate.crossFour73
 have _g0:=atom18 q gate.short63
 have _g1:=BF9002 q geo.tr.1
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine2048:=band.fine2048 (by decide)
 have a9:=atom9 q gate.crossPlus73
 have e1:=atom10 q gate.crossFour68
 have e4:=atom11 q gate.crossFour73
 have c9:=atom12 q gate.cross3
 have d7:=atom13 q gate.crossEven73
 have d8:=atom19 q gate.short41b
 have d9:=atom20 q gate.wr72
 have c4:=atom31 q fine2048
 have e2:=udf q b.p15
 have e0:=udr q b.p10
 have b7:=ueo q b.p11
 have b0:=ueR q b.p17
 have c1:=uiy q b.r0
 have d4:=uoP q b.r1
 have b8:=uiz q b.r3
 have b1:=um5 q cut
 have c2:=unN q mn
 have d0:=uej q band.cc
 have b2:=udW q (le_refl 0)
 have b3:=ui6 q ht
 have b4:=udy q (le_refl 0)
 have c3:=udX q b.p9
 have b5:=udY q b.p16
 have b9:=uhS q b.p13
 have c0:=ueC q b.p14
 have d1:=ug5 q rfl
 have e3:=uqA q b.hz
 have b6:=udh q b.n0
 have c7:=ueh q b.n1
 have c5:=udt q b.n3
 have d5:=give30 q _s
 have d6:=give46 q _s
 have d2:=give85 q _s rfl
 have c6:=uAww q _s
 have d3:=uCLQ q _s
 have c8:=uAyA q _s
 constructor
 .by_contra! bad
  exact uB1Q (z:=q) e1 d8 c4 b7 b0 c1 b8 b1 (ugS q bad) d0 b2 b3 b4 c3 b5 b9 b6 c5 d5 c8
 .by_contra! bad
  exact uB1R (z:=q) _g0 c7 (by change (-1)*q.dt<=0;norm_num[q]) (LF6017 q _s) _g c4 b7 b0 c1 b8 b1 c2 (uf9 q bad) b2 b3 b4 c3 b5 b9 c0 d1 b6 d2 c6 c8
 .by_contra! bad
  exact uB1S (z:=q) b6 c7 (LF6017 q _s) (LF6143 q _s) d7 d4 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨rfl,rfl,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (LF5045 q _s) c9 c4 (atom34 q bad) b7 b0 c1 b8 b1 c2 b2 b3 b4 c3 b5 b9 c0 c5 d6 c6 d3
 .by_contra! bad
  exact uB1T (z:=q) d9 b6 (LF6017 q _s) a9 d8 c4 b7 b0 c1 b8 b1 c2 (ugA q bad) b2 b3 b4 c3 b5 b9 c0 d5 d3 c8
 .by_contra! bad
  exact uB1U (z:=q) c9 d7 c5 (by change (-1)*q.dt<=0;norm_num[q]) (LF5045 q _s) a9 c4 b7 b0 c1 b8 b1 c2 (ugL q bad) b2 b3 b4 c3 b5 b9 c0 d1 b6 d2 c6 c8
 .by_contra! bad
  exact uB1V (z:=q) (LF6017 q _s) (LF6143 q _s) c9 d7 c4 b7 b0 c1 d4 b8 b1 c2 (ugK q bad) b2 b3 b4 b5 b9 c0 b6 c5 c6
 .by_contra! bad
  exact uB1W (z:=q) (payR950000 q gate.ex78x0) (payR950001 q gate.ex78x1) (payR950007 q gate.ex78x7) e0 (ug9 q b.p12) c7 (atom11130 q gate.crossEven73x77) (usA q geo.tr.2) (u2A q geo.tr.1) (uAeu q geo.tr.1) (BF8012 q band) d4 d0 b6 (LF6143 q _s) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨rfl,rfl,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (LF5045 q _s) c9 c4 b7 b0 c1 b8 b1 c2 (ugJ q bad) b2 b3 b4 c3 b5 b9 c0 c5 d5 c6 d3
 .by_contra! bad
  exact uB1X (z:=q) a9 d9 c4 b7 b0 c1 b8 b1 c2 (ugC q bad) b2 b3 b4 c3 b5 b9 c0 d1 b6 d5 d2
 .by_contra! bad
  exact uB1Y (z:=q) c9 (ug9 q b.p12) b7 c1 d0 c8 (LF6017 q _s) (LF6143 q _s) _g1 c6 _g c4 b0 b8 b1 c2 (ugE q bad) b2 b3 b4 c3 b5 b9 c0 b6 c7 c5 d6 d3
 .by_contra! bad
  exact uBtK (z:=q) c9 (ug9 q b.p12) b7 d4 d0 d1 d2 c8 (LF6017 q _s) _g1 e1 d8 c4 b0 b8 b1 c2 (ugB q bad) b2 b3 b4 b5 b9 c0 e3 b6 c7 c5 d3
 .by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  exact uB1Z (z:=q) (atom4823 q badx6) _g0 (LF6017 q _s) c4 (by change (-1)*q.dt<=0;norm_num[q]) (LF5045 q _s) (ud3 q b.p8) (BF8013 q band) a9 d9 e2 e0 b7 b0 c1 b1 c2 (uhRWide q b.n3 badx6) b2 b3 b4 c3 b5 c0 d1 b6 c7 d2
 .by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  exact uB1a (z:=q) (payR950005 q gate.ex78x5) (payR950007 q gate.ex78x7) c9 d7 c4 b0 b8 b1 (umf q badR) d0 b2 b3 b4 c3 b5 b9 c0 b6 c5 d6 c6
theorem uCYA {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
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
 have f4:=atom10 q gate.crossFour68
 have f5:=atom11 q gate.crossFour73
 have f7:=atom13 q gate.crossEven73
 have f8:=atom19 q gate.short41b
 have f9:=atom27 q fit.size
 have d7:=atom31 q fine2048
 have d5:=atom43 q fit.area
 have e3:=ug9 q b.p12
 have c8:=ud8 q r.r0
 have b8:=uen q r.r4
 have c5:=ueo q b.p11
 have c9:=ueR q b.p17
 have b0:=ueE q r.r6
 have b9:=uk5 q r.r7
 have b1:=um5 q cut
 have b2:=unN q mn
 have d8:=u3r q ri
 have b3:=udW q r.dn
 have d1:=ugu q r.ht
 have b4:=udy q r.un
 have c6:=ujs q r.ixn
 have c0:=ufd q r.ha
 have c1:=ufe q r.sn
 have c7:=udX q b.p9
 have b5:=udY q b.p16
 have b6:=uhS q b.p13
 have b7:=ueC q b.p14
 have c2:=udh q b.n0
 have d9:=udt q b.n3
 have e6:=give46 q prices
 have e7:=uAww q prices
 have c3:=uAfs q prices
 have c4:=uAf4 q prices
 have d4:=uAyo q prices
 have f0:=uAvj q
 have f3:=uyj q geo.tr.1
 constructor
 .by_contra! bad
  exact done45 (z:=q) (payR1400011 q gate.nqFour76) (payR950013 q gate.ex78x13) (BF9022 q band) (ueh q b.n1) d9 (LF6017 q prices) f4 (atom11 q gate.crossFour73) d7 d5 c8 b8 c9 b0 b9 b1 b2 (ugDOld77 q mv.tn bad) b3 d1 b4 c0 c1 b5 b6 b7 c2 e6
 .by_contra! bad
  exact done46 (z:=q) (uiy q b.r0) (uiz q b.r3) b1 b3 b4 d7 b7 (ueh q b.n1) (by change (-1)*q.dt<=0;dsimp only [q];linarith only [mv.tn]) (LF6017 q prices) f8 d5 c5 c9 b0 b9 b2 (ugb q bad) d8 c6 c7 b5 b6 d9
 .intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done47 (z:=q) (atom12 q gate.cross3) (uiy q b.r0) (uiz q b.r3) (uf5 q r.tn) b6 (ueh q b.n1) (LF5044 q prices) (LF6017 q prices) (LF6143 q prices) (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) f7 f9 d7 e3 c5 c9 b0 b9 b1 b2 d8 b3 b4 c6 c7 b5 b7 e7 c3 c4 d4 f3 f0 (uhm q ⟨ht,bad⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have shift:x 11+4<=x 1+x 13\/x 11+2<=2*x 12+2*x 13:=by
    rcases geo.degrees.shifted with e|e
    .left
     unfold terminalSmall.ut8 at e
     linear_combination e
    .right
     unfold terminalSmall.umR at e
     linear_combination e
   have fst:2*(x 17+x 14)<=2*x 16+x 1-4\/4*(x 17+x 14)<=4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
    rcases mv.roof.fst with e|e
    .left
     linear_combination e+mv.roof.low
    .right
     linear_combination e+3*mv.roof.low
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have f5:=atom11 q gate.crossFour73
   have f6:=atom12 q gate.cross3
   have d6:=atom17 q failB
   have e0:=udf q b.p15
   have e1:=uADq q r.hb
   have e2:=uADr q r.r1
   have b8:=uen q r.r4
   have c5:=ueo q b.p11
   have b0:=ueE q r.r6
   have b1:=um5 q cut
   have b2:=unN q mn
   have d0:=uft q boost0
   have b3:=udW q r.dn
   have e4:=uid q gm
   have b4:=udy q r.un
   have c6:=ujs q r.ixn
   have c0:=ufd q r.ha
   have d2:=ug3 q jn
   have d3:=uge q lm
   have c1:=ufe q r.sn
   have c7:=udX q b.p9
   have b5:=udY q b.p16
   have b6:=uhS q b.p13
   have b7:=ueC q b.p14
   have c2:=udh q b.n0
   have c3:=uAfs q prices
   have c4:=uAf4 q prices
   have d4:=uAyo q prices
   have f1:=uwu q fst
   have f2:=uwv q shift
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   exact done48 (z:=q) (payR1500019 q failB) (payR2302470 q prices) (ugu q r.ht) (LF6017 q prices) (payR950013 q gate.ex78x13) (payR950014 q gate.ex78x14) (uiz q b.r3) (atom4817 q failB) (atom4818 q bad8) (atom4821 q bad11) (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) (udt q b.n3) (atom7 q bad7) (by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]) (BF9022 q band) (ud8 q r.r0) (ueR q b.p17) (atom27 q fit.size) (atom31 q fine2048) (LF5044 q prices) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (uk5 q r.r7) (ueh q b.n1) (ug9 q b.p12) (by change (4*q.cr+((-1)*q.x15+((-2)*q.x18+4*q.x19)))<=0;dsimp only [q];linarith only [band.cc]) (by change (2+(2*q.ix+((-1)*q.x1+q.x9)))<=0;dsimp only [q];linarith only [mv.roof.lbs]) (BF8012 q band) (BF8013 q band) (atom0 q bad5) (atom2 q bad3) (atom11 q gate.crossFour73) f6 d6 e0 e1 e2 b8 c5 b0 b1 b2 d0 b3 e4 b4 c6 c0 d2 d3 c1 c7 b5 b6 b7 c2 c3 c4 d4 f1 f2
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a9:=atom9 q gate.crossPlus73
   have d6:=atom17 q failB
   have d5:=atom43 q fit.area
   have c8:=ud8 q r.r0
   have b8:=uen q r.r4
   have b0:=ueE q r.r6
   have b9:=uk5 q r.r7
   have b1:=um5 q cut
   have b2:=unN q mn
   have d0:=uft q boost0
   have b3:=udW q r.dn
   have d1:=ugu q r.ht
   have b4:=udy q r.un
   have e5:=uiE q gn
   have c0:=ufd q r.ha
   have d2:=ug3 q jn
   have d3:=uge q lm
   have c1:=ufe q r.sn
   have b5:=udY q b.p16
   have b6:=uhS q b.p13
   have b7:=ueC q b.p14
   have c2:=udh q b.n0
   have c3:=uAfs q prices
   have e8:=uCK3 q prices
   have c4:=uAf4 q prices
   have e9:=uAyA q prices
   by_contra! bad
   exact done49 (z:=q) (atom12 q gate.cross3) (uwd q b.r2) (atom31 q fine2048) (by change ((-20272)+(q.x4+q.x5))<=0;dsimp only [q];linarith only [fit.low]) (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (by change (-1)*q.dt<=0;dsimp only [q];linarith only [mv.tn]) (LF5045 q prices) a9 d6 d5 c8 b8 b0 b9 b1 b2 (ugM q bad) d0 b3 d1 b4 e5 c0 d2 d3 c1 b5 b6 b7 c2 c3 e8 c4 e9
end ProximityPrize.SubmissionBinaryLower.ucl
