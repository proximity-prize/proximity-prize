import ProximityPrize.SubmissionBinaryLower.PriceLift85y0
import ProximityPrize.SubmissionBinaryLower.PriceLift85y10
import ProximityPrize.SubmissionBinaryLower.PriceLift85y4
import ProximityPrize.SubmissionBinaryLower.PriceLift85y2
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
theorem uDdx {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .a 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _s:=by simpa only [q,shift76] using prices
 have _g:=atom18 q gate.short63
 have _g0:=atom11 q gate.crossFour73
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have a9:=atom9 q gate.crossPlus73
 have e3:=atom11 q gate.crossFour73
 have d8:=atom12 q gate.cross3
 have d1:=atom13 q gate.crossEven73
 have d9:=atom19 q gate.short41b
 have e0:=atom20 q gate.wr72
 have c1:=udf q b.p15
 have c2:=udr q b.p10
 have b0:=ueo q b.p11
 have b1:=ueR q b.p17
 have d4:=uiy q b.r0
 have d5:=uiz q b.r3
 have b2:=um4 q cut
 have c3:=unM q mn
 have e2:=u1h q b.cor
 have c7:=uej q band.cc
 have b3:=udW q (le_refl 0)
 have b4:=ui6 q ht
 have b5:=udy q (le_refl 0)
 have b6:=um6 q fee
 have b7:=udX q b.p9
 have d6:=udY q b.p16
 have c4:=ud3 q b.p8
 have d7:=uhS q b.p13
 have c5:=ueC q b.p14
 have d2:=ug5 q rfl
 have b8:=udh q b.n0
 have c6:=ueh q b.n1
 have c8:=udt q b.n3
 have b9:=give57 q _s
 have c0:=uATp q _s
 have e1:=uCJN q _s rfl
 have d3:=uCJd q _s rfl
 have c9:=uAxq q _s
 have d0:=uCLm q _s
 constructor
 .by_contra! bad
  exact uBzp (z:=q) (atom8 q gate.cross15) c7 (uqA q b.hz) (uCFb q band) (LF6070 q _s) (LF6062 q _s) d9 c1 c2 b0 b1 b2 c3 (ugS q bad) b3 b4 b5 b6 b7 c4 c5 c8 b9 c0 c9
 .by_contra! bad
  exact uBzq (z:=q) _g (LF6062 q _s) e0 c9 (BF9010 q band) c0 (uCJe q _s) (LF5155 q _s) a9 c1 c2 b0 b1 b2 c3 (uf9 q bad) b3 b4 b5 b6 b7 c4 c5 d2 b8 c6 b9 e1 d3
 .by_contra! bad
  exact uBzr (z:=q) d8 d1 (atom34 q bad) c1 c2 b0 b1 b2 c7 b3 b4 b5 b6 b7 c4 b8 c8 b9 c0 d0
 .by_contra! bad
  exact uBzs (z:=q) (payR703356 q _s) (payR950017 q gate.ex78x17) c7 (uqA q b.hz) (guard77x9642 q gate.cross22) (boost77x25542 q _s) _g b8 c6 (LF6062 q _s) (LF5155 q _s) (BF9010 q band) (uCJe q _s) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.he.1 | done)⟩;norm_num [Line53.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) a9 e0 c1 c2 b0 b1 b2 c3 (ugA q bad) b3 b4 b5 b6 b7 c4 c5 d2 b9 c0 d3 c9
 .by_contra! bad
  exact uBzt (z:=q) (payR703356 q _s) c7 (LF6062 q _s) (uCFb q band) (LF5155 q _s) d8 (by change ((-1048576)+(1024*q.joint+((-1)*q.x18+q.x19)))<=0;dsimp only [q];linarith only [band.fine512 (by decide)]) _g0 d1 c1 c2 b0 b1 b2 c3 (ugL q bad) b3 b4 b5 b6 b7 c4 c5 b8 c6 b9 c0
 .by_contra! bad
  exact uBzu (z:=q) (LF6070 q _s) (atom11130 q gate.crossEven73x77) d1 c1 c2 b0 b1 b2 (ugK q bad) c7 b3 b4 b5 b6 b7 c4 c5 b8 c6 c0 c9 d0
 .by_contra! bad
  exact uBzv (z:=q) (payR703356 q _s) (payR950004 q gate.ex78x4) (LF6062 q _s) (LF6070 q _s) d8 c1 c2 b0 b1 b2 (ugJ q bad) b3 b4 b5 b6 b7 c4 c5 b8 c8 b9 c0 c9 d0
 .by_contra! bad
  exact uBzw (z:=q) (LF6062 q _s) (BF9010 q band) d9 e0 c1 c2 b0 b1 b2 c3 (ugC q bad) b3 b4 b5 b6 b7 c4 c5 b8 b9 c0
 .by_contra! bad
  exact uBzx (z:=q) d1 b0 b1 d4 d5 b2 c3 e2 (ugE q bad) b3 b4 b5 b6 b7 d6 d7 b8 c6 b9 c0 d0
 .by_contra! bad
  exact uBtA (z:=q) d9 (LF6070 q _s) _g0 c6 (uCJe q _s) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.he.1 | done)⟩;norm_num [Line53.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) d8 d1 b0 b1 d4 d5 b2 c3 (ugB q bad) b3 b4 b5 b6 b7 d6 d7 d2 b8 c8 b9 c0 d3
 .by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  exact uBzy (z:=q) (uej q band.cc) (half77 q band) (LF5155 q _s) (LF6062 q _s) _g (uCJe q _s) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.he.1 | done)⟩;norm_num [Line53.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) (LF5157 q (by simpa only [q,shift76] using spprices)) a9 c1 c2 b0 b1 b2 c3 (uhRWide q b.n3 badx6) b3 b4 b5 b6 b7 c4 c5 d2 b8 c6 b9 e1 d3
 .by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  exact uBzz (z:=q) d1 b0 b1 d4 d5 b2 c3 (ugj q badL) b3 b4 b5 b6 b7 d6 d7 b8 c6 c8 b9 c0 d0
theorem uCXp {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .a 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have e0:=atom19 q gate.short41b
 have d7:=atom30 q fine512
 have d8:=atom43 q fit.area
 have f6:=atom46 q fit.high
 have b0:=udf q b.p15
 have d0:=ue8 q r.r3
 have b6:=udr q b.p10
 have c0:=ud8 q r.r0
 have d1:=uen q r.r4
 have c5:=ueo q b.p11
 have c6:=ueR q b.p17
 have d2:=ueE q r.r6
 have b1:=um4 q cut
 have b2:=unM q mn
 have c7:=udW q r.dn
 have d3:=ugu q r.ht
 have c1:=udy q r.un
 have e5:=ufd q r.ha
 have e7:=ufe q r.sn
 have b3:=um6 q fee
 have b4:=udX q b.p9
 have c8:=udY q b.p16
 have b7:=ud3 q b.p8
 have c2:=ueI q band.xx
 have b5:=ueC q b.p14
 have b8:=udh q b.n0
 have d5:=ueh q b.n1
 have f1:=give57 q prices
 have b9:=uATp q prices
 have f2:=uCJe q prices
 have d6:=uAxG q prices
 have c3:=uAf0 q prices
 have c9:=uAxQ q prices
 have d9:=uAxq q prices
 have c4:=uAgC q prices
 constructor
 .by_contra! bad
  exact done0 (z:=q) (guard77x9640 q gate.nqFour76) (boost77x162574 q prices) (atom11 q gate.crossFour73) (udt q b.n3) (LF6070 q prices) (LF6062 q prices) (LF5155 q prices) (atom10 q gate.crossFour68) e0 b9 (LF5247 q prices) (by have h:=prices ⟨0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.he.1 | done)⟩;norm_num [Line53.total] at h;change (-1)*q.joint<=0;dsimp only [q];linarith only [h]) (BF8033 q band) a9 f6 b0 d0 c0 d1 d2 b1 b2 (ugDOld77 q mv.tn bad) d3 c1 e5 e7 b3 b4 c8 b5 b8 d5 f2 c9
 .by_contra! bad
  exact done1 (z:=q) a8 e0 d7 d8 b0 b6 c5 c6 b1 b2 (ugb q bad) c7 c1 b3 b4 b7 b5 d5 c9 d9
 .intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done2 (z:=q) (payR700298 q prices) (payR701448 q prices) (LF6062 q prices) (LF6064 q prices) (ug9 q b.p12) (uiN q b.p16) (ujf q b.p13) (LF6063 q prices) (uiy q b.r0) c8 (LF6070 q prices) (BF9002 q geo.tr.1) c6 (udt q b.n3) (uCLm q prices) (LF5247 q prices) (by change q.dt<=0;dsimp only [q];linarith only [ht]) (by change (-1)*q.dt<=0;dsimp only [q];linarith only [mv.tn]) (LF5155 q prices) (BF8033 q band) d7 b0 b6 c5 b1 b2 c7 c1 b3 b4 b7 c2 b5 b8 d5 f1 b9 d6 c3 d9 c4 (uhm q ⟨ht,bad⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have f5:=atom17 q failB
   have d7:=atom30 q fine512
   have b0:=udf q b.p15
   have d0:=ue8 q r.r3
   have b6:=udr q b.p10
   have e1:=ug9 q b.p12
   have c0:=ud8 q r.r0
   have d1:=uen q r.r4
   have d2:=ueE q r.r6
   have b1:=um4 q cut
   have b2:=unM q mn
   have e2:=uft q boost0
   have e3:=uiY q bound
   have e4:=uid q gm
   have d4:=ug3 q jn
   have e6:=umJ q ln
   have b3:=um6 q fee
   have b4:=udX q b.p9
   have c8:=udY q b.p16
   have e8:=uiN q b.p16
   have b7:=ud3 q b.p8
   have e9:=ujf q b.p13
   have c2:=ueI q band.xx
   have b5:=ueC q b.p14
   have b8:=udh q b.n0
   have f0:=udt q b.n3
   have b9:=uATp q prices
   have d6:=uAxG q prices
   have c3:=uAf0 q prices
   have c4:=uAgC q prices
   have f3:=uml q geo.tr.1
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   exact done3 (z:=q) (payR700298 q prices) (atom2 q bad3) (atom4817 q failB) (ueh q b.n1) (LF6061 q prices) (LF6062 q prices) (LF6063 q prices) (LF6064 q prices) (udW q r.dn) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (atom6 q bad6) (atom7 q bad7) (LF5155 q prices) (ufd q r.ha) (ufe q r.sn) (BF8033 q band) (atom3 q bad4) f5 d7 b0 d0 b6 e1 c0 d1 d2 b1 b2 e2 e3 e4 d4 e6 b3 b4 c8 e8 b7 e9 c2 b5 b8 f0 b9 d6 c3 c4 f3
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have f4:=atom10 q gate.crossFour68
   have d8:=atom43 q fit.area
   have b0:=udf q b.p15
   have b6:=udr q b.p10
   have c0:=ud8 q r.r0
   have c5:=ueo q b.p11
   have c6:=ueR q b.p17
   have b1:=um4 q cut
   have b2:=unM q mn
   have c7:=udW q r.dn
   have d3:=ugu q r.ht
   have c1:=udy q r.un
   have d4:=ug3 q jn
   have b3:=um6 q fee
   have b4:=udX q b.p9
   have b7:=ud3 q b.p8
   have c2:=ueI q band.xx
   have b5:=ueC q b.p14
   have b8:=udh q b.n0
   have b9:=uATp q prices
   have c3:=uAf0 q prices
   have c9:=uAxQ q prices
   have c4:=uAgC q prices
   by_contra! bad
   exact done4 (z:=q) (ue8 q r.r3) (uen q r.r4) (ueE q r.r6) (uft q boost0) (udY q b.p16) (udt q b.n3) (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (atom17 q failB) (LF6064 q prices) f4 d8 b0 b6 c0 c5 c6 b1 b2 (ugM q bad) c7 d3 c1 d4 b3 b4 b7 c2 b5 b8 b9 c3 c9 c4
theorem sta128 {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .a 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _s:=by simpa only [q,shift76] using prices
 have _g:=atom11130 q gate.crossEven73x77
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine128:=band.fine (by decide)
 have a9:=atom9 q gate.crossPlus73
 have f9:=atom11 q gate.crossFour73
 have d6:=atom13 q gate.crossEven73
 have e0:=atom18 q gate.short63
 have f0:=atom19 q gate.short41b
 have e1:=atom20 q gate.wr72
 have c4:=atom28 q fine128
 have b9:=udf q b.p15
 have c0:=udr q b.p10
 have f1:=ug9 q b.p12
 have b0:=ueo q b.p11
 have b1:=ueR q b.p17
 have d7:=uiy q b.r0
 have f2:=uoP q b.r1
 have e4:=uiz q b.r3
 have b2:=umS q cut
 have d1:=uoQ q mn
 have c1:=uej q band.cc
 have b3:=udW q (le_refl 0)
 have c8:=uf5 q (le_refl 0)
 have c5:=ui6 q ht
 have b4:=udy q (le_refl 0)
 have d2:=ueb q band.cap
 have b5:=um6 q fee
 have b6:=udX q b.p9
 have d8:=udY q b.p16
 have f3:=uiN q b.p16
 have c2:=ud3 q b.p8
 have f4:=ujf q b.p13
 have e5:=uhS q b.p13
 have f5:=ueI q band.xx
 have d3:=ueC q b.p14
 have f6:=ug5 q rfl
 have b7:=udh q b.n0
 have c3:=ueh q b.n1
 have c9:=udt q b.n3
 have b8:=give8 q _s
 have d0:=give10 q _s
 have d4:=give16 q _s
 have c6:=give49 q _s
 have f7:=uCKG q (by simpa only [q,shift76] using spprices) rfl
 have d5:=uCLj q _s
 have f8:=uww q geo.tr.2
 have e6:=u2A q geo.tr.1
 have e2:=uCFX q band
 have e7:=uAvb q band
 have c7:=uAAm q band
 have d9:=uAet q band
 have e8:=uAvc q band
 have e3:=uCFY q band
 have e9:=uAvd q band
 constructor
 .by_contra! bad
  exact uBz0 (z:=q) f0 c4 b9 c0 b0 b1 b2 (ugS q bad) c1 b3 c8 b4 d2 b5 b6 c2 b7 c9 b8
 .by_contra! bad
  exact uBz1 (z:=q) (uAve q band) e0 d9 (BF9050 q band) (BF9020 q band) e1 c4 b9 c0 f1 b0 b1 d7 f2 b2 d1 (uf9 q bad) c1 b3 c8 c5 b4 b5 b6 d8 f3 c2 f4 d3 b7 c3 b8 d0 d4 c6 e2 e7 c7 d9 e6 f8
 .by_contra! bad
  exact uBz2 (z:=q) d6 c4 (atom34 q bad) b9 c0 b0 b1 b2 c1 b3 c5 b4 d2 b5 b6 c2 b7 c9 b8 d5
 .by_contra! bad
  exact uBz3 (z:=q) e0 e1 c4 b9 c0 b0 b1 b2 (ugA q bad) c1 b3 c8 b4 b5 b6 c2 d3 b7 c3 b8 d0 d4 c6 e8 c7
 .by_contra! bad
  exact uBz4 (z:=q) (payR1400016 q gate.crossRear9) (payR950001 q gate.ex78x1) (payR950010 q gate.ex78x10) (payR950012 q gate.ex78x12) c7 (atom12 q gate.cross3) c4 c8 d3 c3 d4 e2 (atom11 q gate.crossFour73) d6 b9 c0 b0 b1 b2 (ugL q bad) c1 b3 c5 b4 d2 b5 b6 c2 b7 b8 d0 c6
 .by_contra! bad
  exact uBz5 (z:=q) d0 _g d6 c4 b9 c0 b0 b1 b2 (ugK q bad) c1 b3 c5 b4 d2 b5 b6 c2 b7 c3 b8 d5
 .by_contra! bad
  exact uBz6 (z:=q) (payR700725 q _s) _g d6 c4 b9 c0 b0 b1 b2 (ugJ q bad) c1 b3 c5 b4 d2 b5 b6 c2 b7 c9 b8 d5
 .by_contra! bad
  exact uBz7 (z:=q) (payR1400000 q gate.short41b) (payR1651280 q _s) (payR950017 q gate.ex78x17) d0 e3 e0 e1 c4 b9 c0 b0 b1 b2 d1 (ugC q bad) c1 b3 c8 b4 b5 b6 c2 d3 b7 c3 b8 d4 c6 e3 c7
 .by_contra! bad
  exact uBz8 (z:=q) d6 c4 b0 b1 d7 e4 b2 d1 (ugE q bad) b3 c5 b4 b5 b6 d8 e5 b7 c3 c9 b8 d5
 .by_contra! bad
  exact uBtB (z:=q) f0 c4 b9 c0 b0 b1 d7 b2 d1 (ugB q bad) b3 b4 b5 b6 d8 b7 c3 c9 b8 c6
 .by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  exact uBz9 (z:=q) (payR950017 q gate.ex78x17) (atom4822 q badx23) (atom4824 q bad75) c4 (BF9050 q band) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) e0 a9 e1 b9 c0 b0 b1 b2 (ulDWide q b.n3 badx23) c1 b3 c8 c5 b4 b5 b6 c2 f5 d3 f6 b7 c3 b8 d0 d4 c6 f7 e9 c7 d9
 .by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  exact uB0A (z:=q) c6 (LF5248 q _s) d6 c4 b0 b1 d7 e4 b2 d1 (ugj q badL) b3 c5 b4 b5 b6 d8 e5 b7 c3 c9 b8 d5
theorem uCXq {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .a 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine128:=band.fine (by decide)
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a9:=atom9 q gate.crossPlus73
 have d8:=atom19 q gate.short41b
 have c0:=atom28 q fine128
 have b0:=udf q b.p15
 have c1:=ue8 q r.r3
 have d2:=udr q b.p10
 have d9:=ug9 q b.p12
 have c2:=ud8 q r.r0
 have c3:=uen q r.r4
 have e9:=ueo q b.p11
 have f0:=ueR q b.p17
 have c4:=ueE q r.r6
 have b1:=umS q cut
 have f5:=uoQ q mn
 have b2:=uej q band.cc
 have b3:=udW q r.dn
 have f1:=ujr q hoff
 have f9:=uf5 q r.tn
 have g1:=ugu q r.ht
 have d3:=udy q r.un
 have c5:=ufd q r.ha
 have c6:=ueb q band.cap
 have c7:=ufe q r.sn
 have b4:=um6 q fee
 have b5:=udX q b.p9
 have b6:=udY q b.p16
 have e3:=uiN q b.p16
 have d4:=ud3 q b.p8
 have e4:=ujf q b.p13
 have e5:=ueI q band.xx
 have d5:=ueC q b.p14
 have f2:=ug5 q rfl
 have b7:=udh q b.n0
 have c8:=ueh q b.n1
 have c9:=udt q b.n3
 have b8:=give8 q prices
 have d0:=give10 q prices
 have d6:=give16 q prices
 have g3:=give49 q prices
 have d1:=uAfp q prices
 have g6:=uCKY q prices
 have e6:=uAxk q prices
 have e7:=uAy1 q prices
 have b9:=uml q geo.tr.1
 have g7:=uCGA q band
 have f3:=uAez q band
 have g8:=uAFF q band
 have d7:=u0O q band
 constructor
 .by_contra! bad
  exact done5 (z:=q) (payR701446 q prices) (payR701447 q prices) (guard77x9640 q gate.nqFour76) d5 d7 (atom11 q gate.crossFour73) b3 c9 d6 (LF5248 q prices) c0 f3 a9 d8 b0 c1 c2 c3 c4 b1 (ugDOld77 q mv.tn bad) b2 g1 d3 c5 c6 c7 b4 b5 b6 b7 c8 b8 d0 g6
 .by_contra! bad
  exact done6 (z:=q) d8 c0 b0 d2 e9 f0 b1 (ugb q bad) b2 b3 f1 c6 b4 b5 d4 f2 c8 c9 d0
 .intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done7 (z:=q) (payR700254 q prices) (payR701835 q prices) (payR701836 q prices) (LF6190 q prices) (LF6044 q prices) (by change (q.x13+((-1)*q.x15+(-2)*q.x16))<=0;dsimp only [q];linarith only [b.p13]) b9 (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9055 q band) (BF9020 q band) (LF5249 q prices) (uoP q b.r1) (uiy q b.r0) b6 (LF5248 q prices) (by change q.dt<=0;dsimp only [q];linarith only [ht]) (LF5250 q prices) d8 c0 b0 d2 d9 e9 f0 b1 f5 b2 b3 f1 f9 d3 c6 b4 b5 e3 d4 e4 e5 d5 f2 b7 c8 c9 b8 d0 d6 g3 d1 e6 e7 g7 f3 g8 d7 b9 (uhm q ⟨ht,bad⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine128:=band.fine (by decide)
   have e8:=atom17 q failB
   have c0:=atom28 q fine128
   have b0:=udf q b.p15
   have c1:=ue8 q r.r3
   have d2:=udr q b.p10
   have f4:=uz4 q r.r5
   have d9:=ug9 q b.p12
   have c2:=ud8 q r.r0
   have c3:=uen q r.r4
   have c4:=ueE q r.r6
   have b1:=umS q cut
   have e0:=uft q boost0
   have b2:=uej q band.cc
   have b3:=udW q r.dn
   have f7:=uiY q bound
   have f8:=uid q gm
   have e1:=uiE q gn
   have c5:=ufd q r.ha
   have g2:=ug3 q jn
   have e2:=uge q lm
   have c7:=ufe q r.sn
   have b4:=um6 q fee
   have b5:=udX q b.p9
   have b6:=udY q b.p16
   have e3:=uiN q b.p16
   have d4:=ud3 q b.p8
   have e4:=ujf q b.p13
   have e5:=ueI q band.xx
   have d5:=ueC q b.p14
   have b7:=udh q b.n0
   have c8:=ueh q b.n1
   have c9:=udt q b.n3
   have b8:=give8 q prices
   have d0:=give10 q prices
   have d6:=give16 q prices
   have g4:=uCIf q prices
   have d1:=uAfp q prices
   have g5:=uCKR q prices
   have e6:=uAxk q prices
   have e7:=uAy1 q prices
   have b9:=uml q geo.tr.1
   have d7:=u0O q band
   have g9:=uCGB q band
   have h0:=uAvi q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   exact done8 (z:=q) (payR1500019 q failB) (payR700252 q prices) (payR700254 q prices) (atom2 q bad3) (uADr q r.r1) (uk5 q r.r7) (uf5 q r.tn) (atom4817 q failB) (atom4818 q bad8) (LF6044 q prices) b9 (BF9020 q band) (LF5249 q prices) (uoQ q (by have v75:=band.mn;norm_num at v75;exact v75)) (LF5250 q prices) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (ueb q band.cap) b9 (atom3 q bad4) (atom6 q bad6) (atom7 q bad7) e8 c0 b0 c1 d2 f4 d9 c2 c3 c4 b1 e0 b2 b3 f7 f8 e1 c5 g2 e2 c7 b4 b5 b6 e3 d4 e4 e5 d5 b7 c8 c9 b8 d0 d6 g4 d1 g5 e6 e7 g9 h0 d7 b9
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine128:=band.fine (by decide)
   have e8:=atom17 q failB
   have d8:=atom19 q gate.short41b
   have c0:=atom28 q fine128
   have b0:=udf q b.p15
   have c1:=ue8 q r.r3
   have c2:=ud8 q r.r0
   have c3:=uen q r.r4
   have c4:=ueE q r.r6
   have b1:=umS q cut
   have f6:=unh q r.bn
   have e0:=uft q boost0
   have b2:=uej q band.cc
   have b3:=udW q r.dn
   have g0:=ulq q jt
   have d3:=udy q r.un
   have e1:=uiE q gn
   have c5:=ufd q r.ha
   have c6:=ueb q band.cap
   have e2:=uge q lm
   have c7:=ufe q r.sn
   have b4:=um6 q fee
   have b5:=udX q b.p9
   have b6:=udY q b.p16
   have b7:=udh q b.n0
   have b8:=give8 q prices
   have d1:=uAfp q prices
   by_contra! bad
   exact done9 (z:=q) (udt q b.n3) (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (LF5249 q prices) e8 d8 c0 b0 c1 c2 c3 c4 b1 (ugM q bad) f6 e0 b2 b3 g0 d3 e1 c5 c6 e2 c7 b4 b5 b6 b7 b8 d1
theorem uDdy {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .a 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _s:=by simpa only [q,shift76] using prices
 have _g:=atom18 q gate.short63
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine2048:=band.fine2048 (by decide)
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have e4:=atom11 q gate.crossFour73
 have e0:=atom12 q gate.cross3
 have d1:=atom13 q gate.crossEven73
 have e1:=atom19 q gate.short41b
 have d9:=atom20 q gate.wr72
 have c9:=atom31 q fine2048
 have c2:=udf q b.p15
 have c3:=udr q b.p10
 have b0:=ueo q b.p11
 have b1:=ueR q b.p17
 have d5:=uiy q b.r0
 have d6:=uiz q b.r3
 have b2:=um5 q cut
 have c1:=unN q mn
 have d2:=uej q band.cc
 have b3:=udW q (le_refl 0)
 have b4:=ui6 q ht
 have b5:=udy q (le_refl 0)
 have b6:=um6 q fee
 have b7:=udX q b.p9
 have d7:=udY q b.p16
 have c4:=ud3 q b.p8
 have d8:=uhS q b.p13
 have b8:=ueI q band.xx
 have c5:=ueC q b.p14
 have d3:=ug5 q rfl
 have b9:=udh q b.n0
 have c6:=ueh q b.n1
 have c8:=udt q b.n3
 have c7:=give58 q _s
 have d4:=give71 q _s
 have e2:=uCI6 q _s rfl
 have e3:=uCLN q _s rfl
 have c0:=uAxr q _s
 have d0:=uCLn q _s
 constructor
 .by_contra! bad
  exact uB0B (z:=q) b9 c8 (by change (-1)*q.dt<=0;norm_num[q]) (LF6069 q _s) a8 e1 c9 c2 c3 b0 b1 b2 c1 (ugS q bad) b3 b4 b5 b6 b7 c4 b8 c5 d3 d4 e3 c0
 .by_contra! bad
  exact uB0C (z:=q) d4 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) a9 d9 c9 c2 c3 b0 b1 b2 c1 (uf9 q bad) b3 b4 b5 b6 b7 c4 b8 c5 d3 c7 e2 c0
 .by_contra! bad
  exact uB0D (z:=q) e0 d1 (atom34 q bad) c2 c3 b0 b1 b2 d2 b3 b4 b5 b6 b7 c4 b8 b9 c8 c0 d0
 .by_contra! bad
  exact uB0E (z:=q) _g b9 c6 (by change (-1)*q.dt<=0;norm_num[q]) (LF6069 q _s) d9 c9 c2 c3 b0 b1 b2 c1 (ugA q bad) b3 b4 b5 b6 b7 c4 b8 c5 c7 d4 c0
 .by_contra! bad
  exact uB0F (z:=q) e0 c6 (LF6069 q _s) (atom11 q gate.crossFour73) d1 c9 c2 c3 b0 b1 b2 c1 (ugL q bad) b3 b4 b5 b6 b7 c4 b8 c5 b9 c7 c0
 .by_contra! bad
  exact uB0G (z:=q) c9 c7 (LF6069 q _s) d1 c2 c3 b0 b1 b2 (ugK q bad) d2 b3 b4 b5 b6 b7 c4 b8 c5 b9 c6 c0 d0
 .by_contra! bad
  exact uB0H (z:=q) d1 c9 c8 (LF6069 q _s) e0 c2 c3 b0 b1 b2 c1 (ugJ q bad) b3 b4 b5 b6 b7 c4 b8 c5 d3 b9 c7 e3 c0 d0
 .by_contra! bad
  exact uB0I (z:=q) _g c1 b9 c6 (by change (-1)*q.dt<=0;norm_num[q]) (LF6069 q _s) (BF9022 q band) c9 a9 d9 c2 c3 b0 b1 b2 (ugC q bad) d2 b3 b4 b5 b6 b7 c4 b8 c5 d3 c7 d4 e2 c0
 .by_contra! bad
  exact uB0J (z:=q) d1 b0 b1 d5 d6 b2 c1 (ugE q bad) b3 b4 b5 b6 b7 d7 d8 b8 b9 c6 c8 c0 d0
 .by_contra! bad
  exact uBtC (z:=q) e1 b0 b1 d5 d6 b2 c1 (ugB q bad) b3 b4 b5 b6 b7 d7 d8 b8 b9 c6 c8 c0
 .by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  exact uB0K (z:=q) (atom4823 q badx6) _g (LF6069 q _s) e1 d2 (BF8013 q band) d9 c9 c2 c3 b0 b1 b2 c1 (uhRWide q b.n3 badx6) b3 b4 b5 b6 b7 c4 c5 b9 c6 c7
 .by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  exact uB0L (z:=q) d1 b0 b1 d5 d6 b2 c1 (ugj q badL) b3 b4 b5 b6 b7 d7 d8 b8 b9 c6 c8 c0 d0
theorem uCXr {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .a 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine2048:=band.fine2048 (by decide)
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have f3:=atom10 q gate.crossFour68
 have c9:=atom19 q gate.short41b
 have d9:=atom31 q fine2048
 have b0:=udf q b.p15
 have b7:=ue8 q r.r3
 have c7:=udr q b.p10
 have b8:=ud8 q r.r0
 have d0:=uen q r.r4
 have e1:=ueo q b.p11
 have e2:=ueR q b.p17
 have b9:=ueE q r.r6
 have b1:=um5 q cut
 have c0:=unN q mn
 have b2:=udW q r.dn
 have e6:=ujr q hoff
 have c1:=udy q r.un
 have d2:=ufd q r.ha
 have d4:=ufe q r.sn
 have b3:=um6 q fee
 have b4:=udX q b.p9
 have c2:=udY q b.p16
 have c8:=ud3 q b.p8
 have b5:=ueI q band.xx
 have b6:=ueC q b.p14
 have f0:=ug5 q rfl
 have c3:=udh q b.n0
 have c4:=ueh q b.n1
 have c5:=udt q b.n3
 have f1:=uCKc q prices
 have d5:=uAxr q prices
 have d6:=uAx2 q prices
 have c6:=uAgJ q prices
 have d7:=uCL0 q prices
 constructor
 .by_contra! bad
  exact done10 (z:=q) (payR950011 q gate.ex78x11) (payR950013 q gate.ex78x13) (uej q band.cc) b2 (BF8013 q band) (atom11 q gate.crossFour73) c0 c5 (LF6069 q prices) d9 (by change (4*q.dt+(q.x27+(-1)*q.x8))<=0;dsimp only [q];linarith only [mv.ht]) (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (LF5251 q prices) a9 f3 c9 b0 b7 b8 d0 b9 b1 (ugDOld77 q mv.tn bad) c1 d2 d4 b3 b4 c2 b5 b6 c3 c4 f1 d5 d7
 .by_contra! bad
  exact done11 (z:=q) c9 b0 c7 e1 e2 b1 c0 (ugb q bad) b2 c1 b3 b4 c8 b5 b6 c4 c5 d5 d7
 .intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done12 (z:=q) (LF5253 q prices) (uAyz q prices) (by change (-1)*q.dt<=0;dsimp only [q];linarith only [mv.tn]) (LF6069 q prices) (LF6250 q prices) (BF9003 q geo.tr.2) (BF9022 q band) a8 c9 d9 b0 c7 e1 e2 b1 c0 b2 e6 c1 b3 b4 c8 b5 b6 f0 c4 c5 d5 d6 c6 d7 (uhm q ⟨ht,bad⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine2048:=band.fine2048 (by decide)
   have e0:=atom17 q failB
   have f4:=atom27 q fit.size
   have d9:=atom31 q fine2048
   have b0:=udf q b.p15
   have b7:=ue8 q r.r3
   have c7:=udr q b.p10
   have b8:=ud8 q r.r0
   have b9:=ueE q r.r6
   have b1:=um5 q cut
   have c0:=unN q mn
   have d1:=uft q boost0
   have b2:=udW q r.dn
   have e4:=uiY q bound
   have e5:=uid q gm
   have e9:=ug3 q jn
   have d3:=uge q lm
   have b3:=um6 q fee
   have b4:=udX q b.p9
   have c2:=udY q b.p16
   have c8:=ud3 q b.p8
   have b5:=ueI q band.xx
   have b6:=ueC q b.p14
   have c3:=udh q b.n0
   have c4:=ueh q b.n1
   have d6:=uAx2 q prices
   have c6:=uAgJ q prices
   have d8:=uAyz q prices
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   exact done13 (z:=q) (ug9 q b.p12) (ueo q b.p11) (udy q r.un) (ufd q r.ha) (ufe q r.sn) (atom3 q bad4) (atom6 q bad6) (uCLn q prices) (by change ((-1)*q.x13+(q.x15+2*q.x16))<=0;dsimp only [q];linarith only [b.p13]) (by change (q.x11+((-2)*q.x14+((-2)*q.x15+((-2)*q.x16+((-1)*q.x17+q.x18)))))<=0;dsimp only [q];linarith only [b.p16]) (by change ((-1)*q.ix+q.sl)<=0;dsimp only [q];linarith only [mv.si]) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (LF5253 q prices) (uiy q b.r0) (BF8003 q geo.tr.1) (atom2 q bad3) e0 f4 d9 b0 b7 c7 b8 b9 b1 c0 d1 b2 e4 e5 e9 d3 b3 b4 c2 c8 b5 b6 c3 c4 d6 c6 d8
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a8:=atom8 q gate.cross15
   have e0:=atom17 q failB
   have c9:=atom19 q gate.short41b
   have b0:=udf q b.p15
   have b7:=ue8 q r.r3
   have b8:=ud8 q r.r0
   have d0:=uen q r.r4
   have b9:=ueE q r.r6
   have b1:=um5 q cut
   have d1:=uft q boost0
   have e3:=uej q band.cc
   have b2:=udW q r.dn
   have e7:=ulq q jt
   have c1:=udy q r.un
   have e8:=uiE q gn
   have d2:=ufd q r.ha
   have d3:=uge q lm
   have d4:=ufe q r.sn
   have b3:=um6 q fee
   have b4:=udX q b.p9
   have c2:=udY q b.p16
   have b5:=ueI q band.xx
   have b6:=ueC q b.p14
   have c3:=udh q b.n0
   have c5:=udt q b.n3
   have f2:=uCLO q prices
   have c6:=uAgJ q prices
   have d8:=uAyz q prices
   by_contra! bad
   exact done14 (z:=q) (atom10 q gate.crossFour68) (atom11 q gate.crossFour73) (atom31 q fine2048) (by change ((-20272)+(q.x4+q.x5))<=0;dsimp only [q];linarith only [fit.low]) (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) a8 e0 c9 b0 b7 b8 d0 b9 b1 (ugM q bad) d1 e3 b2 e7 c1 e8 d2 d3 d4 b3 b4 c2 b5 b6 c3 c5 f2 c6 d8
theorem sta256 {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .a 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _s:=by simpa only [q,shift76] using prices
 have _g:=atom18 q gate.short63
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
 have fine256:=band.fine256 (by decide)
 have e9:=atom11 q gate.crossFour73
 have d2:=atom13 q gate.crossEven73
 have e4:=atom19 q gate.short41b
 have d7:=atom20 q gate.wr72
 have c5:=atom29 q fine256
 have b8:=udf q b.p15
 have b9:=udr q b.p10
 have e5:=ug9 q b.p12
 have b0:=ueo q b.p11
 have b1:=ueR q b.p17
 have d3:=uiy q b.r0
 have e0:=uiz q b.r3
 have b2:=um2 q cut
 have c6:=upi q mn
 have c0:=uej q band.cc
 have b3:=udW q (le_refl 0)
 have c3:=uf5 q (le_refl 0)
 have c9:=ui6 q ht
 have b4:=udy q (le_refl 0)
 have d4:=ueb q band.cap
 have b5:=um6 q fee
 have b6:=udX q b.p9
 have d5:=udY q b.p16
 have e6:=uiN q b.p16
 have c1:=ud3 q b.p8
 have e7:=ujf q b.p13
 have d6:=uhS q b.p13
 have c7:=ueC q b.p14
 have b7:=udh q b.n0
 have c4:=ueh q b.n1
 have c8:=udt q b.n3
 have c2:=uAxh q _s
 have d0:=uCLk q _s
 have d1:=uAzH q _s
 have e8:=uwv q shift
 have e1:=u2A q geo.tr.1
 have e2:=uAeu q geo.tr.1
 have d8:=uCFZ q band
 have d9:=uAFE q band
 have e3:=uAev q geo.tr.2
 constructor
 .by_contra! bad
  exact uB0M (z:=q) e4 b8 b9 b0 b1 b2 (ugS q bad) c0 b3 c3 b4 b5 b6 c1 c7 b7 c8 d1
 .by_contra! bad
  exact uB0N (z:=q) _g (LF6234 q _s) d7 c5 b8 b9 e5 b0 b1 d3 b2 c6 (uf9 q bad) c0 b3 c3 b4 b5 b6 d5 e6 c1 e7 d6 c7 b7 c4 c2 e8 e2 d8 d9 e1 e3
 .by_contra! bad
  exact uB0O (z:=q) d2 (atom34 q bad) b8 b9 b0 b1 b2 c0 b3 c9 b4 b5 b6 c1 c7 b7 c8 d0 d1
 .by_contra! bad
  exact uB0P (z:=q) d7 c5 b8 b9 b0 b1 b2 (ugA q bad) c0 b3 c3 b4 d4 b5 b6 c1 b7 c2 d1
 .by_contra! bad
  exact uB0Q (z:=q) (payR950010 q gate.ex78x10) (payR950012 q gate.ex78x12) (atom12 q gate.cross3) c6 c7 (LF6234 q _s) (uCFE q band) (atom11 q gate.crossFour73) d2 c5 b8 b9 b0 b1 b2 (ugL q bad) c0 b3 c3 b4 d4 b5 b6 c1 b7 c4 c2
 .by_contra! bad
  exact uB0R (z:=q) (atom11130 q gate.crossEven73x77) d2 c5 b8 b9 b0 b1 b2 (ugK q bad) c0 b3 c9 b4 d4 b5 b6 c1 b7 c4 c2 d0
 .by_contra! bad
  exact uB0S (z:=q) d2 b8 b9 b0 b1 b2 (ugJ q bad) c0 b3 c9 b4 b5 b6 c1 c7 b7 c8 d0 d1
 .by_contra! bad
  exact uB0T (z:=q) d7 c5 b8 b9 b0 b1 b2 (ugC q bad) c0 b3 c3 b4 d4 b5 b6 c1 b7 c2 d1
 .by_contra! bad
  exact uB0U (z:=q) d2 c5 b0 b1 d3 e0 b2 c6 (ugE q bad) b3 c9 b4 b5 b6 d5 d6 b7 c4 c8 c2 d0
 .by_contra! bad
  exact uBtD (z:=q) e4 c5 b8 b9 b0 b1 d3 b2 c6 (ugB q bad) b3 c3 b4 b5 b6 d5 b7 c4 c8 c2
 .by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  exact uB0V (z:=q) (payR1400022 q gate.shortK9) (payR1950730 q _s) (payR950017 q gate.ex78x17) (LF6234 q _s) (ulDWide q b.n3 badx23) (atom9 q gate.crossPlus73) (LF5158 q (by simpa only [q,shift76] using spprices)) _g (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) d7 c5 b8 b9 b0 b1 b2 c6 (uhRWide q b.n3 badx6) c0 b3 c3 b4 b5 b6 c1 c7 b7 c4 c2 d8 d9
 .by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  exact uB0W (z:=q) d2 c5 b0 b1 d3 e0 b2 c6 (ugj q badL) b3 c9 b4 b5 b6 d5 d6 b7 c4 c8 c2 d0
theorem uCXs {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .a 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine256:=band.fine256 (by decide)
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have f8:=atom11 q gate.crossFour73
 have e0:=atom19 q gate.short41b
 have e1:=atom29 q fine256
 have b0:=udf q b.p15
 have b8:=ue8 q r.r3
 have c7:=udr q b.p10
 have b9:=ud8 q r.r0
 have c0:=uen q r.r4
 have e2:=ueo q b.p11
 have e3:=ueR q b.p17
 have d1:=ueE q r.r6
 have b1:=um2 q cut
 have c1:=uej q band.cc
 have b2:=udW q r.dn
 have e8:=ujr q hoff
 have e4:=uf5 q r.tn
 have f0:=ugu q r.ht
 have c2:=udy q r.un
 have d3:=ufd q r.ha
 have d4:=ueb q band.cap
 have d6:=ufe q r.sn
 have b3:=um6 q fee
 have b4:=udX q b.p9
 have c8:=udY q b.p16
 have c9:=ud3 q b.p8
 have c3:=ueI q band.xx
 have b6:=ueC q b.p14
 have f4:=ug5 q rfl
 have b7:=udh q b.n0
 have c4:=ueh q b.n1
 have b5:=udt q b.n3
 have d7:=give70 q prices
 have d8:=uAxh q prices
 have c5:=uAgE q prices
 have c6:=uAgu q prices
 have d0:=uAFG q band
 constructor
 .by_contra! bad
  exact done15 (z:=q) (payR1400022 q gate.shortK9) (payR1625640 q prices) (payR702559 q prices) (payR950014 q gate.ex78x14) (payR950016 q gate.ex78x16) (guard77x9640 q gate.nqFour76) (LF6234 q prices) b6 d0 (atom11 q gate.crossFour73) e1 b0 b8 b9 c0 d1 b1 (ugDOld77 q mv.tn bad) c1 b2 f0 c2 d3 d4 d6 b3 b4 c8 b7 c4 b5 d8
 .by_contra! bad
  exact done16 (z:=q) e0 e1 b0 c7 e2 e3 b1 (ugb q bad) c1 b2 e4 c2 d4 b3 b4 c9 c4 b5 d8
 .intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done17 (z:=q) (ug9 q b.p12) (by change ((-1)*q.x13+(q.x15+2*q.x16))<=0;dsimp only [q];linarith only [b.p13]) (by change (q.x11+((-2)*q.x14+((-2)*q.x15+((-2)*q.x16+((-1)*q.x17+q.x18)))))<=0;dsimp only [q];linarith only [b.p16]) (LF6234 q prices) (uiy q b.r0) (upi q (by have hv:=band.mn;norm_num at hv;exact hv)) c8 (LF6247 q prices) (LF6255 q prices) (BF9002 q geo.tr.1) (BF9033 q band) (LF5254 q prices) e1 b0 c7 e2 e3 b1 c1 b2 e8 e4 c2 d4 b3 b4 c9 c3 b6 f4 b7 c4 b5 d7 d8 c5 c6 d0 (uhm q ⟨ht,bad⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have d9:=atom17 q failB
   have b0:=udf q b.p15
   have b8:=ue8 q r.r3
   have c7:=udr q b.p10
   have b9:=ud8 q r.r0
   have c0:=uen q r.r4
   have b1:=um2 q cut
   have d2:=uft q boost0
   have c1:=uej q band.cc
   have b2:=udW q r.dn
   have e6:=uiY q bound
   have e7:=uid q gm
   have f2:=ug3 q jn
   have f3:=umJ q ln
   have d5:=uge q lm
   have b3:=um6 q fee
   have b4:=udX q b.p9
   have c9:=ud3 q b.p8
   have c3:=ueI q band.xx
   have b6:=ueC q b.p14
   have b7:=udh q b.n0
   have c4:=ueh q b.n1
   have b5:=udt q b.n3
   have d7:=give70 q prices
   have f5:=uCKX q prices
   have f6:=uCLD q prices
   have c5:=uAgE q prices
   have c6:=uAgu q prices
   have d0:=uAFG q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   exact done18 (z:=q) (payR702781 q prices) (payR702795 q prices) (ueR q b.p17) (uAAn q geo.tr.2) (uAFE q band) (LF6247 q prices) (BF9002 q geo.tr.1) (ug9 q b.p12) (atom3 q bad4) (uAxh q prices) (by change ((-1)*q.x13+(q.x15+2*q.x16))<=0;dsimp only [q];linarith only [b.p13]) (by change (q.x11+((-2)*q.x14+((-2)*q.x15+((-2)*q.x16+((-1)*q.x17+q.x18)))))<=0;dsimp only [q];linarith only [b.p16]) (LF5254 q prices) (ueE q r.r6) (upi q (by have v75:=band.mn;norm_num at v75;exact v75)) (udY q b.p16) (atom29 q fine256) (uf5 q r.tn) (LF5255 q prices) (uAzH q prices) (ujr q hoff) (udy q r.un) (ufd q r.ha) (ufe q r.sn) (ug5 q rfl) (by change ((-1)*q.ix+q.sl)<=0;dsimp only [q];linarith only [mv.si]) (by change (1+(2*q.x13+((-1)*q.x8+(-1)*q.x9)))<=0;dsimp only [q];linarith only [mv.roof.ldeg]) (BF8003 q geo.tr.1) (atom2 q bad3) (atom6 q bad6) (atom7 q bad7) d9 b0 b8 c7 b9 c0 b1 d2 c1 b2 e6 e7 f2 f3 d5 b3 b4 c9 c3 b6 b7 c4 b5 d7 f5 f6 c5 c6 d0
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have d9:=atom17 q failB
   have e0:=atom19 q gate.short41b
   have b0:=udf q b.p15
   have b8:=ue8 q r.r3
   have b9:=ud8 q r.r0
   have c0:=uen q r.r4
   have d1:=ueE q r.r6
   have b1:=um2 q cut
   have e5:=upi q mn
   have d2:=uft q boost0
   have b2:=udW q r.dn
   have e9:=ulq q jt
   have c2:=udy q r.un
   have f1:=uiE q gn
   have d3:=ufd q r.ha
   have d5:=uge q lm
   have d6:=ufe q r.sn
   have b3:=um6 q fee
   have b4:=udX q b.p9
   have c8:=udY q b.p16
   have c3:=ueI q band.xx
   have b6:=ueC q b.p14
   have b7:=udh q b.n0
   have b5:=udt q b.n3
   have c5:=uAgE q prices
   have f7:=uAzH q prices
   have c6:=uAgu q prices
   by_contra! bad
   exact done19 (z:=q) d9 e0 b0 b8 b9 c0 d1 b1 e5 (ugM q bad) d2 b2 e9 c2 f1 d3 d5 d6 b3 b4 c8 c3 b6 b7 b5 c5 f7 c6
theorem sta32 {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .a 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _s:=by simpa only [q,shift76] using prices
 have _g:=atom12 q gate.cross3
 have _g0:=atom11 q gate.crossFour73
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut32x73 rfl).2
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have f6:=atom10 q gate.crossFour68
 have f7:=atom11 q gate.crossFour73
 have d7:=atom13 q gate.crossEven73
 have f3:=atom18 q gate.short63
 have e6:=atom19 q gate.short41b
 have e8:=atom20 q gate.wr72
 have c4:=udf q b.p15
 have c5:=udr q b.p10
 have e9:=ug9 q b.p12
 have b0:=ueo q b.p11
 have b1:=ueR q b.p17
 have d2:=uiy q b.r0
 have b2:=umC q cut
 have d8:=uon q mn
 have e2:=uoP q b.r1
 have e3:=uiz q b.r3
 have d3:=upJ q cutX
 have c6:=uej q band.cc
 have b3:=udW q (le_refl 0)
 have c9:=uf5 q (le_refl 0)
 have b4:=ui6 q ht
 have b5:=udy q (le_refl 0)
 have b8:=ueb q band.cap
 have b6:=um6 q fee
 have b7:=udX q b.p9
 have d4:=udY q b.p16
 have c7:=ud3 q b.p8
 have f0:=ujf q b.p13
 have e4:=uhS q b.p13
 have c8:=ueI q band.xx
 have d9:=ueC q b.p14
 have b9:=ug5 q rfl
 have c0:=udh q b.n0
 have d0:=ueh q b.n1
 have d1:=udt q b.n3
 have e0:=give3 q _s
 have f1:=give36 q _s
 have c1:=uCIw q _s rfl
 have f4:=uCI7 q (by simpa only [q,shift76] using spprices) rfl
 have d5:=uCJY q _s
 have e5:=uAw0 q _s
 have c2:=uAfu q _s
 have d6:=uAx8 q _s
 have c3:=uAgs q _s
 have f5:=uml q geo.tr.1
 have f2:=uqG q geo.tr.1
 have e1:=uATa q band
 have e7:=u7N q band
 constructor
 .by_contra! bad
  exact uB0X (z:=q) (LF6028 q _s) a8 e6 c4 c5 b0 b1 b2 (ugS q bad) c6 b3 b4 b5 b8 b6 b7 c7 c8 b9 d1 c1 c2 c3
 .by_contra! bad
  exact uB0Y (z:=q) (LF6262 q _s) (LF6028 q _s) a9 f3 c4 c5 e9 b0 b1 d2 b2 e2 (uf9 q bad) c6 b3 c9 b4 b5 b8 b6 b7 d4 c7 f0 c8 d9 b9 c0 d0 e0 c1 c3 e1 f5
 .by_contra! bad
  exact uB0Z (z:=q) _g (LF6028 q _s) d7 (atom34 q bad) c4 c5 b0 b1 b2 c6 b3 b4 b5 b8 b6 b7 c7 b9 c0 d1 c1 c2 d6
 .by_contra! bad
  exact uB0a (z:=q) (uAfi q _s) (uwt q band) b8 d9 c0 e0 c9 c2 (LF6028 q _s) f7 (BF9014 q band) a9 e6 e8 c4 c5 b0 b1 b2 (ugA q bad) c6 b3 b4 b5 b6 b7 c7 c8 b9 f1 c1 d5 c3
 .by_contra! bad
  exact uB0b (z:=q) (give3 q _s) (give36 q _s) (LF6262 q _s) (payR950012 q gate.ex78x12) c2 (LF6028 q _s) (BF9027 q band) _g c9 d9 d3 (uAfi q _s) e1 _g0 d7 c4 c5 b0 b1 b2 (ugL q bad) c6 b3 b4 b5 b8 b6 b7 c7 c8 c0 d0 d5 c3
 .by_contra! bad
  exact uB0c (z:=q) _g c8 c3 (LF6028 q _s) d7 c4 c5 b0 b1 b2 (ugK q bad) c6 b3 b4 b5 b8 b6 b7 c7 b9 c0 c1 d5 c2 d6
 .by_contra! bad
  exact uB0d (z:=q) _g (LF6028 q _s) d7 c4 c5 b0 b1 b2 (ugJ q bad) c6 b3 b4 b5 b8 b6 b7 c7 b9 c0 d1 c1 c2 d6
 .by_contra! bad
  exact uB0e (z:=q) e5 (LF6028 q _s) a9 _g0 e6 e8 c4 c5 b0 b1 b2 (ugC q bad) c6 b3 c9 b4 b5 b8 b6 b7 c7 c8 b9 c0 e0 f1 c1 d5 c2 c3 e7
 .by_contra! bad
  exact uB0f (z:=q) d3 b8 c2 c3 (LF6028 q _s) d7 b0 b1 d2 b2 d8 e3 (ugE q bad) b3 b4 b5 b6 b7 d4 e4 b9 c0 d0 d1 c1 d6
 .by_contra! bad
  exact uBtE (z:=q) e2 d3 c9 c2 c3 (LF6028 q _s) f6 e6 b0 b1 d2 b2 d8 e3 (ugB q bad) b3 b4 b5 b6 b7 d4 e4 b9 c0 d0 d1 c1
 .by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  exact uB0g (z:=q) f3 (uAfi q _s) (atom4822 q badx23) (atom4824 q bad75) (guard77x9642 q gate.cross22) (LF6262 q _s) (LF6263 q _s) e5 (LF6028 q _s) (BF9027 q band) (BF9014 q band) (BF9026 q band) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) d8 a9 e8 c4 c5 e9 b0 b1 d2 b2 e2 d3 (ulDWide q b.n3 badx23) (uhRWide q b.n3 badx6) c6 b3 c9 b4 b5 b8 b6 b7 d4 c7 f0 c8 d9 b9 c0 d0 e0 c1 f4 c3 e7 f2
 .by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  exact uB0h (z:=q) (payR704583 q _s) c8 c2 (LF6262 q _s) (atom11130 q gate.crossEven73x77) (LF6028 q _s) (BF9014 q band) b8 _g d0 d1 (uAfi q _s) e1 d7 b0 b1 d2 b2 d8 e3 d3 (ugj q badL) b3 b4 b5 b6 b7 d4 e4 b9 c0 c1 d5 e5 d6 c3
theorem mova32 {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .a 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ex32:(x 15-2*x 19)<2048\/2048<(x 15-2*x 19)\/((x 18-x 19)/2)<0\/0<((x 18-x 19)/2)\/joint<=1800\/cr<=0:=by
  rcases lt_trichotomy (x 15-2*x 19) 2048 with h|h|h
  .exact .inl h
  .rcases lt_trichotomy ((x 18-x 19)/2) 0 with z0|z0|z0
   .exact .inr (.inr (.inl z0))
   .exact .inr (.inr (.inr (.inr (band.extra32x71 rfl h z0))))
   .exact .inr (.inr (.inr (.inl z0)))
  .exact .inr (.inl h)
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have f1:=atom10 q gate.crossFour68
 have g2:=atom11 q gate.crossFour73
 have e7:=atom19 q gate.short41b
 have b0:=udf q b.p15
 have d3:=ue8 q r.r3
 have b8:=udr q b.p10
 have c2:=ud8 q r.r0
 have d4:=uen q r.r4
 have c9:=ueo q b.p11
 have d0:=ueR q b.p17
 have d5:=ueE q r.r6
 have b9:=umC q cut
 have f2:=unh q r.bn
 have b1:=uej q band.cc
 have b2:=udW q r.dn
 have f5:=ujr q hoff
 have e8:=uf5 q r.tn
 have c3:=ugu q r.ht
 have c4:=udy q r.un
 have f6:=ufd q r.ha
 have b3:=ueb q band.cap
 have f7:=ufe q r.sn
 have b4:=um6 q fee
 have b5:=udX q b.p9
 have e0:=udY q b.p16
 have c0:=ud3 q b.p8
 have b6:=ueI q band.xx
 have c5:=ueC q b.p14
 have f8:=ug5 q rfl
 have c1:=udh q b.n0
 have e1:=ueh q b.n1
 have c6:=udt q b.n3
 have d1:=give3 q prices
 have e2:=give67 q prices
 have b7:=uAfi q prices
 have e9:=uAw0 q prices
 have e3:=uAfu q prices
 have e4:=uAw8 q prices
 have f9:=uAx8 q prices
 have f0:=uCLr q prices
 have c7:=uAgm q prices
 have e5:=uAzF q prices
 have c8:=uAgs q prices
 have d2:=uwt q band
 have g0:=u4R q ex32
 have g1:=u4S q band
 constructor
 .by_contra! bad
  exact done20 (z:=q) g2 b6 d1 c8 b2 c5 (LF6028 q prices) d2 f1 e7 b0 d3 c2 d4 d5 b9 (ugDOld77 q mv.tn bad) b1 c3 c4 f6 b3 f7 b4 b5 e0 c1 e1 c6 b7 f0
 .by_contra! bad
  exact done21 (z:=q) e8 c5 (LF6028 q prices) a8 e7 b0 b8 c9 d0 (ugb q bad) b1 b2 c4 b3 b4 b5 c0 b6 e1 c6 b7 e9 f0 c8
 .intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done22 (z:=q) a8 a9 f1 (atom11 q gate.crossFour73) e7 b0 b8 c9 d0 b9 f2 b1 b2 f5 e8 c4 b3 b4 b5 c0 b6 c5 f8 c1 e1 c6 d1 e2 b7 e9 e3 e4 f9 c7 e5 c8 d2 g0 g1 (uhm q ⟨ht,bad⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a9:=atom9 q gate.crossPlus73
   have e6:=atom17 q failB
   have b0:=udf q b.p15
   have d3:=ue8 q r.r3
   have b8:=udr q b.p10
   have c2:=ud8 q r.r0
   have d4:=uen q r.r4
   have d5:=ueE q r.r6
   have b9:=umC q cut
   have d6:=uft q boost0
   have b1:=uej q band.cc
   have b2:=udW q r.dn
   have f3:=uiY q bound
   have f4:=uid q gm
   have c3:=ugu q r.ht
   have d7:=uiE q gn
   have d8:=ug3 q jn
   have b3:=ueb q band.cap
   have d9:=uge q lm
   have b4:=um6 q fee
   have b5:=udX q b.p9
   have e0:=udY q b.p16
   have c0:=ud3 q b.p8
   have b6:=ueI q band.xx
   have c5:=ueC q b.p14
   have c1:=udh q b.n0
   have c6:=udt q b.n3
   have e2:=give67 q prices
   have b7:=uAfi q prices
   have e4:=uAw8 q prices
   have c7:=uAgm q prices
   have e5:=uAzF q prices
   have c8:=uAgs q prices
   have d2:=uwt q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   exact done23 (z:=q) (payR1500019 q failB) (payR703110 q prices) (payR703112 q prices) (contour77 q band) (atom1 q bad1) (umJ q ln) (atom4817 q failB) (atom4819 q bad9) (atom4821 q bad11) (LF6028 q prices) (guard77x9642 q gate.cross22) (BF9025 q band) (BF9061 q band) (BF9026 q band) (atom19 q gate.short41b) (LF5256 q prices) (BF8002 q band) (atom0 q bad5) (atom2 q bad3) (atom5 q bad0) a9 e6 b0 d3 b8 c2 d4 d5 b9 d6 b1 b2 f3 f4 c3 d7 d8 b3 d9 b4 b5 e0 c0 b6 c5 c1 c6 e2 b7 e4 c7 e5 c8 d2
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a8:=atom8 q gate.cross15
   have e6:=atom17 q failB
   have b0:=udf q b.p15
   have b8:=udr q b.p10
   have c2:=ud8 q r.r0
   have c9:=ueo q b.p11
   have d0:=ueR q b.p17
   have b9:=umC q cut
   have d6:=uft q boost0
   have b1:=uej q band.cc
   have b2:=udW q r.dn
   have c3:=ugu q r.ht
   have c4:=udy q r.un
   have d7:=uiE q gn
   have d8:=ug3 q jn
   have b3:=ueb q band.cap
   have d9:=uge q lm
   have b4:=um6 q fee
   have b5:=udX q b.p9
   have c0:=ud3 q b.p8
   have b6:=ueI q band.xx
   have c1:=udh q b.n0
   have d1:=give3 q prices
   have b7:=uAfi q prices
   have e3:=uAfu q prices
   have c7:=uAgm q prices
   by_contra! bad
   exact done24 (z:=q) (ue8 q r.r3) (uAzF q prices) (atom11 q gate.crossFour73) (uen q r.r4) (ueE q r.r6) (udY q b.p16) (uCJY q prices) (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) a8 e6 b0 b8 c2 c9 d0 b9 (ugM q bad) d6 b1 b2 c3 c4 d7 d8 b3 d9 b4 b5 c0 b6 c1 d1 b7 e3 c7
end ProximityPrize.SubmissionBinaryLower.ucl
