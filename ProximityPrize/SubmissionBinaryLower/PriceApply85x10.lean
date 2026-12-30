import ProximityPrize.SubmissionBinaryLower.PriceLift85y9
import ProximityPrize.SubmissionBinaryLower.PriceLift85y1
import ProximityPrize.SubmissionBinaryLower.PriceLift85y4
import ProximityPrize.SubmissionBinaryLower.PriceLift85y8
import ProximityPrize.SubmissionBinaryLower.PriceLift85y0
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
theorem stp256 {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .p 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,shift76] using prices
 have _s0:=by simpa only [q,shift76] using spprices
 have _g:=atom11130 q gate.crossEven73x77
 have _g0:=atom12 q gate.cross3
 have _g1:=guard77x9640 q gate.nqFour76
 have _g2:=atom11 q gate.crossFour73
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine256:=band.fine256 (by decide)
 have a9:=atom9 q gate.crossPlus73
 have f3:=atom10 q gate.crossFour68
 have f5:=atom11 q gate.crossFour73
 have d7:=atom13 q gate.crossEven73
 have d9:=atom18 q gate.short63
 have e8:=atom19 q gate.short41b
 have e1:=atom20 q gate.wr72
 have d0:=atom29 q fine256
 have b9:=udf q b.p15
 have c0:=udr q b.p10
 have f1:=ug9 q b.p12
 have b0:=ueo q b.p11
 have b8:=ueR q b.p17
 have c5:=uiy q b.r0
 have f4:=uoP q b.r1
 have e4:=uiz q b.r3
 have b5:=um2 q cut
 have c1:=upi q mn
 have c9:=uej q band.cc
 have b1:=udW q (le_refl 0)
 have c6:=uf5 q (le_refl 0)
 have d1:=ui6 q ht
 have b2:=udy q (le_refl 0)
 have c3:=ueb q band.cap
 have b6:=udX q b.p9
 have c7:=udY q b.p16
 have e5:=uiN q b.p16
 have d2:=ud3 q b.p8
 have f2:=ujf q b.p13
 have e6:=uhS q b.p13
 have b3:=ueI q band.xx
 have c2:=ueC q b.p14
 have d3:=ug5 q rfl
 have e7:=uqA q b.hz
 have b7:=udh q b.n0
 have d6:=ueh q b.n1
 have c8:=udt q b.n3
 have b4:=give26 q _s
 have c4:=give84 q _s
 have d4:=uCJV q _s rfl
 have d5:=uAxn q _s
 have e2:=uAxo q _s
 have e0:=uAFE q band
 have e9:=uvs q geo.tr.1
 have e3:=u0M q geo.tr.2
 have d8:=uAex q band
 have f0:=uCF9 q band
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBrb (z:=q) e8 b9 c0 b0 b8 b5 c1 (ugS q bad) b1 c6 b2 c3 (uer q fee pos) b6 d2 b3 c2 c8 b4 e2
  .exact uBrc (z:=q) e8 d0 b9 c0 b0 b8 c5 (ugS q bad) c9 b1 c6 b2 c3 (ues q fee neg) b6 c7 b3 c2 c8 b4 e2
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBrd (z:=q) (payR1848510 q _s) (ueb q band.cap) (give84 q _s) (LF6047 q _s) (payR950017 q gate.ex78x17) d9 e3 a9 e1 d0 b9 c0 f1 b0 b8 f4 b5 c1 (uf9 q bad) c9 b1 c6 b2 (uer q fee pos) b6 (ubz q pos) e5 d2 f2 b3 c2 d3 b7 d6 b4 d4 d8 e0 e9 e3
  .exact uBre (z:=q) (payR1848510 q _s) (ueb q band.cap) (give84 q _s) (LF6047 q _s) (payR950017 q gate.ex78x17) d9 a9 e1 d0 b9 c0 b0 b8 c5 b5 (uf9 q bad) c9 b1 c6 d1 b2 (ues q fee neg) b6 c7 b3 c2 d3 b7 d6 b4 d4 f0
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBrg (z:=q) d7 (atom34 q bad) b9 c0 b0 b5 c1 b1 d1 b2 (uer q fee pos) b6 (ubz q pos) d2 b3 c2 b7 c8 b4 c4 d5
  .exact uBrh (z:=q) d7 (atom34 q bad) b9 c0 b0 b8 c5 b5 c1 b1 d1 b2 (ues q fee neg) b6 c7 b3 c2 b7 c8 b4 c4 d5
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBri (z:=q) e1 b8 c9 e5 c2 (LF6047 q _s) (usA q geo.tr.2) (u2A q geo.tr.1) (uCFE q band) e0 d9 d0 b9 c0 b0 b5 c1 (ugA q bad) b1 c6 b2 c3 (uer q fee pos) b6 (ubz q pos) d2 b3 b7 b4 c4
  .exact uBrj (z:=q) a9 b5 c1 e7 (LF6047 q _s) (uCFE q band) d9 d0 b9 c0 b0 b8 c5 (ugA q bad) c9 b1 c6 b2 c3 (ues q fee neg) b6 c7 b3 c2 b7 b4 c4
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBrk (z:=q) (payR1848510 q _s) (payR950001 q gate.ex78x1) _g1 _g c2 d8 _g0 d0 c9 d6 _g2 d7 b9 c0 b0 b8 b5 c1 (ugL q bad) b1 c6 b2 c3 (uer q fee pos) b6 d2 b3 d3 b7 b4 c4 d4
  .exact uBrl (z:=q) (payR1848510 q _s) (payR950001 q gate.ex78x1) _g1 _g b5 d8 _g0 d0 d6 _g2 d7 b9 c0 b0 b8 c5 (ugL q bad) c9 b1 c6 b2 c3 (ues q fee neg) b6 c7 b3 c2 d3 b7 b4 c4 d4
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBrm (z:=q) c3 (LF6047 q _s) _g d7 b9 c0 b0 b5 c1 (ugK q bad) b1 d1 b2 (uer q fee pos) b6 (ubz q pos) d2 b3 c2 b7 c8 b4 c4 d5
  .exact uBrn (z:=q) c3 (LF6047 q _s) _g d7 b9 c0 b0 b8 c5 b5 c1 (ugK q bad) b1 d1 b2 (ues q fee neg) b6 c7 b3 c2 b7 c8 b4 c4 d5
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBro (z:=q) _g0 c3 (LF6047 q _s) d7 b9 c0 b0 b5 c1 (ugJ q bad) b1 d1 b2 (uer q fee pos) b6 (ubz q pos) d2 b3 c2 b7 c8 b4 c4 d5
  .exact uBrp (z:=q) _g0 c3 (LF6047 q _s) d7 b9 c0 b0 b8 c5 b5 c1 (ugJ q bad) b1 d1 b2 (ues q fee neg) b6 c7 b3 c2 b7 c8 b4 c4 d5
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBrr (z:=q) c6 (LF6047 q _s) b8 d9 d0 f0 e1 b9 c0 b0 b5 c1 (ugC q bad) b1 d1 b2 c3 (uer q fee pos) b6 (ubz q pos) d2 b3 c2 b7 b4 c4
  .exact uBrs (z:=q) c6 (LF6047 q _s) d9 d0 d8 e1 b9 c0 b0 b8 c5 b5 (ugC q bad) c9 b1 d1 b2 c3 (ues q fee neg) b6 c7 b3 c2 b7 b4 c4
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBrt (z:=q) d6 c4 d5 d7 d0 b0 b8 c5 b5 c1 (ugE q bad) b1 b2 c3 (uer q fee pos) b6 (ubz q pos) c7 b3 d3 b7 c8 b4 d4 e2
  .exact uBru (z:=q) c9 d6 c4 d5 d7 d0 b0 b8 c5 e4 b5 c1 (ugE q bad) b1 b2 c3 (ues q fee neg) b6 c7 e6 b3 d3 b7 c8 b4 d4 e2
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBuN (z:=q) f3 e8 d0 b0 b8 c5 b5 c1 (ugB q bad) b1 c6 b2 (uer q fee pos) (ubz q pos) c7 b3 e7 b7 c8 b4 c4
  .exact uBuO (z:=q) f3 e8 d0 b0 b8 c5 e4 b5 (ugB q bad) c9 b1 c6 b2 (ues q fee neg) c7 e6 b3 e7 b7 c8 b4 c4
 .by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases _pn with pos|neg
  .exact uBrv (z:=q) (atom4822 q badx23) (atom4824 q bad75) (LF6047 q _s) (ulDWide q b.n3 badx23) (LF5229 q _s0) b9 (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) a9 d9 e1 d0 c0 f1 b0 b8 b5 c1 (uhRWide q b.n3 badx6) c9 b1 c6 d1 b2 c3 (uer q fee pos) b6 (ubz q pos) e5 d2 f2 b3 c2 d3 b7 d6 b4 d4 d8 e0 e9 e3
  .exact uBrw (z:=q) (payR1400022 q gate.shortK9) (atom4822 q badx23) (atom4824 q bad75) (LF6047 q _s) (ulDWide q b.n3 badx23) (LF5229 q _s0) d9 (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) a9 e1 d0 b9 c0 b0 b8 b5 c1 (uhRWide q b.n3 badx6) c9 b1 c6 d1 b2 (ues q fee neg) b6 d2 b3 c2 d3 b7 d6 b4 d4 d8 e0
 .by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases _pn with pos|neg
  .exact uBrx (z:=q) c4 (by change q.dt<=0;norm_num[q]) d7 d0 b0 b8 c5 b5 c1 (ugj q badL) b1 b2 c3 (uer q fee pos) b6 (ubz q pos) c7 b3 d3 b7 c8 b4 d4 d5
  .exact uBry (z:=q) d1 _g0 d6 d7 d0 b0 b8 c5 e4 b5 (ugj q badL) c9 b1 b2 c3 (ues q fee neg) b6 c7 e6 b3 d3 b7 c8 b4 d4 d5
theorem uCYv {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .p 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _g0:=atom11 q gate.crossFour73
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine256:=band.fine256 (by decide)
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have f8:=atom11 q gate.crossFour73
 have e1:=atom19 q gate.short41b
 have c9:=atom29 q fine256
 have b0:=udf q b.p15
 have d2:=ue8 q r.r3
 have b5:=udr q b.p10
 have c3:=ud8 q r.r0
 have d3:=uen q r.r4
 have d6:=ueo q b.p11
 have c7:=ueR q b.p17
 have b8:=ueE q r.r6
 have b6:=um2 q cut
 have d0:=upi q mn
 have b9:=uej q band.cc
 have b1:=udW q r.dn
 have d8:=ujr q hoff
 have d7:=uf5 q r.tn
 have d4:=ugu q r.ht
 have c4:=udy q r.un
 have e5:=ujs q r.ixn
 have f6:=ufd q r.ha
 have c8:=ueb q band.cap
 have f7:=ufe q r.sn
 have b2:=udX q b.p9
 have c0:=udY q b.p16
 have c5:=ud3 q b.p8
 have b3:=ueI q band.xx
 have c1:=ueC q b.p14
 have d9:=ug5 q rfl
 have b7:=udh q b.n0
 have d1:=ueh q b.n1
 have c2:=udt q b.n3
 have b4:=give26 q prices
 have e8:=uCJW q prices
 have c6:=uAfz q prices
 have e9:=uAxn q prices
 have f1:=uCLZ q prices
 have e0:=uAFG q band
 have f3:=uAes q band
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBzB (z:=q) (payR950013 q gate.ex78x13) c3 b8 c0 e0 _g0 c9 b0 d2 b5 d3 b6 d0 (ugDOld77 q mv.tn bad) b1 d4 c4 c8 (uer q fee pos) b2 (ubz q pos) b3 b7 d1 c2 b4
  .exact uBzC (z:=q) (payR950013 q gate.ex78x13) b6 e0 _g0 c9 b0 d2 c3 d3 b8 (ugDOld77 q mv.tn bad) b9 b1 d4 c4 f6 c8 f7 (ues q fee neg) b2 c0 b3 c1 b7 d1 c2 b4
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBzD (z:=q) e1 c9 b0 b5 d6 c7 b6 (ugb q bad) b9 b1 d7 c4 c8 (uer q fee pos) b2 c5 b3 d1 c2 b4
  .exact uBzE (z:=q) e1 c9 b0 b5 d6 c7 b8 (ugb q bad) b9 b1 d8 d7 e5 c8 (ues q fee neg) b2 c0 b3 c1 d9 d1 c2 b4
 .intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases _pn with pos|neg
  .exact uBzF (z:=q) b9 c1 (LF6048 q prices) (LF6046 q prices) (LF6206 q prices) (by change (q.x11+((-2)*q.x14+((-2)*q.x15+((-2)*q.x16+((-1)*q.x17+q.x18)))))<=0;dsimp only [q];linarith only [b.p16]) (ug9 q b.p12) (by change ((-1)*q.x13+(q.x15+2*q.x16))<=0;dsimp only [q];linarith only [b.p13]) (by change (1+(2*q.x13+((-1)*q.x8+(-1)*q.x9)))<=0;dsimp only [q];linarith only [mv.roof.ldeg]) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (LF5141 q prices) (LF5142 q prices) e1 c9 b0 b5 d6 c7 b6 d0 b1 d8 d7 c4 (uer q fee pos) b2 (ubz q pos) c5 b3 d9 b7 d1 c2 b4 e8 c6 e9 f1 f3 (uhm q ⟨ht,bad⟩)
  .exact uBzG (z:=q) (payR700274 q prices) (payR700280 q prices) (LF6048 q prices) (LF6046 q prices) (LF6206 q prices) (uiy q b.r0) (LF5141 q prices) (LF5142 q prices) e1 c9 b0 b5 d6 c7 b8 b6 b9 b1 d8 d7 c4 e5 (ues q fee neg) b2 c0 b3 c1 d9 b7 d1 c2 b4 e8 c6 e9 f1 e0 (uhm q ⟨ht,bad⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine256:=band.fine256 (by decide)
   have f4:=atom17 q failB
   have c9:=atom29 q fine256
   have b0:=udf q b.p15
   have d2:=ue8 q r.r3
   have b5:=udr q b.p10
   have c3:=ud8 q r.r0
   have d3:=uen q r.r4
   have b8:=ueE q r.r6
   have b6:=um2 q cut
   have d0:=upi q mn
   have e2:=uft q boost0
   have b9:=uej q band.cc
   have b1:=udW q r.dn
   have e3:=uiY q bound
   have e4:=uid q gm
   have d5:=ug3 q jn
   have c8:=ueb q band.cap
   have e6:=uge q lm
   have b2:=udX q b.p9
   have c0:=udY q b.p16
   have c5:=ud3 q b.p8
   have b3:=ueI q band.xx
   have c1:=ueC q b.p14
   have b7:=udh q b.n0
   have c2:=udt q b.n3
   have b4:=give26 q prices
   have c6:=uAfz q prices
   have f2:=uCLp q prices
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBzH (z:=q) (payR700274 q prices) (payR700276 q prices) (payR700280 q prices) (atom2 q bad3) (atom7 q bad7) (atom4817 q failB) (LF6050 q prices) (LF6046 q prices) (LF6047 q prices) (LF6048 q prices) (LF6049 q prices) (ug9 q b.p12) (ueR q b.p17) (by change ((-1)*q.x13+(q.x15+2*q.x16))<=0;dsimp only [q];linarith only [b.p13]) (by change (q.x11+((-2)*q.x14+((-2)*q.x15+((-2)*q.x16+((-1)*q.x17+q.x18)))))<=0;dsimp only [q];linarith only [b.p16]) (by change (3+(5*q.ix+((-2)*q.x1+(q.x12+2*q.x13))))<=0;dsimp only [q];linarith only [mv.roof.lphi]) (by change (1+(2*q.x13+((-1)*q.x8+(-1)*q.x9)))<=0;dsimp only [q];linarith only [mv.roof.ldeg]) (ufd q r.ha) (ufe q r.sn) (BF9002 q geo.tr.1) (ueh q b.n1) (atom6 q bad6) (uCLZ q prices) (by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]) (LF5143 q prices) (uf5 q r.tn) (LF5141 q prices) d2 (LF5142 q prices) (LF5144 q prices) (uAFG q band) (atom3 q bad4) f4 c9 b0 b5 c3 d3 b6 d0 e2 b1 e3 e4 d5 c8 e6 (uer q fee pos) b2 (ubz q pos) c5 b3 b7 c2 b4 c6 f2
   .exact uBzI (z:=q) (payR1500019 q failB) (payR700274 q prices) (payR700276 q prices) (payR700280 q prices) (LF6046 q prices) (LF6047 q prices) (LF6048 q prices) (LF6049 q prices) (atom4817 q failB) (atom2 q bad3) (atom7 q bad7) (LF6050 q prices) b5 (ueh q b.n1) (atom6 q bad6) (uCLZ q prices) (by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]) (LF5143 q prices) (uf5 q r.tn) (LF5141 q prices) (LF5142 q prices) (LF5144 q prices) b6 (uAFG q band) (atom3 q bad4) f4 c9 b0 d2 c3 d3 b8 e2 b9 b1 e3 e4 d5 c8 e6 (ues q fee neg) b2 c0 c5 b3 c1 b7 c2 b4 c6 f2
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a9:=atom9 q gate.crossPlus73
   have f5:=atom43 q fit.area
   have b0:=udf q b.p15
   have b5:=udr q b.p10
   have c3:=ud8 q r.r0
   have c7:=ueR q b.p17
   have b8:=ueE q r.r6
   have b6:=um2 q cut
   have d0:=upi q mn
   have b9:=uej q band.cc
   have b1:=udW q r.dn
   have d4:=ugu q r.ht
   have c4:=udy q r.un
   have d5:=ug3 q jn
   have b2:=udX q b.p9
   have c0:=udY q b.p16
   have c5:=ud3 q b.p8
   have b3:=ueI q band.xx
   have c1:=ueC q b.p14
   have b7:=udh q b.n0
   have b4:=give26 q prices
   have e7:=give84 q prices
   have c6:=uAfz q prices
   have f0:=uAxo q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBzJ (z:=q) (ue8 q r.r3) (uen q r.r4) (uft q boost0) (ueb q band.cap) (udt q b.n3) (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (LF5143 q prices) (LF5141 q prices) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (atom17 q failB) a9 f5 b0 b5 c3 c7 b8 b6 d0 (ugM q bad) b1 d4 c4 d5 (uer q fee pos) b2 c0 c5 b3 c1 b7 b4 e7 c6 f0
   .exact uBzK (z:=q) (atom19 q gate.short41b) (ufd q r.ha) (ufe q r.sn) (by change ((-1)*q.dt+q.j)<=0;dsimp only [q];linarith only [jt]) (LF6047 q prices) (ue8 q r.r3) (uen q r.r4) (uft q boost0) (ueb q band.cap) (udt q b.n3) (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (LF5143 q prices) (LF5141 q prices) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (atom17 q failB) a9 f5 b0 b5 c3 c7 b8 b6 (ugM q bad) b9 b1 d4 c4 d5 (ues q fee neg) b2 c0 c5 b3 c1 b7 b4 e7 c6 f0
theorem stp32 {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .p 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,shift76] using prices
 have _s0:=by simpa only [q,shift76] using spprices
 have _g:=atom11 q gate.crossFour73
 have _g0:=atom11130 q gate.crossEven73x77
 have _g1:=atom18 q gate.short63
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut32x73 rfl).2
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have f8:=atom10 q gate.crossFour68
 have f9:=atom11 q gate.crossFour73
 have f0:=atom12 q gate.cross3
 have d5:=atom13 q gate.crossEven73
 have d8:=atom19 q gate.short41b
 have e6:=atom20 q gate.wr72
 have c0:=udf q b.p15
 have b9:=udr q b.p10
 have e7:=ug9 q b.p12
 have b4:=ueo q b.p11
 have f5:=uwd q b.r2
 have b0:=ueR q b.p17
 have c1:=uiy q b.r0
 have c4:=umC q cut
 have d3:=uon q mn
 have e8:=uoP q b.r1
 have f1:=uiz q b.r3
 have d0:=upJ q cutX
 have f6:=u1h q b.cor
 have c5:=uej q band.cc
 have b1:=udW q (le_refl 0)
 have e2:=uf5 q (le_refl 0)
 have b5:=ui6 q ht
 have b2:=udy q (le_refl 0)
 have b3:=ueb q band.cap
 have b6:=udX q b.p9
 have b8:=udY q b.p16
 have e4:=uiN q b.p16
 have d6:=ud3 q b.p8
 have f2:=uhS q b.p13
 have c2:=ueI q band.xx
 have c8:=ueC q b.p14
 have d9:=ug5 q rfl
 have e9:=uqA q b.hz
 have b7:=udh q b.n0
 have d1:=ueh q b.n1
 have c7:=udt q b.n3
 have e0:=give99 q _s rfl
 have f7:=uCJy q _s0
 have c6:=uAft q _s
 have c3:=uAxi q _s
 have d4:=uAyD q _s
 have c9:=uAgM q _s
 have d2:=uAyq q _s
 have e5:=uAgY q _s
 have f3:=uml q geo.tr.1
 have e1:=usA q geo.tr.2
 have e3:=uATa q band
 have d7:=u7N q band
 have f4:=uAew q band
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBrz (z:=q) d3 d0 c8 a8 d8 c0 b9 b4 b0 c4 (ugS q bad) c5 b1 b5 b2 b3 (uer q fee pos) b6 d6 c2 d9 c7 e0 c6 d2
  .exact uBr0 (z:=q) d8 c0 b9 b4 b0 c1 (ugS q bad) f6 c5 b1 b5 b2 b3 (ues q fee neg) b6 b8 c2 c8 c7 c6 d2
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBr2 (z:=q) _g1 (BF9027 q band) a9 e6 c0 b9 e7 b4 f5 b0 c1 c4 d3 e8 d0 (uf9 q bad) b1 b5 b2 b3 (uer q fee pos) b6 (ubz q pos) b8 e4 d6 d9 b7 d1 e0 c3 c9 d7 f3 e1
  .exact uBr3 (z:=q) _g (uCIe q _s) _g1 (BF8005 q band) a9 e6 c0 b9 b4 b0 c1 c4 (uf9 q bad) c5 b1 b5 b2 b3 (ues q fee neg) b6 b8 c2 c8 d9 b7 d1 e0 c3 c9 d7
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBr4 (z:=q) d5 (atom34 q bad) c0 b9 b4 b0 c1 c4 d0 b1 b5 b2 b3 (uer q fee pos) b6 b8 c2 b7 c7 c6 d4 c9
  .exact uBr5 (z:=q) d5 (atom34 q bad) c0 b9 b4 b0 c1 f6 c5 b1 b5 b2 b3 (ues q fee neg) b6 b8 c2 c8 b7 c7 c6 d4
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBr6 (z:=q) e9 (u2A q geo.tr.1) (uCFf q band) (BF9025 q band) a9 d8 e6 c0 b9 e7 b4 f5 b0 c1 c4 d3 e8 d0 (ugA q bad) b1 b5 b2 b3 (uer q fee pos) b6 (ubz q pos) b8 e4 d6 d9 b7 d1 e0 c6 c3 c9 d2 e3 f3 e1
  .exact uBr7 (z:=q) (payR1648290 q _s) (payR700637 q _s) (payR950017 q gate.ex78x17) (BF9027 q band) a9 d8 e6 c0 b9 b4 b0 c1 (ugA q bad) c5 b1 b5 b2 b3 (ues q fee neg) b6 b8 c2 c8 d9 b7 d1 e0 c6 c3 c9 d2 e3
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBr8 (z:=q) (BF9027 q band) f0 d3 d0 (by change q.dt<=0;norm_num[q]) c5 c3 d7 _g d5 c0 b9 b4 b0 c4 (ugL q bad) b1 e2 b2 b3 (uer q fee pos) b6 (ubz q pos) d6 c2 b7 d1 c9 d2
  .exact uBr9 (z:=q) (BF9027 q band) f0 c4 c9 (by change q.dt<=0;norm_num[q]) d7 _g d5 c0 b9 b4 b0 c1 (ugL q bad) c5 b1 e2 b2 b3 (ues q fee neg) b6 b8 c2 c8 b7 d1 c3 d2
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBsA (z:=q) d5 c0 b9 b4 b0 c1 c4 d0 (ugK q bad) b1 b5 b2 b3 (uer q fee pos) b6 b8 c2 b7 c6 d4 c9 e5
  .exact uBsB (z:=q) d5 c0 b9 b4 b0 c1 (ugK q bad) c5 b1 b5 b2 b3 (ues q fee neg) b6 b8 c2 c8 b7 c6 c3 d4 e5
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBsD (z:=q) d5 c0 b9 b4 b0 c1 c4 d0 (ugJ q bad) b1 b5 b2 b3 (uer q fee pos) b6 b8 c2 b7 c7 c6 d4 c9
  .exact uBsE (z:=q) d5 c0 b9 b4 b0 c1 (ugJ q bad) c5 b1 b5 b2 b3 (ues q fee neg) b6 b8 c2 c8 b7 c7 c6 c3 d4
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBsF (z:=q) (payR1648290 q _s) (payR950015 q gate.ex78x15) (payR950016 q gate.ex78x16) (payR950017 q gate.ex78x17) a8 d8 c0 b9 e7 b4 b0 c1 c4 d3 e8 d0 (ugC q bad) b1 b5 b2 b3 (uer q fee pos) b6 (ubz q pos) b8 e4 d6 d9 b7 c7 e0 c6 c3 c9 d2 f4 f3 e1
  .exact uBsG (z:=q) (payR1648290 q _s) (payR950015 q gate.ex78x15) (payR950016 q gate.ex78x16) (payR950017 q gate.ex78x17) a8 d8 c0 b9 b4 b0 c1 (ugC q bad) c5 b1 b5 b2 b3 (ues q fee neg) b6 b8 c2 c8 d9 b7 c7 e0 c6 c3 c9 d2 f4
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBsH (z:=q) d5 b4 b0 c1 c4 d3 d0 (ugE q bad) b1 b5 b2 b3 (uer q fee pos) b6 (ubz q pos) b8 b7 c6 c3 d4 e5
  .exact uBsI (z:=q) f0 d5 b0 f1 (ugE q bad) c5 b1 b5 b2 b3 (ues q fee neg) b6 b8 f2 c2 c8 b7 d1 c3 d4 d2
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBuQ (z:=q) f8 d8 b4 b0 c1 c4 d3 d0 (ugB q bad) b1 b5 b2 b3 (uer q fee pos) (ubz q pos) b8 e9 b7 c7 c6 c3
  .exact uBuR (z:=q) f8 d8 b4 b0 c4 e8 f1 (ugB q bad) c5 b1 b5 b2 b3 (ues q fee neg) b8 f2 c2 e9 b7 c7 c6 c3
 .by_contra! bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases _pn with pos|neg
  .exact uBsJ (z:=q) (payR1400022 q gate.shortK9) (payR1648290 q _s) (uAgM q _s) (payR950017 q gate.ex78x17) (BF9025 q band) (BF9047 q band) a8 a9 e9 (LF6184 q _s) c4 e2 b3 d1 (LF5230 q _s0) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) d8 c7 e3 e6 c0 b9 b4 b0 d3 (ulDWide q b.n3 badx23) (uhRWide q b.n3 badx6) c5 b1 b5 b2 (uer q fee pos) b6 d6 c2 c8 b7 f7 c3
  .exact uBsK (z:=q) (payR1400022 q gate.shortK9) (payR1648290 q _s) (uqA q b.hz) (LF6184 q _s) (uAgM q _s) (payR950017 q gate.ex78x17) (BF9025 q band) (BF9026 q band) (BF9047 q band) (BF9051 q band) (LF6167 q _s) b0 e2 b3 (LF5230 q _s0) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) d8 c7 e3 e6 c0 b9 b4 c1 (ulDWide q b.n3 badx23) (uhRWide q b.n3 badx6) c5 b1 b5 b2 (ues q fee neg) b6 b8 d6 c2 c8 b7 d1 f7 c3
 .by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases _pn with pos|neg
  .exact uBsL (z:=q) (payR700637 q _s) (payR950001 q gate.ex78x1) (payR950009 q gate.ex78x9) (payR950010 q gate.ex78x10) (umf q badR) e2 e4 _g0 e1 (u2A q geo.tr.1) (uCFG q band) (BF8004 q geo.tr.2) (BF8008 q band) (stairPrice77x32 q band) c0 b9 (LF6132 q _s) c9 d2 d6 d1 c7 d7 f0 d5 b4 b0 c1 c4 d3 d0 (ugj q badL) b1 b5 b2 b3 (uer q fee pos) b6 (ubz q pos) b8 b7 c3 d4 e5
  .exact uBsM (z:=q) (payR700637 q _s) (payR950001 q gate.ex78x1) (payR950009 q gate.ex78x9) (payR950010 q gate.ex78x10) b9 e7 e2 e4 (LF6183 q _s) _g0 (uAAn q geo.tr.2) e1 (u2A q geo.tr.1) (uCFG q band) (BF8008 q band) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (stairPrice77x32 q band) (LF6132 q _s) d1 c9 d2 c4 b4 c1 d3 d0 c7 d7 f0 d5 b0 f1 (umf q badR) (ugj q badL) c5 b1 b5 b2 b3 (ues q fee neg) b6 b8 f2 c2 c8 b7 c3 d4 e5
theorem movp32 {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .p 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _g5:=atom11 q gate.crossFour73
 have ex32:(x 15-2*x 19)<2048\/2048<(x 15-2*x 19)\/((x 18-x 19)/2)<0\/0<((x 18-x 19)/2)\/joint<=1800\/cr<=0:=by
  rcases lt_trichotomy (x 15-2*x 19) 2048 with h|h|h
  .exact .inl h
  .rcases lt_trichotomy ((x 18-x 19)/2) 0 with z0|z0|z0
   .exact .inr (.inr (.inl z0))
   .exact .inr (.inr (.inr (.inr (band.extra32x71 rfl h z0))))
   .exact .inr (.inr (.inr (.inl z0)))
  .exact .inr (.inl h)
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut32x73 rfl).2
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a8:=atom8 q gate.cross15
 have d4:=atom10 q gate.crossFour68
 have h4:=atom11 q gate.crossFour73
 have d5:=atom19 q gate.short41b
 have h3:=atom35 q fit.volume
 have b0:=udf q b.p15
 have d6:=ue8 q r.r3
 have b7:=udr q b.p10
 have h0:=ug9 q b.p12
 have c5:=ud8 q r.r0
 have c6:=uen q r.r4
 have e7:=ueo q b.p11
 have c7:=ueR q b.p17
 have b8:=ueE q r.r6
 have c2:=umC q cut
 have d0:=uon q mn
 have f4:=uk5 q r.r7
 have c3:=upJ q cutX
 have f5:=unh q r.bn
 have b4:=uej q band.cc
 have b1:=udW q r.dn
 have f0:=ujr q hoff
 have e8:=uf5 q r.tn
 have d8:=ugu q r.ht
 have b5:=udy q r.un
 have g0:=ujs q r.ixn
 have g1:=ufd q r.ha
 have b2:=ueb q band.cap
 have g3:=ufe q r.sn
 have b3:=udX q b.p9
 have b9:=udY q b.p16
 have c8:=ud3 q b.p8
 have b6:=ueI q band.xx
 have c0:=ueC q b.p14
 have f1:=ug5 q rfl
 have c1:=udh q b.n0
 have d3:=ueh q b.n1
 have c4:=udt q b.n3
 have d1:=give64 q prices
 have f2:=uCIe q prices
 have c9:=uAfj q prices
 have e0:=uAft q prices
 have e1:=uAxa q prices
 have f3:=uAxi q prices
 have g4:=uAyD q prices
 have g5:=uCLi q prices
 have e2:=uAyM q prices
 have e3:=uAgM q prices
 have e4:=uAyq q prices
 have e5:=uAgY q prices
 have e6:=uAzE q prices
 have d2:=uwt q band
 have g6:=u4R q ex32
 have g7:=u4S q band
 have g8:=uATc q geo.tr.2
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBzL (z:=q) d3 (LF6132 q prices) (LF6183 q prices) (LF6184 q prices) d4 b4 (LF6026 q prices) e4 d2 (BF9027 q band) _g5 b0 d6 c5 c6 b8 c2 c3 (ugDOld77 q mv.tn bad) b1 d8 b5 g1 b2 g3 (uer q fee pos) b3 b9 b6 c0 c1 c4 g5 e5
  .exact uBzM (z:=q) (uADr q r.r1) (uz4 q r.r5) (usA q geo.tr.2) (u2A q geo.tr.1) (uCFf q band) c7 c2 d0 c3 d3 (by change (q.x13+((-1)*q.x15+(-2)*q.x16))<=0;dsimp only [q];linarith only [b.p13]) (LF6183 q prices) d4 (LF6132 q prices) (LF6184 q prices) (LF6026 q prices) f4 d2 g8 (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9025 q band) _g5 h3 b0 d6 c5 c6 b8 (ugDOld77 q mv.tn bad) b4 b1 d8 b5 g1 b2 g3 (ues q fee neg) b3 b9 b6 c0 c1 c4 g5 e5
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBzN (z:=q) (LF6026 q prices) a8 d5 b0 b7 e7 c7 (ugb q bad) b4 b1 f0 e8 b2 (uer q fee pos) b3 (ubz q pos) c8 b6 f1 d3 c4 f2 e4
  .exact uBzO (z:=q) d5 b0 b7 e7 c7 b8 (ugb q bad) b4 b1 e8 b5 g0 b2 (ues q fee neg) b3 b9 b6 c0 d3 c4 f3 e4
 .intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases _pn with pos|neg
  .exact uBzP (z:=q) d4 d5 b0 b7 e7 c7 c2 d0 c3 f5 b4 b1 f0 e8 b5 b2 (uer q fee pos) b3 (ubz q pos) c8 b6 c0 f1 c1 d3 c4 d1 f2 c9 e0 e1 f3 g4 e2 e3 e4 e6 d2 g6 g7 (uhm q ⟨ht,bad⟩)
  .exact uBzQ (z:=q) a8 d4 d5 b0 b7 h0 e7 c7 b8 c2 f4 c3 f5 b4 b1 f0 e8 b5 g0 b2 (ues q fee neg) b3 b9 b6 c0 f1 c1 d3 c4 d1 f2 c9 e0 e1 f3 g4 e2 e3 e4 e6 d2 g6 g7 g8 (uhm q ⟨ht,bad⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have _g0:=guard77x9640 q gate.nqFour76
   have _g1:=atom11 q gate.crossFour73
   have _g2:=atom19 q gate.short41b
   have _g3:=atom12 q gate.cross3
   have _g4:=atom8 q gate.cross15
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have cutX:=(band.cut32x73 rfl).2
   have a9:=atom9 q gate.crossPlus73
   have d4:=atom10 q gate.crossFour68
   have e9:=atom17 q failB
   have g9:=atom43 q fit.area
   have b0:=udf q b.p15
   have d6:=ue8 q r.r3
   have b7:=udr q b.p10
   have c5:=ud8 q r.r0
   have c6:=uen q r.r4
   have c7:=ueR q b.p17
   have b8:=ueE q r.r6
   have c2:=umC q cut
   have d0:=uon q mn
   have c3:=upJ q cutX
   have d7:=uft q boost0
   have b4:=uej q band.cc
   have b1:=udW q r.dn
   have f6:=uiY q bound
   have f7:=uid q gm
   have d8:=ugu q r.ht
   have b5:=udy q r.un
   have g2:=ug3 q jn
   have b2:=ueb q band.cap
   have d9:=uge q lm
   have b3:=udX q b.p9
   have b9:=udY q b.p16
   have c8:=ud3 q b.p8
   have b6:=ueI q band.xx
   have c0:=ueC q b.p14
   have c1:=udh q b.n0
   have c4:=udt q b.n3
   have d1:=give64 q prices
   have c9:=uAfj q prices
   have e1:=uAxa q prices
   have e2:=uAyM q prices
   have e6:=uAzE q prices
   have d2:=uwt q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBzR (z:=q) (boost77x156116 q prices) (payR704268 q prices) (payR704411 q prices) (payR704570 q prices) (payR950013 q gate.ex78x13) _g4 (uk5 q r.r7) (umJ q ln) (atom4817 q failB) (atom4819 q bad9) (LF6261 q prices) _g0 (boost77x20871 q prices) (usA q geo.tr.2) (u2A q geo.tr.1) (uCFf q band) (BF9051 q band) c0 d6 (ug9 q b.p12) (by change ((-1)*q.x13+(q.x15+2*q.x16))<=0;dsimp only [q];linarith only [b.p13]) (by change (q.x11+((-2)*q.x14+((-2)*q.x15+((-2)*q.x16+((-1)*q.x17+q.x18)))))<=0;dsimp only [q];linarith only [b.p16]) (by change (3+(5*q.ix+((-2)*q.x1+(q.x12+2*q.x13))))<=0;dsimp only [q];linarith only [mv.roof.lphi]) (by change (1+(2*q.x13+((-1)*q.x8+(-1)*q.x9)))<=0;dsimp only [q];linarith only [mv.roof.ldeg]) (ufd q r.ha) (ufe q r.sn) (ueo q b.p11) _g3 (unh q r.bn) (BF9002 q geo.tr.1) (BF9014 q band) (BF9026 q band) _g1 (LF5145 q prices) _g2 (ujr q hoff) (ug5 q rfl) (uAgM q prices) (LF5146 q prices) (LF5147 q prices) (BF8001 q band) (BF8002 q band) (atom0 q bad5) (atom1 q bad1) (atom2 q bad3) (atom4 q bad2) (atom5 q bad0) a9 d4 e9 g9 b0 b7 c5 c6 c7 b8 c2 d0 c3 d7 b4 b1 f6 f7 d8 b5 g2 b2 d9 (uer q fee pos) b3 (ubz q pos) b9 c8 b6 c1 c4 d1 c9 e1 e2 e6 d2
   .exact uBzS (z:=q) (payR1500019 q failB) (payR704268 q prices) (payR704411 q prices) (payR704570 q prices) (contour77 q band) _g4 (umJ q ln) _g0 (boost77x20871 q prices) (boost77x156116 q prices) (boost77x159302 q prices) (usA q geo.tr.2) (uCFf q band) (BF9051 q band) (stairPrice77x32 q band) (twinPrice77 q band) (atom4817 q failB) c3 (LF6261 q prices) (ug9 q b.p12) (uk5 q r.r7) (by change (3+(5*q.ix+((-2)*q.x1+(q.x12+2*q.x13))))<=0;dsimp only [q];linarith only [mv.roof.lphi]) d0 (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (atom4819 q bad9) (by change (q.x11+((-2)*q.x14+((-2)*q.x15+((-2)*q.x16+((-1)*q.x17+q.x18)))))<=0;dsimp only [q];linarith only [b.p16]) (by change (q.x13+((-1)*q.x15+(-2)*q.x16))<=0;dsimp only [q];linarith only [b.p13]) (ufd q r.ha) (ufe q r.sn) _g3 (uiy q b.r0) (uATc q geo.tr.2) (BF9000 q (by rcases geo.degrees.first with e|e;left;unfold terminalSmall.uAoe at e;linarith only[e];right;unfold terminalSmall.uAof at e;linarith only[e])) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9014 q band) (BF9026 q band) _g1 (LF5145 q prices) (LF5147 q prices) _g2 (ujr q hoff) (ug5 q rfl) (uAgM q prices) (LF5146 q prices) (BF8001 q band) (BF8002 q band) (atom0 q bad5) (atom1 q bad1) (atom2 q bad3) (atom4 q bad2) (atom5 q bad0) a9 d4 e9 g9 b0 d6 b7 c5 c6 c7 b8 c2 d7 b4 b1 f6 f7 d8 b5 g2 b2 d9 (ues q fee neg) b3 b9 c8 b6 c0 c1 c4 d1 c9 e1 e2 e6 d2
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have _g:=atom11 q gate.crossFour73
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have cutX:=(band.cut32x73 rfl).2
   have a8:=atom8 q gate.cross15
   have e9:=atom17 q failB
   have d5:=atom19 q gate.short41b
   have b0:=udf q b.p15
   have b7:=udr q b.p10
   have c5:=ud8 q r.r0
   have c6:=uen q r.r4
   have b8:=ueE q r.r6
   have c2:=umC q cut
   have d0:=uon q mn
   have c3:=upJ q cutX
   have d7:=uft q boost0
   have b4:=uej q band.cc
   have b1:=udW q r.dn
   have f8:=ulq q jt
   have b5:=udy q r.un
   have f9:=uiE q gn
   have b2:=ueb q band.cap
   have d9:=uge q lm
   have b3:=udX q b.p9
   have b9:=udY q b.p16
   have c8:=ud3 q b.p8
   have b6:=ueI q band.xx
   have c0:=ueC q b.p14
   have c1:=udh q b.n0
   have d1:=give64 q prices
   have c9:=uAfj q prices
   have e0:=uAft q prices
   have e3:=uAgM q prices
   have e5:=uAgY q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBzT (z:=q) (payR701478 q prices) _g (ue8 q r.r3) b8 (ufd q r.ha) (ufe q r.sn) b9 (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (LF5146 q prices) (by change (-1)*q.j<=0;dsimp only [q];linarith only [jn]) a8 e9 d5 b0 b7 c5 c6 c2 d0 c3 (ugM q bad) d7 b1 f8 b5 f9 b2 d9 (uer q fee pos) b3 (ubz q pos) c8 c1 c9 e0 e3 e5
   .exact uBzU (z:=q) (payR701478 q prices) _g (ue8 q r.r3) (ufd q r.ha) (ufe q r.sn) e3 (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (LF5146 q prices) (by change (-1)*q.j<=0;dsimp only [q];linarith only [jn]) a8 e9 d5 b0 b7 c5 c6 b8 (ugM q bad) d7 b4 b1 f8 b5 f9 b2 d9 (ues q fee neg) b3 b9 c8 b6 c0 c1 d1 c9 e0 e5
theorem stp512 {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .p 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,shift76] using prices
 have _s0:=by simpa only [q,shift76] using spprices
 have _g:=atom12 q gate.cross3
 have _g0:=atom11 q gate.crossFour73
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have a9:=atom9 q gate.crossPlus73
 have e6:=atom10 q gate.crossFour68
 have f4:=atom11 q gate.crossFour73
 have d5:=atom13 q gate.crossEven73
 have d9:=atom18 q gate.short63
 have e7:=atom19 q gate.short41b
 have e0:=atom20 q gate.wr72
 have c9:=atom30 q fine512
 have c3:=udf q b.p15
 have c2:=udr q b.p10
 have b7:=ueo q b.p11
 have b9:=ueR q b.p17
 have c5:=uiy q b.r0
 have e3:=uiz q b.r3
 have b0:=um3 q cut
 have b1:=un3 q mn
 have d7:=uej q band.cc
 have b2:=udW q (le_refl 0)
 have d1:=uf5 q (le_refl 0)
 have c6:=ui6 q ht
 have b3:=udy q (le_refl 0)
 have c0:=ueb q band.cap
 have b8:=udX q b.p9
 have c7:=udY q b.p16
 have e4:=uiN q b.p16
 have d4:=ud3 q b.p8
 have e5:=uhS q b.p13
 have b4:=ueI q band.xx
 have c1:=ueC q b.p14
 have d2:=ug5 q rfl
 have f0:=uqA q b.hz
 have b5:=udh q b.n0
 have d6:=ueh q b.n1
 have c8:=udt q b.n3
 have e1:=uCIu q _s rfl
 have c4:=uAwk q _s
 have d8:=uCJm q _s rfl
 have f1:=uAw1 q _s
 have d3:=uCLT q _s
 have e2:=uAym q _s
 have b6:=uAUA q _s
 have e8:=uws q geo.tr.1
 have e9:=usA q geo.tr.2
 have f2:=uvs q geo.tr.1
 have f3:=u0M q geo.tr.2
 have d0:=uAey q band
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBsO (z:=q) c0 c1 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) e6 e7 c9 c3 c2 b7 b9 b0 b1 (ugS q bad) b2 d1 b3 (uer q fee pos) b8 d4 b4 d2 b5 c8 d8 b6
  .exact uBsP (z:=q) c0 c1 e6 e7 c9 c3 c2 b7 b9 c5 b0 b1 (ugS q bad) b2 d1 b3 (ues q fee neg) b8 c7 b4 d2 b5 c8 d8 b6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBsQ (z:=q) (payR1648940 q _s) (payR1846590 q _s) (payR950017 q gate.ex78x17) d9 d1 c1 (LF6006 q _s) a9 e0 c9 c2 b9 b0 b1 (uf9 q bad) b2 c6 b3 (uer q fee pos) b8 (ubz q pos) e4 b4 d2 b5 d6 e1 c4 b6 d0 f2 e9
  .exact uBsR (z:=q) (payR1648940 q _s) (payR1846590 q _s) (payR950017 q gate.ex78x17) d9 d1 c1 (LF6006 q _s) d7 a9 e0 c9 c3 c2 b7 b9 c5 b0 b1 (uf9 q bad) b2 c6 b3 (ues q fee neg) b8 c7 b4 d2 b5 d6 e1 c4 f1 b6 d0
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBsS (z:=q) d5 (atom34 q bad) c3 c2 b7 b0 b1 b2 c6 b3 c0 (uer q fee pos) b8 (ubz q pos) d4 b4 c1 b5 c8 d3 b6
  .exact uBsT (z:=q) d5 (atom34 q bad) c3 c2 b7 b9 c5 b0 b1 b2 c6 b3 c0 (ues q fee neg) b8 c7 b4 c1 b5 c8 d3 b6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBsU (z:=q) e0 c9 (LF6006 q _s) (uCFL q band) e4 b9 e8 e9 c0 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) a9 d9 c3 c2 b7 b0 b1 (ugA q bad) b2 d1 b3 (uer q fee pos) b8 (ubz q pos) d4 b4 c1 d2 b5 c4 d8 b6
  .exact uBsV (z:=q) (payR1648940 q _s) (payR1846590 q _s) (payR950017 q gate.ex78x17) e0 (LF6006 q _s) d7 c9 d0 c0 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) a9 d9 c3 c2 b7 b9 c5 b0 b1 (ugA q bad) b2 d1 b3 (ues q fee neg) b8 c7 b4 c1 d2 b5 c4 d8 b6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBsW (z:=q) (payR1846590 q _s) (payR950001 q gate.ex78x1) d1 d6 (LF6006 q _s) c9 d7 d0 _g _g0 d5 c3 c2 b7 b0 b1 (ugL q bad) b2 c6 b3 c0 (uer q fee pos) b8 (ubz q pos) d4 b4 c1 b5 c4 b6
  .exact uBsX (z:=q) (payR1400016 q gate.crossRear9) (payR1846590 q _s) (payR950001 q gate.ex78x1) d1 d6 (LF6006 q _s) c9 d7 d0 _g _g0 d5 c3 c2 b7 b9 c5 b0 b1 (ugL q bad) b2 c6 b3 c0 (ues q fee neg) b8 c7 b4 c1 b5 c4 b6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBsZ (z:=q) d5 c3 c2 b7 b0 b1 (ugK q bad) b2 c6 b3 c0 (uer q fee pos) b8 (ubz q pos) d4 b4 c1 b5 c8 d3 b6
  .exact uBsa (z:=q) _g d5 c3 c2 b7 b9 c5 b0 b1 (ugK q bad) b2 c6 b3 c0 (ues q fee neg) b8 c7 b4 c1 b5 c8 d3 b6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBsb (z:=q) d5 c3 c2 b7 b0 b1 (ugJ q bad) b2 c6 b3 c0 (uer q fee pos) b8 (ubz q pos) d4 b4 c1 b5 c8 d3 b6
  .exact uBsc (z:=q) (payR950004 q gate.ex78x4) _g d5 c3 c2 b7 b9 c5 b0 b1 (ugJ q bad) b2 c6 b3 c0 (ues q fee neg) b8 c7 b4 c1 b5 c8 d3 b6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBsd (z:=q) (payR1648940 q _s) (payR950016 q gate.ex78x16) (payR950017 q gate.ex78x17) c1 b9 d7 d0 e0 c0 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) a9 d9 c9 c3 c2 b7 b0 b1 (ugC q bad) b2 d1 b3 (uer q fee pos) b8 (ubz q pos) d4 b4 d2 b5 c4 d8 b6
  .exact uBse (z:=q) (payR1648940 q _s) (payR950016 q gate.ex78x16) (payR950017 q gate.ex78x17) d7 d0 e0 c0 c1 a9 d9 c9 c3 c2 b7 b9 c5 b0 b1 (ugC q bad) b2 d1 b3 (ues q fee neg) b8 c7 b4 d2 b5 c4 d8 b6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBsf (z:=q) d5 b7 b9 c5 b0 b1 (ugE q bad) b2 b3 c0 (uer q fee pos) b8 (ubz q pos) c7 b4 b5 c8 c4 d3 e2 b6
  .exact uBsg (z:=q) d5 b7 b9 c5 e3 b0 b1 (ugE q bad) b2 b3 c0 (ues q fee neg) b8 c7 e5 b4 b5 c8 c4 d3 e2 b6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBuS (z:=q) e6 e7 c9 b7 b9 c5 b0 b1 (ugB q bad) b2 b3 (uer q fee pos) (ubz q pos) c7 b4 f0 b5 d6 c8 c4 b6
  .exact uBuT (z:=q) e6 e7 c9 b7 b9 c5 e3 b0 b1 (ugB q bad) b2 b3 (ues q fee neg) c7 e5 b4 f0 b5 d6 c8 c4 b6
 .by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases _pn with pos|neg
  .exact uBsh (z:=q) d1 (LF6006 q _s) (ulDWide q b.n3 badx23) c0 (LF5231 q _s0) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) a9 d9 e0 c9 c2 b9 b0 b1 (uhRWide q b.n3 badx6) b2 c6 b3 (uer q fee pos) b8 (ubz q pos) e4 b4 c1 d2 b5 d6 e1 c4 d8 b6 d0 e8 f3
  .exact uBsi (z:=q) (payR1400022 q gate.shortK9) (payR1846590 q _s) (payR950017 q gate.ex78x17) d9 (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) (LF5231 q _s0) (ulDWide q b.n3 badx23) a9 e0 c9 c3 c2 b7 b9 b0 b1 (uhRWide q b.n3 badx6) d7 b2 c6 b3 (ues q fee neg) b8 d4 b4 c1 d2 b5 d6 e1 c4 f1 b6 d0
 .by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases _pn with pos|neg
  .exact uBsk (z:=q) c6 d4 d5 c9 b7 b9 c5 b0 b1 (ugj q badL) b2 b3 c0 (uer q fee pos) b8 (ubz q pos) c7 b4 b5 c4 d3 e2 b6
  .exact uBsl (z:=q) _g c6 c1 c8 d5 c9 b7 b9 c5 e3 b0 b1 (ugj q badL) b2 b3 c0 (ues q fee neg) b8 c7 e5 b4 b5 c4 d3 e2 b6
theorem uCYw {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .p 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _g0:=atom11 q gate.crossFour73
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine512:=band.fine512 (by decide)
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have g8:=atom11 q gate.crossFour73
 have d0:=atom19 q gate.short41b
 have c1:=atom30 q fine512
 have g2:=urv q r.r2
 have b0:=udf q b.p15
 have d1:=ue8 q r.r3
 have b6:=udr q b.p10
 have e8:=ug9 q b.p12
 have c7:=ud8 q r.r0
 have c2:=uen q r.r4
 have d9:=ueo q b.p11
 have e0:=ueR q b.p17
 have c3:=ueE q r.r6
 have g3:=uk5 q r.r7
 have b1:=um3 q cut
 have b7:=un3 q mn
 have e7:=uej q band.cc
 have b2:=udW q r.dn
 have e1:=ujr q hoff
 have e2:=uf5 q r.tn
 have f2:=ugu q r.ht
 have c8:=udy q r.un
 have f3:=ujs q r.ixn
 have g4:=ufd q r.ha
 have e3:=ueb q band.cap
 have g5:=ufe q r.sn
 have b3:=udX q b.p9
 have c4:=udY q b.p16
 have g6:=uiN q b.p16
 have c5:=ud3 q b.p8
 have f5:=ujf q b.p13
 have b4:=ueI q band.xx
 have d5:=ueC q b.p14
 have e4:=ug5 q rfl
 have b8:=udh q b.n0
 have c9:=ueh q b.n1
 have b9:=udt q b.n3
 have d6:=give34 q prices
 have d7:=uAwX q prices
 have f6:=uAwk q prices
 have f8:=uAw1 q prices
 have c6:=uAfy q prices
 have d8:=uAyG q prices
 have e5:=uAym q prices
 have b5:=uAUA q prices
 have g7:=uww q geo.tr.2
 have f9:=uqG q geo.tr.1
 have g0:=uws q geo.tr.1
 have c0:=uAFD q band
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBzV (z:=q) (payR950011 q gate.ex78x11) (payR950013 q gate.ex78x13) (LF6006 q prices) (LF6241 q prices) e7 c1 c0 _g0 b0 d1 b6 c2 b1 b7 (ugDOld77 q mv.tn bad) b2 f2 c8 e3 (uer q fee pos) b3 (ubz q pos) b4 d5 b8 c9 e5 b5
  .exact uBzW (z:=q) (payR950011 q gate.ex78x11) (payR950013 q gate.ex78x13) (LF6006 q prices) (LF6241 q prices) e7 c0 _g0 c1 b0 d1 c7 c2 c3 b1 (ugDOld77 q mv.tn bad) b2 f2 c8 g4 e3 g5 (ues q fee neg) b3 c4 b4 d5 b8 c9 e5 b5
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBzX (z:=q) d0 b0 b6 d9 e0 b1 b7 (ugb q bad) b2 e1 e2 e3 (uer q fee pos) b3 c5 b4 d5 e4 c9 b9 b5
  .exact uBzY (z:=q) d0 c1 b0 b6 d9 e0 c3 b1 (ugb q bad) b2 e1 e2 f3 e3 (ues q fee neg) b3 c4 b4 d5 e4 c9 b9 b5
 .intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases _pn with pos|neg
  .exact uBzZ (z:=q) (LF6006 q prices) (LF6191 q prices) (LF6192 q prices) (LF5148 q prices) d0 c1 g2 b0 b6 e8 d9 e0 b1 b7 b2 e1 e2 c8 (uer q fee pos) b3 (ubz q pos) g6 c5 f5 b4 e4 b8 c9 b9 d6 d7 f6 f8 c6 d8 e5 b5 c0 f9 (utf q ⟨ht,bad⟩)
  .exact uBza (z:=q) (LF6006 q prices) (LF6231 q prices) (LF6191 q prices) (LF6192 q prices) (uiy q b.r0) e1 e4 (LF5148 q prices) (LF5149 q prices) d0 c1 b0 b6 e8 d9 e0 c3 g3 b1 b7 e7 b2 e2 c8 f3 (ues q fee neg) b3 c4 f5 b4 d5 b8 c9 b9 d6 d7 f6 f8 c6 d8 e5 b5 c0 g0 g7 (utf q ⟨ht,bad⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have e6:=atom17 q failB
   have c1:=atom30 q fine512
   have b0:=udf q b.p15
   have d1:=ue8 q r.r3
   have b6:=udr q b.p10
   have c7:=ud8 q r.r0
   have c2:=uen q r.r4
   have c3:=ueE q r.r6
   have b1:=um3 q cut
   have b7:=un3 q mn
   have d2:=uft q boost0
   have b2:=udW q r.dn
   have e9:=uiY q bound
   have f0:=uid q gm
   have d3:=uiE q gn
   have f4:=ug3 q jn
   have d4:=uge q lm
   have b3:=udX q b.p9
   have c4:=udY q b.p16
   have c5:=ud3 q b.p8
   have b4:=ueI q band.xx
   have b8:=udh q b.n0
   have b9:=udt q b.n3
   have d6:=give34 q prices
   have d7:=uAwX q prices
   have c6:=uAfy q prices
   have d8:=uAyG q prices
   have b5:=uAUA q prices
   have c0:=uAFD q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBzb (z:=q) (payR1500019 q failB) (payR702556 q prices) (atom2 q bad3) (uf5 q r.tn) (umJ q ln) (atom4817 q failB) (LF6006 q prices) (LF6191 q prices) (LF6230 q prices) (LF6231 q prices) (ueh q b.n1) (LF5150 q prices) (atom7 q bad7) (LF5148 q prices) (atom3 q bad4) (atom6 q bad6) e6 c1 b0 d1 b6 c7 c2 b1 b7 d2 b2 e9 f0 d3 f4 d4 (uer q fee pos) b3 (ubz q pos) c5 b4 b8 b9 d6 d7 c6 d8 b5 c0
   .exact uBzc (z:=q) (payR1500019 q failB) (payR702556 q prices) (atom2 q bad3) (uf5 q r.tn) (umJ q ln) (atom4817 q failB) (BF8051 q band) (LF6006 q prices) (LF6191 q prices) (uej q band.cc) (LF6230 q prices) (LF6231 q prices) (uAwk q prices) (ueC q b.p14) (ueh q b.n1) (LF5150 q prices) (atom7 q bad7) (LF5149 q prices) (LF5148 q prices) (atom3 q bad4) (atom6 q bad6) e6 c1 b0 d1 b6 c7 c2 c3 b1 b7 d2 b2 e9 f0 d3 f4 d4 (ues q fee neg) b3 c4 c5 b4 b8 b9 d6 d7 c6 d8 b5 c0
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have g1:=atom10 q gate.crossFour68
   have e6:=atom17 q failB
   have d0:=atom19 q gate.short41b
   have c1:=atom30 q fine512
   have b0:=udf q b.p15
   have b6:=udr q b.p10
   have c7:=ud8 q r.r0
   have c2:=uen q r.r4
   have c3:=ueE q r.r6
   have b1:=um3 q cut
   have b7:=un3 q mn
   have d2:=uft q boost0
   have b2:=udW q r.dn
   have f1:=ulq q jt
   have c8:=udy q r.un
   have d3:=uiE q gn
   have d4:=uge q lm
   have b3:=udX q b.p9
   have c4:=udY q b.p16
   have c5:=ud3 q b.p8
   have b4:=ueI q band.xx
   have b8:=udh q b.n0
   have b9:=udt q b.n3
   have f7:=uCJn q prices
   have c6:=uAfy q prices
   have b5:=uAUA q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBzd (z:=q) (ue8 q r.r3) (uf5 q r.tn) (ufd q r.ha) (ueb q band.cap) (ufe q r.sn) (ueC q b.p14) (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) g1 e6 d0 c1 b0 b6 c7 c2 c3 b1 b7 (ugM q bad) d2 b2 f1 c8 d3 d4 (uer q fee pos) b3 c4 c5 b4 b8 b9 f7 c6 b5
   .exact uBze (z:=q) (ue8 q r.r3) (uf5 q r.tn) (ufd q r.ha) (ueb q band.cap) (ufe q r.sn) (ueC q b.p14) (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) g1 e6 d0 c1 b0 b6 c7 c2 c3 b1 b7 (ugM q bad) d2 b2 f1 c8 d3 d4 (ues q fee neg) b3 c4 c5 b4 b8 b9 f7 c6 b5
theorem stp64 {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .p 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,shift76] using prices
 have _s0:=by simpa only [q,shift76] using spprices
 have _g:=atom11 q gate.crossFour73
 have _g0:=atom11130 q gate.crossEven73x77
 have _g1:=atom18 q gate.short63
 have _g2:=BF8043 q gate.crossEven75
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut64x73 rfl).2
 have triple:=band.triple64x73 rfl
 have a9:=atom9 q gate.crossPlus73
 have e6:=atom10 q gate.crossFour68
 have f2:=atom11 q gate.crossFour73
 have e1:=atom12 q gate.cross3
 have d6:=atom13 q gate.crossEven73
 have e0:=atom19 q gate.short41b
 have e2:=atom20 q gate.wr72
 have c9:=atom65 q triple
 have b8:=udf q b.p15
 have b9:=udr q b.p10
 have b4:=ueo q b.p11
 have b7:=ueR q b.p17
 have d0:=uiy q b.r0
 have f0:=uoP q b.r1
 have e4:=uiz q b.r3
 have b5:=ume q cut
 have c2:=uph q mn
 have c0:=usm q cutX
 have d1:=uej q band.cc
 have b0:=udW q (le_refl 0)
 have b1:=ui6 q ht
 have b2:=udy q (le_refl 0)
 have c3:=ueb q band.cap
 have b3:=udX q b.p9
 have c5:=udY q b.p16
 have d3:=ud3 q b.p8
 have e5:=uhS q b.p13
 have c6:=ueI q band.xx
 have c4:=ueC q b.p14
 have d4:=ug5 q rfl
 have d2:=uqA q b.hz
 have c1:=udh q b.n0
 have d7:=ueh q b.n1
 have c7:=udt q b.n3
 have e7:=give39 q _s
 have d8:=give55 q _s
 have e8:=give78 q _s
 have e3:=uCIs q _s rfl
 have e9:=uCJp q _s rfl
 have d9:=uCJv q _s rfl
 have d5:=uAxc q _s
 have c8:=uCLX q _s
 have b6:=uAgL q _s
 have f1:=uAgU q _s
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBsm (z:=q) b7 (uiN q b.p16) d2 (LF6029 q _s) (usA q geo.tr.2) (u2A q geo.tr.1) e0 b8 b9 b4 b5 c2 c0 (ugS q bad) b0 b1 b2 c3 (uer q fee pos) b3 (ubz q pos) d3 c4 c7 e7 d5
  .exact uBsn (z:=q) b5 c2 c0 d2 b6 (LF6029 q _s) (uCFM q band) (BF8022 q band) e0 c9 b8 b9 b4 b7 d0 (ugS q bad) d1 b0 b1 b2 c3 (ues q fee neg) b3 c5 c6 c4 c7 e7 d5
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBso (z:=q) b7 _g1 d1 c6 d2 (by change (-1)*q.dt<=0;norm_num[q]) (LF6029 q _s) d8 (BF9015 q band) (BF9016 q band) a9 c9 b8 b9 b4 b5 c2 c0 (uf9 q bad) b0 b1 b2 c3 (uer q fee pos) b3 (ubz q pos) d3 d4 c1 d7 e9 d9
  .exact uBsp (z:=q) _g1 d2 (by change (-1)*q.dt<=0;norm_num[q]) (LF6029 q _s) d8 (BF9015 q band) (BF9016 q band) a9 c9 b8 b9 b4 b7 d0 (uf9 q bad) d1 b0 b1 b2 c3 (ues q fee neg) b3 c5 c6 c4 d4 c1 d7 e9 d9
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBsq (z:=q) d6 (atom34 q bad) b8 b9 b4 b5 c2 c0 b0 b1 b2 c3 (uer q fee pos) b3 (ubz q pos) d3 c4 c1 c7 c8 b6
  .exact uBsr (z:=q) d6 (atom34 q bad) b8 b9 b4 b7 d0 b5 c2 c0 b0 b1 b2 c3 (ues q fee neg) b3 c5 c4 c1 c7 c8 b6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBss (z:=q) (payR1648380 q _s) (payR1848120 q _s) (payR702668 q _s) (payR950015 q gate.ex78x15) b7 e0 c6 d2 c7 b6 (LF6029 q _s) c4 (BF9015 q band) (BF9016 q band) a9 e2 c9 b8 b9 b4 b5 c2 c0 (ugA q bad) b0 b1 b2 c3 (uer q fee pos) b3 (ubz q pos) d3 d4 e3 d9 d5
  .exact uBst (z:=q) (payR1648380 q _s) (payR1848120 q _s) (payR702668 q _s) (payR950015 q gate.ex78x15) e0 d2 c7 b6 (LF6029 q _s) b5 c2 c0 (BF9015 q band) (BF9016 q band) a9 e2 c9 b8 b9 b4 b7 d0 (ugA q bad) d1 b0 b1 b2 c3 (ues q fee neg) b3 c5 c6 c4 d4 e3 d9 d5
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBsv (z:=q) (payR1400016 q gate.crossRear9) (payR1848120 q _s) (guard77x9640 q gate.nqFour76) _g0 b7 c6 (by change (-1)*q.dt<=0;norm_num[q]) (LF6029 q _s) e1 c9 _g d6 b8 b9 b4 b5 c2 c0 (ugL q bad) b0 b1 b2 c3 (uer q fee pos) b3 (ubz q pos) d3 c1 d8 d5 b6
  .exact uBsw (z:=q) d7 c8 (uCFM q band) (BF8022 q band) b6 (by change (-1)*q.dt<=0;norm_num[q]) (LF6029 q _s) e1 _g d6 c9 b8 b9 b4 b7 d0 (ugL q bad) d1 b0 b1 b2 c3 (ues q fee neg) b3 c5 c6 c4 c1 d8 d5
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBsx (z:=q) _g0 d6 b8 b9 b4 b5 c2 c0 (ugK q bad) b0 b1 b2 c3 (uer q fee pos) b3 (ubz q pos) d3 c4 c1 c7 c8 b6
  .exact uBsy (z:=q) _g0 d6 b8 b9 b4 b7 d0 b5 c2 c0 (ugK q bad) b0 b1 b2 c3 (ues q fee neg) b3 c5 c4 c1 c7 c8 b6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBsz (z:=q) (payR702668 q _s) e1 (uiN q b.p16) (usA q geo.tr.2) (u2A q geo.tr.1) _g2 d6 b8 b9 b7 b5 c2 c0 (ugJ q bad) b0 b1 b2 c3 (uer q fee pos) b3 (ubz q pos) c4 c1 c7 c8 b6
  .exact uBs0 (z:=q) (payR702668 q _s) e1 d1 c6 _g2 d6 b8 b9 b4 b7 d0 b5 c2 c0 (ugJ q bad) b0 b1 b2 c3 (ues q fee neg) b3 c5 c4 c1 c7 c8 b6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBs1 (z:=q) (payR1648380 q _s) (payR1848120 q _s) (give39 q _s) (payR950016 q gate.ex78x16) (payR950017 q gate.ex78x17) b7 e2 d2 b6 (LF6029 q _s) d5 c4 (BF9015 q band) (BF9016 q band) a9 e6 e0 c9 b8 b9 b4 b5 c2 c0 (ugC q bad) b0 b1 b2 c3 (uer q fee pos) b3 (ubz q pos) d3 d4 c1 e3
  .exact uBs2 (z:=q) (payR1648380 q _s) (payR1848120 q _s) (give39 q _s) (payR950016 q gate.ex78x16) (payR950017 q gate.ex78x17) b5 e2 d2 (LF6029 q _s) d5 c0 (BF9015 q band) (BF9016 q band) a9 e6 e0 c9 b8 b9 b4 b7 d0 (ugC q bad) d1 b0 b1 b2 (ues q fee neg) b3 c5 c6 c4 d4 c1 e3 b6
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBs3 (z:=q) a9 _g c9 b4 b7 d0 b5 c2 c0 (ugE q bad) b0 b1 b2 (uer q fee pos) b3 (ubz q pos) c5 c1 d7 c8 b6
  .exact uBs4 (z:=q) a9 _g c9 b7 e4 b5 (ugE q bad) d1 b0 b1 b2 (ues q fee neg) b3 c5 e5 c6 c1 d7 c8 b6 f1
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBuU (z:=q) e6 e0 c9 b4 b7 d0 b5 c2 c0 (ugB q bad) b0 b1 b2 (uer q fee pos) b3 (ubz q pos) c5 c7 e8 c8 b6
  .exact uBuV (z:=q) e6 e0 c9 b4 b7 f0 e4 b5 (ugB q bad) d1 b0 b1 b2 (ues q fee neg) c5 e5 c6 d2 c7 e8 c8 b6
 .by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases _pn with pos|neg
  .exact uBs6 (z:=q) (payR1400022 q gate.shortK9) (payR1648380 q _s) (payR1848120 q _s) (payR950017 q gate.ex78x17) (ulDWide q b.n3 badx23) d7 (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) (LF5232 q _s0) a9 e2 c9 b8 b9 b4 b5 c2 c0 (uhRWide q b.n3 badx6) b0 b1 b2 (uer q fee pos) b3 (ubz q pos) d3 d4 c1 d8 d9 b6
  .exact uBs7 (z:=q) (payR1400022 q gate.shortK9) (payR1648380 q _s) (payR1848120 q _s) (payR950017 q gate.ex78x17) _g1 d2 (LF6029 q _s) (BF9005 q band) d7 (LF5232 q _s0) (ulDWide q b.n3 badx23) (by change (5242880+((-4)*q.x10+((-2)*q.x14+((-10)*q.x15+((-8)*q.x17+(q.x18+(11*q.x19+(2*q.x23+((-20)*q.x4+((-20)*q.x5+10*q.x6))))))))))<=0;dsimp only [q];linarith only [bad75,b.n3]) a9 e2 c9 b8 b9 b4 b7 (uhRWide q b.n3 badx6) d1 b0 b1 b2 (ues q fee neg) b3 d3 c6 c4 d4 c1 d8 d9 b6
 .by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases _pn with pos|neg
  .exact uBs8 (z:=q) e1 d6 c9 b4 b7 d0 b5 c2 c0 (umf q badR) (ugj q badL) b0 b1 b2 (uer q fee pos) b3 (ubz q pos) c5 c1 c8 b6
  .exact uBs9 (z:=q) e1 d6 c9 b4 d0 e4 b5 (umf q badR) (ugj q badL) d1 b0 b1 b2 (ues q fee neg) b3 c5 e5 c6 c1 c7 c8 b6
theorem movp64 {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .p 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _g:=atom11 q gate.crossFour73
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have cutX:=(band.cut64x73 rfl).2
 have triple:=band.triple64x73 rfl
 have a9:=atom9 q gate.crossPlus73
 have f4:=atom11 q gate.crossFour73
 have f3:=atom19 q gate.short41b
 have c2:=atom65 q triple
 have b0:=udf q b.p15
 have d3:=ue8 q r.r3
 have b3:=udr q b.p10
 have c3:=ud8 q r.r0
 have d4:=uen q r.r4
 have d1:=ueo q b.p11
 have c8:=ueR q b.p17
 have b4:=ueE q r.r6
 have b5:=ume q cut
 have c4:=uph q mn
 have b7:=usm q cutX
 have c5:=uej q band.cc
 have b8:=udW q r.dn
 have d9:=uf5 q r.tn
 have d5:=ugu q r.ht
 have b9:=udy q r.un
 have e4:=ujs q r.ixn
 have e5:=ufd q r.ha
 have b1:=ueb q band.cap
 have e7:=ufe q r.sn
 have b2:=udX q b.p9
 have b6:=udY q b.p16
 have c6:=ud3 q b.p8
 have c0:=ueI q band.xx
 have c9:=ueC q b.p14
 have d0:=udh q b.n0
 have d2:=ueh q b.n1
 have c7:=uAfv q prices
 have e9:=uCKh q prices
 have e0:=uAxc q prices
 have d8:=uAgL q prices
 have c1:=uAgU q prices
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBzf (z:=q) (payR700323 q prices) b3 c5 c6 c0 c9 (LF6029 q prices) (guard77x9640 q gate.nqFour76) (quadPrice76 q band) e5 e7 (LF5151 q prices) a9 _g c2 b0 d3 c3 d4 b4 b5 c4 b7 (ugDOld77 q mv.tn bad) b8 d5 b9 b1 (uer q fee pos) b2 (ubz q pos) b6 d0 d2 c1
  .exact uBzg (z:=q) b7 (udt q b.n3) (LF6029 q prices) (uCFM q band) (BF8022 q band) c9 (LF5151 q prices) a9 _g c2 b0 d3 c3 d4 b4 b5 (ugDOld77 q mv.tn bad) c5 b8 d5 b9 e5 b1 e7 (ues q fee neg) b2 b6 c0 d0 d2 c1
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBzh (z:=q) c5 c0 (uqA q b.hz) (LF6029 q prices) (udt q b.n3) (LF5152 q prices) f3 c2 b0 b3 d1 c8 b5 c4 b7 (ugb q bad) b8 d9 b9 b1 (uer q fee pos) b2 c6 d2 e0 c1
  .exact uBzi (z:=q) c9 (uqA q b.hz) (LF6029 q prices) (uiy q b.r0) (udt q b.n3) (LF5152 q prices) f3 c2 b0 b3 d1 c8 b4 b5 (ugb q bad) c5 b8 d9 b9 e4 b1 (ues q fee neg) b2 b6 c0 d2 e0 c1
 .intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases _pn with pos|neg
  .exact uBzj (z:=q) (udt q b.n3) (uqA q b.hz) (LF6029 q prices) (BF9015 q band) (BF9016 q band) c1 (LF5153 q prices) c4 d9 (LF5151 q prices) (LF5154 q prices) c2 b0 b3 d1 c8 b5 b7 b8 b9 b1 (uer q fee pos) b2 (ubz q pos) c6 c0 d0 d2 c7 e9 e0 d8 (utf q ⟨ht,bad⟩)
  .exact uBzk (z:=q) (udt q b.n3) (uCLw q prices) (uCLX q prices) (uqA q b.hz) (LF6029 q prices) (BF9015 q band) (BF9016 q band) (uiy q b.r0) c1 (LF5153 q prices) d9 (LF5151 q prices) (LF5154 q prices) c2 b0 b3 d1 c8 b4 c5 b8 b9 e4 b1 (ues q fee neg) b2 b6 c0 c9 d0 d2 c7 e9 e0 d8 (utf q ⟨ht,bad⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have cutX:=(band.cut64x73 rfl).2
   have triple:=band.triple64x73 rfl
   have f2:=atom17 q failB
   have c2:=atom65 q triple
   have b0:=udf q b.p15
   have d3:=ue8 q r.r3
   have b3:=udr q b.p10
   have c3:=ud8 q r.r0
   have d4:=uen q r.r4
   have b4:=ueE q r.r6
   have b5:=ume q cut
   have c4:=uph q mn
   have b7:=usm q cutX
   have e1:=uft q boost0
   have c5:=uej q band.cc
   have e2:=uiY q bound
   have e3:=uid q gm
   have d6:=ug3 q jn
   have b1:=ueb q band.cap
   have e6:=umJ q ln
   have b2:=udX q b.p9
   have b6:=udY q b.p16
   have c6:=ud3 q b.p8
   have c0:=ueI q band.xx
   have c9:=ueC q b.p14
   have d7:=udt q b.n3
   have c7:=uAfv q prices
   have d8:=uAgL q prices
   have c1:=uAgU q prices
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBzl (z:=q) (payR1500019 q failB) (payR1619090 q prices) (payR1648380 q prices) c5 (ugu q r.ht) c0 c9 (atom4818 q bad8) (atom4821 q bad11) (LF6029 q prices) (quadPrice76 q band) (atom4817 q failB) b4 b6 d4 (udW q r.dn) (udh q b.n0) (ueh q b.n1) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (LF5154 q prices) (LF5153 q prices) (LF5151 q prices) (BF8022 q band) (BF8030 q band) (atom2 q bad3) (atom6 q bad6) (atom7 q bad7) f2 c2 b0 d3 b3 c3 b5 c4 b7 e1 e2 e3 d6 b1 e6 (uer q fee pos) b2 (ubz q pos) c6 d7 c7 d8 c1
   .exact uBzm (z:=q) (payR1500019 q failB) (payR1619090 q prices) (payR1648380 q prices) (give39 q prices) (LF6029 q prices) (payR701915 q prices) (uiE q gn) (quadPrice76 q band) (atom4817 q failB) (udy q r.un) (ujs q r.ixn) (ufd q r.ha) (ufe q r.sn) (udh q b.n0) (ueh q b.n1) (LF5154 q prices) (LF5153 q prices) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) b3 (udW q r.dn) (LF5151 q prices) (BF8022 q band) (BF8030 q band) (atom2 q bad3) (atom6 q bad6) (atom7 q bad7) f2 c2 b0 d3 c3 d4 b4 e1 c5 e2 e3 d6 b1 e6 (ues q fee neg) b2 b6 c6 c0 c9 d7 c7 d8 c1
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have cutX:=(band.cut64x73 rfl).2
   have triple:=band.triple64x73 rfl
   have f1:=atom10 q gate.crossFour68
   have c2:=atom65 q triple
   have b0:=udf q b.p15
   have b3:=udr q b.p10
   have c3:=ud8 q r.r0
   have d1:=ueo q b.p11
   have c8:=ueR q b.p17
   have b4:=ueE q r.r6
   have b5:=ume q cut
   have c4:=uph q mn
   have b7:=usm q cutX
   have b8:=udW q r.dn
   have d5:=ugu q r.ht
   have b9:=udy q r.un
   have d6:=ug3 q jn
   have b1:=ueb q band.cap
   have b2:=udX q b.p9
   have b6:=udY q b.p16
   have c6:=ud3 q b.p8
   have d0:=udh q b.n0
   have d7:=udt q b.n3
   have e8:=uCIt q prices
   have c7:=uAfv q prices
   have f0:=uCLw q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact uBzn (z:=q) (ue8 q r.r3) (uen q r.r4) (uft q boost0) (ufd q r.ha) (ufe q r.sn) (uAgL q prices) (by change ((-20272)+(q.x4+q.x5))<=0;dsimp only [q];linarith only [fit.low]) (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (LF5153 q prices) (by change ((-1)*q.dt+q.j)<=0;dsimp only [q];linarith only [jt]) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (atom17 q failB) f1 c2 b0 b3 c3 c8 b4 b5 c4 b7 (ugM q bad) b8 d5 b9 d6 b1 (uer q fee pos) b2 b6 c6 d0 d7 e8 c7 f0
   .exact uBzo (z:=q) (payR1400011 q gate.nqFour76) (payR1619090 q prices) (payR1648380 q prices) (ud3 q b.p8) (ue8 q r.r3) (uen q r.r4) (uft q boost0) (ufd q r.ha) (ufe q r.sn) (uAgL q prices) (by change ((-20272)+(q.x4+q.x5))<=0;dsimp only [q];linarith only [fit.low]) (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (LF5153 q prices) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (by change (-1)*q.g<=0;dsimp only [q];linarith only [gn]) (atom17 q failB) f1 c2 b0 b3 c3 d1 c8 b4 b5 c4 b7 (ugM q bad) b8 d5 b9 d6 b1 (ues q fee neg) b2 b6 d0 d7 e8 c7 f0
end ProximityPrize.SubmissionBinaryLower.ucl
