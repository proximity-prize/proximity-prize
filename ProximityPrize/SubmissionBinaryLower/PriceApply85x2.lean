import ProximityPrize.SubmissionBinaryLower.PriceLift85y7
import ProximityPrize.SubmissionBinaryLower.PriceLift85y11
import ProximityPrize.SubmissionBinaryLower.PriceLift85y4
import ProximityPrize.SubmissionBinaryLower.PriceLift85y10
import ProximityPrize.SubmissionBinaryLower.PriceLift85y8
import ProximityPrize.SubmissionBinaryLower.PriceLift85y6
import ProximityPrize.SubmissionBinaryLower.PriceLift85y0
import ProximityPrize.SubmissionBinaryLower.PriceLift85y9
import ProximityPrize.SubmissionBinaryLower.PriceLift85y5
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
theorem uDfR {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:upy x) (le:uo1 x)
 (aux:T60.uAYk 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) z (x 15) (x 16) (x 17) (x 19))
 (w:upH .even 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
 obtain ⟨joint,cr,band,⟨flat,bill⟩,prices⟩:=aux.2 (by decide)
 let xr:ℚ:=0
 let sr:ℚ:=0
 have fee:Fee53 .even ((x 18-x 19)/2) (x 15-2*x 19) 0 sr:=rfl
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have eb76:F9045 q:=by cases flat with | false => right;have e:=bill ⟨0,0,0,50000000,0,0,0,0,-50000000,50000000,50000000,-100000000⟩ (by exact ⟨by intro h;first | contradiction | decide,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (1048578+((-4)*q.x15+((-2)*q.x16+((-3)*q.x17+(2*q.x18+(q.x19+((-2)*q.x27+((-4)*q.x4+((-4)*q.x5+2*q.x8)))))))))<=0;dsimp only [q];linarith only [e] | true => left;have e:=bill ⟨-100000000,0,25000000,25000000,0,-25000000,25000000,0,0,0,-50000000,0⟩ (by exact ⟨by intro h;first | contradiction | decide,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (1048576+((-2)*q.cr+((-1)*q.x10+((-2)*q.x14+((-2)*q.x15+((-2)*q.x17+(q.x18+(q.x19+(4*q.x27+(-8)*q.x4)))))))))<=0;dsimp only [q];linarith only [e]
 have _s:=by simpa only [q,shift76] using prices
 have _g:=atom11130 q gate.crossEven73x77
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
 have a9:=atom9 q gate.crossPlus73
 have e2:=atom10 q gate.crossFour68
 have f6:=atom11 q gate.crossFour73
 have d4:=atom12 q gate.cross3
 have d5:=atom13 q gate.crossEven73
 have e9:=atom19 q gate.short41b
 have e1:=atom20 q gate.wr72
 have c7:=atom29 q fine256
 have f0:=udf q b.p15
 have e3:=udr q b.p10
 have d6:=ug9 q b.p12
 have b0:=ueo q b.p11
 have e4:=uwd q b.r2
 have b1:=ueR q b.p17
 have b2:=uiy q b.r0
 have c4:=uoP q b.r1
 have c1:=uiz q b.r3
 have b3:=um2 q cut
 have c8:=upi q mn
 have f1:=u1h q b.cor
 have f2:=uAZo q le
 have e5:=u3r q ri
 have b4:=uej q band.cc
 have b5:=udW q (le_refl 0)
 have b6:=ui6 q ht
 have b7:=udy q (le_refl 0)
 have d1:=ueb q band.cap
 have c2:=udX q b.p9
 have b8:=udY q b.p16
 have b9:=uhS q b.p13
 have c3:=ueC q b.p14
 have e6:=uuE q rfl
 have d7:=ug5 q rfl
 have f3:=uqA q b.hz
 have c0:=udh q b.n0
 have c5:=ueh q b.n1
 have c6:=udt q b.n3
 have c9:=give31 q _s
 have e7:=uCJB q _s rfl (by norm_num [q])
 have e8:=uCJi q _s rfl
 have d8:=uCJk q _s rfl
 have d0:=uAxw q _s
 have d2:=uAyB q _s
 have d3:=uCLt q _s
 have d9:=uCL8 q _s
 have e0:=uwv q shift
 have f4:=u4T q geo.tr.1
 have f5:=uyj q geo.tr.1
 constructor
 .by_contra! bad
  exact uB1b (z:=q) e2 e9 c7 b0 b1 b2 c1 b3 (ugS q bad) b4 b5 b6 b7 c2 b8 b9 c0 c6 c9 d2
 .by_contra! bad
  exact uB1c (z:=q) (guard77x9642 q gate.cross22) c8 c7 d2 (LF6209 q _s) (LF6210 q _s) e3 d1 (LF6211 q _s) d6 c9 (LF6212 q _s) (LF6213 q _s) c3 c1 e0 (BF9003 q geo.tr.2) (BF9032 q band) (BF9033 q band) a9 e1 b0 e4 b1 b2 b3 (uf9 q bad) f1 b4 b5 b6 b7 c2 b8 b9 d7 c0 c5 d8
 .by_contra! bad
  exact uB1d (z:=q) (payR1031310 q _s) (udf q b.p15) (udr q b.p10) (ug9 q b.p12) (uiz q b.r3) (boost77x162035 q _s) (ueb q band.cap) (udX q b.p9) (ujf q b.p13) (payR905501 q _s) (payR908139 q _s) (payR950000 q gate.ex78x0) eb76 c3 (LF6015 q _s) (LF6211 q _s) _g (LF6016 q _s) c0 c9 (LF5052 q _s) (LF5051 q _s) (by change (-1)*q.dt<=0;norm_num[q]) d4 (LF5047 q _s) (BF8040 q band) d5 c7 (atom34 q bad) b0 e4 b1 b2 c4 b3 e5 b4 b5 b6 b7 b8 b9 c5 c6 d0 d3
 .by_contra! bad
  exact uB1e (z:=q) (LF6210 q _s) (LF6211 q _s) (payR950017 q gate.ex78x17) a9 e1 b0 b1 b2 c1 b3 (ugA q bad) b4 b5 b6 b7 d1 c2 b8 b9 d7 c0 c9 d8 d9
 .by_contra! bad
  exact uB1f (z:=q) (payR1031310 q _s) (payR950013 q gate.ex78x13) (payR950017 q gate.ex78x17) (guard77x9640 q gate.nqFour76) c7 c5 (LF6015 q _s) d1 c2 d3 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨rfl,rfl,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (LF5052 q _s) (LF5050 q _s) (atom11 q gate.crossFour73) d4 d5 b0 b1 b2 c4 c1 b3 (ugL q bad) b4 b5 b6 b7 b8 b9 c3 e6 c0 e7
 .by_contra! bad
  exact uB1g (z:=q) (payR1031310 q _s) (udf q b.p15) (udr q b.p10) (ug9 q b.p12) (boost77x162035 q _s) (u3r q ri) (ueb q band.cap) (udX q b.p9) (ujf q b.p13) (payR905501 q _s) (payR908139 q _s) (payR950000 q gate.ex78x0) (payR950001 q gate.ex78x1) (BF9001 q shift) eb76 c3 (LF6209 q _s) (LF6210 q _s) (LF6211 q _s) _g d4 (LF6015 q _s) (LF6016 q _s) (LF6195 q _s) (LF6197 q _s) (LF6196 q _s) (BF9017 q gate.crossEven75) (LF5052 q _s) (LF5050 q _s) (by change (-1)*q.dt<=0;norm_num[q]) (LF5047 q _s) (BF8040 q band) d5 c7 b0 b1 b2 c4 c1 b3 (ugK q bad) b4 b5 b6 b7 b8 b9 c0 c5 c6 d0 d3
 .by_contra! bad
  exact uB1h (z:=q) (payR1031310 q _s) (payR905501 q _s) (payR950000 q gate.ex78x0) e5 c5 _g c8 d1 c3 (LF5052 q _s) (uAya q _s) (LF6015 q _s) (LF6016 q _s) d4 d5 c7 b0 b1 b2 c4 c1 b3 (ugJ q bad) b4 b5 b6 b7 b8 b9 c0 c6 d0 d3
 .by_contra! bad
  exact uB1i (z:=q) (LF5049 q _s) a9 e1 b0 b1 b2 c1 b3 (ugC q bad) b4 b5 b6 b7 d1 c2 b8 b9 d7 c0 c9 e8 d8
 .by_contra! bad
  exact uB1j (z:=q) e2 (LF5049 q _s) (LF5047 q _s) (LF5050 q _s) d4 c7 d6 b0 b1 b2 c4 b3 c8 (ugE q bad) b4 b5 b6 b7 c2 b8 b9 c3 e6 c0 c6 e7 d0 d2 f5
 .by_contra! bad
  exact uBtL (z:=q) e2 d5 e9 d6 b0 b1 b2 c4 c1 b3 c8 (ugB q bad) f2 b4 b5 b6 b7 c2 b8 b9 c3 f3 c0 c6 d0 d2 d9 e0 f4
 .by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  exact uB1k (z:=q) (atom4823 q badx6) (atom18 q gate.short63) (ud3 q b.p8) d8 (LF6211 q _s) b9 b4 (LF6210 q _s) e0 (BF9003 q geo.tr.2) (BF9062 q band) c9 (by change (-1)*q.dt<=0;norm_num[q]) (LF5051 q _s) (LF5046 q _s) c7 (LF5049 q _s) (BF8040 q band) a9 e1 f0 e3 b0 b1 b2 b3 c8 (uhRWide q b.n3 badx6) b5 b6 b7 c2 b8 d7 c0 c5 e8 d2 d9
 .by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  exact uB1l (z:=q) d6 b0 b2 c4 c8 (LF6210 q _s) (u2A q geo.tr.1) (LF6015 q _s) (LF6016 q _s) d4 b3 (by change (-1)*q.dt<=0;norm_num[q]) (LF5047 q _s) (LF5050 q _s) d5 c7 b1 c1 (umf q badR) (ugj q badL) b4 b5 b6 b7 c2 b8 b9 c3 c0 c5 c6 d0 d3
theorem uCYB {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _g:=guard77x9640 q gate.nqFour76
 have _g0:=atom11 q gate.crossFour73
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
 have fine256:=band.fine256 (by decide)
 have a9:=atom9 q gate.crossPlus73
 have e8:=atom10 q gate.crossFour68
 have g6:=atom11 q gate.crossFour73
 have g4:=atom19 q gate.short41b
 have g5:=atom21 q fit.spread
 have c8:=atom29 q fine256
 have f1:=atom35 q fit.volume
 have e9:=atom43 q fit.area
 have c9:=udf q b.p15
 have d0:=udr q b.p10
 have d1:=ug9 q b.p12
 have d2:=ud8 q r.r0
 have f4:=uen q r.r4
 have c5:=ueo q b.p11
 have b8:=ueR q b.p17
 have b0:=ueE q r.r6
 have b1:=uk5 q r.r7
 have b2:=um2 q cut
 have d3:=upi q mn
 have d4:=u3r q ri
 have b3:=uej q band.cc
 have b4:=udW q r.dn
 have f2:=uf5 q r.tn
 have d6:=ugu q r.ht
 have b9:=udy q r.un
 have c6:=ujs q r.ixn
 have d7:=ufd q r.ha
 have f3:=ueb q band.cap
 have d9:=ufe q r.sn
 have c0:=udX q b.p9
 have b5:=udY q b.p16
 have g0:=ujf q b.p13
 have c1:=uhS q b.p13
 have b6:=ueC q b.p14
 have b7:=udh q b.n0
 have c2:=ueh q b.n1
 have c3:=udt q b.n3
 have e0:=uAxC q prices
 have e1:=uAxT q prices
 have e2:=uAxw q prices
 have e3:=uAya q prices
 have e4:=uAyd q prices
 have c4:=uAgn q prices
 have e5:=uAzA q prices
 have e6:=uwu q fst
 have g3:=uAAn q geo.tr.2
 have e7:=uyj q geo.tr.1
 have c7:=uAe0 q band
 constructor
 .by_contra! bad
  exact done50 (z:=q) (payR2800221 q bad) (payR906901 q prices) (payR950013 q gate.ex78x13) (LF6209 q prices) (LF6210 q prices) (LF6211 q prices) (LF6212 q prices) _g (ugD77 q mv.tn bad) (boost77x157542 q prices) (boost77x162035 q prices) (atom12 q gate.cross3) (LF6195 q prices) (LF6196 q prices) (LF6016 q prices) d3 (by change (3+(5*q.ix+((-2)*q.x1+(q.x12+2*q.x13))))<=0;dsimp only [q];linarith only [mv.roof.lphi]) (LF6197 q prices) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) c3 e2 (LF5046 q prices) (LF5047 q prices) (LF5048 q prices) d4 (LF5049 q prices) c8 c0 c2 (LF5050 q prices) f2 (give31 q prices) (LF5051 q prices) (LF5052 q prices) c7 e8 _g0 e9 d2 f4 b8 b0 b1 b2 (ugDOld77 q mv.tn bad) b3 b4 d6 b9 d7 f3 d9 b5 c1 b6 b7 e3
 .by_contra! bad
  exact done51 (z:=q) (payR950015 q gate.ex78x15) (uiy q b.r0) (uiz q b.r3) b2 c8 b3 b4 b9 f3 c2 e2 (atom8 q gate.cross15) (uCL8 q prices) (LF5052 q prices) (LF6015 q prices) g4 e9 c5 b8 b0 b1 d3 (ugb q bad) d4 c6 c0 b5 c1 c3
 .intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done52 (z:=q) (LF5050 q prices) (LF6015 q prices) (LF6209 q prices) _g (uiy q b.r0) (uiz q b.r3) (LF5052 q prices) a9 e8 _g0 g5 c8 f1 c9 d0 d1 c5 b8 b0 b1 b2 d3 d4 b3 b4 f2 b9 c6 c0 b5 g0 c1 b6 b7 c2 c3 e0 e1 e2 e4 c4 e5 e6 c7 e7 g3 (utf q ⟨ht,bad⟩)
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
   have fine256:=band.fine256 (by decide)
   have f0:=atom17 q failB
   have c8:=atom29 q fine256
   have c9:=udf q b.p15
   have d0:=udr q b.p10
   have d1:=ug9 q b.p12
   have c5:=ueo q b.p11
   have b8:=ueR q b.p17
   have b0:=ueE q r.r6
   have b1:=uk5 q r.r7
   have b2:=um2 q cut
   have d5:=uft q boost0
   have b3:=uej q band.cc
   have b4:=udW q r.dn
   have f5:=uiY q bound
   have f6:=uid q gm
   have c6:=ujs q r.ixn
   have d8:=ug3 q jn
   have f8:=umJ q ln
   have c0:=udX q b.p9
   have b5:=udY q b.p16
   have b6:=ueC q b.p14
   have b7:=udh q b.n0
   have c2:=ueh q b.n1
   have e0:=uAxC q prices
   have e1:=uAxT q prices
   have e3:=uAya q prices
   have e4:=uAyd q prices
   have c4:=uAgn q prices
   have e5:=uAzA q prices
   have e6:=uwu q fst
   have e7:=uyj q geo.tr.1
   have c7:=uAe0 q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   exact done53 (z:=q) (payR1500019 q failB) (boost77x162035 q prices) (ud8 q r.r0) (uhS q b.p13) (udt q b.n3) (atom4817 q failB) (LF6016 q prices) (LF6209 q prices) (LF6210 q prices) (LF6211 q prices) (uiy q b.r0) (LF5052 q prices) (uiz q b.r3) (atom3 q bad4) (atom6 q bad6) f0 c8 c9 d0 d1 c5 b8 b0 b1 b2 d5 b3 b4 f5 f6 c6 d8 f8 c0 b5 b6 b7 c2 e0 e1 e3 e4 c4 e5 e6 c7 e7
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have e8:=atom10 q gate.crossFour68
   have f0:=atom17 q failB
   have f1:=atom35 q fit.volume
   have e9:=atom43 q fit.area
   have d2:=ud8 q r.r0
   have b0:=ueE q r.r6
   have b1:=uk5 q r.r7
   have b2:=um2 q cut
   have d5:=uft q boost0
   have b3:=uej q band.cc
   have b4:=udW q r.dn
   have d6:=ugu q r.ht
   have b9:=udy q r.un
   have f7:=uiE q gn
   have d7:=ufd q r.ha
   have d8:=ug3 q jn
   have f9:=uge q lm
   have d9:=ufe q r.sn
   have b5:=udY q b.p16
   have c1:=uhS q b.p13
   have b6:=ueC q b.p14
   have b7:=udh q b.n0
   have c3:=udt q b.n3
   have g1:=uCKy q prices
   have g2:=uAyB q prices
   have c4:=uAgn q prices
   by_contra! bad
   exact done54 (z:=q) (uqA q b.hz) (atom4817 q failB) (LF6016 q prices) (atom12 q gate.cross3) (uwd q b.r2) (atom29 q fine256) (uf5 q r.tn) (ueb q band.cap) (uAyd q prices) (by change ((-20272)+(q.x4+q.x5))<=0;dsimp only [q];linarith only [fit.low]) (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) e8 f0 f1 e9 d2 b0 b1 b2 (ugM q bad) d5 b3 b4 d6 b9 f7 d7 d8 f9 d9 b5 c1 b6 b7 c3 g1 g2 c4
theorem uDfS {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:upy x) (le:uo1 x)
 (aux:T60.uAYk 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) z (x 15) (x 16) (x 17) (x 19))
 (w:upH .even 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
 have easy:=T60.uDeG b gate geo.degrees aux
 obtain ⟨joint,cr,band,⟨flat,bill⟩,prices⟩:=aux.1 rfl
 let xr:ℚ:=0
 let sr:ℚ:=0
 have fee:Fee53 .even ((x 18-x 19)/2) (x 15-2*x 19) 0 sr:=rfl
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _s:=by simpa only [q,shift76] using prices
 have _g:=atom11 q gate.crossFour73
 have eb76:F9052 q:=by cases flat with | false => left;exact ⟨(by have e:=bill ⟨-69018393,-44923180,12344199,10117405,-20912516,-8568324,6701436,20912519,-8519910,8519916,8519918,-10068987⟩ (by unfold T60.EvenLine74.eligible;rw[if_neg (by decide)];refine ⟨by decide,?_⟩;right;right;right;right;right;right;left;rfl);norm_num [T60.EvenLine74.total] at e;change (17918329094620+((-13402872)*q.cr+((-41825038)*q.joint+((-12344199)*q.x10+((-17136648)*q.x14+(4550390*q.x15+((-17039836)*q.x16+((-28754728)*q.x17+(25608152*q.x18+((-80503488)*q.x19+((-10068987)*q.x27+((-200000000)*q.x4+((-61963214)*q.x5+(89846360*q.x6+10068987*q.x8))))))))))))))<=0;dsimp only [q];linarith only [e]),⟨(by have e:=bill ⟨0,0,0,0,0,0,0,0,0,100000000,0,0⟩ (by unfold T60.EvenLine74.eligible;rw[if_neg (by decide)];refine ⟨by decide,?_⟩;right;right;right;right;right;right;right;right;left;rfl);norm_num [T60.EvenLine74.total] at e;change ((-1)*q.x15+((-1)*q.x4+(-1)*q.x5))<=0;dsimp only [q];linarith only [e]),(by have e:=bill ⟨-88854999,-25572708,7840745,5078427,-12579181,-4738443,5035925,19793090,-5439642,5439648,5439650,-5779622⟩ (by unfold T60.EvenLine74.eligible;rw[if_neg (by decide)];refine ⟨by decide,?_⟩;right;right;right;right;right;right;right;left;rfl);norm_num [T60.EvenLine74.total] at e;change (10672506536260+((-10071850)*q.cr+((-39586180)*q.joint+((-7840745)*q.x10+((-9476886)*q.x14+(4122212*q.x15+((-10879300)*q.x16+((-15596504)*q.x17+(15617735*q.x18+((-50337955)*q.x19+((-5779622)*q.x27+((-200000000)*q.x4+((-22290002)*q.x5+(51145416*q.x6+5779622*q.x8))))))))))))))<=0;dsimp only [q];linarith only [e])⟩⟩ | true => right;exact (by have e:=bill ⟨-96000000,0,22000000,26000000,0,-26000000,4000000,0,0,0,-48000000,0⟩ (by unfold T60.EvenLine74.eligible;rw[if_pos rfl]);norm_num [T60.EvenLine74.total] at e;change (13631488+((-4)*q.cr+((-11)*q.x10+((-26)*q.x14+((-26)*q.x15+((-26)*q.x17+(13*q.x18+(13*q.x19+(48*q.x27+((-100)*q.x4+(-4)*q.x5))))))))))<=0;dsimp only [q];linarith only [e])
 have eb78:F2200002 q:=by cases flat with | false => left;have pay:=bill ⟨-66189662,-45376130,14187850,10861014,-24170616,-9982852,3678274,24170680,-8761380,8761388,8761392,-9639512⟩ (by unfold T60.EvenLine74.eligible;rw[if_neg (by decide)];refine ⟨by decide,?_⟩;right;right;right;right;right;right;right;right;right;rfl);norm_num [T60.EvenLine74.total] at pay;change ((9827384668208)+((-3678274)*q.cr+((-24170680)*q.joint+((-7093925)*q.x10+((-9982852)*q.x14+((4548214)*q.x15+((-8761392)*q.x16+((-15241710)*q.x17+((13752812)*q.x18+((-46852334)*q.x19+((-4819756)*q.x27+((-100000000)*q.x4+((-33810338)*q.x5+((45376130)*q.x6+(4819756)*q.x8))))))))))))))≤0;dsimp only [q];linarith only [pay] | true => right;exact (by have e:=bill ⟨-96000000,0,22000000,26000000,0,-26000000,4000000,0,0,0,-48000000,0⟩ (by unfold T60.EvenLine74.eligible;rw[if_pos rfl]);norm_num [T60.EvenLine74.total] at e;change (13631488+((-4)*q.cr+((-11)*q.x10+((-26)*q.x14+((-26)*q.x15+((-26)*q.x17+(13*q.x18+(13*q.x19+(48*q.x27+((-100)*q.x4+(-4)*q.x5))))))))))<=0;dsimp only [q];linarith only [e])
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
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have f4:=atom10 q gate.crossFour68
 have g5:=atom11 q gate.crossFour73
 have e9:=atom12 q gate.cross3
 have g4:=atom13 q gate.crossEven73
 have e2:=atom19 q gate.short41b
 have g0:=atom20 q gate.wr72
 have g1:=udf q b.p15
 have c9:=udr q b.p10
 have d0:=ug9 q b.p12
 have b0:=ueo q b.p11
 have b1:=ueR q b.p17
 have b2:=uiy q b.r0
 have b3:=umC q cut
 have c4:=uon q mn
 have e3:=uoP q b.r1
 have c3:=uiz q b.r3
 have b4:=uej q band.cc
 have b5:=udW q (le_refl 0)
 have d2:=uf5 q (le_refl 0)
 have b6:=ui6 q ht
 have b7:=udy q (le_refl 0)
 have b8:=ueb q band.cap
 have b9:=udX q b.p9
 have c0:=udY q b.p16
 have e4:=uiN q b.p16
 have c5:=uhS q b.p13
 have d1:=ueC q b.p14
 have e5:=uuE q rfl
 have e6:=ug5 q rfl
 have f5:=uqA q b.hz
 have c1:=udh q b.n0
 have d3:=ueh q b.n1
 have d4:=udt q b.n3
 have d5:=give4 q _s
 have c7:=give77 q _s
 have e7:=uCKN q _s rfl (by norm_num [q])
 have d6:=uCKu q _s rfl
 have c8:=uAxY q _s
 have g2:=uCLF q _s
 have c2:=uAxv q _s
 have g3:=uCLg q _s
 have f6:=uCLo q _s
 have d7:=uCL2 q _s
 have d8:=uwv q shift
 have f7:=u4T q geo.tr.1
 have f8:=uyj q geo.tr.1
 have e8:=uww q geo.tr.2
 have f0:=u2A q geo.tr.1
 have f1:=uAva q geo.tr.1
 have d9:=uAev q geo.tr.2
 have e0:=uATa q band
 have f2:=u7N q band
 have e1:=uAew q band
 have f3:=uCFd q geo.tr.1
 have f9:=uCFe q band
 have c6:=uCFf q band
 constructor
 .by_contra! bad
  exact uB1m (z:=q) (LF6152 q _s) (guard77x9642 q gate.cross22) c6 (uCKv q _s) a8 f4 e2 c9 d0 b0 b1 b2 b3 c4 c3 (ugS q bad) b4 b5 b6 b7 b8 b9 c0 e4 c5 e6 c1 d4 c7 d6 c8 c2 d8 e0 f0 e8
 .by_contra! bad
  exact uB1n (z:=q) (atom18 q gate.short63) (LF5167 q _s) c4 c6 a9 g0 b0 b1 b2 b3 c3 (uf9 q bad) b4 b5 d2 b6 b7 b8 b9 c0 c5 d1 c1 d3 d5 c7 c2 e1
 .exact easy.1
 .by_contra! bad
  exact uB1o (z:=q) a9 (LF5167 q _s) (uCKv q _s) c6 a8 _g e2 b0 b1 b2 b3 c3 (ugA q bad) b4 b5 b6 b7 b8 b9 c0 c5 e6 c1 d5 c7 d6 c8 c2 f6 d7 e1
 .by_contra! bad
  exact uB1p (z:=q) (payR1211190 q _s) (payR1400016 q gate.crossRear9) (LF6135 q _s) (payR950000 q gate.ex78x0) (payR950001 q gate.ex78x1) (LF6151 q _s) c6 e9 d2 (uCKv q _s) d1 a9 e0 _g b0 b1 b2 b3 c3 (ugL q bad) b4 b5 b6 b7 b8 b9 c0 c5 e5 c1 d3 e7 c2 d7
 .exact easy.2.1
 .exact easy.2.2
 .by_contra! bad
  exact uB1q (z:=q) (payR1211190 q _s) (payR950015 q gate.ex78x15) (payR950017 q gate.ex78x17) a8 a9 f4 e2 c9 d0 b0 b1 b2 b3 c4 c3 (ugC q bad) b4 b5 b6 b7 b8 b9 c0 e4 e6 c1 d4 c7 d6 c8 c2 f6 e0 f3 e8
 .by_contra! bad
  exact uB1r (z:=q) c2 (LF5054 q _s) c3 a9 _g e9 d0 b0 b1 b2 b3 c4 e3 (ugE q bad) b4 b5 b6 b7 b8 b9 c0 c5 d1 e5 f5 c1 d5 e7 c8 d7 f8
 .by_contra! bad
  exact uBtM (z:=q) f4 c9 f5 d9 a8 _g e9 e2 d0 b0 b1 b2 b3 c4 e3 c3 (ugB q bad) b4 b5 b6 b7 b8 b9 c0 c5 d1 c1 d4 c8 c2 g3 d8 f7
 .by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  exact uB1s (z:=q) (payR1211190 q _s) (payR1400022 q gate.shortK9) (payR1647800 q _s) (payR761076 q _s) (payR950016 q gate.ex78x16) (payR950017 q gate.ex78x17) b4 (atom4823 q badx6) (LF6135 q _s) (BF9047 q band) d2 (LF5167 q _s) (BF8041 q band) a9 e2 g0 g1 c9 b0 b1 b2 b3 c4 (uhRWide q b.n3 badx6) b5 b6 b7 b8 b9 c0 c1 d3 d5 c7 c2 f9 e1 c6
 .by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  exact uB1t (z:=q) (payR1210870 q _s) (payR1211190 q _s) (payR1300051 q easy.2.1) (payR1300052 q easy.2.2) (payR1400012 q gate.cross22) (payR2211392 q _s) (payR701072 q _s) (payR761076 q _s) (uCLo q _s) (payR950000 q gate.ex78x0) (payR950001 q gate.ex78x1) (payR950004 q gate.ex78x4) (payR950005 q gate.ex78x5) (payR950006 q gate.ex78x6) (payR950007 q gate.ex78x7) (payR950009 q gate.ex78x9) (payR950010 q gate.ex78x10) (payR950012 q gate.ex78x12) eb78 (LF6135 q _s) (atom11130 q gate.crossEven73x77) (boost77x20958 q _s) (atom140972 q gate.crossRear9) (boost77x152621 q (by simpa only [q,mul_zero,add_zero] using prices)) (boost77x154135 q (by simpa only [q,mul_zero,add_zero] using prices)) (boost77x154477 q (by simpa only [q,mul_zero,add_zero] using prices)) (boost77x155462 q (by simpa only [q,mul_zero,add_zero] using prices)) (boost77x155897 q (by simpa only [q,mul_zero,add_zero] using prices)) (boost77x156739 q (by simpa only [q,mul_zero,add_zero] using prices)) (boost77x157887 q (by simpa only [q,mul_zero,add_zero] using prices)) (boost77x159161 q (by simpa only [q,mul_zero,add_zero] using prices)) (uCFF q band) (contour77 q band) (stairPrice77x32 q band) (LF6149 q _s) (LF6150 q _s) (LF6151 q _s) (LF6152 q _s) (LF6153 q _s) (LF5167 q _s) (uCLG q _s) (by have e75:=ri;unfold upy qDegree uDegree yDegree at e75;change (41943040+((-40)*q.x10+((-80)*q.x14+((-45)*q.x15+((-60)*q.x17+(30*q.x18+((-200)*q.x4+((-184)*q.x5+176*q.x6))))))))<=0;dsimp only [q];linarith only [e75]) e3 (ud3 q b.p8) (by change ((-1)*q.x13+(q.x15+2*q.x16))<=0;dsimp only [q];linarith only [b.p13]) d8 f7 f8 e8 f0 f1 d9 f3 (BF9000 q (by rcases geo.degrees.first with e|e;left;unfold terminalSmall.uAoe at e;linarith only[e];right;unfold terminalSmall.uAof at e;linarith only[e])) (BF9001 q shift) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9047 q band) (BF9014 q band) (BF9026 q band) (BF9017 q gate.crossEven75) (BF9051 q band) eb76 (uCKv q _s) (LF5054 q _s) (uwd q b.r2) c7 f2 (BF8002 q band) e9 g4 c9 d0 b0 b1 b2 b3 c4 c3 (umf q badR) (ugj q badL) b4 b5 d2 b6 b7 b8 b9 c0 e4 c5 d1 e5 c1 d3 d4 e7 d6 c8 g2 c2 d7 d8 f2 f1 d9
theorem uCYC {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _g:=atom11 q gate.crossFour73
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
 have e3:=atom10 q gate.crossFour68
 have h7:=atom11 q gate.crossFour73
 have e2:=atom12 q gate.cross3
 have e5:=atom19 q gate.short41b
 have c6:=atom35 q fit.volume
 have e9:=udf q b.p15
 have d0:=udr q b.p10
 have d1:=ug9 q b.p12
 have c0:=ud8 q r.r0
 have c7:=ueo q b.p11
 have b0:=ueR q b.p17
 have b1:=ueE q r.r6
 have b2:=umC q cut
 have b3:=uk5 q r.r7
 have b4:=uej q band.cc
 have b5:=udW q r.dn
 have f5:=ujr q hoff
 have f6:=uf5 q r.tn
 have c1:=ugu q r.ht
 have b6:=udy q r.un
 have e6:=ujs q r.ixn
 have d3:=ufd q r.ha
 have b7:=ueb q band.cap
 have d4:=ufe q r.sn
 have c2:=udX q b.p9
 have b8:=udY q b.p16
 have g2:=uiN q b.p16
 have b9:=uhS q b.p13
 have d5:=ueC q b.p14
 have g3:=ug5 q rfl
 have c3:=udh q b.n0
 have c4:=ueh q b.n1
 have c5:=udt q b.n3
 have d6:=give4 q prices
 have d7:=uAwR q prices
 have g4:=uCKH q prices
 have g5:=uCKM q prices
 have g6:=uCKv q prices
 have g7:=uAxY q prices
 have g8:=uCLG q prices
 have e7:=uAxv q prices
 have d8:=uAx0 q prices
 have d9:=uAyH q prices
 have e0:=uAyN q prices
 have c8:=uwt q band
 have e1:=u4R q ex32
 have c9:=u4S q band
 have h3:=u4T q geo.tr.1
 have h4:=uCGH q band
 have h5:=uww q geo.tr.2
 constructor
 .by_contra! bad
  exact done55 (z:=q) (payR1211190 q prices) (payR950013 q gate.ex78x13) (uz4 q r.r5) (uiz q b.r3) (LF6135 q prices) (guard77x9640 q gate.nqFour76) (boost77x156587 q prices) (boost77x156988 q prices) (boost77x161497 q prices) (u2A q geo.tr.1) e2 (uon q (by have hv:=band.mn;norm_num at hv;exact hv)) (LF6235 q prices) (uADr q r.r1) (uwd q b.r2) (LF6236 q prices) c9 (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) b1 (LF5053 q prices) c4 (uen q r.r4) (LF5054 q prices) c8 (BF8005 q band) e3 _g c6 c0 b0 b2 b3 (ugDOld77 q mv.tn bad) b4 b5 c1 b6 d3 b7 d4 c2 b8 b9 c3 c5 d6 g4
 .by_contra! bad
  exact done56 (z:=q) (uiy q b.r0) (uiz q b.r3) (LF5054 q prices) a8 e3 c7 b0 b1 b2 b3 (ugb q bad) b4 b5 b6 e6 b7 c2 b8 b9 c4 c5 d6 g5 e7
 .intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done57 (z:=q) (payR1211190 q prices) (payR1228180 q prices) (payR1400011 q gate.nqFour76) (payR702182 q prices) (payR763403 q prices) (payR950015 q gate.ex78x15) (BF8007 q band) (LF5268 q prices) (LF5267 q prices) (LF5167 q prices) (LF5054 q prices) (uiy q b.r0) (uiz q b.r3) a8 a9 e3 _g e2 e5 c6 e9 d0 d1 c7 b0 b1 b2 b3 b4 b5 f5 f6 b6 e6 b7 c2 b8 g2 b9 d5 g3 c4 c5 d6 d7 g6 g7 g8 e7 d8 d9 e0 c8 e1 c9 h4 h3 h5 (utf q ⟨ht,bad⟩)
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
   have a9:=atom9 q gate.crossPlus73
   have h7:=atom11 q gate.crossFour73
   have e2:=atom12 q gate.cross3
   have h8:=atom13 q gate.crossEven73
   have e4:=atom17 q failB
   have e5:=atom19 q gate.short41b
   have c6:=atom35 q fit.volume
   have f0:=ue8 q r.r3
   have d0:=udr q b.p10
   have f1:=uADr q r.r1
   have d1:=ug9 q b.p12
   have c0:=ud8 q r.r0
   have c7:=ueo q b.p11
   have b0:=ueR q b.p17
   have b1:=ueE q r.r6
   have b2:=umC q cut
   have f3:=uon q mn
   have b3:=uk5 q r.r7
   have d2:=uft q boost0
   have b4:=uej q band.cc
   have b5:=udW q r.dn
   have f4:=uid q gm
   have c1:=ugu q r.ht
   have b6:=udy q r.un
   have f9:=ug3 q jn
   have b7:=ueb q band.cap
   have g0:=umJ q ln
   have c2:=udX q b.p9
   have b8:=udY q b.p16
   have b9:=uhS q b.p13
   have d5:=ueC q b.p14
   have c3:=udh q b.n0
   have c4:=ueh q b.n1
   have c5:=udt q b.n3
   have d7:=uAwR q prices
   have d8:=uAx0 q prices
   have d9:=uAyH q prices
   have e0:=uAyN q prices
   have c8:=uwt q band
   have e1:=u4R q ex32
   have c9:=u4S q band
   have h0:=uwu q fst
   have e8:=uwv q shift
   have h6:=uAvm q geo.tr.1
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   exact done58 (z:=q) (payR1211190 q prices) (payR1228180 q prices) (payR1500019 q failB) (payR950011 q gate.ex78x11) (payR950014 q gate.ex78x14) (payR950015 q gate.ex78x15) (payR950016 q gate.ex78x16) (uz4 q r.r5) (uiN q b.p16) (uqA q b.hz) (uCLG q prices) (LF5054 q prices) (LF6135 q prices) (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) (boost77x20460 q prices) (boost77x20461 q prices) (boost77x20463 q prices) (boost77x20464 q prices) (boost77x39604 q prices) (atom140972 q gate.crossRear9) (boost77x154665 q prices) (boost77x156739 q prices) (uAAn q geo.tr.2) (usA q geo.tr.2) (u2A q geo.tr.1) (uCFF q band) (uAeu q geo.tr.1) (BF8006 q band) (BF8008 q band) (BF8014 q band) (BF8020 q mv.roof.sh) (BF9051 q band) (step77x32 q band) (rectPrice77 q band) (stairPrice77x32 q band) (uwd q b.r2) (LF6248 q prices) (atom10 q gate.crossFour68) (give4 q prices) (uAxY q prices) (uAxv q prices) (atom8 q gate.cross15) (atom4817 q failB) (uen q r.r4) (ujr q hoff) (ug5 q rfl) (LF5167 q prices) (by change (q.l+(-1)*q.x4)<=0;dsimp only [q];linarith only [lm]) (uf5 q r.tn) e8 (uCGH q band) (uww q geo.tr.2) (BF9023 q band) (BF9014 q band) (ufd q r.ha) (ufe q r.sn) (atom6 q bad6) (LF5267 q prices) (LF5268 q prices) (uiz q b.r3) (uiy q b.r0) (BF8050 q band) (BF8007 q band) (atom0 q bad5) (atom2 q bad3) (atom4 q bad2) (atom5 q bad0) (atom7 q bad7) a9 (atom11 q gate.crossFour73) e2 h8 e4 e5 c6 f0 d0 f1 d1 c0 c7 b0 b1 b2 f3 b3 d2 b4 b5 f4 c1 b6 f9 b7 g0 c2 b8 b9 d5 c3 c4 c5 d7 d8 d9 e0 h0 e8 c8 e1 c9 h6
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a8:=atom8 q gate.cross15
   have a9:=atom9 q gate.crossPlus73
   have e4:=atom17 q failB
   have c6:=atom35 q fit.volume
   have h9:=atom43 q fit.area
   have c0:=ud8 q r.r0
   have f2:=uen q r.r4
   have b0:=ueR q b.p17
   have b1:=ueE q r.r6
   have b2:=umC q cut
   have b3:=uk5 q r.r7
   have d2:=uft q boost0
   have b4:=uej q band.cc
   have b5:=udW q r.dn
   have f7:=ulq q jt
   have c1:=ugu q r.ht
   have b6:=udy q r.un
   have f8:=uiE q gn
   have d3:=ufd q r.ha
   have b7:=ueb q band.cap
   have g1:=uge q lm
   have d4:=ufe q r.sn
   have b8:=udY q b.p16
   have b9:=uhS q b.p13
   have c3:=udh q b.n0
   have g9:=uCLz q prices
   by_contra! bad
   exact done59 (z:=q) (payR1211190 q prices) (boost77x20464 q prices) (give4 q prices) (payR702182 q prices) (payR950014 q gate.ex78x14) (payR950015 q gate.ex78x15) (atom19 q gate.short41b) (ue8 q r.r3) (udr q b.p10) (uADr q r.r1) (uz4 q r.r5) (ueo q b.p11) (uiz q b.r3) (udX q b.p9) (uiN q b.p16) (ueC q b.p14) (give77 q prices) (uCKv q prices) (uAxY q prices) (LF6152 q prices) (guard77x9640 q gate.nqFour76) (boost77x20461 q prices) (boost77x20463 q prices) (u4S q band) (uAAn q geo.tr.2) (usA q geo.tr.2) (u2A q geo.tr.1) (BF8001 q band) (BF8020 q mv.roof.sh) (BF9051 q band) (stairPrice77x32 q band) a8 a9 e4 c6 h9 c0 f2 b0 b1 b2 b3 (ugM q bad) d2 b4 b5 f7 c1 b6 f8 d3 b7 g1 d4 b8 b9 c3 g9
theorem uDfT {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _s:=by simpa only [q,shift76] using prices
 have _g:=atom11130 q gate.crossEven73x77
 have _g0:=atom18 q gate.short63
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
 have a9:=atom9 q gate.crossPlus73
 have e3:=atom10 q gate.crossFour68
 have d7:=atom12 q gate.cross3
 have d5:=atom13 q gate.crossEven73
 have e9:=atom19 q gate.short41b
 have e0:=atom20 q gate.wr72
 have c9:=atom30 q fine512
 have e4:=udf q b.p15
 have e5:=udr q b.p10
 have d6:=ug9 q b.p12
 have b0:=ueo q b.p11
 have b1:=ueR q b.p17
 have b2:=uiy q b.r0
 have d1:=uoP q b.r1
 have c6:=uiz q b.r3
 have b3:=um3 q cut
 have c5:=un3 q mn
 have e6:=uAZo q le
 have b9:=uej q band.cc
 have b4:=udW q (le_refl 0)
 have b5:=ui6 q ht
 have b6:=udy q (le_refl 0)
 have d8:=ueb q band.cap
 have c3:=udX q b.p9
 have b7:=udY q b.p16
 have c0:=uhS q b.p13
 have c4:=ueC q b.p14
 have c1:=uuE q rfl
 have b8:=udh q b.n0
 have d2:=ueh q b.n1
 have c7:=udt q b.n3
 have d0:=give32 q _s
 have c2:=give87 q _s rfl (by norm_num [q])
 have d3:=uAyC q _s
 have d4:=uCLu q _s
 have c8:=uAgg q _s
 have e1:=uAzC q _s
 have d9:=uAzK q _s
 have e2:=uwv q shift
 have e7:=u4T q geo.tr.1
 have e8:=uyj q geo.tr.1
 constructor
 .by_contra! bad
  exact uB1u (z:=q) e3 e9 c9 b0 b1 b2 c6 b3 (ugS q bad) b9 b4 b5 b6 c3 b7 c0 b8 c7 d0 d3
 .by_contra! bad
  exact uB1v (z:=q) _g0 (LF5170 q _s) (by change (-1)*q.dt<=0;norm_num[q]) b9 (give86 q _s) (BF9046 q band) e0 b0 b1 b2 c6 b3 c5 (uf9 q bad) b4 b5 b6 c3 b7 c0 c4 c1 b8 d2 c2 c8 d9
 .by_contra! bad
  exact uB1w (z:=q) (payR1617730 q _s) (payR950000 q gate.ex78x0) (u3r q ri) d3 (LF5173 q _s) (LF6133 q _s) _g d2 (LF5170 q _s) (by change (-1)*q.dt<=0;norm_num[q]) (give86 q _s) d7 (BF9046 q band) d8 d0 e1 (LF5168 q _s) (LF5169 q _s) d5 c9 (atom34 q bad) b0 b1 b2 d1 b3 b9 b4 b5 b6 b7 c0 c4 c1 b8 c7 c2 d4 c8
 .by_contra! bad
  exact uB1x (z:=q) (payR1400003 q gate.short63) (LF6133 q _s) (payR950017 q gate.ex78x17) a9 e0 b0 b1 b2 c6 b3 c5 (ugA q bad) b4 b5 b6 d8 c3 b7 c0 c4 c1 b8 d0 c2
 .by_contra! bad
  exact uB1y (z:=q) (guard77x9640 q gate.nqFour76) _g (boost77x39635 q _s) (BF8051 q band) d5 (LF5171 q _s) (by change (-1)*q.dt<=0;norm_num[q]) b9 (BF9046 q band) c9 (give86 q _s) (LF5170 q _s) d7 b0 b1 b2 c6 b3 c5 (ugL q bad) b4 b5 b6 d8 c3 b7 c0 c4 c1 b8 d0 c2 d4
 .by_contra! bad
  exact uB1z (z:=q) (payR950000 q gate.ex78x0) (payR950001 q gate.ex78x1) d6 c5 c3 (LF5170 q _s) (LF6134 q _s) _g e2 (BF9041 q band) d2 (by change (-1)*q.dt<=0;norm_num[q]) (by have e75:=ri;unfold upy qDegree uDegree yDegree at e75;change (41943040+((-40)*q.x10+((-80)*q.x14+((-45)*q.x15+((-60)*q.x17+(30*q.x18+((-200)*q.x4+((-184)*q.x5+176*q.x6))))))))<=0;dsimp only [q];linarith only [e75]) (LF5169 q _s) (LF5171 q _s) (give86 q _s) (BF8042 q band) d5 c9 b0 b1 b2 d1 b3 (ugK q bad) b9 b4 b5 b6 b7 c0 c4 c1 b8 c7 c2 d4 c8
 .by_contra! bad
  exact uB10 (z:=q) (payR1617730 q _s) (payR950001 q gate.ex78x1) (payR950004 q gate.ex78x4) (uf5 q (le_refl 0)) _g (boost77x39635 q _s) d0 (LF5171 q _s) (LF5169 q _s) d3 (BF9046 q band) (BF9041 q band) d7 d5 c9 b0 b1 b2 d1 c6 b3 (ugJ q bad) b9 b4 b5 b6 b7 c0 c1 b8 c7 c2 d4
 .by_contra! bad
  exact uB11 (z:=q) a9 e0 c9 b0 b1 b2 c6 b3 (ugC q bad) b9 b4 b5 b6 c3 b7 c0 c4 c1 b8 d0 c2
 .by_contra! bad
  exact uB12 (z:=q) d7 c9 d6 b0 b1 b2 d1 b3 c5 (ugE q bad) b9 b4 b5 b6 c3 b7 c0 c4 c1 b8 c7 c2 d3 c8 e8
 .by_contra! bad
  exact uBtN (z:=q) e3 d5 d6 b0 b1 b2 d1 b3 c5 (ugB q bad) e6 b9 b4 b5 b6 c3 b7 c0 c4 c1 b8 c7 c2 d3 c8 e1 d9 e2 e7
 .by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  exact uB13 (z:=q) (atom4823 q badx6) _g0 (ud3 q b.p8) (give86 q _s) (LF6133 q _s) (LF6134 q _s) a9 (by change (-1)*q.dt<=0;norm_num[q]) (LF5172 q _s) (LF5173 q _s) b9 c9 (BF8042 q band) e0 e4 e5 b0 b1 b2 b3 c5 (uhRWide q b.n3 badx6) b4 b5 b6 c3 b7 c4 c1 b8 d2 c2 c8 d9
 .by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  exact uB14 (z:=q) (payR950007 q gate.ex78x7) d6 b0 b2 c5 (LF5170 q _s) (u2A q geo.tr.1) d5 b3 d2 (LF5171 q _s) (give86 q _s) (by change (-1)*q.dt<=0;norm_num[q]) d7 c9 b1 c6 (umf q badR) (ugj q badL) b9 b4 b5 b6 c3 b7 c0 c4 c1 b8 c7 c2 d4 c8
theorem uCYD {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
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
 have e7:=atom10 q gate.crossFour68
 have h0:=atom11 q gate.crossFour73
 have f1:=atom19 q gate.short41b
 have d1:=atom30 q fine512
 have g9:=atom35 q fit.volume
 have e9:=atom43 q fit.area
 have f2:=udf q b.p15
 have d2:=udr q b.p10
 have d3:=ug9 q b.p12
 have b8:=ud8 q r.r0
 have d4:=uen q r.r4
 have c6:=ueo q b.p11
 have b9:=ueR q b.p17
 have b0:=ueE q r.r6
 have b1:=uk5 q r.r7
 have b2:=um3 q cut
 have c0:=un3 q mn
 have f3:=u3r q ri
 have c7:=uej q band.cc
 have b3:=udW q r.dn
 have f6:=uf5 q r.tn
 have f7:=ugu q r.ht
 have b4:=udy q r.un
 have d6:=ujs q r.ixn
 have d7:=ufd q r.ha
 have c8:=ueb q band.cap
 have d9:=ufe q r.sn
 have c1:=udX q b.p9
 have b5:=udY q b.p16
 have c2:=uhS q b.p13
 have b6:=ueC q b.p14
 have g1:=uqA q b.hz
 have b7:=udh q b.n0
 have c3:=ueh q b.n1
 have c4:=udt q b.n3
 have c9:=give86 q prices
 have e0:=uAxO q prices
 have e1:=uAxP q prices
 have e2:=uAxl q prices
 have e3:=uAyc q prices
 have e4:=uAyj q prices
 have c5:=uAgV q prices
 have d0:=uAgg q prices
 have g3:=uAzC q prices
 have e5:=uAzK q prices
 have e6:=uwu q fst
 have g4:=uwv q shift
 have g5:=uAvm q geo.tr.1
 have f0:=uCGI q band
 have g6:=uATc q geo.tr.2
 constructor
 .by_contra! bad
  exact done60 (z:=q) (payR1606230 q prices) (payR2800221 q bad) (boost77x39634 q prices) (payR950013 q gate.ex78x13) (uz4 q r.r5) e5 (LF6133 q prices) (guard77x9640 q gate.nqFour76) (ugD77 q mv.tn bad) (u2A q geo.tr.1) (LF5170 q prices) (LF6128 q prices) (LF6129 q prices) c3 (LF5168 q prices) (LF5172 q prices) c1 c7 (uiY q bound) d6 (LF5173 q prices) d1 f0 e7 (atom11 q gate.crossFour73) b8 d4 b9 b0 b1 b2 c0 (ugDOld77 q mv.tn bad) b3 f7 b4 d7 c8 d9 b5 c2 b6 b7 c4 g3
 .by_contra! bad
  exact done61 (z:=q) f1 d1 (uiy q b.r0) (uiz q b.r3) c8 c3 (LF5169 q prices) a8 e9 c6 b9 b0 b1 b2 c0 (ugb q bad) f3 b3 b4 d6 c1 b5 c2 b6 c4 c9 d0 e5
 .intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done62 (z:=q) (payR1606230 q prices) (payR1617730 q prices) (boost77x29015 q prices) (BF8051 q band) (LF6203 q prices) (LF6163 q prices) (uiy q b.r0) (LF5271 q prices) (LF5170 q prices) (LF5171 q prices) b7 (by change ((-1)*q.x20+((-1)*q.x27+q.x8))<=0;dsimp only [q];ring_nf <;> norm_num) (give87 q prices rfl (by dsimp only[q];linarith only[ht,hu])) (LF5169 q prices) (uiz q b.r3) a8 f1 d1 g9 f2 d2 d3 c6 b9 b0 b1 b2 c0 c7 b3 f6 b4 d6 c1 b5 c2 b6 g1 c3 c4 c9 e0 e1 e2 e3 e4 c5 d0 e5 e6 g4 f0 g5 g6 (utf q ⟨ht,bad⟩)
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
   have fine512:=band.fine512 (by decide)
   have g8:=atom13 q gate.crossEven73
   have e8:=atom17 q failB
   have d1:=atom30 q fine512
   have d2:=udr q b.p10
   have d3:=ug9 q b.p12
   have b8:=ud8 q r.r0
   have c6:=ueo q b.p11
   have b9:=ueR q b.p17
   have b0:=ueE q r.r6
   have b1:=uk5 q r.r7
   have b2:=um3 q cut
   have d5:=uft q boost0
   have c7:=uej q band.cc
   have b3:=udW q r.dn
   have f4:=uiY q bound
   have f5:=uid q gm
   have b4:=udy q r.un
   have d8:=ug3 q jn
   have f9:=umJ q ln
   have c1:=udX q b.p9
   have b5:=udY q b.p16
   have b6:=ueC q b.p14
   have b7:=udh q b.n0
   have c3:=ueh q b.n1
   have c4:=udt q b.n3
   have c9:=give86 q prices
   have e0:=uAxO q prices
   have e2:=uAxl q prices
   have e3:=uAyc q prices
   have e4:=uAyj q prices
   have c5:=uAgV q prices
   have d0:=uAgg q prices
   have e6:=uwu q fst
   have g7:=uAvn q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   exact done63 (z:=q) (LF6133 q prices) (boost77x29015 q prices) (boost77x39634 q prices) (LF6163 q prices) (LF6164 q prices) (atom4817 q failB) (atom11 q gate.crossFour73) (uwd q b.r2) (uiy q b.r0) (LF5169 q prices) (LF5171 q prices) (atom12 q gate.cross3) (atom6 q bad6) (LF5272 q prices) (LF5170 q prices) (BF8051 q band) (atom2 q bad3) (atom3 q bad4) (atom7 q bad7) g8 e8 d1 d2 d3 b8 c6 b9 b0 b1 b2 d5 c7 b3 f4 f5 b4 d8 f9 c1 b5 b6 b7 c3 c4 c9 e0 e2 e3 e4 c5 d0 e6 g7
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a9:=atom9 q gate.crossPlus73
   have e7:=atom10 q gate.crossFour68
   have e8:=atom17 q failB
   have e9:=atom43 q fit.area
   have b8:=ud8 q r.r0
   have d4:=uen q r.r4
   have b0:=ueE q r.r6
   have b1:=uk5 q r.r7
   have b2:=um3 q cut
   have c0:=un3 q mn
   have d5:=uft q boost0
   have b3:=udW q r.dn
   have b4:=udy q r.un
   have f8:=uiE q gn
   have d7:=ufd q r.ha
   have d8:=ug3 q jn
   have c8:=ueb q band.cap
   have g0:=uge q lm
   have d9:=ufe q r.sn
   have b5:=udY q b.p16
   have c2:=uhS q b.p13
   have b6:=ueC q b.p14
   have b7:=udh q b.n0
   have e1:=uAxP q prices
   have g2:=uAyC q prices
   have c5:=uAgV q prices
   by_contra! bad
   exact done64 (z:=q) (atom27 q fit.size) (uz4 q r.r5) (ueR q b.p17) (udX q b.p9) (atom4817 q failB) (LF6133 q prices) (guard77x9640 q gate.nqFour76) (boost77x39634 q prices) (boost77x39635 q prices) (atom12 q gate.cross3) (by change (2+(2*q.ix+((-1)*q.x1+q.x9)))<=0;dsimp only [q];linarith only [mv.roof.lbs]) (udf q b.p15) (uAyc q prices) (by change ((-1)*q.x13+(q.x15+2*q.x16))<=0;dsimp only [q];linarith only [b.p13]) (by change (3+(5*q.ix+((-2)*q.x1+(q.x12+2*q.x13))))<=0;dsimp only [q];linarith only [mv.roof.lphi]) (uej q band.cc) (LF5171 q prices) (by change (1+(2*q.x13+((-1)*q.x8+(-1)*q.x9)))<=0;dsimp only [q];linarith only [mv.roof.ldeg]) (by change (q.x11+((-2)*q.x14+((-2)*q.x15+((-2)*q.x16+((-1)*q.x17+q.x18)))))<=0;dsimp only [q];linarith only [b.p16]) (uwu q fst) (uwv q shift) (uAvm q geo.tr.1) (uCGI q band) (uATc q geo.tr.2) (uwd q b.r2) (uiY q bound) (uf5 q r.tn) (atom30 q fine512) (by change ((-20272)+(q.x4+q.x5))<=0;dsimp only [q];linarith only [fit.low]) (by change ((-32500)+(2*q.x1+((-3)*q.x27+(4*q.x4+4*q.x5))))<0;dsimp only [q];linarith only [fit.width]) (by change ((-348480)+(q.x1+(3*q.x4+3*q.x5)))<=0;dsimp only [q];linarith only [fit.range]) (LF5170 q prices) a9 e7 e8 e9 b8 d4 b0 b1 b2 c0 (ugM q bad) d5 b3 b4 f8 d7 d8 c8 g0 d9 b5 c2 b6 b7 e1 g2 c5
theorem uDfU {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:upy x) (le:uo1 x)
 (aux:T60.uAYk 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) z (x 15) (x 16) (x 17) (x 19))
 (w:upH .even 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
 obtain ⟨joint,cr,band,⟨flat,bill⟩,prices⟩:=aux.2 (by decide)
 let xr:ℚ:=0
 let sr:ℚ:=0
 have fee:Fee53 .even ((x 18-x 19)/2) (x 15-2*x 19) 0 sr:=rfl
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _s:=by simpa only [q,shift76] using prices
 have _g:=atom12 q gate.cross3
 have _g0:=atom11 q gate.crossFour73
 have _g1:=atom8 q gate.cross15
 have _g2:=BF8043 q gate.crossEven75
 have eb76:F9045 q:=by cases flat with | false => right;have e:=bill ⟨0,0,0,50000000,0,0,0,0,-50000000,50000000,50000000,-100000000⟩ (by exact ⟨by intro h;first | contradiction | decide,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (1048578+((-4)*q.x15+((-2)*q.x16+((-3)*q.x17+(2*q.x18+(q.x19+((-2)*q.x27+((-4)*q.x4+((-4)*q.x5+2*q.x8)))))))))<=0;dsimp only [q];linarith only [e] | true => left;have e:=bill ⟨-100000000,0,25000000,25000000,0,-25000000,25000000,0,0,0,-50000000,0⟩ (by exact ⟨by intro h;first | contradiction | decide,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (1048576+((-2)*q.cr+((-1)*q.x10+((-2)*q.x14+((-2)*q.x15+((-2)*q.x17+(q.x18+(q.x19+(4*q.x27+(-8)*q.x4)))))))))<=0;dsimp only [q];linarith only [e]
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have triple:=band.triple64x73 rfl
 have a9:=atom9 q gate.crossPlus73
 have e9:=atom10 q gate.crossFour68
 have f0:=atom11 q gate.crossFour73
 have d3:=atom13 q gate.crossEven73
 have e5:=atom19 q gate.short41b
 have e7:=atom20 q gate.wr72
 have c5:=atom65 q triple
 have d5:=udf q b.p15
 have d6:=udr q b.p10
 have b0:=ueo q b.p11
 have b1:=ueR q b.p17
 have b2:=uiy q b.r0
 have d7:=uoP q b.r1
 have b8:=uiz q b.r3
 have b3:=ume q cut
 have c9:=uph q mn
 have b9:=uej q band.cc
 have b4:=udW q (le_refl 0)
 have c3:=ui6 q ht
 have b5:=udy q (le_refl 0)
 have d0:=ueb q band.cap
 have c0:=udX q b.p9
 have b6:=udY q b.p16
 have b7:=uhS q b.p13
 have d1:=ueC q b.p14
 have c4:=uuE q rfl
 have e2:=ug5 q rfl
 have c1:=udh q b.n0
 have d4:=ueh q b.n1
 have c8:=udt q b.n3
 have e6:=give37 q _s
 have d8:=give61 q _s
 have e3:=give62 q _s
 have d9:=give79 q _s
 have e4:=give91 q _s rfl
 have e0:=uCIg q _s
 have e1:=uCIj q _s
 have e8:=uCIp q _s rfl
 have c2:=uCKn q _s rfl (by norm_num [q])
 have c6:=uAxX q _s
 have d2:=uAx7 q _s
 have c7:=uCLy q _s
 constructor
 .by_contra! bad
  exact uB15 (z:=q) _g1 c8 e6 (give92 q _s) a9 e5 c5 b0 b1 b2 b8 b3 (ugS q bad) b9 b4 c3 b5 c0 b6 b7 c4 c1 e4 c2 d2
 .by_contra! bad
  exact uB16 (z:=q) a9 e7 c5 b0 b1 b2 b8 b3 (uf9 q bad) b9 b4 b5 c0 b6 b7 c1 d4 d8 e3 c6
 .by_contra! bad
  exact uB17 (z:=q) (by have e75:=ri;unfold upy qDegree uDegree yDegree at e75;change (41943040+((-40)*q.x10+((-80)*q.x14+((-45)*q.x15+((-60)*q.x17+(30*q.x18+((-200)*q.x4+((-184)*q.x5+176*q.x6))))))))<=0;dsimp only [q];linarith only [e75]) d5 d6 (ug9 q b.p12) (by change ((-1)*q.x13+(q.x15+2*q.x16))<=0;dsimp only [q];linarith only [b.p13]) eb76 _g c1 (uAxJ q _s) d2 c7 (by change (-1)*q.dt<=0;norm_num[q]) (LF5174 q _s) c9 d1 (BF8022 q band) (BF8030 q band) _g2 d3 (atom34 q bad) c5 b0 b1 b2 b8 b3 b9 b4 c3 b5 d0 c0 b6 b7 c4 d4 c8 e1 c2
 .by_contra! bad
  exact uB18 (z:=q) (payR950015 q gate.ex78x15) (payR950017 q gate.ex78x17) _g1 e5 (uAxJ q _s) a9 c5 b0 b1 b2 b8 b3 (ugA q bad) b9 b4 c3 b5 d0 c0 b6 b7 e2 d8 e4 c2 c6
 .by_contra! bad
  exact uB19 (z:=q) (give37 q _s) (payR950013 q gate.ex78x13) (payR950017 q gate.ex78x17) _g0 c5 b0 b1 b2 d7 b8 b3 (ugL q bad) b9 b4 c3 b5 d0 b6 b7 c4 c1 d9 c2 c6
 .by_contra! bad
  exact uB2A (z:=q) (atom11130 q gate.crossEven73x77) _g (uwd q b.r2) c7 (by have e75:=ri;unfold upy qDegree uDegree yDegree at e75;change (41943040+((-40)*q.x10+((-80)*q.x14+((-45)*q.x15+((-60)*q.x17+(30*q.x18+((-200)*q.x4+((-184)*q.x5+176*q.x6))))))))<=0;dsimp only [q];linarith only [e75]) d5 d6 (ug9 q b.p12) (by change ((-1)*q.x13+(q.x15+2*q.x16))<=0;dsimp only [q];linarith only [b.p13]) c6 eb76 d7 d0 c1 (by change (-1)*q.dt<=0;norm_num[q]) (uAxJ q _s) (LF5174 q _s) c9 d1 (BF8022 q band) (BF8030 q band) _g2 d3 c5 b0 b1 b2 b8 b3 (ugK q bad) b9 b4 c3 b5 c0 b6 b7 c4 c8 d9 e0 e1 c2
 .by_contra! bad
  exact uB2B (z:=q) c9 (boost77x160742 q (by simpa only [q,mul_zero,add_zero] using prices)) (by have e75:=ri;unfold upy qDegree uDegree yDegree at e75;change (41943040+((-40)*q.x10+((-80)*q.x14+((-45)*q.x15+((-60)*q.x17+(30*q.x18+((-200)*q.x4+((-184)*q.x5+176*q.x6))))))))<=0;dsimp only [q];linarith only [e75]) d5 d6 (ug9 q b.p12) c6 (by change ((-1)*q.x13+(q.x15+2*q.x16))<=0;dsimp only [q];linarith only [b.p13]) d9 (BF9017 q gate.crossEven75) eb76 _g d4 c8 d2 c7 (by change (-1)*q.dt<=0;norm_num[q]) (uAxJ q _s) (LF5174 q _s) d1 (BF8022 q band) (BF8030 q band) d3 c5 b0 b1 b2 b8 b3 (ugJ q bad) b9 b4 c3 b5 d0 c0 b6 b7 c4 c1 e0 e1 c2
 .by_contra! bad
  exact uB2C (z:=q) (payR1400001 q gate.wr72) (payR950017 q gate.ex78x17) d3 c4 c2 c6 c7 (give92 q _s) e5 d2 (LF5177 q _s) (by change (-1)*q.dt<=0;norm_num[q]) _g1 (BF9015 q band) (BF9016 q band) eb76 a9 c5 b0 b1 b2 b8 b3 (ugC q bad) b9 b4 c3 b5 d0 c0 b6 b7 e2 c1 e6 d8 e4
 .by_contra! bad
  exact uB2D (z:=q) _g b0 d3 b2 b3 c9 (by change q.dt<=0;norm_num[q]) (ug9 q b.p12) (BF8003 q geo.tr.1) _g0 c5 b1 b8 (ugE q bad) b9 b4 b5 c0 b6 b7 d1 c4 c1 c8 e0 c2 c6 d2 c7
 .by_contra! bad
  exact uBtO (z:=q) _g0 b0 b2 d7 b3 (uqA q b.hz) c7 (uAxJ q _s) (by change (-1)*q.dt<=0;norm_num[q]) _g (ug9 q b.p12) d3 (give92 q _s) (BF8003 q geo.tr.1) e9 c5 b1 b8 (ugB q bad) b9 b4 c3 b5 c0 b6 b7 d1 e2 c1 c8 e3 e8 c2 d2
 .by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  exact uB2E (z:=q) e5 (ud3 q b.p8) (atom4823 q badx6) (guard77x9642 q gate.cross22) d3 c4 c2 c7 b7 e3 (LF6142 q _s) (give92 q _s) (ug9 q b.p12) (uwd q b.r2) (by change ((-1)*q.x13+(q.x15+2*q.x16))<=0;dsimp only [q];linarith only [b.p13]) (BF9000 q (by rcases geo.degrees.first with e|e;left;unfold terminalSmall.uAoe at e;linarith only[e];right;unfold terminalSmall.uAof at e;linarith only[e])) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9003 q geo.tr.2) (BF9016 q band) (BF9008 q band) eb76 (by change (-1)*q.dt<=0;norm_num[q]) (LF5177 q _s) a9 e7 c5 d5 d6 b0 b1 b2 b3 c9 (uhRWide q b.n3 badx6) b4 c3 b5 c0 b6 c1 d4 d8 c6
 .by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  exact uB2F (z:=q) (payR950005 q gate.ex78x5) d7 (u2A q geo.tr.1) b0 b2 b3 c9 c8 (uAxJ q _s) (by have e75:=ri;unfold upy qDegree uDegree yDegree at e75;change (41943040+((-40)*q.x10+((-80)*q.x14+((-45)*q.x15+((-60)*q.x17+(30*q.x18+((-200)*q.x4+((-184)*q.x5+176*q.x6))))))))<=0;dsimp only [q];linarith only [e75]) _g (ug9 q b.p12) (uwd q b.r2) eb76 c1 d9 (LF5174 q _s) d3 c5 b1 b8 (umf q badR) (ugj q badL) b9 b4 c3 b5 c0 b6 b7 d1 c4 d4 e0 e1 c2 c7
theorem uCYE {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:upy x) (le:uo1 x)
 (aux:T60.uAYk 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) z (x 15) (x 16) (x 17) (x 19))
 (w:upH .even 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,band,⟨flat,bill⟩,prices⟩:=aux.2 (by decide)
 let xr:ℚ:=0
 let sr:ℚ:=0
 have fee:Fee53 .even ((x 18-x 19)/2) (x 15-2*x 19) 0 sr:=rfl
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have eb76:F9045 q:=by cases flat with | false => right;have e:=bill ⟨0,0,0,50000000,0,0,0,0,-50000000,50000000,50000000,-100000000⟩ (by exact ⟨by intro h;first | contradiction | decide,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (1048578+((-4)*q.x15+((-2)*q.x16+((-3)*q.x17+(2*q.x18+(q.x19+((-2)*q.x27+((-4)*q.x4+((-4)*q.x5+2*q.x8)))))))))<=0;dsimp only [q];linarith only [e] | true => left;have e:=bill ⟨-100000000,0,25000000,25000000,0,-25000000,25000000,0,0,0,-50000000,0⟩ (by exact ⟨by intro h;first | contradiction | decide,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (1048576+((-2)*q.cr+((-1)*q.x10+((-2)*q.x14+((-2)*q.x15+((-2)*q.x17+(q.x18+(q.x19+(4*q.x27+(-8)*q.x4)))))))))<=0;dsimp only [q];linarith only [e]
 have fst:2*(x 17+x 14)<=2*x 16+x 1-4\/4*(x 17+x 14)<=4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
  rcases mv.roof.fst with e|e
  .left
   linear_combination e+mv.roof.low
  .right
   linear_combination e+3*mv.roof.low
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have triple:=band.triple64x73 rfl
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have c8:=atom10 q gate.crossFour68
 have f7:=atom11 q gate.crossFour73
 have f8:=atom19 q gate.short41b
 have e0:=atom35 q fit.volume
 have b7:=atom65 q triple
 have e7:=udf q b.p15
 have c9:=udr q b.p10
 have d0:=ug9 q b.p12
 have b8:=ud8 q r.r0
 have c4:=ueo q b.p11
 have b9:=ueR q b.p17
 have b6:=ueE q r.r6
 have b0:=uk5 q r.r7
 have b1:=ume q cut
 have e2:=u3r q ri
 have b2:=uej q band.cc
 have b3:=udW q r.dn
 have f0:=ujr q hoff
 have c5:=ugu q r.ht
 have c0:=udy q r.un
 have e3:=ujs q r.ixn
 have d2:=ufd q r.ha
 have c1:=ueb q band.cap
 have d4:=ufe q r.sn
 have b4:=udX q b.p9
 have b5:=udY q b.p16
 have c2:=uhS q b.p13
 have f4:=ug5 q rfl
 have f5:=uqA q b.hz
 have d5:=udh q b.n0
 have d6:=ueh q b.n1
 have d7:=udt q b.n3
 have e4:=uCIq q prices
 have c6:=uAxJ q prices
 have e5:=uAxX q prices
 have c3:=uAf9 q prices
 have e6:=uAx7 q prices
 have d8:=uAyF q prices
 have d9:=uAyk q prices
 have c7:=uwu q fst
 constructor
 .by_contra! bad
  exact done65 (z:=q) (uAxJ q prices) (payR703957 q prices) (payR950015 q gate.ex78x15) (ue8 q r.r3) (uADr q r.r1) (uz4 q r.r5) (uen q r.r4) e2 (ueC q b.p14) d6 (LF5177 q prices) (guard77x9640 q gate.nqFour76) c7 (uAAn q geo.tr.2) (usA q geo.tr.2) (u2A q geo.tr.1) (uCFM q band) (BF8004 q geo.tr.2) (BF8020 q mv.roof.sh) (BF8022 q band) c1 (LF6258 q prices) c8 (atom11 q gate.crossFour73) b7 b8 b9 b6 b0 b1 (ugDOld77 q mv.tn bad) b2 b3 c5 c0 d2 d4 b4 b5 c2 d5 d7 e5 e6
 .by_contra! bad
  exact done66 (z:=q) (uiy q b.r0) (uiz q b.r3) c5 c6 (atom8 q gate.cross15) c8 e0 b7 c4 b9 b0 b1 (ugb q bad) e2 b2 b3 c0 e3 c1 b4 b5 c2 d6 d7 e4 e5
 .intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done67 (z:=q) (payR700626 q prices) (payR700627 q prices) (uiy q b.r0) (uiz q b.r3) (by change (-1)*q.dt<=0;dsimp only [q];linarith only [mv.tn]) (atom12 q gate.cross3) d7 e6 (atom43 q fit.area) (by change ((-108829)+(q.x1+((-1)*q.x27+(q.x4+q.x5))))<=0;dsimp only [q];linarith only [fit.gap]) (by change ((-32500)+(2*q.x1+((-3)*q.x27+(4*q.x4+4*q.x5))))<0;dsimp only [q];linarith only [fit.width]) (LF5177 q prices) (BF9015 q band) (BF9016 q band) eb76 c8 f8 e0 b7 e7 c9 d0 c4 b9 b6 b0 b1 b2 b3 f0 c0 e3 c1 b4 b5 c2 f4 f5 d6 e4 c6 c3 d8 d9 c7 (uhm q ⟨ht,bad⟩)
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
   have triple:=band.triple64x73 rfl
   have f7:=atom11 q gate.crossFour73
   have e1:=atom17 q failB
   have b7:=atom65 q triple
   have c9:=udr q b.p10
   have d0:=ug9 q b.p12
   have b8:=ud8 q r.r0
   have c4:=ueo q b.p11
   have b9:=ueR q b.p17
   have b6:=ueE q r.r6
   have b0:=uk5 q r.r7
   have b1:=ume q cut
   have d1:=uft q boost0
   have b2:=uej q band.cc
   have b3:=udW q r.dn
   have e8:=uiY q bound
   have e9:=uid q gm
   have d3:=ug3 q jn
   have c1:=ueb q band.cap
   have f2:=umJ q ln
   have b4:=udX q b.p9
   have b5:=udY q b.p16
   have c3:=uAf9 q prices
   have d8:=uAyF q prices
   have d9:=uAyk q prices
   have c7:=uwu q fst
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   exact done68 (z:=q) (payR1400011 q gate.nqFour76) (payR1603250 q prices) (udt q b.n3) (payR700626 q prices) (payR700627 q prices) (payR950008 q gate.ex78x8) (atom2 q bad3) (atom4 q bad2) (atom6 q bad6) (atom11 q gate.crossFour73) e1 b7 c9 d0 b8 c4 b9 b6 b0 b1 d1 b2 b3 e8 e9 d3 c1 f2 b4 b5 c3 d8 d9 c7
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have triple:=band.triple64x73 rfl
   have c8:=atom10 q gate.crossFour68
   have e1:=atom17 q failB
   have e0:=atom35 q fit.volume
   have f9:=atom43 q fit.area
   have b7:=atom65 q triple
   have b8:=ud8 q r.r0
   have b6:=ueE q r.r6
   have b0:=uk5 q r.r7
   have b1:=ume q cut
   have d1:=uft q boost0
   have b2:=uej q band.cc
   have b3:=udW q r.dn
   have c5:=ugu q r.ht
   have c0:=udy q r.un
   have f1:=uiE q gn
   have d2:=ufd q r.ha
   have d3:=ug3 q jn
   have f3:=uge q lm
   have d4:=ufe q r.sn
   have b4:=udX q b.p9
   have b5:=udY q b.p16
   have c2:=uhS q b.p13
   have d5:=udh q b.n0
   have f6:=give92 q prices
   have c6:=uAxJ q prices
   have c3:=uAf9 q prices
   by_contra! bad
   exact done69 (z:=q) (payR950015 q gate.ex78x15) c8 e1 e0 f9 b7 b8 b6 b0 b1 (ugM q bad) d1 b2 b3 c5 c0 f1 d2 d3 f3 d4 b4 b5 c2 d5 f6 c6 c3
theorem uDfV {x:ℕ->ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .f 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have _s:=by simpa only [q,shift76] using prices
 have _s0:=by simpa only [q,shift76] using spprices
 have _g:=atom12 q gate.cross3
 have _g0:=atom18 q gate.short63
 have _g1:=atom11 q gate.crossFour73
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have tFee:=tight rfl
 norm_num at tFee
 have fine512:=band.fine512 (by decide)
 have e1:=atom11 q gate.crossFour73
 have d3:=atom13 q gate.crossEven73
 have d9:=atom19 q gate.short41b
 have d6:=atom20 q gate.wr72
 have c2:=atom30 q fine512
 have c0:=udf q b.p15
 have c1:=udr q b.p10
 have b0:=ueo q b.p11
 have c4:=ueR q b.p17
 have d1:=uiy q b.r0
 have d7:=uiz q b.r3
 have b1:=um4 q cut
 have b2:=unM q mn
 have b3:=uAR1 q tFee
 have b4:=udW q (le_refl 0)
 have b7:=ui6 q ht
 have b5:=udy q (le_refl 0)
 have e0:=ueb q band.cap
 have b6:=udX q b.p9
 have d2:=udY q b.p16
 have c5:=ud3 q b.p8
 have d8:=uhS q b.p13
 have b9:=ueC q b.p14
 have b8:=udh q b.n0
 have d4:=ueh q b.n1
 have c7:=udt q b.n3
 have c8:=uAfm q _s
 have c6:=uAfo q _s
 have c9:=uCLe q _s
 have d0:=uAgQ q _s
 have d5:=uAgT q _s
 have c3:=uAyx q _s
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB2G (z:=q) c4 (uiN q b.p16) (usA q geo.tr.2) (u2A q geo.tr.1) (uCFt q band) d9 c0 c1 b0 b1 b2 b3 (ugS q bad) b4 b7 b5 b6 (ubz q pos) c5 b9 c7 c6 d5 c3
  .exact uB2H (z:=q) (uf5 q (le_refl 0)) (ueI q band.xx) (LF6202 q (by simpa only [q,mul_zero,add_zero] using prices)) (uCFb q band) (uCFt q band) (BF8033 q band) d9 c0 c1 b0 c4 b1 b2 b3 (ugS q bad) b4 b7 b5 b6 c5 b9 c7 c6 d5 c3
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB2I (z:=q) _g0 d4 d0 (BF9010 q band) d6 c2 c0 c1 b0 b1 b2 b3 (uf9 q bad) b4 b7 b5 b6 (ubz q pos) c5 b9 b8 c8 c3
  .exact uB2J (z:=q) _g0 d4 d0 (BF9010 q band) d6 c2 c0 c1 b0 c4 b1 b2 b3 (uf9 q bad) b4 b7 b5 b6 c5 b9 b8 c8 c3
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB2K (z:=q) d3 c2 (atom34 q bad) c0 c1 b0 b1 b2 b3 b4 b7 b5 b6 (ubz q pos) c5 b9 b8 c7 c6 c9
  .exact uB2L (z:=q) d3 c2 (atom34 q bad) c0 c1 b0 c4 d1 b1 b2 b3 b4 b7 b5 b6 d2 b9 b8 c7 c6 c9
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB2M (z:=q) d0 (uCFb q band) d6 c2 c0 c1 b0 b1 b2 b3 (ugA q bad) b4 b7 b5 b6 (ubz q pos) c5 b9 c6 d5 c3
  .exact uB2N (z:=q) (payR1400000 q gate.short41b) (payR2000790 q _s) (udh q b.n0) (udt q b.n3) (payR950015 q gate.ex78x15) (atom9 q gate.crossPlus73) (uqA q b.hz) d0 (uCFb q band) d6 c2 c0 c1 b0 c4 b1 b2 b3 (ugA q bad) b4 b7 b5 b6 c5 b9 c6 d5 c3
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB2O (z:=q) _g d4 d0 (uCFb q band) _g1 d3 c2 c0 c1 b0 b1 b2 b3 (ugL q bad) b4 b7 b5 b6 (ubz q pos) c5 b9 b8 c8 c3
  .exact uB2P (z:=q) _g (uej q band.cc) d4 d0 (LF6168 q _s) (uCFb q band) _g1 d3 c2 c0 c1 b0 c4 b1 b2 b3 (ugL q bad) b4 b7 b5 b6 c5 b9 b8 c8 c3
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB2Q (z:=q) _g c3 (uCFb q band) d3 c2 c0 c1 b0 b1 b2 b3 (ugK q bad) b4 b7 b5 b6 (ubz q pos) c5 b9 b8 c7 c6 c9
  .exact uB2R (z:=q) _g (uej q band.cc) c3 (uCFb q band) d3 c2 c0 c1 b0 c4 d1 b1 b2 b3 (ugK q bad) b4 b7 b5 b6 d2 b9 b8 c7 c6 c9
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB2S (z:=q) d3 c2 c0 c1 b0 b1 b2 b3 (ugJ q bad) b4 b7 b5 b6 (ubz q pos) c5 b9 b8 c7 c6 c9
  .exact uB2T (z:=q) (payR950001 q gate.ex78x1) _g d3 c2 c0 c1 b0 c4 d1 b1 b2 b3 (ugJ q bad) b4 b7 b5 b6 d2 b9 b8 c7 c6 c9
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB2U (z:=q) (LF6202 q _s) (by change (-1)*q.dt<=0;norm_num[q]) (BF9010 q band) d6 c2 c0 c1 b0 b1 b2 b3 (ugC q bad) b4 b7 b5 b6 (ubz q pos) c5 b9 b8 c6 c3
  .exact uB2V (z:=q) (by change (-1)*q.dt<=0;norm_num[q]) (LF6202 q _s) (BF9010 q band) d6 c2 c0 c1 b0 c4 b1 b2 b3 (ugC q bad) b4 b7 b5 b6 c5 b9 b8 c6 c3
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uB2W (z:=q) d3 c2 b0 c4 d1 b1 b2 b3 (ugE q bad) b4 b7 b5 b6 (ubz q pos) d2 b8 c6 c9 d0 d5
  .exact uB2X (z:=q) d3 c2 b0 d1 d7 b1 b2 b3 (ugE q bad) b4 b7 b5 e0 b6 d2 d8 b8 c7 c9 d0 d5
 .by_contra! bad
  rcases _pn with pos|neg
  .exact uBtP (z:=q) d9 c2 b0 c4 d1 b1 b2 b3 (ugB q bad) b4 b5 b6 (ubz q pos) d2 b8 c7 c8 c6 d0
  .exact uBtQ (z:=q) d9 c2 b0 c4 d1 d7 b1 b2 b3 (ugB q bad) b4 b5 b6 d2 d8 b8 c7 c8 c6 d0
 .by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases _pn with pos|neg
  .exact uB2Y (z:=q) _g0 (atom4822 q badx23) (atom4824 q bad75) (LF6169 q (by simpa only [q,mul_zero,add_zero] using prices)) (usA q geo.tr.2) (ug9 q b.p12) (by change ((-1)*q.x13+(q.x15+2*q.x16))<=0;dsimp only [q];linarith only [b.p13]) (by change (q.x11+((-2)*q.x14+((-2)*q.x15+((-2)*q.x16+((-1)*q.x17+q.x18)))))<=0;dsimp only [q];linarith only [b.p16]) c4 (BF9002 q geo.tr.1) (ulDWide q b.n3 badx23) c2 c3 (LF5178 q _s0) d6 c0 c1 b0 b1 b2 b3 (uhRWide q b.n3 badx6) b4 b7 b5 b6 (ubz q pos) c5 b9 b8 d4 c8
  .exact uB2Z (z:=q) _g0 (atom4822 q badx23) (atom4824 q bad75) (by change (-1)*q.dt<=0;norm_num[q]) (LF6168 q _s) (LF6169 q _s) (BF9010 q band) (ulDWide q b.n3 badx23) c2 c3 (LF5178 q _s0) d6 c0 c1 b0 c4 b1 b2 b3 (uhRWide q b.n3 badx6) b4 b7 b5 b6 c5 b9 b8 d4 c8
 .by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases _pn with pos|neg
  .exact uB2a (z:=q) d3 c2 b0 c4 d1 b1 b2 b3 (ugj q badL) b4 b7 b5 e0 b6 (ubz q pos) d2 b8 c8 c9 c3
  .exact uB2b (z:=q) d3 c2 b0 d1 d7 b1 b2 b3 (ugj q badL) b4 b7 b5 b6 d2 d8 b9 b8 c7 c8 c9 c3
theorem uCYF {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .f 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have _pn:=le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14)
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have tFee:=tight rfl
 norm_num at tFee
 have fine512:=band.fine512 (by decide)
 have hoff:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have e0:=atom10 q gate.crossFour68
 have e3:=atom19 q gate.short41b
 have e1:=atom30 q fine512
 have f2:=urv q r.r2
 have b0:=udf q b.p15
 have c6:=ue8 q r.r3
 have c3:=udr q b.p10
 have f3:=ug9 q b.p12
 have c4:=ud8 q r.r0
 have c7:=uen q r.r4
 have c8:=ueo q b.p11
 have c9:=ueR q b.p17
 have d0:=ueE q r.r6
 have b1:=um4 q cut
 have b5:=unM q mn
 have b2:=uAR1 q tFee
 have b7:=udW q r.dn
 have e6:=ujr q hoff
 have e2:=uf5 q r.tn
 have d1:=ugu q r.ht
 have b8:=udy q r.un
 have d2:=ufd q r.ha
 have f4:=ueb q band.cap
 have d4:=ufe q r.sn
 have b3:=udX q b.p9
 have d5:=udY q b.p16
 have f5:=uiN q b.p16
 have c5:=ud3 q b.p8
 have f6:=ujf q b.p13
 have b4:=ueC q b.p14
 have e9:=ug5 q rfl
 have b6:=udh q b.n0
 have d6:=ueh q b.n1
 have b9:=udt q b.n3
 have d7:=uAfm q prices
 have d8:=uAfo q prices
 have d9:=uAxe q prices
 have c0:=uAgH q prices
 have c1:=uAgQ q prices
 have c2:=uAgT q prices
 have f7:=uml q geo.tr.1
 constructor
 .by_contra! bad
  rcases _pn with pos|neg
  .exact done70 (z:=q) (payR1400022 q gate.shortK9) (payR950014 q gate.ex78x14) (BF9010 q band) e0 e3 e1 b0 c6 c7 b1 b5 b2 (ugDOld77 q mv.tn bad) d1 b8 d2 d4 b3 (ubz q pos) b4 b6 b9 c1 c2
  .exact done71 (z:=q) (payR1400022 q gate.shortK9) (payR950014 q gate.ex78x14) (LF6202 q prices) (BF9010 q band) e0 e3 e1 b0 c6 c4 c7 d0 b1 b5 b2 (ugDOld77 q mv.tn bad) d1 b8 d2 d4 b3 d5 b4 b6 b9 c1 c2
 .by_contra! bad
  exact done72 (z:=q) e3 e1 b0 c3 c8 c9 b1 b2 (ugb q bad) b7 e2 b8 f4 b3 c5 b4 b9 c1 c2
 .intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases _pn with pos|neg
  .exact done73 (z:=q) (LF6065 q prices) e1 f2 b0 c3 f3 c8 c9 b1 b5 b2 b7 e6 e2 b8 b3 (ubz q pos) f5 c5 f6 b4 e9 b6 d6 b9 d7 d8 d9 c0 c1 c2 f7 (uhm q ⟨ht,bad⟩)
  .exact done74 (z:=q) (uAyx q prices) (LF6065 q prices) (by change ((-1)*q.x15+((-4)*q.x18+(6*q.x19+4*q.xr)))<=0;dsimp only [q];linarith only [band.xx]) (LF5274 q prices) (LF5275 q prices) e1 b0 c3 c8 c9 b1 b5 b2 b7 e6 e2 b8 b3 c5 b4 e9 b6 d6 b9 d7 d8 d9 c0 c1 c2 (uhm q ⟨ht,bad⟩)
 .intro j l g jn jt jo ln lm gn gm failB
  constructor
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have tFee:=tight rfl
   norm_num at tFee
   have f1:=atom17 q failB
   have b0:=udf q b.p15
   have c6:=ue8 q r.r3
   have c4:=ud8 q r.r0
   have c7:=uen q r.r4
   have d0:=ueE q r.r6
   have b1:=um4 q cut
   have b5:=unM q mn
   have b2:=uAR1 q tFee
   have e4:=uft q boost0
   have b7:=udW q r.dn
   have e5:=uiY q bound
   have e7:=uiE q gn
   have d2:=ufd q r.ha
   have d3:=ug3 q jn
   have e8:=uge q lm
   have d4:=ufe q r.sn
   have b3:=udX q b.p9
   have d5:=udY q b.p16
   have b4:=ueC q b.p14
   have b6:=udh q b.n0
   have d6:=ueh q b.n1
   have d7:=uAfm q prices
   have d9:=uAxe q prices
   have c0:=uAgH q prices
   have c1:=uAgQ q prices
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact done75 (z:=q) (payR1903040 q prices) (LF6202 q prices) (LF6065 q prices) (udr q b.p10) (udt q b.n3) (atom6 q bad6) (atom7 q bad7) (by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]) (by change ((-1)*q.db+q.g)<=0;dsimp only [q];linarith only [gm]) (LF5274 q prices) (LF5275 q prices) (atom30 q fine512) (atom2 q bad3) (by change ((-1)*q.x15+((-4)*q.x18+(6*q.x19+4*q.xr)))<=0;dsimp only [q];linarith only [band.xx]) (LF5276 q prices) (BF8033 q band) (atom3 q bad4) f1 b0 c6 c7 b1 b5 b2 e4 b7 e5 e7 d2 d3 e8 d4 b3 (ubz q pos) b4 b6 d6 d7 d9 c0 c1
   .exact done76 (z:=q) (payR1903040 q prices) (LF6202 q prices) (LF6065 q prices) (udr q b.p10) (udt q b.n3) (atom6 q bad6) (atom7 q bad7) (by change (-1)*q.l<=0;dsimp only [q];linarith only [ln]) (by change ((-1)*q.db+q.g)<=0;dsimp only [q];linarith only [gm]) (LF5274 q prices) (LF5275 q prices) (atom30 q fine512) (ud3 q b.p8) (atom2 q bad3) (by change ((-1)*q.x15+((-4)*q.x18+(6*q.x19+4*q.xr)))<=0;dsimp only [q];linarith only [band.xx]) (LF5276 q prices) (BF8033 q band) (atom3 q bad4) f1 b0 c6 c4 c7 d0 b1 b5 b2 e4 b7 e5 e7 d2 d3 e8 d4 b3 d5 b4 b6 d6 d7 d9 c0 c1
  .let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have tFee:=tight rfl
   norm_num at tFee
   have e0:=atom10 q gate.crossFour68
   have b0:=udf q b.p15
   have c3:=udr q b.p10
   have c4:=ud8 q r.r0
   have c8:=ueo q b.p11
   have c9:=ueR q b.p17
   have d0:=ueE q r.r6
   have b1:=um4 q cut
   have b5:=unM q mn
   have b2:=uAR1 q tFee
   have b7:=udW q r.dn
   have d1:=ugu q r.ht
   have b8:=udy q r.un
   have d3:=ug3 q jn
   have b3:=udX q b.p9
   have d5:=udY q b.p16
   have c5:=ud3 q b.p8
   have b4:=ueC q b.p14
   have b6:=udh q b.n0
   have b9:=udt q b.n3
   have d8:=uAfo q prices
   have c0:=uAgH q prices
   have c2:=uAgT q prices
   have f0:=uAyx q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   .exact done77 (z:=q) (payR950015 q gate.ex78x15) e0 b0 c3 c4 c8 b1 b5 b2 (ugM q bad) b7 d1 b8 d3 b3 (ubz q pos) c5 b4 b6 b9 d8 c0 c2 f0
   .exact done78 (z:=q) (payR950015 q gate.ex78x15) e0 b0 c3 c4 c9 d0 b1 b5 b2 (ugM q bad) b7 d1 b8 d3 b3 d5 c5 b4 b6 b9 d8 c0 c2 f0
end ProximityPrize.SubmissionBinaryLower.ucl
