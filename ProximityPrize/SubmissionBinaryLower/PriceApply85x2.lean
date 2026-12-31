import ProximityPrize.SubmissionBinaryLower.PriceLift85y3
import ProximityPrize.SubmissionBinaryLower.PriceLift85y2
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
private theorem w0 {x t a i:ℚ} (h:0<=x) (g:1640000<144*x+187*t+90*a+183*i):1640000<147*x+187*t+90*a+183*i:=by linarith
set_option maxHeartbeats 90000000
private theorem h5 (q:Site74) (h:q.x1+3*(q.x4+q.x5)<=348200):F5003 q:=by
 change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0
 linarith only[h]
private theorem h6 (q:Site74) (h:q.x4+q.x5<=20272):F5043 q:=by
 change ((-20272)+(q.x4+q.x5))<=0
 linarith only[h]
private theorem h7 (q:Site74) (h:2*q.x1+4*(q.x4+q.x5)<3*q.x27+32500):F5237 q:=by
 change ((-32500)+(2*q.x1+((-3)*q.x27+(4*q.x4+4*q.x5))))<0
 linarith only[h]
private theorem y0 (d:Line53) (g:ℤ):d.total g 0 0=d.total g 0 (2*0+0):=by norm_num
theorem uDfR {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:upy x) (le:uo1 x)
 (aux:T60.uAYk 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) z (x 15) (x 16) (x 17) (x 19))
 (w:upH .even 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
 obtain⟨joint,cr,band,⟨flat,bill⟩,prices⟩:=aux.2.1 (by decide)
 let xr:ℚ:=0
 let sr:ℚ:=0
 have fee:Fee53 .even ((x 18-x 19)/2) (x 15-2*x 19) 0 sr:=rfl
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have H5:F9045 q:=by cases flat with | false=>right;have e:=bill ⟨0,0,0,50000000,0,0,0,0,-50000000,50000000,50000000,-100000000⟩ (by exact⟨by intro h;first | contradiction | decide,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (1048578+((-4)*q.x15+((-2)*q.x16+((-3)*q.x17+(2*q.x18+(q.x19+((-2)*q.x27+((-4)*q.x4+((-4)*q.x5+2*q.x8)))))))))<=0;dsimp only [q];linarith only [e] | true=>left;have e:=bill ⟨-100000000,0,25000000,25000000,0,-25000000,25000000,0,0,0,-50000000,0⟩ (by exact⟨by intro h;first | contradiction | decide,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (1048576+((-2)*q.cr+((-1)*q.x10+((-2)*q.x14+((-2)*q.x15+((-2)*q.x17+(q.x18+(q.x19+(4*q.x27+(-8)*q.x4)))))))))<=0;dsimp only [q];linarith only [e]
 have F0:F186616 q:=by
  have e:=bill ⟨-75000000,-175000000,50000000,37500000,-62500000,-50000000,12500000,100000000,0,0,0,0⟩ ⟨by intro h;decide,⟨rfl,rfl⟩⟩
  norm_num [T60.EvenLine74.total] at e
  change (4194304+((-2)*q.cr+((-16)*q.joint+((-4)*q.x10+((-8)*q.x14+(4*q.x15+((-6)*q.x17+(4*q.x18+((-18)*q.x19+((-16)*q.x4+((-4)*q.x5+28*q.x6)))))))))))<=0
  dsimp only [q]
  linarith only [e]
 have ht:(0:ℚ)=0:=rfl
 have p4:x 11+4<=x 1+x 13\/x 11+2<=2*x 12+2*x 13:=by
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
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a12:=atom12 q gate.cross3
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a29:=atom29 q fine256
 have z7:=udf q b.p15
 have z4:=udr q b.p10
 have w1:=ug9 q b.p12
 have y6:=ueo q b.p11
 have Q8:=uwd q b.r2
 have y5:=ueR q b.p17
 have z6:=uiy q b.r0
 have w9:=uoP q b.r1
 have z9:=uiz q b.r3
 have j0:=um2 q cut
 have H6:=upi q mn
 have M4:=u1h q b.cor
 have Q9:=uAZo q le
 have H9:=u3r q ri
 have y9:=uej q band.cc
 have y1:=udW q (le_refl 0)
 have z3:=ui6 q ht
 have y2:=udy q (le_refl 0)
 have z8:=ueb q band.cap
 have y3:=udX q b.p9
 have y7:=udY q b.p16
 have z1:=uhS q b.p13
 have y8:=ueC q b.p14
 have w8:=uuE q rfl
 have j3:=ug5 q rfl
 have J5:=uqA q b.hz
 have y4:=udh q b.n0
 have z5:=ueh q b.n1
 have z2:=udt q b.n3
 have H4:=give31 q (by simpa only [q,y0] using prices)
 have C6:=uCJB q (by simpa only [q,y0] using prices) rfl (by norm_num [q])
 have C7:=uCJi q (by simpa only [q,y0] using prices) rfl
 have G7:=uCJk q (by simpa only [q,y0] using prices) rfl
 have L8:=uAxw q (by simpa only [q,y0] using prices)
 have h3:=uAyB q (by simpa only [q,y0] using prices)
 have L3:=uCLt q (by simpa only [q,y0] using prices)
 have X9:=uCL8 q (by simpa only [q,y0] using prices)
 have j7:=uwv q p4
 have L4:=u4T q geo.tr.1
 have J1:=uyj q geo.tr.1
 constructor
 ·by_contra! bad
  exact uB1b (z:=q) a10 a19 a29 y6 y5 z6 z9 j0 (ugS q bad) y9 y1 z3 y2 y3 y7 z1 y4 z2 H4 h3
 ·by_contra! bad
  exact uB1c (z:=q) (atom18 q gate.short63) (payR3023590000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) (guard77x9642 q gate.cross22) H6 a29 h3 (LF6209 q (by simpa only [q,y0] using prices)) (LF6210 q (by simpa only [q,y0] using prices)) z4 z8 (LF6211 q (by simpa only [q,y0] using prices)) w1 H4 (LF6212 q (by simpa only [q,y0] using prices)) (LF6213 q (by simpa only [q,y0] using prices)) y8 z9 j7 (BF9003 q geo.tr.2) (BF9032 q band) (BF9033 q band) a9 a20 y6 Q8 y5 z6 j0 (uf9 q bad) M4 y9 y1 z3 y2 y3 y7 z1 j3 y4 z5 G7
 ·by_contra! bad
  exact uB1d (z:=q) z7 w1 z9 H6 z8 y3 (uiN q b.p16) (ud3 q b.p8) (ujf q b.p13) (by have e:=bill ⟨-100000000,-175000000,50000000,37500000,-87500000,-50000000,12500000,175000000,0,0,0,37500000⟩ (by exact⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.EvenLine74.total] at e;change (4194304+((-2)*q.cr+((-28)*q.joint+((-4)*q.x10+((-8)*q.x14+(8*q.x15+((-6)*q.x17+(4*q.x18+((-26)*q.x19+(3*q.x27+((-16)*q.x4+(28*q.x6+(-3)*q.x8))))))))))))<=0;dsimp only [q];linarith only [e]) (by have e:=bill ⟨-18625000,-149750000,46531250,34218750,-34812500,-46062500,11406250,11218750,0,0,0,-7406250⟩ (by exact⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.EvenLine74.total] at e;change (1545601024+((-730)*q.cr+((-718)*q.joint+((-1489)*q.x10+((-2948)*q.x14+(38*q.x15+((-2190)*q.x17+(1474*q.x18+((-3740)*q.x19+((-237)*q.x27+((-6400)*q.x4+((-5208)*q.x5+(9584*q.x6+237*q.x8)))))))))))))<=0;dsimp only [q];linarith only [e]) (by have e:=bill ⟨-54400000,-161600000,46800000,34000000,-34800000,-46000000,11600000,62800000,0,0,0,-7200000⟩ (by exact⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.EvenLine74.total] at e;change (120586240+((-58)*q.cr+((-314)*q.joint+((-117)*q.x10+((-230)*q.x14+(4*q.x15+((-170)*q.x17+(115*q.x18+((-293)*q.x19+((-18)*q.x27+((-500)*q.x4+((-228)*q.x5+(808*q.x6+18*q.x8)))))))))))))<=0;dsimp only [q];linarith only [e]) (by have e:=bill ⟨-25120000,-91480000,46680000,34040000,-34940000,-46080000,600000000,33560000,0,0,0,-7220000⟩ (by exact⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.EvenLine74.total] at e;change (2415919104+((-60000)*q.cr+((-3356)*q.joint+((-2334)*q.x10+((-4608)*q.x14+(90*q.x15+((-3404)*q.x17+(2304*q.x18+((-5888)*q.x19+((-361)*q.x27+((-10000)*q.x4+((-7488)*q.x5+(9148*q.x6+361*q.x8)))))))))))))<=0;dsimp only [q];linarith only [e]) j7 L4 (BF9062 q band) (by cases flat with | false=>right;exact(by have e:=bill ⟨-46875000,-52500000,625000,50000000,-625000,0,600000000,47500000,-50000000,50000000,50000000,-99375000⟩ (by exact⟨by intro h;decide,rfl,rfl,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (83886240+((-1920)*q.cr+((-152)*q.joint+((-1)*q.x10+((-318)*q.x15+((-160)*q.x16+((-240)*q.x17+(160*q.x18+(76*q.x19+((-159)*q.x27+((-320)*q.x4+((-170)*q.x5+(168*q.x6+159*q.x8)))))))))))))<=0;dsimp only [q];linarith only [e]) | true=>left;exact(by have e:=bill ⟨-100000000,0,25000000,25000000,0,-25000000,25000000,0,0,0,-50000000,0⟩ (by exact⟨(by intro h;cases h),rfl⟩);norm_num [T60.EvenLine74.total] at e;change (1048576+((-2)*q.cr+((-1)*q.x10+((-2)*q.x14+((-2)*q.x15+((-2)*q.x17+(1*q.x18+(1*q.x19+(4*q.x27+(-8)*q.x4)))))))))<=0;dsimp only [q];linarith only [e])) z4 h3 (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF18176 q gate.crossEven75x77) y8 (LF6015 q (by simpa only [q,y0] using prices)) (LF6211 q (by simpa only [q,y0] using prices)) (atom11130 q gate.crossEven73x77) (LF6016 q (by simpa only [q,y0] using prices)) y4 H4 (LF5052 q (by simpa only [q,y0] using prices)) (LF5051 q (by simpa only [q,y0] using prices)) (uf5 q le_rfl) a12 (LF5047 q (by simpa only [q,y0] using prices)) (BF8040 q band) a13 a29 (atom34 q bad) y6 Q8 y5 z6 w9 j0 H9 y9 y1 z3 y2 y7 z1 z5 z2 L8 L3
 ·by_contra! bad
  exact uB1e (z:=q) (payR3023590000 q (by simpa only [q,y0] using prices)) a29 (uf5 q (le_refl 0)) y8 (by have e:=bill ⟨-100000000,-175000000,50000000,37500000,-87500000,-50000000,12500000,175000000,0,0,0,37500000⟩ (by exact⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.EvenLine74.total] at e;change (4194304+((-2)*q.cr+((-28)*q.joint+((-4)*q.x10+((-8)*q.x14+(8*q.x15+((-6)*q.x17+(4*q.x18+((-26)*q.x19+(3*q.x27+((-16)*q.x4+(28*q.x6+(-3)*q.x8))))))))))))<=0;dsimp only [q];linarith only [e]) (by have e:=bill ⟨-54400000,-161600000,46800000,34000000,-34800000,-46000000,11600000,62800000,0,0,0,-7200000⟩ (by exact⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.EvenLine74.total] at e;change (120586240+((-58)*q.cr+((-314)*q.joint+((-117)*q.x10+((-230)*q.x14+(4*q.x15+((-170)*q.x17+(115*q.x18+((-293)*q.x19+((-18)*q.x27+((-500)*q.x4+((-228)*q.x5+(808*q.x6+18*q.x8)))))))))))))<=0;dsimp only [q];linarith only [e]) (uAFG q band) a11 (LF6210 q (by simpa only [q,y0] using prices)) (LF6211 q (by simpa only [q,y0] using prices)) a9 a20 y6 y5 z6 z9 j0 (ugA q bad) y9 y1 z3 y2 z8 y3 y7 z1 j3 y4 H4 G7 X9
 ·by_contra! bad
  have M1:F488615 q:=by
   have e:=bill ⟨-25000000,-175000000,50000000,37500000,-12500000,-50000000,12500000,0,0,0,0,0⟩ ⟨by intro;decide,by exact⟨rfl,rfl⟩⟩
   dsimp only [F488615,RationalRows.holds,coords,R488615,RationalRows.qval,RationalRows.coord,q]
   norm_num [T60.EvenLine74.total] at e
   linear_combination (1/12500000:ℚ)*e
  exact uB1f (z:=q) (payR3023590000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) a9 (uf5 q (le_refl 0)) (LF6209 q (by simpa only [q,y0] using prices)) (LF6210 q (by simpa only [q,y0] using prices)) (LF6211 q (by simpa only [q,y0] using prices)) (by have e:=bill ⟨-54400000,-161600000,46800000,34000000,-34800000,-46000000,11600000,62800000,0,0,0,-7200000⟩ (by exact⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.EvenLine74.total] at e;change (120586240+((-58)*q.cr+((-314)*q.joint+((-117)*q.x10+((-230)*q.x14+(4*q.x15+((-170)*q.x17+(115*q.x18+((-293)*q.x19+((-18)*q.x27+((-500)*q.x4+((-228)*q.x5+(808*q.x6+18*q.x8)))))))))))))<=0;dsimp only [q];linarith only [e]) (uAFG q band) (atom11130 q gate.crossEven73x77) (atom140972 q gate.crossRear9) M1 (guard77x9640 q gate.nqFour76) a29 z5 (LF6015 q (by simpa only [q,y0] using prices)) z8 y3 L3 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨rfl,rfl,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩⟩;norm_num [Line53.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (LF5052 q (by simpa only [q,y0] using prices)) (LF5050 q (by simpa only [q,y0] using prices)) (atom11 q gate.crossFour73) a12 a13 y6 y5 z6 w9 z9 j0 (ugL q bad) y9 y1 z3 y2 y7 z1 y8 w8 y4 C6
 ·by_contra! bad
  exact uB1g (z:=q) (payR3023590000 q (by simpa only [q,y0] using prices)) (ueb q band.cap) (udX q b.p9) Q8 H6 (atom140972 q gate.crossRear9) (BF9003 q geo.tr.2) z7 z4 w1 (ujf q b.p13) F0 H5 y8 (LF6209 q (by simpa only [q,y0] using prices)) (LF6210 q (by simpa only [q,y0] using prices)) (LF6211 q (by simpa only [q,y0] using prices)) (atom11130 q gate.crossEven73x77) a12 (LF6015 q (by simpa only [q,y0] using prices)) (LF6016 q (by simpa only [q,y0] using prices)) (LF6195 q (by simpa only [q,y0] using prices)) (LF6197 q (by simpa only [q,y0] using prices)) (LF6196 q (by simpa only [q,y0] using prices)) (BF9017 q gate.crossEven75) (LF5052 q (by simpa only [q,y0] using prices)) (LF5050 q (by simpa only [q,y0] using prices)) (uf5 q le_rfl) (LF5047 q (by simpa only [q,y0] using prices)) (BF8040 q band) a13 a29 y6 y5 z6 w9 z9 j0 (ugK q bad) y9 y1 z3 y2 y7 z1 y4 z5 z2 L8 L3
 ·by_contra! bad
  exact uB1h (z:=q) (udf q b.p15) (payR3023590000 q (by simpa only [q,y0] using prices)) (ud3 q b.p8) (atom6800001 q gate.new6800001) H5 (uiN q b.p16) (by have e:=bill ⟨-18625000,-149750000,46531250,34218750,-34812500,-46062500,11406250,11218750,0,0,0,-7406250⟩ (by exact⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.EvenLine74.total] at e;change (1545601024+((-730)*q.cr+((-718)*q.joint+((-1489)*q.x10+((-2948)*q.x14+(38*q.x15+((-2190)*q.x17+(1474*q.x18+((-3740)*q.x19+((-237)*q.x27+((-6400)*q.x4+((-5208)*q.x5+(9584*q.x6+237*q.x8)))))))))))))<=0;dsimp only [q];linarith only [e]) (by have e:=bill ⟨-54400000,-161600000,46800000,34000000,-34800000,-46000000,11600000,62800000,0,0,0,-7200000⟩ (by exact⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.EvenLine74.total] at e;change (120586240+((-58)*q.cr+((-314)*q.joint+((-117)*q.x10+((-230)*q.x14+(4*q.x15+((-170)*q.x17+(115*q.x18+((-293)*q.x19+((-18)*q.x27+((-500)*q.x4+((-228)*q.x5+(808*q.x6+18*q.x8)))))))))))))<=0;dsimp only [q];linarith only [e]) (by have e:=bill ⟨-25120000,-91480000,46680000,34040000,-34940000,-46080000,600000000,33560000,0,0,0,-7220000⟩ (by exact⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.EvenLine74.total] at e;change (2415919104+((-60000)*q.cr+((-3356)*q.joint+((-2334)*q.x10+((-4608)*q.x14+(90*q.x15+((-3404)*q.x17+(2304*q.x18+((-5888)*q.x19+((-361)*q.x27+((-10000)*q.x4+((-7488)*q.x5+(9148*q.x6+361*q.x8)))))))))))))<=0;dsimp only [q];linarith only [e]) L4 (BF9002 q geo.tr.1) (BF9066 q band) (BF18176 q gate.crossEven75x77) (shapeU791835 q band) z4 w1 (uf5 q (le_refl 0)) y3 (LF6211 q (by simpa only [q,y0] using prices)) (boost77x162035 q (by simpa only [q,mul_zero,add_zero] using prices)) (BF9032 q band) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9003 q geo.tr.2) H9 z5 (atom11130 q gate.crossEven73x77) H6 z8 y8 (LF5052 q (by simpa only [q,y0] using prices)) (uAya q (by simpa only [q,y0] using prices)) (LF6015 q (by simpa only [q,y0] using prices)) (LF6016 q (by simpa only [q,y0] using prices)) a12 a13 a29 y6 y5 z6 w9 z9 j0 (ugJ q bad) y9 y1 z3 y2 y7 z1 y4 z2 L8 L3
 ·by_contra! bad
  exact uB1i (z:=q) (payR3023590000 q (by simpa only [q,y0] using prices)) a11 a29 y8 (by have e:=bill ⟨-65000000,-167500000,48750000,35000000,-51250000,-47500000,11250000,65000000,0,0,0,-2500000⟩ (by exact⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.EvenLine74.total] at e;change (39845888+((-18)*q.cr+((-104)*q.joint+((-39)*q.x10+((-76)*q.x14+(26*q.x15+((-56)*q.x17+(38*q.x18+((-146)*q.x19+((-2)*q.x27+((-160)*q.x4+((-56)*q.x5+(268*q.x6+2*q.x8)))))))))))))<=0;dsimp only [q];linarith only [e]) (by have e:=bill ⟨-100000000,-175000000,50000000,37500000,-87500000,-50000000,12500000,175000000,0,0,0,37500000⟩ (by exact⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.EvenLine74.total] at e;change (4194304+((-2)*q.cr+((-28)*q.joint+((-4)*q.x10+((-8)*q.x14+(8*q.x15+((-6)*q.x17+(4*q.x18+((-26)*q.x19+(3*q.x27+((-16)*q.x4+(28*q.x6+(-3)*q.x8))))))))))))<=0;dsimp only [q];linarith only [e]) (by have e:=bill ⟨-54400000,-161600000,46800000,34000000,-34800000,-46000000,11600000,62800000,0,0,0,-7200000⟩ (by exact⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.EvenLine74.total] at e;change (120586240+((-58)*q.cr+((-314)*q.joint+((-117)*q.x10+((-230)*q.x14+(4*q.x15+((-170)*q.x17+(115*q.x18+((-293)*q.x19+((-18)*q.x27+((-500)*q.x4+((-228)*q.x5+(808*q.x6+18*q.x8)))))))))))))<=0;dsimp only [q];linarith only [e]) (uAFG q band) (LF5049 q (by simpa only [q,y0] using prices)) a9 a20 y6 y5 z6 z9 j0 (ugC q bad) y9 y1 z3 y2 z8 y3 y7 z1 j3 y4 H4 C7 G7
 ·by_contra! bad
  exact uB1j (z:=q) (atom11130 q gate.crossEven73x77) (payR3023590000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) (LF6016 q (by simpa only [q,y0] using prices)) (LF6211 q (by simpa only [q,y0] using prices)) a10 (LF5049 q (by simpa only [q,y0] using prices)) (LF5047 q (by simpa only [q,y0] using prices)) (LF5050 q (by simpa only [q,y0] using prices)) a12 a29 w1 y6 y5 z6 w9 j0 H6 (ugE q bad) y9 y1 z3 y2 y3 y7 z1 y8 w8 y4 z2 C6 L8 h3 J1
 ·by_contra! bad
  exact uBtL (z:=q) (atom11130 q gate.crossEven73x77) (atom29 q fine256) (LF6016 q (by simpa only [q,y0] using prices)) (LF6211 q (by simpa only [q,y0] using prices)) a10 a13 a19 w1 y6 y5 z6 w9 z9 j0 H6 (ugB q bad) Q9 y9 y1 z3 y2 y3 y7 z1 y8 J5 y4 z2 L8 h3 X9 j7 L4
 ·by_contra! bad
  have h4:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have J3:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have p3:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  exact uB1k (z:=q) (payR3023590000 q (by simpa only [q,y0] using prices)) (atom4823 q p3) (atom18 q gate.short63) (ud3 q b.p8) G7 (LF6211 q (by simpa only [q,y0] using prices)) z1 y9 (LF6210 q (by simpa only [q,y0] using prices)) j7 (BF9003 q geo.tr.2) (BF9062 q band) H4 (uf5 q le_rfl) (LF5051 q (by simpa only [q,y0] using prices)) (LF5046 q (by simpa only [q,y0] using prices)) a29 (LF5049 q (by simpa only [q,y0] using prices)) (BF8040 q band) a9 a20 z7 z4 y6 y5 z6 j0 H6 (uhRWide q b.n3 p3) y1 z3 y2 y3 y7 j3 y4 z5 C7 h3 X9
 ·by_contra! bad
  obtain⟨badL,badR⟩:=bad
  exact uB1l (z:=q) (uwd q b.r2) (payR3023590000 q (by simpa only [q,y0] using prices)) (LF6211 q (by simpa only [q,y0] using prices)) (uwv q p4) (atom140972 q gate.crossRear9) (split145014 q gate.cross145014) w1 y6 z6 w9 H6 (LF6210 q (by simpa only [q,y0] using prices)) (u2A q geo.tr.1) (LF6015 q (by simpa only [q,y0] using prices)) (LF6016 q (by simpa only [q,y0] using prices)) a12 j0 (uf5 q le_rfl) (LF5047 q (by simpa only [q,y0] using prices)) (LF5050 q (by simpa only [q,y0] using prices)) a13 a29 y5 z9 (umf q badR) (ugj q badL) y9 y1 z3 y2 y3 y7 z1 y8 y4 z5 z2 L8 L3
theorem uCYB {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have fst:2*(x 17+x 14)<=2*x 16+x 1-4\/4*(x 17+x 14)<=4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
  rcases mv.roof.fst with e|e
  ·left
   linear_combination e+mv.roof.low
  ·right
   linear_combination e+3*mv.roof.low
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have fine256:=band.fine256 (by decide)
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a19:=atom19 q gate.short41b
 have a21:=atom21 q fit.spread
 have a29:=atom29 q fine256
 have a35:=atom35 q fit.volume
 have a43:=atom43 q fit.area
 have z7:=udf q b.p15
 have z4:=udr q b.p10
 have w1:=ug9 q b.p12
 have w7:=ud8 q r.r0
 have H3:=uen q r.r4
 have y6:=ueo q b.p11
 have y5:=ueR q b.p17
 have w2:=ueE q r.r6
 have w6:=uk5 q r.r7
 have j0:=um2 q cut
 have H6:=upi q mn
 have H9:=u3r q ri
 have y9:=uej q band.cc
 have y1:=udW q r.dn
 have j9:=uf5 q r.tn
 have p1:=ugu q r.ht
 have y2:=udy q r.un
 have H1:=ujs q r.ixn
 have p5:=ufd q r.ha
 have z8:=ueb q band.cap
 have p6:=ufe q r.sn
 have y3:=udX q b.p9
 have y7:=udY q b.p16
 have G1:=ujf q b.p13
 have z1:=uhS q b.p13
 have y8:=ueC q b.p14
 have y4:=udh q b.n0
 have z5:=ueh q b.n1
 have z2:=udt q b.n3
 have K4:=uAxC q prices
 have K7:=uAxT q prices
 have L8:=uAxw q prices
 have X3:=uAya q prices
 have X5:=uAyd q prices
 have D9:=uAgn q prices
 have X8:=uAzA q prices
 have H2:=uwu q fst
 have N6:=uAAn q geo.tr.2
 have J1:=uyj q geo.tr.1
 have Q2:=uAe0 q band
 constructor
 ·by_contra! bad
  exact done50 (z:=q) (payR3016913000 q prices) (uAFG q band) (uz4 q r.r5) (ugD78a q mv.dn mv.tn (w0 mv.dn bad)) (BF9002 q geo.tr.1) (LF6209 q prices) (LF6210 q prices) (LF6211 q prices) (LF6212 q prices) (guard77x9640 q gate.nqFour76) (ugD77a q mv.dn mv.tn (w0 mv.dn bad)) (boost77x157542 q prices) (boost77x162035 q prices) (atom12 q gate.cross3) (LF6195 q prices) (LF6196 q prices) (LF6016 q prices) H6 (uADr q mv.roof.lphi) (LF6197 q prices) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) z2 L8 (LF5046 q prices) (LF5047 q prices) (LF5048 q prices) H9 (LF5049 q prices) a29 y3 z5 (LF5050 q prices) j9 (give31 q prices) (LF5051 q prices) (LF5052 q prices) Q2 a10 (atom11 q gate.crossFour73) a43 w7 H3 y5 w2 w6 j0 (ugDOld77 q mv.dn mv.tn (w0 mv.dn bad)) y9 y1 p1 y2 p5 z8 p6 y7 z1 y8 y4 X3
 ·by_contra! bad
  exact done51 (z:=q) j9 (boost77x162035 q prices) (uiy q b.r0) (uiz q b.r3) j0 a29 y9 y1 y2 z8 z5 L8 (atom8 q gate.cross15) (uCL8 q prices) (LF5052 q prices) (LF6015 q prices) a19 a43 y6 y5 w2 w6 H6 (ugb q bad) H9 H1 y3 y7 z1 z2
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done52 (z:=q) (boost77x162035 q prices) (atom19 q gate.short41b) (payR3016913000 q prices) (payR3017647000 q prices) (LF6016 q prices) (atom8 q gate.cross15) (LF5050 q prices) (LF6015 q prices) (LF6209 q prices) (guard77x9640 q gate.nqFour76) (uiy q b.r0) (uiz q b.r3) (LF5052 q prices) a9 a10 (atom11 q gate.crossFour73) a21 a29 a35 z7 z4 w1 y6 y5 w2 w6 j0 H6 H9 y9 y1 j9 y2 H1 y3 y7 G1 z1 y8 y4 z5 z2 K4 K7 L8 X5 D9 X8 H2 Q2 J1 N6 (utf q b.n0 ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have fst:2*(x 17+x 14)<=2*x 16+x 1-4\/4*(x 17+x 14)<=4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
    rcases mv.roof.fst with e|e
    ·left
     linear_combination e+mv.roof.low
    ·right
     linear_combination e+3*mv.roof.low
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine256:=band.fine256 (by decide)
   have a17:=atom17 q failB
   have a29:=atom29 q fine256
   have z7:=udf q b.p15
   have z4:=udr q b.p10
   have w1:=ug9 q b.p12
   have y6:=ueo q b.p11
   have y5:=ueR q b.p17
   have w2:=ueE q r.r6
   have w6:=uk5 q r.r7
   have j0:=um2 q cut
   have j6:=uft q boost0
   have y9:=uej q band.cc
   have y1:=udW q r.dn
   have J9:=uiY q bound
   have S6:=uid q gm
   have H1:=ujs q r.ixn
   have j2:=ug3 q jn
   have S7:=umJ q ln
   have y3:=udX q b.p9
   have y7:=udY q b.p16
   have y8:=ueC q b.p14
   have y4:=udh q b.n0
   have z5:=ueh q b.n1
   have K4:=uAxC q prices
   have K7:=uAxT q prices
   have X3:=uAya q prices
   have X5:=uAyd q prices
   have D9:=uAgn q prices
   have X8:=uAzA q prices
   have H2:=uwu q fst
   have J1:=uyj q geo.tr.1
   have Q2:=uAe0 q band
   by_contra! bad
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   exact done53 (z:=q) (payR3017647000 q prices) (boost77x157542 q prices) (atom180627 q failB) (boost77x162035 q prices) (ud8 q r.r0) (uhS q b.p13) (udt q b.n3) (atom4817 q failB) (LF6016 q prices) (LF6209 q prices) (LF6210 q prices) (LF6211 q prices) (uiy q b.r0) (LF5052 q prices) (uiz q b.r3) (atom3 q bad4) (atom6 q bad6) a17 a29 z7 z4 w1 y6 y5 w2 w6 j0 j6 y9 y1 J9 S6 H1 j2 S7 y3 y7 y8 y4 z5 K4 K7 X3 X5 D9 X8 H2 Q2 J1
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a10:=atom10 q gate.crossFour68
   have a17:=atom17 q failB
   have a35:=atom35 q fit.volume
   have a43:=atom43 q fit.area
   have w7:=ud8 q r.r0
   have w2:=ueE q r.r6
   have w6:=uk5 q r.r7
   have j0:=um2 q cut
   have j6:=uft q boost0
   have y9:=uej q band.cc
   have y1:=udW q r.dn
   have p1:=ugu q r.ht
   have y2:=udy q r.un
   have L6:=uiE q gn
   have p5:=ufd q r.ha
   have j2:=ug3 q jn
   have L7:=uge q lm
   have p6:=ufe q r.sn
   have y7:=udY q b.p16
   have z1:=uhS q b.p13
   have y8:=ueC q b.p14
   have y4:=udh q b.n0
   have z2:=udt q b.n3
   have N1:=uCKy q prices
   have h3:=uAyB q prices
   have D9:=uAgn q prices
   by_contra! bad
   exact done54 (z:=q) (payR3023590000 q prices) (give31 q prices) (atom792416 q failB) (guard77x9640 q gate.nqFour76) (uqA q b.hz) (atom4817 q failB) (LF6016 q prices) (atom12 q gate.cross3) (uwd q b.r2) (atom29 q fine256) (uf5 q r.tn) (ueb q band.cap) (uAyd q prices) (h6 q fit.low) (h5 q fit.range) a10 a17 a35 a43 w7 w2 w6 j0 (ugM q bad) j6 y9 y1 p1 y2 L6 p5 j2 L7 p6 y7 z1 y8 y4 z2 N1 h3 D9
theorem uDfS {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:upy x) (le:uo1 x)
 (aux:T60.uAYk 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) z (x 15) (x 16) (x 17) (x 19))
 (w:upH .even 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
 have C2:=T60.uDeG b gate geo.degrees aux
 obtain⟨joint,cr,band,⟨flat,bill⟩,cut629,prices⟩:=aux.1 rfl
 let xr:ℚ:=0
 let sr:ℚ:=0
 have fee:Fee53 .even ((x 18-x 19)/2) (x 15-2*x 19) 0 sr:=rfl
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have H5:F9052 q:=by cases flat with | false=>left;exact⟨(by have e:=bill ⟨-69018393,-44923180,12344199,10117405,-20912516,-8568324,6701436,20912519,-8519910,8519916,8519918,-10068987⟩ (by unfold T60.EvenLine74.eligible;rw[if_neg (by decide)];refine⟨by decide,?_⟩;right;right;right;right;right;right;left;rfl);norm_num [T60.EvenLine74.total] at e;change (17918329094620+((-13402872)*q.cr+((-41825038)*q.joint+((-12344199)*q.x10+((-17136648)*q.x14+(4550390*q.x15+((-17039836)*q.x16+((-28754728)*q.x17+(25608152*q.x18+((-80503488)*q.x19+((-10068987)*q.x27+((-200000000)*q.x4+((-61963214)*q.x5+(89846360*q.x6+10068987*q.x8))))))))))))))<=0;dsimp only [q];linarith only [e]),⟨(by have e:=bill ⟨0,0,0,0,0,0,0,0,0,100000000,0,0⟩ (by unfold T60.EvenLine74.eligible;rw[if_neg (by decide)];refine⟨by decide,?_⟩;right;right;right;right;right;right;right;right;left;rfl);norm_num [T60.EvenLine74.total] at e;change ((-1)*q.x15+((-1)*q.x4+(-1)*q.x5))<=0;dsimp only [q];linarith only [e]),(by have e:=bill ⟨-88854999,-25572708,7840745,5078427,-12579181,-4738443,5035925,19793090,-5439642,5439648,5439650,-5779622⟩ (by unfold T60.EvenLine74.eligible;rw[if_neg (by decide)];refine⟨by decide,?_⟩;right;right;right;right;right;right;right;left;rfl);norm_num [T60.EvenLine74.total] at e;change (10672506536260+((-10071850)*q.cr+((-39586180)*q.joint+((-7840745)*q.x10+((-9476886)*q.x14+(4122212*q.x15+((-10879300)*q.x16+((-15596504)*q.x17+(15617735*q.x18+((-50337955)*q.x19+((-5779622)*q.x27+((-200000000)*q.x4+((-22290002)*q.x5+(51145416*q.x6+5779622*q.x8))))))))))))))<=0;dsimp only [q];linarith only [e])⟩⟩ | true=>right;exact(by have e:=bill ⟨-96000000,0,22000000,26000000,0,-26000000,4000000,0,0,0,-48000000,0⟩ (by unfold T60.EvenLine74.eligible;rw[if_pos rfl]);norm_num [T60.EvenLine74.total] at e;change (13631488+((-4)*q.cr+((-11)*q.x10+((-26)*q.x14+((-26)*q.x15+((-26)*q.x17+(13*q.x18+(13*q.x19+(48*q.x27+((-100)*q.x4+(-4)*q.x5))))))))))<=0;dsimp only [q];linarith only [e])
 have C1:F173080 q:=by cases flat with | false=>left;have e:=bill ⟨-26291000,-103499000,31976000,24806000,-56081000,-24108000,8364000,56082000,-16925000,16927000,16927000,-17623000⟩ (by unfold T60.EvenLine74.eligible;rw[if_neg (by decide)];refine⟨by decide,?_⟩;right;right;right;right;right;right;right;right;right;rfl);norm_num [T60.EvenLine74.total] at e;change (43026252862+((-16728)*q.cr+((-112164)*q.joint+((-31976)*q.x10+((-48216)*q.x14+(28696*q.x15+((-33854)*q.x16+((-66539)*q.x17+(57960*q.x18+((-215745)*q.x19+(17623*q.x20+((-200000)*q.x4+((-147418)*q.x5+206998*q.x6)))))))))))))<=0;dsimp only [q];linarith only [e] | true=>right;exact(by have e:=bill ⟨-96000000,0,22000000,26000000,0,-26000000,4000000,0,0,0,-48000000,0⟩ (by unfold T60.EvenLine74.eligible;rw[if_pos rfl]);norm_num [T60.EvenLine74.total] at e;change (13631488+((-4)*q.cr+((-11)*q.x10+((-26)*q.x14+((-26)*q.x15+((-26)*q.x17+(13*q.x18+(13*q.x19+(48*q.x27+((-100)*q.x4+(-4)*q.x5))))))))))<=0;dsimp only [q];linarith only [e])
 have ht:(0:ℚ)=0:=rfl
 have p4:x 11+4<=x 1+x 13\/x 11+2<=2*x 12+2*x 13:=by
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
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a12:=atom12 q gate.cross3
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have z7:=udf q b.p15
 have z4:=udr q b.p10
 have w1:=ug9 q b.p12
 have y6:=ueo q b.p11
 have y5:=ueR q b.p17
 have z6:=uiy q b.r0
 have j8:=umC q cut
 have J4:=uon q mn
 have w9:=uoP q b.r1
 have z9:=uiz q b.r3
 have y9:=uej q band.cc
 have y1:=udW q (le_refl 0)
 have j9:=uf5 q (le_refl 0)
 have z3:=ui6 q ht
 have y2:=udy q (le_refl 0)
 have z8:=ueb q band.cap
 have y3:=udX q b.p9
 have y7:=udY q b.p16
 have S0:=uiN q b.p16
 have z1:=uhS q b.p13
 have y8:=ueC q b.p14
 have w8:=uuE q rfl
 have j3:=ug5 q rfl
 have J5:=uqA q b.hz
 have y4:=udh q b.n0
 have z5:=ueh q b.n1
 have z2:=udt q b.n3
 have J6:=give4 q (by simpa only [q,y0] using prices)
 have S9:=give77 q (by simpa only [q,y0] using prices)
 have K3:=uCKN q (by simpa only [q,y0] using prices) rfl (by norm_num [q])
 have G8:=uCKu q (by simpa only [q,y0] using prices) rfl
 have S1:=uAxY q (by simpa only [q,y0] using prices)
 have N2:=uCLF q (by simpa only [q,y0] using prices)
 have H7:=uAxv q (by simpa only [q,y0] using prices)
 have N4:=uCLg q (by simpa only [q,y0] using prices)
 have C8:=uCLo q (by simpa only [q,y0] using prices)
 have D8:=uCL2 q (by simpa only [q,y0] using prices)
 have j7:=uwv q p4
 have L4:=u4T q geo.tr.1
 have J1:=uyj q geo.tr.1
 have G0:=uww q geo.tr.2
 have Q4:=u2A q geo.tr.1
 have Q5:=uAva q geo.tr.1
 have D0:=uAev q geo.tr.2
 have D1:=uATa q band
 have Q6:=u7N q band
 have D2:=uAew q band
 have Q7:=uCFd q geo.tr.1
 have C4:=uCFe q band
 have J8:=uCFf q band
 constructor
 ·by_contra! bad
  exact uB1m (z:=q) (boost77x173228 q (by simpa only [q,mul_zero,add_zero] using prices)) (boost77x155897 q (by simpa only [q,mul_zero,add_zero] using prices)) (LF6152 q (by simpa only [q,y0] using prices)) (guard77x9642 q gate.cross22) J8 (uCKv q (by simpa only [q,y0] using prices)) a8 a10 a19 z4 w1 y6 y5 z6 j8 J4 z9 (ugS q bad) y9 y1 z3 y2 z8 y3 y7 S0 z1 j3 y4 z2 S9 G8 S1 H7 j7 D1 Q4 G0
 ·by_contra! bad
  exact uB1n (z:=q) (payR16014632000 q (by simpa only [q,y0] using prices)) (payR3013620000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) (LF6135 q (by simpa only [q,y0] using prices)) (atom18 q gate.short63) (LF5167 q (by simpa only [q,y0] using prices)) J4 J8 a9 a20 y6 y5 z6 j8 z9 (uf9 q bad) y9 y1 j9 z3 y2 z8 y3 y7 z1 y8 y4 z5 J6 S9 H7 D2
 ·exact C2.1
 ·by_contra! bad
  exact uB1o (z:=q) (payR16014632000 q (by simpa only [q,y0] using prices)) (boost77x173228 q (by simpa only [q,mul_zero,add_zero] using prices)) a9 (LF5167 q (by simpa only [q,y0] using prices)) (uCKv q (by simpa only [q,y0] using prices)) J8 a8 (atom11 q gate.crossFour73) a19 y6 y5 z6 j8 z9 (ugA q bad) y9 y1 z3 y2 z8 y3 y7 z1 j3 y4 J6 S9 G8 S1 H7 C8 D8 D2
 ·by_contra! bad
  exact uB1p (z:=q) (uon q mn) (payR16014632000 q (by simpa only [q,y0] using prices)) (uCLF q (by simpa only [q,y0] using prices)) (u3r q ri) z2 (LF6149 q (by simpa only [q,y0] using prices)) (atom11130 q gate.crossEven73x77) (boost77x152621 q (by simpa only [q,y0] using prices)) (u4S q band) (by cases flat with | false=>right;exact⟨(by have e:=bill ⟨-66640000,-166640000,52080000,31280000,55760000,-47920000,12480000,-5760000,0,0,0,0⟩ (by unfold T60.EvenLine74.eligible;rw[if_neg (by decide)];exact⟨by decide,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (628097024+((-312)*q.cr+(144*q.joint+((-651)*q.x10+((-1198)*q.x14+((-2176)*q.x15+((-782)*q.x17+(599*q.x18+(2971*q.x19+((-2500)*q.x4+((-834)*q.x5+4166*q.x6)))))))))))<=0;dsimp only [q];linarith only [e]),(by have e:=bill ⟨0,0,16000000,16000000,-32000000,-20000000,4000000,-88000000,4000000,0,0,72000000⟩ (by unfold T60.EvenLine74.eligible;rw[if_neg (by decide)];exact⟨by decide,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (4194304+((-2)*q.cr+(44*q.joint+((-4)*q.x10+((-10)*q.x14+(8*q.x15+((-8)*q.x17+(4*q.x18+((-28)*q.x19+(18*q.x27+((-50)*q.x4+((-50)*q.x5+(-18)*q.x8))))))))))))<=0;dsimp only [q];linarith only [e]),(by have e:=bill ⟨-41250000,-76000000,31250000,21500000,-58750000,-27500000,8250000,58750000,-6000000,6000000,6000000,0⟩ (by unfold T60.EvenLine74.eligible;rw[if_neg (by decide)];exact⟨by decide,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (140509232+((-66)*q.cr+((-470)*q.joint+((-125)*q.x10+((-220)*q.x14+(250*q.x15+((-48)*q.x16+((-196)*q.x17+(158*q.x18+((-902)*q.x19+((-800)*q.x4+((-470)*q.x5+608*q.x6))))))))))))<=0;dsimp only [q];linarith only [e])⟩ | true=>left;exact(by have e:=bill ⟨-96000000,0,22000000,26000000,0,-26000000,4000000,0,0,0,-48000000,0⟩ (by unfold T60.EvenLine74.eligible;rw[if_pos rfl]);norm_num [T60.EvenLine74.total] at e;change (13631488+((-4)*q.cr+((-11)*q.x10+((-26)*q.x14+((-26)*q.x15+((-26)*q.x17+(13*q.x18+(13*q.x19+(48*q.x27+((-100)*q.x4+(-4)*q.x5))))))))))<=0;dsimp only [q];linarith only [e])) (LF6135 q (by simpa only [q,y0] using prices)) (guard77x9640 q gate.nqFour76) (atom140972 q gate.crossRear9) (LF6151 q (by simpa only [q,y0] using prices)) J8 a12 j9 (uCKv q (by simpa only [q,y0] using prices)) y8 a9 D1 (atom11 q gate.crossFour73) y6 y5 z6 j8 z9 (ugL q bad) y9 y1 z3 y2 z8 y3 y7 z1 w8 y4 z5 K3 H7 D8
 ·exact C2.2.1
 ·exact C2.2.2
 ·by_contra! bad
  exact uB1q (z:=q) (atom18 q gate.short63) a20 (uwd q b.r2) J6 (LF5167 q (by simpa only [q,y0] using prices)) (LF6135 q (by simpa only [q,y0] using prices)) (boost77x173228 q (by simpa only [q,y0] using prices)) (BF8001 q band) (BF9051 q band) a8 a9 a10 a19 z4 w1 y6 y5 z6 j8 J4 z9 (ugC q bad) y9 y1 z3 y2 z8 y3 y7 S0 j3 y4 z2 S9 G8 S1 H7 C8 D1 Q7 G0
 ·by_contra! bad
  exact uB1r (z:=q) (atom11130 q gate.crossEven73x77) (uwd q b.r2) (udt q b.n3) (LF6149 q (by simpa only [q,y0] using prices)) H7 (LF5054 q (by simpa only [q,y0] using prices)) z9 a9 (atom11 q gate.crossFour73) a12 w1 y6 y5 z6 j8 J4 w9 (ugE q bad) y9 y1 z3 y2 z8 y3 y7 z1 y8 w8 J5 y4 J6 K3 S1 D8 J1
 ·by_contra! bad
  exact uBtM (z:=q) a10 z4 J5 D0 a8 (atom11 q gate.crossFour73) a12 a19 w1 y6 y5 z6 j8 J4 w9 z9 (ugB q bad) y9 y1 z3 y2 z8 y3 y7 z1 y8 y4 z2 S1 H7 N4 j7 L4
 ·by_contra! bad
  have h4:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have J3:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have p3:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  exact uB1s (z:=q) (atom10 q gate.crossFour68) (atom11130 q gate.crossEven73x77) (uiz q b.r3) (boost77x159161 q (by simpa only [q,y0] using prices)) (payR16014632000 q (by simpa only [q,y0] using prices)) (payR3013614000 q (by simpa only [q,y0] using prices)) (payR3013620000 q (by simpa only [q,y0] using prices)) (payR3014585000 q (by simpa only [q,y0] using prices)) (uhS q b.p13) (atom6800008 q gate.new6800008) (atom6800010 q gate.new6800010) (uAxY q (by simpa only [q,y0] using prices)) (u2A q geo.tr.1) (rectPrice77 q band) (contour77 q band) a13 y8 D8 (LF5054 q (by simpa only [q,y0] using prices)) (boost77x173228 q (by simpa only [q,y0] using prices)) (by cases flat with | false=>right;exact⟨(by have e:=bill ⟨-66640000,-166640000,52080000,31280000,55760000,-47920000,12480000,-5760000,0,0,0,0⟩ (by unfold T60.EvenLine74.eligible;rw[if_neg (by decide)];exact⟨by decide,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (628097024+((-312)*q.cr+(144*q.joint+((-651)*q.x10+((-1198)*q.x14+((-2176)*q.x15+((-782)*q.x17+(599*q.x18+(2971*q.x19+((-2500)*q.x4+((-834)*q.x5+4166*q.x6)))))))))))<=0;dsimp only [q];linarith only [e]),(by have e:=bill ⟨0,0,16000000,16000000,-32000000,-20000000,4000000,-88000000,4000000,0,0,72000000⟩ (by unfold T60.EvenLine74.eligible;rw[if_neg (by decide)];exact⟨by decide,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (4194304+((-2)*q.cr+(44*q.joint+((-4)*q.x10+((-10)*q.x14+(8*q.x15+((-8)*q.x17+(4*q.x18+((-28)*q.x19+(18*q.x27+((-50)*q.x4+((-50)*q.x5+(-18)*q.x8))))))))))))<=0;dsimp only [q];linarith only [e]),(by have e:=bill ⟨-41250000,-76000000,31250000,21500000,-58750000,-27500000,8250000,58750000,-6000000,6000000,6000000,0⟩ (by unfold T60.EvenLine74.eligible;rw[if_neg (by decide)];exact⟨by decide,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (140509232+((-66)*q.cr+((-470)*q.joint+((-125)*q.x10+((-220)*q.x14+(250*q.x15+((-48)*q.x16+((-196)*q.x17+(158*q.x18+((-902)*q.x19+((-800)*q.x4+((-470)*q.x5+608*q.x6))))))))))))<=0;dsimp only [q];linarith only [e])⟩ | true=>left;exact(by have e:=bill ⟨-96000000,0,22000000,26000000,0,-26000000,4000000,0,0,0,-48000000,0⟩ (by unfold T60.EvenLine74.eligible;rw[if_pos rfl]);norm_num [T60.EvenLine74.total] at e;change (13631488+((-4)*q.cr+((-11)*q.x10+((-26)*q.x14+((-26)*q.x15+((-26)*q.x17+(13*q.x18+(13*q.x19+(48*q.x27+((-100)*q.x4+(-4)*q.x5))))))))))<=0;dsimp only [q];linarith only [e])) a11 (atom18 q gate.short63) (ud3 q b.p8) (guard77x9642 q gate.cross22) (boost77x155897 q (by simpa only [q,mul_zero,add_zero] using prices)) (boost77x157887 q (by simpa only [q,mul_zero,add_zero] using prices)) (BF9026 q band) (BF9051 q band) J5 (guard77x9640 q gate.nqFour76) y9 (atom4823 q p3) (LF6135 q (by simpa only [q,y0] using prices)) (BF9047 q band) j9 (LF5167 q (by simpa only [q,y0] using prices)) (BF8041 q band) a9 a19 a20 z7 z4 y6 y5 z6 j8 J4 (uhRWide q b.n3 p3) y1 z3 y2 z8 y3 y7 y4 z5 J6 S9 H7 C4 D2 J8
 ·by_contra! bad
  obtain⟨badL,badR⟩:=bad
  exact uB1t (z:=q) (atom11 q gate.crossFour73) (payR16014632000 q (by simpa only [q,y0] using prices)) (payR3013620000 q (by simpa only [q,y0] using prices)) (payR3014585000 q (by simpa only [q,y0] using prices)) (atom6800001 q gate.new6800001) (atom6800014 q gate.new6800014) (by cases flat with | false=>right;exact⟨(by have e:=bill ⟨-66640000,-166640000,52080000,31280000,55760000,-47920000,12480000,-5760000,0,0,0,0⟩ (by unfold T60.EvenLine74.eligible;rw[if_neg (by decide)];exact⟨by decide,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (628097024+((-312)*q.cr+(144*q.joint+((-651)*q.x10+((-1198)*q.x14+((-2176)*q.x15+((-782)*q.x17+(599*q.x18+(2971*q.x19+((-2500)*q.x4+((-834)*q.x5+4166*q.x6)))))))))))<=0;dsimp only [q];linarith only [e]),(by have e:=bill ⟨0,0,16000000,16000000,-32000000,-20000000,4000000,-88000000,4000000,0,0,72000000⟩ (by unfold T60.EvenLine74.eligible;rw[if_neg (by decide)];exact⟨by decide,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (4194304+((-2)*q.cr+(44*q.joint+((-4)*q.x10+((-10)*q.x14+(8*q.x15+((-8)*q.x17+(4*q.x18+((-28)*q.x19+(18*q.x27+((-50)*q.x4+((-50)*q.x5+(-18)*q.x8))))))))))))<=0;dsimp only [q];linarith only [e]),(by have e:=bill ⟨-41250000,-76000000,31250000,21500000,-58750000,-27500000,8250000,58750000,-6000000,6000000,6000000,0⟩ (by unfold T60.EvenLine74.eligible;rw[if_neg (by decide)];exact⟨by decide,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (140509232+((-66)*q.cr+((-470)*q.joint+((-125)*q.x10+((-220)*q.x14+(250*q.x15+((-48)*q.x16+((-196)*q.x17+(158*q.x18+((-902)*q.x19+((-800)*q.x4+((-470)*q.x5+608*q.x6))))))))))))<=0;dsimp only [q];linarith only [e]),(by have e:=bill ⟨-65205425,-50792810,13726885,11669680,-23608695,-9881894,4489085,44576268,-10121806,10121814,10121817,-11909560⟩ (by unfold T60.EvenLine74.eligible;rw[if_neg (by decide)];exact⟨by decide,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (20975419974834+(((-8978170)*q.cr)+(((-89152536)*q.joint)+(((-13726885)*q.x10)+(((-19763788)*q.x14)+((3634402*q.x15)+(((-20243634)*q.x16)+(((-33461177)*q.x17)+((30125517*q.x18)+(((-91099120)*q.x19)+(((-11909560)*q.x27)+(((-200000000)*q.x4)+(((-69589150)*q.x5)+((101585620*q.x6)+(11909560*q.x8)))))))))))))))<=0;dsimp only [q];linarith only [e]),(by have e:=bill ⟨-63932219,-50832651,16247297,12209019,-29226210,-12978998,4960598,44144004,-7458862,7458870,7458873,-6688851⟩ (by unfold T60.EvenLine74.eligible;rw[if_neg (by decide)];exact⟨by decide,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (21430664405106+(((-9921196)*q.cr)+(((-88288008)*q.joint)+(((-16247297)*q.x10)+(((-25957996)*q.x14)+((19116642*q.x15)+(((-14917746)*q.x16)+(((-31876911)*q.x17)+((27896733*q.x18)+(((-112924662)*q.x19)+(((-6688851)*q.x27)+(((-200000000)*q.x4)+(((-72135562)*q.x5)+((101665302*q.x6)+(6688851*q.x8)))))))))))))))<=0;dsimp only [q];linarith only [e]),(by have e:=bill ⟨-61816237,-49845752,20243904,13895713,-38183558,-17939739,5783968,46271734,-4044052,4044060,4044063,5⟩ (by unfold T60.EvenLine74.eligible;rw[if_neg (by decide)];exact⟨by decide,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (23051683719742+(((-11567936)*q.cr)+(((-92543468)*q.joint)+(((-20243904)*q.x10)+(((-35879478)*q.x14)+((40487570*q.x15)+(((-8088126)*q.x16)+(((-31835489)*q.x17)+((26027854*q.x18)+(((-146926597)*q.x19)+((5*q.x27)+(((-200000000)*q.x4)+(((-76367526)*q.x5)+((99691504*q.x6)+((-5)*q.x8)))))))))))))))<=0;dsimp only [q];linarith only [e]),(by have e:=bill ⟨-61638710,-49660227,20360844,13911419,-38361085,-18000327,5817380,46539025,-4088934,4088942,4088945,5⟩ (by unfold T60.EvenLine74.eligible;rw[if_neg (by decide)];exact⟨by decide,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (23162277120226+(((-11634760)*q.cr)+(((-93078050)*q.joint)+(((-20360844)*q.x10)+(((-36000654)*q.x14)+((40721448*q.x15)+(((-8177890)*q.x16)+(((-31911783)*q.x17)+((26178206*q.x18)+(((-147710763)*q.x19)+((5*q.x27)+(((-200000000)*q.x4)+(((-76722580)*q.x5)+((99320454*q.x6)+((-5)*q.x8)))))))))))))))<=0;dsimp only [q];linarith only [e]),(by have e:=bill ⟨-57025491,-49655542,20223781,13862720,-38132815,-17909119,5778219,46225739,-4046426,4046434,4046437,5⟩ (by unfold T60.EvenLine74.eligible;rw[if_neg (by decide)];exact⟨by decide,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (23022065646794+(((-11556438)*q.cr)+(((-92451478)*q.joint)+(((-20223781)*q.x10)+(((-35818238)*q.x14)+((40447322*q.x15)+(((-8092874)*q.x16)+(((-31771877)*q.x17)+((26001982*q.x18)+(((-146761365)*q.x19)+((5*q.x27)+(((-200000000)*q.x4)+(((-85949018)*q.x5)+((99311084*q.x6)+((-5)*q.x8)))))))))))))))<=0;dsimp only [q];linarith only [e])⟩ | true=>left;exact(by have e:=bill ⟨-96000000,0,22000000,26000000,0,-26000000,4000000,0,0,0,-48000000,0⟩ (by unfold T60.EvenLine74.eligible;rw[if_pos rfl]);norm_num [T60.EvenLine74.total] at e;change (13631488+((-4)*q.cr+((-11)*q.x10+((-26)*q.x14+((-26)*q.x15+((-26)*q.x17+(13*q.x18+(13*q.x19+(48*q.x27+((-100)*q.x4+(-4)*q.x5))))))))))<=0;dsimp only [q];linarith only [e])) (rectPrice77 q band) a10 (u1h q b.cor) (BF8001 q band) (by cases flat with | false=>right;exact⟨(by have e:=bill ⟨-66640000,-166640000,52080000,31280000,55760000,-47920000,12480000,-5760000,0,0,0,0⟩ (by unfold T60.EvenLine74.eligible;rw[if_neg (by decide)];exact⟨by decide,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (628097024+((-312)*q.cr+(144*q.joint+((-651)*q.x10+((-1198)*q.x14+((-2176)*q.x15+((-782)*q.x17+(599*q.x18+(2971*q.x19+((-2500)*q.x4+((-834)*q.x5+4166*q.x6)))))))))))<=0;dsimp only [q];linarith only [e]),(by have e:=bill ⟨0,0,16000000,16000000,-32000000,-20000000,4000000,-88000000,4000000,0,0,72000000⟩ (by unfold T60.EvenLine74.eligible;rw[if_neg (by decide)];exact⟨by decide,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (4194304+((-2)*q.cr+(44*q.joint+((-4)*q.x10+((-10)*q.x14+(8*q.x15+((-8)*q.x17+(4*q.x18+((-28)*q.x19+(18*q.x27+((-50)*q.x4+((-50)*q.x5+(-18)*q.x8))))))))))))<=0;dsimp only [q];linarith only [e]),(by have e:=bill ⟨-41250000,-76000000,31250000,21500000,-58750000,-27500000,8250000,58750000,-6000000,6000000,6000000,0⟩ (by unfold T60.EvenLine74.eligible;rw[if_neg (by decide)];exact⟨by decide,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (140509232+((-66)*q.cr+((-470)*q.joint+((-125)*q.x10+((-220)*q.x14+(250*q.x15+((-48)*q.x16+((-196)*q.x17+(158*q.x18+((-902)*q.x19+((-800)*q.x4+((-470)*q.x5+608*q.x6))))))))))))<=0;dsimp only [q];linarith only [e])⟩ | true=>left;exact(by have e:=bill ⟨-96000000,0,22000000,26000000,0,-26000000,4000000,0,0,0,-48000000,0⟩ (by unfold T60.EvenLine74.eligible;rw[if_pos rfl]);norm_num [T60.EvenLine74.total] at e;change (13631488+((-4)*q.cr+((-11)*q.x10+((-26)*q.x14+((-26)*q.x15+((-26)*q.x17+(13*q.x18+(13*q.x19+(48*q.x27+((-100)*q.x4+(-4)*q.x5))))))))))<=0;dsimp only [q];linarith only [e])) (by cases flat with | false=>right;exact(by have e:=bill ⟨-21750000,-115000000,32000000,25750000,-53750000,-21750000,8500000,55500000,-22500000,22500000,22500000,-26500000⟩ (by unfold T60.EvenLine74.eligible;rw[if_neg (by decide)];exact⟨by decide,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (185598132+((-68)*q.cr+((-444)*q.joint+((-128)*q.x10+((-174)*q.x14+(44*q.x15+((-180)*q.x16+((-296)*q.x17+(267*q.x18+((-831)*q.x19+((-106)*q.x27+((-800)*q.x4+((-626)*q.x5+(920*q.x6+106*q.x8))))))))))))))<=0;dsimp only [q];linarith only [e]) | true=>left;exact(by have e:=bill ⟨-96000000,0,22000000,26000000,0,-26000000,4000000,0,0,0,-48000000,0⟩ (by unfold T60.EvenLine74.eligible;rw[if_pos rfl]);norm_num [T60.EvenLine74.total] at e;change (13631488+((-4)*q.cr+((-11)*q.x10+((-26)*q.x14+((-26)*q.x15+((-26)*q.x17+(13*q.x18+(13*q.x19+(48*q.x27+((-100)*q.x4+(-4)*q.x5))))))))))<=0;dsimp only [q];linarith only [e])) (charge790369 q cut629) z7 (LF6135 q (by simpa only [q,y0] using prices)) (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) (atom140972 q gate.crossRear9) (boost77x152621 q (by simpa only [q,mul_zero,add_zero] using prices)) (boost77x154135 q (by simpa only [q,mul_zero,add_zero] using prices)) (boost77x154477 q (by simpa only [q,mul_zero,add_zero] using prices)) (boost77x154665 q (by simpa only [q,mul_zero,add_zero] using prices)) (boost77x155462 q (by simpa only [q,mul_zero,add_zero] using prices)) (boost77x155897 q (by simpa only [q,mul_zero,add_zero] using prices)) (boost77x156739 q (by simpa only [q,mul_zero,add_zero] using prices)) (boost77x157887 q (by simpa only [q,mul_zero,add_zero] using prices)) (boost77x159161 q (by simpa only [q,mul_zero,add_zero] using prices)) (boost77x173228 q (by simpa only [q,mul_zero,add_zero] using prices)) (boost77x173731 q (by simpa only [q,mul_zero,add_zero] using prices)) (contour77 q band) (split145002 q gate.cross145002) C1 (LF6149 q (by simpa only [q,y0] using prices)) (LF6150 q (by simpa only [q,y0] using prices)) (LF6151 q (by simpa only [q,y0] using prices)) (LF6152 q (by simpa only [q,y0] using prices)) (LF6153 q (by simpa only [q,y0] using prices)) (LF5167 q (by simpa only [q,y0] using prices)) (uCLG q (by simpa only [q,y0] using prices)) (by have e75:=ri;unfold upy qDegree uDegree yDegree at e75;change (41943040+((-40)*q.x10+((-80)*q.x14+((-45)*q.x15+((-60)*q.x17+(30*q.x18+((-200)*q.x4+((-184)*q.x5+176*q.x6))))))))<=0;dsimp only [q];linarith only [e75]) w9 (ud3 q b.p8) (ujf q b.p13) j7 L4 J1 G0 Q4 Q5 D0 Q7 (BF9000 q (by rcases geo.degrees.first with e|e;left;unfold terminalSmall.uAoe at e;linarith only[e];right;unfold terminalSmall.uAof at e;linarith only[e])) (BF9001 q p4) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9047 q band) (BF9014 q band) (BF9026 q band) (BF9017 q gate.crossEven75) (BF9051 q band) H5 (uCKv q (by simpa only [q,y0] using prices)) (LF5054 q (by simpa only [q,y0] using prices)) (uwd q b.r2) S9 Q6 (BF8002 q band) a12 a13 z4 w1 y6 y5 z6 j8 J4 z9 (umf q badR) (ugj q badL) y9 y1 j9 z3 y2 z8 y3 y7 S0 z1 y8 w8 y4 z5 z2 K3 G8 S1 N2 H7 D8 j7 Q6 Q5 D0
theorem uCYC {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have C3:(x 15-2*x 19)<2048\/2048<(x 15-2*x 19)\/((x 18-x 19)/2)<0\/0<((x 18-x 19)/2)\/joint<=1800\/cr<=0:=by
  rcases lt_trichotomy (x 15-2*x 19) 2048 with h|h|h
  ·exact .inl h
  ·rcases lt_trichotomy ((x 18-x 19)/2) 0 with z0|z0|z0
   ·exact .inr (.inr (.inl z0))
   ·exact .inr (.inr (.inr (.inr (band.extra32x71 rfl h z0))))
   ·exact .inr (.inr (.inr (.inl z0)))
  ·exact .inr (.inl h)
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have J2:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a12:=atom12 q gate.cross3
 have a19:=atom19 q gate.short41b
 have a35:=atom35 q fit.volume
 have z7:=udf q b.p15
 have z4:=udr q b.p10
 have w1:=ug9 q b.p12
 have w7:=ud8 q r.r0
 have y6:=ueo q b.p11
 have y5:=ueR q b.p17
 have w2:=ueE q r.r6
 have j8:=umC q cut
 have w6:=uk5 q r.r7
 have y9:=uej q band.cc
 have y1:=udW q r.dn
 have S8:=ujr q J2
 have j9:=uf5 q r.tn
 have p1:=ugu q r.ht
 have y2:=udy q r.un
 have H1:=ujs q r.ixn
 have p5:=ufd q r.ha
 have z8:=ueb q band.cap
 have p6:=ufe q r.sn
 have y3:=udX q b.p9
 have y7:=udY q b.p16
 have S0:=uiN q b.p16
 have z1:=uhS q b.p13
 have y8:=ueC q b.p14
 have j3:=ug5 q rfl
 have y4:=udh q b.n0
 have z5:=ueh q b.n1
 have z2:=udt q b.n3
 have J6:=give4 q prices
 have K2:=uAwR q prices
 have M8:=uCKH q prices
 have M9:=uCKM q prices
 have N0:=uCKv q prices
 have S1:=uAxY q prices
 have N3:=uCLG q prices
 have H7:=uAxv q prices
 have K9:=uAx0 q prices
 have X1:=uAyH q prices
 have X2:=uAyN q prices
 have Q0:=uwt q band
 have C0:=u4R q C3
 have Q1:=u4S q band
 have L4:=u4T q geo.tr.1
 have N7:=uCGH q band
 have G0:=uww q geo.tr.2
 constructor
 ·by_contra! bad
  exact done55 (z:=q) (payR3013614000 q prices) (payR3014585000 q prices) L4 (ugD78a q mv.dn mv.tn (w0 mv.dn bad)) (uz4 q r.r5) (uiz q b.r3) (LF6135 q prices) (guard77x9640 q gate.nqFour76) (boost77x156587 q prices) (boost77x156988 q prices) (boost77x161497 q prices) (u2A q geo.tr.1) a12 (uon q (by have hv:=band.mn;norm_num at hv;exact hv)) (LF6235 q prices) (uADr q r.r1) (uwd q b.r2) (LF6236 q prices) Q1 (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) w2 (LF5053 q prices) z5 (uen q r.r4) (LF5054 q prices) Q0 (BF8005 q band) a10 (atom11 q gate.crossFour73) a35 w7 y5 j8 w6 (ugDOld77 q mv.dn mv.tn (w0 mv.dn bad)) y9 y1 p1 y2 p5 z8 p6 y3 y7 z1 y4 z2 J6 M8
 ·by_contra! bad
  exact done56 (z:=q) (payR3013614000 q prices) (uiy q b.r0) (uiz q b.r3) (LF5054 q prices) a8 a10 y6 y5 w2 j8 w6 (ugb q bad) y9 y1 y2 H1 z8 y3 y7 z1 z5 z2 J6 M9 H7
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done57 (z:=q) (payR16014632000 q prices) (payR3020654000 q prices) (payR3020654001 q prices) (LF6151 q prices) (liftEven5879 q prices) (lift78x232015 q prices) (step77x32 q band) (guard77x9640 q gate.nqFour76) (boost77x20461 q prices) (boost77x20463 q prices) (boost77x173228 q prices) (BF8007 q band) (LF5268 q prices) (LF5267 q prices) (LF5167 q prices) (LF5054 q prices) (uiy q b.r0) (uiz q b.r3) a8 a9 a10 (atom11 q gate.crossFour73) a12 a19 a35 z7 z4 w1 y6 y5 w2 j8 w6 y9 y1 S8 j9 y2 H1 z8 y3 y7 S0 z1 y8 j3 z5 z2 J6 K2 N0 S1 N3 H7 K9 X1 X2 Q0 C0 Q1 N7 L4 G0 (utf q b.n0 ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have p4:x 11+4<=x 1+x 13\/x 11+2<=2*x 12+2*x 13:=by
    rcases geo.degrees.shifted with e|e
    ·left
     unfold terminalSmall.ut8 at e
     linear_combination e
    ·right
     unfold terminalSmall.umR at e
     linear_combination e
   have fst:2*(x 17+x 14)<=2*x 16+x 1-4\/4*(x 17+x 14)<=4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
    rcases mv.roof.fst with e|e
    ·left
     linear_combination e+mv.roof.low
    ·right
     linear_combination e+3*mv.roof.low
   have C3:(x 15-2*x 19)<2048\/2048<(x 15-2*x 19)\/((x 18-x 19)/2)<0\/0<((x 18-x 19)/2)\/joint<=1800\/cr<=0:=by
    rcases lt_trichotomy (x 15-2*x 19) 2048 with h|h|h
    ·exact .inl h
    ·rcases lt_trichotomy ((x 18-x 19)/2) 0 with z0|z0|z0
     ·exact .inr (.inr (.inl z0))
     ·exact .inr (.inr (.inr (.inr (band.extra32x71 rfl h z0))))
     ·exact .inr (.inr (.inr (.inl z0)))
    ·exact .inr (.inl h)
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a9:=atom9 q gate.crossPlus73
   have a11:=atom11 q gate.crossFour73
   have a12:=atom12 q gate.cross3
   have a13:=atom13 q gate.crossEven73
   have a17:=atom17 q failB
   have a19:=atom19 q gate.short41b
   have a35:=atom35 q fit.volume
   have S4:=ue8 q r.r3
   have z4:=udr q b.p10
   have M3:=uADr q r.r1
   have w1:=ug9 q b.p12
   have w7:=ud8 q r.r0
   have y6:=ueo q b.p11
   have y5:=ueR q b.p17
   have w2:=ueE q r.r6
   have j8:=umC q cut
   have J4:=uon q mn
   have w6:=uk5 q r.r7
   have j6:=uft q boost0
   have y9:=uej q band.cc
   have y1:=udW q r.dn
   have S6:=uid q gm
   have p1:=ugu q r.ht
   have y2:=udy q r.un
   have j2:=ug3 q jn
   have z8:=ueb q band.cap
   have S7:=umJ q ln
   have y3:=udX q b.p9
   have y7:=udY q b.p16
   have z1:=uhS q b.p13
   have y8:=ueC q b.p14
   have y4:=udh q b.n0
   have z5:=ueh q b.n1
   have z2:=udt q b.n3
   have K2:=uAwR q prices
   have K9:=uAx0 q prices
   have X1:=uAyH q prices
   have X2:=uAyN q prices
   have Q0:=uwt q band
   have C0:=u4R q C3
   have Q1:=u4S q band
   have H2:=uwu q fst
   have j7:=uwv q p4
   have Q3:=uAvm q geo.tr.1
   by_contra! bad
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   exact done58 (z:=q) (boost77x159161 q prices) (payR3013614000 q prices) (payR3014585000 q prices) (payR3020654000 q prices) (payR3020654001 q prices) (payR3020657000 q prices) (atom792411 q failB) (atom792416 q failB) (uiY q bound) (liftEven5879 q prices) (lift78x232012 q prices) (lift78x232015 q prices) (lift78x232018 q prices) (lift78x232019 q prices) (atom4818 q bad8) (boost77x157887 q prices) (atom180567 q failB) (atom180591 q failB) (uz4 q r.r5) (uiN q b.p16) (uqA q b.hz) (uCLG q prices) (LF5054 q prices) (LF6135 q prices) (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) (boost77x20460 q prices) (boost77x20461 q prices) (boost77x20463 q prices) (boost77x20464 q prices) (boost77x39604 q prices) (atom140972 q gate.crossRear9) (boost77x154665 q prices) (boost77x156739 q prices) (uAAn q geo.tr.2) (usA q geo.tr.2) (u2A q geo.tr.1) (uCFF q band) (uAeu q geo.tr.1) (BF8006 q band) (BF8008 q band) (BF8014 q band) (BF8020 q mv.roof.sh) (BF9051 q band) (step77x32 q band) (rectPrice77 q band) (stairPrice77x32 q band) (uwd q b.r2) (LF6248 q prices) (atom10 q gate.crossFour68) (give4 q prices) (uAxY q prices) (uAxv q prices) (atom8 q gate.cross15) (atom4817 q failB) (uen q r.r4) (ujr q J2) (ug5 q rfl) (LF5167 q prices) (uge q lm) (uf5 q r.tn) j7 (uCGH q band) (uww q geo.tr.2) (BF9023 q band) (BF9014 q band) (ufd q r.ha) (ufe q r.sn) (atom6 q bad6) (LF5267 q prices) (LF5268 q prices) (uiz q b.r3) (uiy q b.r0) (BF8050 q band) (BF8007 q band) (atom0 q bad5) (atom2 q bad3) (atom4 q bad2) (atom5 q bad0) (atom7 q bad7) a9 (atom11 q gate.crossFour73) a12 a13 a17 a19 a35 S4 z4 M3 w1 w7 y6 y5 w2 j8 J4 w6 j6 y9 y1 S6 p1 y2 j2 z8 S7 y3 y7 z1 y8 y4 z5 z2 K2 K9 X1 X2 H2 j7 Q0 C0 Q1 Q3
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a8:=atom8 q gate.cross15
   have a9:=atom9 q gate.crossPlus73
   have a17:=atom17 q failB
   have a35:=atom35 q fit.volume
   have a43:=atom43 q fit.area
   have w7:=ud8 q r.r0
   have H3:=uen q r.r4
   have y5:=ueR q b.p17
   have w2:=ueE q r.r6
   have j8:=umC q cut
   have w6:=uk5 q r.r7
   have j6:=uft q boost0
   have y9:=uej q band.cc
   have y1:=udW q r.dn
   have M5:=ulq q jt
   have p1:=ugu q r.ht
   have y2:=udy q r.un
   have L6:=uiE q gn
   have p5:=ufd q r.ha
   have z8:=ueb q band.cap
   have L7:=uge q lm
   have p6:=ufe q r.sn
   have y7:=udY q b.p16
   have z1:=uhS q b.p13
   have y4:=udh q b.n0
   have N5:=uCLz q prices
   by_contra! bad
   exact done59 (z:=q) (payR16014632000 q prices) (boost77x173228 q prices) (payR3020654001 q prices) (atom10 q gate.crossFour68) (ujs q r.ixn) (BF9003 q geo.tr.2) (ug9 q b.p12) (uiy q b.r0) (ug3 q jn) (udt q b.n3) (boost77x155897 q prices) (atom19 q gate.short41b) (ue8 q r.r3) (udr q b.p10) (uADr q r.r1) (uz4 q r.r5) (ueo q b.p11) (uiz q b.r3) (udX q b.p9) (uiN q b.p16) (ueC q b.p14) (give77 q prices) (uCKv q prices) (uAxY q prices) (LF6152 q prices) (guard77x9640 q gate.nqFour76) (boost77x20461 q prices) (boost77x20463 q prices) (u4S q band) (uAAn q geo.tr.2) (usA q geo.tr.2) (u2A q geo.tr.1) (BF8001 q band) (BF8020 q mv.roof.sh) (BF9051 q band) (stairPrice77x32 q band) a8 a9 a17 a35 a43 w7 H3 y5 w2 j8 w6 (ugM q bad) j6 y9 y1 M5 p1 y2 L6 p5 z8 L7 p6 y7 z1 y4 N5
theorem uDfT {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:upy x) (le:uo1 x)
 (aux:T60.uAYk 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) z (x 15) (x 16) (x 17) (x 19)) (w:upH .even 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
 obtain⟨joint,cr,band,⟨flat,bill⟩,prices⟩:=aux.2.2 (by decide)
 let xr:ℚ:=0
 let sr:ℚ:=0
 have fee:Fee53 .even ((x 18-x 19)/2) (x 15-2*x 19) 0 sr:=rfl
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have p4:x 11+4<=x 1+x 13\/x 11+2<=2*x 12+2*x 13:=by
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
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a12:=atom12 q gate.cross3
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a30:=atom30 q fine512
 have z7:=udf q b.p15
 have z4:=udr q b.p10
 have w1:=ug9 q b.p12
 have y6:=ueo q b.p11
 have y5:=ueR q b.p17
 have z6:=uiy q b.r0
 have w9:=uoP q b.r1
 have z9:=uiz q b.r3
 have j1:=um3 q cut
 have H0:=un3 q mn
 have Q9:=uAZo q le
 have y9:=uej q band.cc
 have y1:=udW q (le_refl 0)
 have z3:=ui6 q ht
 have y2:=udy q (le_refl 0)
 have z8:=ueb q band.cap
 have y3:=udX q b.p9
 have y7:=udY q b.p16
 have z1:=uhS q b.p13
 have y8:=ueC q b.p14
 have w8:=uuE q rfl
 have y4:=udh q b.n0
 have z5:=ueh q b.n1
 have z2:=udt q b.n3
 have H4:=give32 q (by simpa only [q,y0] using prices)
 have L0:=give87 q (by simpa only [q,y0] using prices) rfl (by norm_num [q])
 have h3:=uAyC q (by simpa only [q,y0] using prices)
 have L3:=uCLu q (by simpa only [q,y0] using prices)
 have H8:=uAgg q (by simpa only [q,y0] using prices)
 have G9:=uAzC q (by simpa only [q,y0] using prices)
 have S3:=uAzK q (by simpa only [q,y0] using prices)
 have j7:=uwv q p4
 have L4:=u4T q geo.tr.1
 have J1:=uyj q geo.tr.1
 constructor
 ·by_contra! bad
  exact uB1u (z:=q) a10 a19 a30 y6 y5 z6 z9 j1 (ugS q bad) y9 y1 z3 y2 y3 y7 z1 y4 z2 H4 h3
 ·by_contra! bad
  exact uB1v (z:=q) (atom30 q fine512) (payR3015076000 q (by simpa only [q,y0] using prices)) (LF5173 q (by simpa only [q,mul_zero,add_zero] using prices)) (LF6134 q (by simpa only [q,y0] using prices)) (atom18 q gate.short63) (LF5170 q (by simpa only [q,y0] using prices)) (uf5 q le_rfl) y9 (give86 q (by simpa only [q,y0] using prices)) (BF9046 q band) a20 y6 y5 z6 z9 j1 H0 (uf9 q bad) y1 z3 y2 y3 y7 z1 y8 w8 y4 z5 L0 H8 S3
 ·by_contra! bad
  exact uB1w (z:=q) (un3 q mn) (uiN q b.p16) (boost77x39634 q (by simpa only [q,y0] using prices)) (payR4016219000 q (by simpa only [q,y0] using prices)) w1 z9 (LF5171 q (by simpa only [q,y0] using prices)) (LF6134 q (by simpa only [q,y0] using prices)) (lift78x232180 q (by simpa only [q,y0] using prices)) j7 z4 y3 (boost77x39635 q (by simpa only [q,mul_zero,add_zero] using prices)) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF18176 q gate.crossEven75x77) (u3r q ri) h3 (LF5173 q (by simpa only [q,y0] using prices)) (LF6133 q (by simpa only [q,y0] using prices)) (atom11130 q gate.crossEven73x77) z5 (LF5170 q (by simpa only [q,y0] using prices)) (uf5 q le_rfl) (give86 q (by simpa only [q,y0] using prices)) a12 (BF9046 q band) z8 H4 G9 (LF5168 q (by simpa only [q,y0] using prices)) (LF5169 q (by simpa only [q,y0] using prices)) a13 a30 (atom34 q bad) y6 y5 z6 w9 j1 y9 y1 z3 y2 y7 z1 y8 w8 y4 z2 L0 L3 H8
 ·by_contra! bad
  exact uB1x (z:=q) (atom19 q gate.short41b) (payR3015076000 q (by simpa only [q,y0] using prices)) (atom18 q gate.short63) a30 y9 (LF6134 q (by simpa only [q,y0] using prices)) (boost77x39635 q (by simpa only [q,mul_zero,add_zero] using prices)) (uATb q band) (guard77x9642 q gate.cross22) S3 (LF6133 q (by simpa only [q,y0] using prices)) (guard77x9640 q gate.nqFour76) a9 a20 y6 y5 z6 z9 j1 H0 (ugA q bad) y1 z3 y2 z8 y3 y7 z1 y8 w8 y4 H4 L0
 ·by_contra! bad
  exact uB1y (z:=q) (payR3015076000 q (by simpa only [q,y0] using prices)) (boost77x39634 q (by simpa only [q,y0] using prices)) (atom11 q gate.crossFour73) (atom140972 q gate.crossRear9) (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) (boost77x39635 q (by simpa only [q,y0] using prices)) (BF8051 q band) a13 (LF5171 q (by simpa only [q,y0] using prices)) (uf5 q le_rfl) y9 (BF9046 q band) a30 (give86 q (by simpa only [q,y0] using prices)) (LF5170 q (by simpa only [q,y0] using prices)) a12 y6 y5 z6 z9 j1 H0 (ugL q bad) y1 z3 y2 z8 y3 y7 z1 y8 w8 y4 H4 L0 L3
 ·by_contra! bad
  exact uB1z (z:=q) (payR3015076000 q (by simpa only [q,y0] using prices)) (give32 q (by simpa only [q,y0] using prices)) (boost77x39634 q (by simpa only [q,y0] using prices)) (payR4016219000 q (by simpa only [q,y0] using prices)) (LF5173 q (by simpa only [q,y0] using prices)) a12 z7 z4 (uwd q b.r2) z9 (ujf q b.p13) (boost77x39635 q (by simpa only [q,mul_zero,add_zero] using prices)) (lift78x232180 q (by simpa only [q,y0] using prices)) (by have e:=bill ⟨-54400000,-161600000,46800000,34000000,-34800000,-46000000,11600000,62800000,0,0,0,-7200000⟩ (by exact⟨by intro h;decide,Or.inr (Or.inl rfl)⟩);norm_num [T60.EvenLine74.total] at e;change (120586240+((-58)*q.cr+((-314)*q.joint+((-117)*q.x10+((-230)*q.x14+(4*q.x15+((-170)*q.x17+(115*q.x18+((-293)*q.x19+((-18)*q.x27+((-500)*q.x4+((-228)*q.x5+(808*q.x6+18*q.x8)))))))))))))<=0;dsimp only [q];linarith only [e]) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF18176 q gate.crossEven75x77) (split145014 q gate.cross145014) (bandU791444 q band) (by cases flat with | false=>right;exact(by have e:=bill ⟨-32800000,-100400000,400000,50000000,-400000,-400000,600000000,100000000,-49600000,49600000,49600000,-99200000⟩ ⟨(by intro hh;decide),Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))⟩;norm_num [T60.EvenLine74.total] at e;change (131072248+((-3000)*q.cr+((-500)*q.joint+((-1)*q.x10+((-2)*q.x14+((-496)*q.x15+((-248)*q.x16+((-374)*q.x17+(249*q.x18+(121*q.x19+((-248)*q.x27+((-500)*q.x4+((-336)*q.x5+(502*q.x6+248*q.x8))))))))))))))<=0;dsimp only [q];linarith only [e]) | true=>left;exact(by have e:=bill ⟨-100000000,-100000000,25000000,25000000,0,-25000000,600000000,0,0,0,-50000000,0⟩ ⟨(by intro hh;cases hh),Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))⟩;norm_num [T60.EvenLine74.total] at e;change (1048576+((-48)*q.cr+((-1)*q.x10+((-2)*q.x14+((-2)*q.x15+((-2)*q.x17+(1*q.x18+(1*q.x19+(4*q.x27+((-8)*q.x4+8*q.x6))))))))))<=0;dsimp only [q];linarith only [e])) w1 H0 y3 (LF5170 q (by simpa only [q,y0] using prices)) (LF6134 q (by simpa only [q,y0] using prices)) (atom11130 q gate.crossEven73x77) j7 (BF9041 q band) z5 (uf5 q le_rfl) (by have e75:=ri;unfold upy qDegree uDegree yDegree at e75;change (41943040+((-40)*q.x10+((-80)*q.x14+((-45)*q.x15+((-60)*q.x17+(30*q.x18+((-200)*q.x4+((-184)*q.x5+176*q.x6))))))))<=0;dsimp only [q];linarith only [e75]) (LF5169 q (by simpa only [q,y0] using prices)) (LF5171 q (by simpa only [q,y0] using prices)) (give86 q (by simpa only [q,y0] using prices)) (BF8042 q band) a13 a30 y6 y5 z6 w9 j1 (ugK q bad) y9 y1 z3 y2 y7 z1 y8 w8 y4 z2 L0 L3 H8
 ·by_contra! bad
  exact uB10 (z:=q) (un3 q mn) (payR3015076000 q (by simpa only [q,y0] using prices)) (udX q b.p9) (ueh q b.n1) (payR4016219000 q (by simpa only [q,y0] using prices)) (LF6133 q (by simpa only [q,y0] using prices)) (u2A q geo.tr.1) (uwv q p4) (boost77x39634 q (by simpa only [q,y0] using prices)) (by have e:=bill ⟨-54400000,-161600000,46800000,34000000,-34800000,-46000000,11600000,62800000,0,0,0,-7200000⟩ (by exact⟨by intro h;decide,Or.inr (Or.inl rfl)⟩);norm_num [T60.EvenLine74.total] at e;change (120586240+((-58)*q.cr+((-314)*q.joint+((-117)*q.x10+((-230)*q.x14+(4*q.x15+((-170)*q.x17+(115*q.x18+((-293)*q.x19+((-18)*q.x27+((-500)*q.x4+((-228)*q.x5+(808*q.x6+18*q.x8)))))))))))))<=0;dsimp only [q];linarith only [e]) (lift78x232180 q (by simpa only [q,mul_zero,add_zero] using prices)) (uf5 q (le_refl 0)) (atom11130 q gate.crossEven73x77) (boost77x39635 q (by simpa only [q,y0] using prices)) H4 (LF5171 q (by simpa only [q,y0] using prices)) (LF5169 q (by simpa only [q,y0] using prices)) h3 (BF9046 q band) (BF9041 q band) a12 a13 a30 y6 y5 z6 w9 z9 j1 (ugJ q bad) y9 y1 z3 y2 y7 z1 w8 y4 z2 L0 L3
 ·by_contra! bad
  exact uB11 (z:=q) (payR3015076000 q (by simpa only [q,y0] using prices)) (atom11 q gate.crossFour73) (LF5172 q (by simpa only [q,y0] using prices)) (boost77x39635 q (by simpa only [q,mul_zero,add_zero] using prices)) (by have e:=bill ⟨-100000000,-175000000,50000000,37500000,-87500000,-50000000,12500000,175000000,0,0,0,37500000⟩ (by exact⟨by intro h;decide,Or.inl rfl⟩);norm_num [T60.EvenLine74.total] at e;change (4194304+((-2)*q.cr+((-28)*q.joint+((-4)*q.x10+((-8)*q.x14+(8*q.x15+((-6)*q.x17+(4*q.x18+((-26)*q.x19+(3*q.x27+((-16)*q.x4+(28*q.x6+(-3)*q.x8))))))))))))<=0;dsimp only [q];linarith only [e]) (by have e:=bill ⟨-54400000,-161600000,46800000,34000000,-34800000,-46000000,11600000,62800000,0,0,0,-7200000⟩ (by exact⟨by intro h;decide,Or.inr (Or.inl rfl)⟩);norm_num [T60.EvenLine74.total] at e;change (120586240+((-58)*q.cr+((-314)*q.joint+((-117)*q.x10+((-230)*q.x14+(4*q.x15+((-170)*q.x17+(115*q.x18+((-293)*q.x19+((-18)*q.x27+((-500)*q.x4+((-228)*q.x5+(808*q.x6+18*q.x8)))))))))))))<=0;dsimp only [q];linarith only [e]) (uATb q band) a9 a20 a30 y6 y5 z6 z9 j1 (ugC q bad) y9 y1 z3 y2 y3 y7 z1 y8 w8 y4 H4 L0
 ·by_contra! bad
  exact uB12 (z:=q) (atom11130 q gate.crossEven73x77) (uAZo q le) (payR3015076000 q (by simpa only [q,y0] using prices)) (boost77x39634 q (by simpa only [q,mul_zero,add_zero] using prices)) (payR4016219000 q (by simpa only [q,y0] using prices)) (LF6133 q (by simpa only [q,y0] using prices)) a12 a30 w1 y6 y5 z6 w9 j1 H0 (ugE q bad) y9 y1 z3 y2 y3 y7 z1 y8 w8 y4 z2 L0 h3 H8 J1
 ·by_contra! bad
  exact uBtN (z:=q) (atom12 q gate.cross3) (uiz q b.r3) (atom19 q gate.short41b) (atom30 q fine512) (ueb q band.cap) (give32 q (by simpa only [q,y0] using prices)) (boost77x39634 q (by simpa only [q,mul_zero,add_zero] using prices)) (LF5173 q (by simpa only [q,mul_zero,add_zero] using prices)) a10 a13 w1 y6 y5 z6 w9 j1 H0 (ugB q bad) Q9 y9 y1 z3 y2 y3 y7 z1 y8 w8 y4 z2 L0 h3 H8 G9 S3 j7 L4
 ·by_contra! bad
  have h4:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have J3:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have p3:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  exact uB13 (z:=q) (payR3015076000 q (by simpa only [q,y0] using prices)) (atom4823 q p3) (atom18 q gate.short63) (ud3 q b.p8) (give86 q (by simpa only [q,y0] using prices)) (LF6133 q (by simpa only [q,y0] using prices)) (LF6134 q (by simpa only [q,y0] using prices)) a9 (uf5 q le_rfl) (LF5172 q (by simpa only [q,y0] using prices)) (LF5173 q (by simpa only [q,y0] using prices)) y9 a30 (BF8042 q band) a20 z7 z4 y6 y5 z6 j1 H0 (uhRWide q b.n3 p3) y1 z3 y2 y3 y7 y8 w8 y4 z5 L0 H8 S3
 ·by_contra! bad
  obtain⟨badL,badR⟩:=bad
  exact uB14 (z:=q) (payR3015076000 q (by simpa only [q,y0] using prices)) (payR4016219000 q (by simpa only [q,y0] using prices)) (LF6133 q (by simpa only [q,y0] using prices)) (lift78x232180 q (by simpa only [q,y0] using prices)) h3 (LF5169 q (by simpa only [q,y0] using prices)) (boost77x39634 q (by simpa only [q,mul_zero,add_zero] using prices)) (atom140972 q gate.crossRear9) w9 (guard77x9640 q gate.nqFour76) (boost77x39635 q (by simpa only [q,mul_zero,add_zero] using prices)) w1 y6 z6 H0 (LF5170 q (by simpa only [q,y0] using prices)) (u2A q geo.tr.1) a13 j1 z5 (LF5171 q (by simpa only [q,y0] using prices)) (give86 q (by simpa only [q,y0] using prices)) (uf5 q le_rfl) a12 a30 y5 z9 (umf q badR) (ugj q badL) y9 y1 z3 y2 y3 y7 z1 y8 w8 y4 z2 L0 L3 H8
theorem uCYD {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have p4:x 11+4<=x 1+x 13\/x 11+2<=2*x 12+2*x 13:=by
  rcases geo.degrees.shifted with e|e
  ·left
   unfold terminalSmall.ut8 at e
   linear_combination e
  ·right
   unfold terminalSmall.umR at e
   linear_combination e
 have fst:2*(x 17+x 14)<=2*x 16+x 1-4\/4*(x 17+x 14)<=4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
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
 have a19:=atom19 q gate.short41b
 have a30:=atom30 q fine512
 have a35:=atom35 q fit.volume
 have a43:=atom43 q fit.area
 have z7:=udf q b.p15
 have z4:=udr q b.p10
 have w1:=ug9 q b.p12
 have w7:=ud8 q r.r0
 have H3:=uen q r.r4
 have y6:=ueo q b.p11
 have y5:=ueR q b.p17
 have w2:=ueE q r.r6
 have w6:=uk5 q r.r7
 have j1:=um3 q cut
 have H0:=un3 q mn
 have H9:=u3r q ri
 have y9:=uej q band.cc
 have y1:=udW q r.dn
 have j9:=uf5 q r.tn
 have p1:=ugu q r.ht
 have y2:=udy q r.un
 have H1:=ujs q r.ixn
 have p5:=ufd q r.ha
 have z8:=ueb q band.cap
 have p6:=ufe q r.sn
 have y3:=udX q b.p9
 have y7:=udY q b.p16
 have z1:=uhS q b.p13
 have y8:=ueC q b.p14
 have J5:=uqA q b.hz
 have y4:=udh q b.n0
 have z5:=ueh q b.n1
 have z2:=udt q b.n3
 have G4:=give86 q prices
 have K5:=uAxO q prices
 have K6:=uAxP q prices
 have K8:=uAxl q prices
 have X4:=uAyc q prices
 have X6:=uAyj q prices
 have D7:=uAgV q prices
 have H8:=uAgg q prices
 have G9:=uAzC q prices
 have S3:=uAzK q prices
 have H2:=uwu q fst
 have j7:=uwv q p4
 have Q3:=uAvm q geo.tr.1
 have M0:=uCGI q band
 have N8:=uATc q geo.tr.2
 constructor
 ·by_contra! bad
  exact done60 (z:=q) (udr q b.p10) (ugD147 q (w0 mv.dn bad)) (uf5 q r.tn) (uqA q b.hz) (boost77x39634 q prices) (LF6134 q prices) (atom6800000 q gate.new6800000) (uAev q geo.tr.2) (uwv q p4) (uADr q r.r1) Q3 (ugD78a q mv.dn mv.tn (w0 mv.dn bad)) (BF9041 q band) (uz4 q r.r5) S3 (LF6133 q prices) (guard77x9640 q gate.nqFour76) (ugD77a q mv.dn mv.tn (w0 mv.dn bad)) (u2A q geo.tr.1) (LF5170 q prices) (LF6128 q prices) (LF6129 q prices) z5 (LF5168 q prices) (LF5172 q prices) y3 y9 (uiY q bound) H1 (LF5173 q prices) a30 M0 a10 (atom11 q gate.crossFour73) w7 H3 y5 w2 w6 j1 H0 (ugDOld77 q mv.dn mv.tn (w0 mv.dn bad)) y1 p1 y2 p5 z8 p6 y7 z1 y8 y4 z2 G9
 ·by_contra! bad
  exact done61 (z:=q) (uf5 q r.tn) (boost77x39634 q prices) (LF5173 q prices) a19 a30 (uiy q b.r0) (uiz q b.r3) z8 z5 (LF5169 q prices) a8 a43 y6 y5 w2 w6 j1 H0 (ugb q bad) H9 y1 y2 H1 y3 y7 z1 y8 z2 G4 H8 S3
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done62 (z:=q) (payR3015076000 q prices) (ueb q band.cap) (boost77x39634 q prices) (LF5173 q prices) (LF6129 q prices) (LF6133 q prices) (boost77x29015 q prices) (BF8051 q band) (LF6203 q prices) (LF6163 q prices) (uiy q b.r0) (LF5271 q prices) (LF5170 q prices) (LF5171 q prices) y4 (by change ((-1)*q.x20+((-1)*q.x27+q.x8))<=0;dsimp only [q];ring_nf<;>norm_num) (give87 q prices rfl (by dsimp only[q];linarith only[ht,hu])) (LF5169 q prices) (uiz q b.r3) a8 a19 a30 a35 z7 z4 w1 y6 y5 w2 w6 j1 H0 y9 y1 j9 y2 H1 y3 y7 z1 y8 J5 z5 z2 G4 K5 K6 K8 X4 X6 D7 H8 S3 H2 j7 M0 Q3 N8 (utf q b.n0 ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have fst:2*(x 17+x 14)<=2*x 16+x 1-4\/4*(x 17+x 14)<=4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
    rcases mv.roof.fst with e|e
    ·left
     linear_combination e+mv.roof.low
    ·right
     linear_combination e+3*mv.roof.low
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have fine512:=band.fine512 (by decide)
   have a13:=atom13 q gate.crossEven73
   have a17:=atom17 q failB
   have a30:=atom30 q fine512
   have z4:=udr q b.p10
   have w1:=ug9 q b.p12
   have w7:=ud8 q r.r0
   have y6:=ueo q b.p11
   have y5:=ueR q b.p17
   have w2:=ueE q r.r6
   have w6:=uk5 q r.r7
   have j1:=um3 q cut
   have j6:=uft q boost0
   have y9:=uej q band.cc
   have y1:=udW q r.dn
   have J9:=uiY q bound
   have S6:=uid q gm
   have y2:=udy q r.un
   have j2:=ug3 q jn
   have S7:=umJ q ln
   have y3:=udX q b.p9
   have y7:=udY q b.p16
   have y8:=ueC q b.p14
   have y4:=udh q b.n0
   have z5:=ueh q b.n1
   have z2:=udt q b.n3
   have G4:=give86 q prices
   have K5:=uAxO q prices
   have K8:=uAxl q prices
   have X4:=uAyc q prices
   have X6:=uAyj q prices
   have D7:=uAgV q prices
   have H8:=uAgg q prices
   have H2:=uwu q fst
   have N9:=uAvn q band
   by_contra! bad
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   exact done63 (z:=q) (uiz q b.r3) (ueb q band.cap) (LF6129 q prices) (atom180627 q failB) (LF6133 q prices) (boost77x29015 q prices) (boost77x39634 q prices) (LF6163 q prices) (LF6164 q prices) (atom4817 q failB) (atom11 q gate.crossFour73) (uwd q b.r2) (uiy q b.r0) (LF5169 q prices) (LF5171 q prices) (atom12 q gate.cross3) (atom6 q bad6) (LF5272 q prices) (LF5170 q prices) (BF8051 q band) (atom2 q bad3) (atom3 q bad4) (atom7 q bad7) a13 a17 a30 z4 w1 w7 y6 y5 w2 w6 j1 j6 y9 y1 J9 S6 y2 j2 S7 y3 y7 y8 y4 z5 z2 G4 K5 K8 X4 X6 D7 H8 H2 N9
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a9:=atom9 q gate.crossPlus73
   have a10:=atom10 q gate.crossFour68
   have a17:=atom17 q failB
   have a43:=atom43 q fit.area
   have w7:=ud8 q r.r0
   have H3:=uen q r.r4
   have w2:=ueE q r.r6
   have w6:=uk5 q r.r7
   have j1:=um3 q cut
   have H0:=un3 q mn
   have j6:=uft q boost0
   have y1:=udW q r.dn
   have y2:=udy q r.un
   have L6:=uiE q gn
   have p5:=ufd q r.ha
   have j2:=ug3 q jn
   have z8:=ueb q band.cap
   have L7:=uge q lm
   have p6:=ufe q r.sn
   have y7:=udY q b.p16
   have z1:=uhS q b.p13
   have y8:=ueC q b.p14
   have y4:=udh q b.n0
   have K6:=uAxP q prices
   have h3:=uAyC q prices
   have D7:=uAgV q prices
   by_contra! bad
   exact done64 (z:=q) (boost77x29015 q prices) (payR3015076000 q prices) (uqA q b.hz) (atom792411 q failB) (atom27 q fit.size) (uz4 q r.r5) (ueR q b.p17) (udX q b.p9) (atom4817 q failB) (LF6133 q prices) (guard77x9640 q gate.nqFour76) (boost77x39634 q prices) (boost77x39635 q prices) (atom12 q gate.cross3) (by change (2+(2*q.ix+((-1)*q.x1+q.x9)))<=0;dsimp only [q];linarith only [mv.roof.lbs]) (udf q b.p15) (uAyc q prices) (ujf q b.p13) (uADr q mv.roof.lphi) (uej q band.cc) (LF5171 q prices) (urv q mv.roof.ldeg) (uiN q b.p16) (uwu q fst) (uwv q p4) (uAvm q geo.tr.1) (uCGI q band) (uATc q geo.tr.2) (uwd q b.r2) (uiY q bound) (uf5 q r.tn) (atom30 q fine512) (h6 q fit.low) (h7 q fit.width) (h5 q fit.range) (LF5170 q prices) a9 a10 a17 a43 w7 H3 w2 w6 j1 H0 (ugM q bad) j6 y1 y2 L6 p5 j2 z8 L7 p6 y7 z1 y8 y4 K6 h3 D7
theorem uDfU {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:upy x) (le:uo1 x)
 (aux:T60.uAYk 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) z (x 15) (x 16) (x 17) (x 19))
 (w:upH .even 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
 obtain⟨joint,cr,band,⟨flat,bill⟩,prices⟩:=aux.2.1 (by decide)
 let xr:ℚ:=0
 let sr:ℚ:=0
 have fee:Fee53 .even ((x 18-x 19)/2) (x 15-2*x 19) 0 sr:=rfl
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have H5:F9045 q:=by cases flat with | false=>right;have e:=bill ⟨0,0,0,50000000,0,0,0,0,-50000000,50000000,50000000,-100000000⟩ (by exact⟨by intro h;first | contradiction | decide,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (1048578+((-4)*q.x15+((-2)*q.x16+((-3)*q.x17+(2*q.x18+(q.x19+((-2)*q.x27+((-4)*q.x4+((-4)*q.x5+2*q.x8)))))))))<=0;dsimp only [q];linarith only [e] | true=>left;have e:=bill ⟨-100000000,0,25000000,25000000,0,-25000000,25000000,0,0,0,-50000000,0⟩ (by exact⟨by intro h;first | contradiction | decide,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (1048576+((-2)*q.cr+((-1)*q.x10+((-2)*q.x14+((-2)*q.x15+((-2)*q.x17+(q.x18+(q.x19+(4*q.x27+(-8)*q.x4)))))))))<=0;dsimp only [q];linarith only [e]
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have h9:=band.triple64x73 rfl
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a65:=atom65 q h9
 have z7:=udf q b.p15
 have z4:=udr q b.p10
 have y6:=ueo q b.p11
 have y5:=ueR q b.p17
 have z6:=uiy q b.r0
 have w9:=uoP q b.r1
 have z9:=uiz q b.r3
 have p7:=ume q cut
 have S5:=uph q mn
 have y9:=uej q band.cc
 have y1:=udW q (le_refl 0)
 have z3:=ui6 q ht
 have y2:=udy q (le_refl 0)
 have z8:=ueb q band.cap
 have y3:=udX q b.p9
 have y7:=udY q b.p16
 have z1:=uhS q b.p13
 have y8:=ueC q b.p14
 have w8:=uuE q rfl
 have j3:=ug5 q rfl
 have y4:=udh q b.n0
 have z5:=ueh q b.n1
 have z2:=udt q b.n3
 have D3:=give37 q (by simpa only [q,y0] using prices)
 have G2:=give61 q (by simpa only [q,y0] using prices)
 have K0:=give62 q (by simpa only [q,y0] using prices)
 have G3:=give79 q (by simpa only [q,y0] using prices)
 have K1:=give91 q (by simpa only [q,y0] using prices) rfl
 have G5:=uCIg q (by simpa only [q,y0] using prices)
 have G6:=uCIj q (by simpa only [q,y0] using prices)
 have M7:=uCIp q (by simpa only [q,y0] using prices) rfl
 have L1:=uCKn q (by simpa only [q,y0] using prices) rfl (by norm_num [q])
 have L2:=uAxX q (by simpa only [q,y0] using prices)
 have J0:=uAx7 q (by simpa only [q,y0] using prices)
 have J7:=uCLy q (by simpa only [q,y0] using prices)
 constructor
 ·by_contra! bad
  exact uB15 (z:=q) (atom10 q gate.crossFour68) (payR3013744000 q (by simpa only [q,y0] using prices)) (ueb q band.cap) (give79 q (by simpa only [q,y0] using prices)) (atom8 q gate.cross15) z2 D3 (give92 q (by simpa only [q,y0] using prices)) a9 a19 a65 y6 y5 z6 z9 p7 (ugS q bad) y9 y1 z3 y2 y3 y7 z1 w8 y4 K1 L1 J0
 ·by_contra! bad
  exact uB16 (z:=q) (payR3013744000 q (by simpa only [q,y0] using prices)) (ueb q band.cap) (give79 q (by simpa only [q,y0] using prices)) a9 a20 a65 y6 y5 z6 z9 p7 (uf9 q bad) y9 y1 y2 y3 y7 z1 y4 z5 G2 K0 L2
 ·by_contra! bad
  exact uB17 (z:=q) (atom11130 q gate.crossEven73x77) (uoP q b.r1) (payR3013744000 q (by simpa only [q,y0] using prices)) (payR3021174000 q (by simpa only [q,y0] using prices)) (uAxX q (by simpa only [q,y0] using prices)) (by have e75:=ri;unfold upy qDegree uDegree yDegree at e75;change (41943040+((-40)*q.x10+((-80)*q.x14+((-45)*q.x15+((-60)*q.x17+(30*q.x18+((-200)*q.x4+((-184)*q.x5+176*q.x6))))))))<=0;dsimp only [q];linarith only [e75]) z7 z4 (ug9 q b.p12) (ujf q b.p13) H5 (atom12 q gate.cross3) y4 (uAxJ q (by simpa only [q,y0] using prices)) J0 J7 (uf5 q le_rfl) (LF5174 q (by simpa only [q,y0] using prices)) S5 y8 (BF8022 q band) (BF8030 q band) (BF8043 q gate.crossEven75) a13 (atom34 q bad) a65 y6 y5 z6 z9 p7 y9 y1 z3 y2 z8 y3 y7 z1 w8 z5 z2 G6 L1
 ·by_contra! bad
  exact uB18 (z:=q) (atom10 q gate.crossFour68) (payR3013744000 q (by simpa only [q,y0] using prices)) (give79 q (by simpa only [q,y0] using prices)) y8 y4 D3 (LF5177 q (by simpa only [q,y0] using prices)) (LF6142 q (by simpa only [q,y0] using prices)) (by have e:=bill ⟨-65000000,-167500000,48750000,35000000,-51250000,-47500000,11250000,65000000,0,0,0,-2500000⟩ (by exact⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.EvenLine74.total] at e;change (39845888+((-18)*q.cr+((-104)*q.joint+((-39)*q.x10+((-76)*q.x14+(26*q.x15+((-56)*q.x17+(38*q.x18+((-146)*q.x19+((-2)*q.x27+((-160)*q.x4+((-56)*q.x5+(268*q.x6+2*q.x8)))))))))))))<=0;dsimp only [q];linarith only [e]) (by have e:=bill ⟨-100000000,-175000000,50000000,37500000,-87500000,-50000000,12500000,175000000,0,0,0,37500000⟩ (by exact⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.EvenLine74.total] at e;change (4194304+((-2)*q.cr+((-28)*q.joint+((-4)*q.x10+((-8)*q.x14+(8*q.x15+((-6)*q.x17+(4*q.x18+((-26)*q.x19+(3*q.x27+((-16)*q.x4+(28*q.x6+(-3)*q.x8))))))))))))<=0;dsimp only [q];linarith only [e]) (BF8022 q band) (quadPrice76 q band) (octPrice77 q band) (atom8 q gate.cross15) a19 (uAxJ q (by simpa only [q,y0] using prices)) a9 a65 y6 y5 z6 z9 p7 (ugA q bad) y9 y1 z3 y2 z8 y3 y7 z1 j3 G2 K1 L1 L2
 ·by_contra! bad
  exact uB19 (z:=q) (ug9 q b.p12) (payR3013744000 q (by simpa only [q,y0] using prices)) (payR3021174000 q (by simpa only [q,y0] using prices)) (udX q b.p9) (ueh q b.n1) (LF6142 q (by simpa only [q,y0] using prices)) (u2A q geo.tr.1) (octPrice77 q band) (uwd q b.r2) S5 y8 D3 J7 (atom140972 q gate.crossRear9) (BF8022 q band) (quadPrice76 q band) (atom11 q gate.crossFour73) a65 y6 y5 z6 w9 z9 p7 (ugL q bad) y9 y1 z3 y2 z8 y7 z1 w8 y4 G3 L1 L2
 ·by_contra! bad
  exact uB2A (z:=q) (payR3013744000 q (by simpa only [q,y0] using prices)) (payR3021174000 q (by simpa only [q,y0] using prices)) (payR3021176000 q (by simpa only [q,y0] using prices)) (ueh q b.n1) (atom140972 q gate.crossRear9) (BF9003 q geo.tr.2) (atom11130 q gate.crossEven73x77) (atom12 q gate.cross3) (uwd q b.r2) J7 (by have e75:=ri;unfold upy qDegree uDegree yDegree at e75;change (41943040+((-40)*q.x10+((-80)*q.x14+((-45)*q.x15+((-60)*q.x17+(30*q.x18+((-200)*q.x4+((-184)*q.x5+176*q.x6))))))))<=0;dsimp only [q];linarith only [e75]) z7 z4 (ug9 q b.p12) (ujf q b.p13) L2 H5 w9 z8 y4 (uf5 q le_rfl) (uAxJ q (by simpa only [q,y0] using prices)) (LF5174 q (by simpa only [q,y0] using prices)) S5 y8 (BF8022 q band) (BF8030 q band) (BF8043 q gate.crossEven75) a13 a65 y6 y5 z6 z9 p7 (ugK q bad) y9 y1 z3 y2 y3 y7 z1 w8 z2 G3 G5 G6 L1
 ·by_contra! bad
  exact uB2B (z:=q) (atom11130 q gate.crossEven73x77) (uoP q b.r1) (atom140972 q gate.crossRear9) (payR3013744000 q (by simpa only [q,y0] using prices)) (payR3021174000 q (by simpa only [q,y0] using prices)) (payR3021176000 q (by simpa only [q,y0] using prices)) (ud3 q b.p8) S5 (boost77x160742 q (by simpa only [q,mul_zero,add_zero] using prices)) (by have e75:=ri;unfold upy qDegree uDegree yDegree at e75;change (41943040+((-40)*q.x10+((-80)*q.x14+((-45)*q.x15+((-60)*q.x17+(30*q.x18+((-200)*q.x4+((-184)*q.x5+176*q.x6))))))))<=0;dsimp only [q];linarith only [e75]) z7 z4 (ug9 q b.p12) L2 (ujf q b.p13) G3 (BF9017 q gate.crossEven75) H5 (atom12 q gate.cross3) z5 z2 J0 J7 (uf5 q le_rfl) (uAxJ q (by simpa only [q,y0] using prices)) (LF5174 q (by simpa only [q,y0] using prices)) y8 (BF8022 q band) (BF8030 q band) a13 a65 y6 y5 z6 z9 p7 (ugJ q bad) y9 y1 z3 y2 z8 y3 y7 z1 w8 y4 G5 G6 L1
 ·by_contra! bad
  exact uB2C (z:=q) (atom10 q gate.crossFour68) (payR3013744000 q (by simpa only [q,y0] using prices)) (udt q b.n3) a11 (by have e:=bill ⟨-65000000,-167500000,48750000,35000000,-51250000,-47500000,11250000,65000000,0,0,0,-2500000⟩ (by exact⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.EvenLine74.total] at e;change (39845888+((-18)*q.cr+((-104)*q.joint+((-39)*q.x10+((-76)*q.x14+(26*q.x15+((-56)*q.x17+(38*q.x18+((-146)*q.x19+((-2)*q.x27+((-160)*q.x4+((-56)*q.x5+(268*q.x6+2*q.x8)))))))))))))<=0;dsimp only [q];linarith only [e]) (by have e:=bill ⟨-100000000,-175000000,50000000,37500000,-87500000,-50000000,12500000,175000000,0,0,0,37500000⟩ (by exact⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.EvenLine74.total] at e;change (4194304+((-2)*q.cr+((-28)*q.joint+((-4)*q.x10+((-8)*q.x14+(8*q.x15+((-6)*q.x17+(4*q.x18+((-26)*q.x19+(3*q.x27+((-16)*q.x4+(28*q.x6+(-3)*q.x8))))))))))))<=0;dsimp only [q];linarith only [e]) a13 w8 L1 L2 J7 (give92 q (by simpa only [q,y0] using prices)) a19 J0 (LF5177 q (by simpa only [q,y0] using prices)) (uf5 q le_rfl) (atom8 q gate.cross15) (BF9015 q band) (BF9016 q band) H5 a9 a65 y6 y5 z6 z9 p7 (ugC q bad) y9 y1 z3 y2 z8 y3 y7 z1 j3 y4 D3 G2 K1
 ·by_contra! bad
  exact uB2D (z:=q) (atom11130 q gate.crossEven73x77) (uoP q b.r1) (atom140972 q gate.crossRear9) (payR3013744000 q (by simpa only [q,y0] using prices)) (payR3021174000 q (by simpa only [q,y0] using prices)) (payR3021176000 q (by simpa only [q,y0] using prices)) (payR3022298000 q (by simpa only [q,y0] using prices)) (ueb q band.cap) (give79 q (by simpa only [q,y0] using prices)) (LF6142 q (by simpa only [q,y0] using prices)) (atom12 q gate.cross3) y6 a13 z6 p7 S5 (ui6 q rfl) (ug9 q b.p12) (BF8003 q geo.tr.1) (atom11 q gate.crossFour73) a65 y5 z9 (ugE q bad) y9 y1 y2 y3 y7 z1 y8 w8 y4 z2 G5 L1 L2 J0 J7
 ·by_contra! bad
  exact uBtO (z:=q) (payR3013744000 q (by simpa only [q,y0] using prices)) (LF6142 q (by simpa only [q,y0] using prices)) (guard77x9640 q gate.nqFour76) (atom11 q gate.crossFour73) y6 z6 w9 p7 (uqA q b.hz) J7 (uAxJ q (by simpa only [q,y0] using prices)) (uf5 q le_rfl) (atom12 q gate.cross3) (ug9 q b.p12) a13 (give92 q (by simpa only [q,y0] using prices)) (BF8003 q geo.tr.1) a10 a65 y5 z9 (ugB q bad) y9 y1 z3 y2 y3 y7 z1 y8 j3 y4 z2 K0 M7 L1 J0
 ·by_contra! bad
  have h4:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have J3:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have p3:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  exact uB2E (z:=q) (atom10 q gate.crossFour68) a19 (ud3 q b.p8) (atom4823 q p3) (guard77x9642 q gate.cross22) a13 w8 L1 J7 z1 K0 (LF6142 q (by simpa only [q,y0] using prices)) (give92 q (by simpa only [q,y0] using prices)) (ug9 q b.p12) (uwd q b.r2) (ujf q b.p13) (BF9000 q (by rcases geo.degrees.first with e|e;left;unfold terminalSmall.uAoe at e;linarith only[e];right;unfold terminalSmall.uAof at e;linarith only[e])) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9003 q geo.tr.2) (BF9016 q band) (BF9008 q band) H5 (uf5 q le_rfl) (LF5177 q (by simpa only [q,y0] using prices)) a9 a20 a65 z7 z4 y6 y5 z6 p7 S5 (uhRWide q b.n3 p3) y1 z3 y2 y3 y7 y4 z5 G2 L2
 ·by_contra! bad
  obtain⟨badL,badR⟩:=bad
  exact uB2F (z:=q) (payR3013744000 q (by simpa only [q,y0] using prices)) (payR3021174000 q (by simpa only [q,y0] using prices)) (payR3021176000 q (by simpa only [q,y0] using prices)) (ueb q band.cap) (atom6800003 q gate.new6800003) D3 J0 (atom11130 q gate.crossEven73x77) (boost77x160742 q (by simpa only [q,mul_zero,add_zero] using prices)) (by have e:=bill ⟨-65000000,-167500000,48750000,35000000,-51250000,-47500000,11250000,65000000,0,0,0,-2500000⟩ (by exact⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.EvenLine74.total] at e;change (39845888+((-18)*q.cr+((-104)*q.joint+((-39)*q.x10+((-76)*q.x14+(26*q.x15+((-56)*q.x17+(38*q.x18+((-146)*q.x19+((-2)*q.x27+((-160)*q.x4+((-56)*q.x5+(268*q.x6+2*q.x8)))))))))))))<=0;dsimp only [q];linarith only [e]) (quadPrice76 q band) (octPrice77 q band) (fourGrid78 q band) (split145002 q gate.cross145002) (guard77x9640 q gate.nqFour76) (atom140972 q gate.crossRear9) w9 (u2A q geo.tr.1) y6 z6 p7 S5 z2 (uAxJ q (by simpa only [q,y0] using prices)) (by have e75:=ri;unfold upy qDegree uDegree yDegree at e75;change (41943040+((-40)*q.x10+((-80)*q.x14+((-45)*q.x15+((-60)*q.x17+(30*q.x18+((-200)*q.x4+((-184)*q.x5+176*q.x6))))))))<=0;dsimp only [q];linarith only [e75]) (atom12 q gate.cross3) (ug9 q b.p12) (uwd q b.r2) H5 y4 G3 (LF5174 q (by simpa only [q,y0] using prices)) a13 a65 y5 z9 (umf q badR) (ugj q badL) y9 y1 z3 y2 y3 y7 z1 y8 w8 z5 G5 G6 L1 J7
theorem uCYE {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:upy x) (le:uo1 x)
 (aux:T60.uAYk 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) z (x 15) (x 16) (x 17) (x 19))
 (w:upH .even 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain⟨joint,cr,band,⟨flat,bill⟩,prices⟩:=aux.2.1 (by decide)
 let xr:ℚ:=0
 let sr:ℚ:=0
 have fee:Fee53 .even ((x 18-x 19)/2) (x 15-2*x 19) 0 sr:=rfl
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have H5:F9045 q:=by cases flat with | false=>right;have e:=bill ⟨0,0,0,50000000,0,0,0,0,-50000000,50000000,50000000,-100000000⟩ (by exact⟨by intro h;first | contradiction | decide,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (1048578+((-4)*q.x15+((-2)*q.x16+((-3)*q.x17+(2*q.x18+(q.x19+((-2)*q.x27+((-4)*q.x4+((-4)*q.x5+2*q.x8)))))))))<=0;dsimp only [q];linarith only [e] | true=>left;have e:=bill ⟨-100000000,0,25000000,25000000,0,-25000000,25000000,0,0,0,-50000000,0⟩ (by exact⟨by intro h;first | contradiction | decide,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (1048576+((-2)*q.cr+((-1)*q.x10+((-2)*q.x14+((-2)*q.x15+((-2)*q.x17+(q.x18+(q.x19+(4*q.x27+(-8)*q.x4)))))))))<=0;dsimp only [q];linarith only [e]
 have fst:2*(x 17+x 14)<=2*x 16+x 1-4\/4*(x 17+x 14)<=4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
  rcases mv.roof.fst with e|e
  ·left
   linear_combination e+mv.roof.low
  ·right
   linear_combination e+3*mv.roof.low
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have h9:=band.triple64x73 rfl
 have J2:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a19:=atom19 q gate.short41b
 have a35:=atom35 q fit.volume
 have a65:=atom65 q h9
 have z7:=udf q b.p15
 have z4:=udr q b.p10
 have w1:=ug9 q b.p12
 have w7:=ud8 q r.r0
 have y6:=ueo q b.p11
 have y5:=ueR q b.p17
 have w2:=ueE q r.r6
 have w6:=uk5 q r.r7
 have p7:=ume q cut
 have H9:=u3r q ri
 have y9:=uej q band.cc
 have y1:=udW q r.dn
 have S8:=ujr q J2
 have p1:=ugu q r.ht
 have y2:=udy q r.un
 have H1:=ujs q r.ixn
 have p5:=ufd q r.ha
 have z8:=ueb q band.cap
 have p6:=ufe q r.sn
 have y3:=udX q b.p9
 have y7:=udY q b.p16
 have z1:=uhS q b.p13
 have j3:=ug5 q rfl
 have J5:=uqA q b.hz
 have y4:=udh q b.n0
 have z5:=ueh q b.n1
 have z2:=udt q b.n3
 have C5:=uCIq q prices
 have D4:=uAxJ q prices
 have L2:=uAxX q prices
 have D6:=uAf9 q prices
 have J0:=uAx7 q prices
 have X0:=uAyF q prices
 have X7:=uAyk q prices
 have H2:=uwu q fst
 constructor
 ·by_contra! bad
  exact done65 (z:=q) (atom12 q gate.cross3) (payR3022298000 q prices) (LF6142 q prices) D4 (BF9002 q geo.tr.1) (ugD187a q mv.dn (w0 mv.dn bad)) (ue8 q r.r3) (uADr q r.r1) (uz4 q r.r5) (uen q r.r4) H9 (ueC q b.p14) z5 (LF5177 q prices) (guard77x9640 q gate.nqFour76) H2 (uAAn q geo.tr.2) (usA q geo.tr.2) (u2A q geo.tr.1) (uCFM q band) (BF8004 q geo.tr.2) (BF8020 q mv.roof.sh) (BF8022 q band) z8 (LF6258 q prices) a10 (atom11 q gate.crossFour73) a65 w7 y5 w2 w6 p7 (ugDOld77 q mv.dn mv.tn (w0 mv.dn bad)) y9 y1 p1 y2 p5 p6 y3 y7 z1 y4 z2 L2 J0
 ·by_contra! bad
  exact done66 (z:=q) (uiy q b.r0) (uiz q b.r3) p1 D4 (atom8 q gate.cross15) a10 a35 a65 y6 y5 w6 p7 (ugb q bad) H9 y9 y1 y2 H1 z8 y3 y7 z1 z5 z2 C5 L2
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done67 (z:=q) (payR3013478000 q prices) (payR3013744000 q prices) (atom8 q gate.cross15) (by have e:=bill ⟨26400000,-174400000,49600000,37600000,-87200000,-50400000,13600000,86400000,0,0,0,13600000⟩ (by exact⟨by intro h;decide,rfl,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (66060288+((-34)*q.cr+((-216)*q.joint+((-62)*q.x10+((-126)*q.x14+(124*q.x15+((-94)*q.x17+(63*q.x18+((-405)*q.x19+(17*q.x27+((-250)*q.x4+((-316)*q.x5+(436*q.x6+(-17)*q.x8)))))))))))))<=0;dsimp only [q];linarith only [e]) (ueC q b.p14) (guard77x9640 q gate.nqFour76) (BF9005 q band) (BF9008 q band) (BF9015 q band) (BF9016 q band) (BF8020 q mv.roof.sh) (uiy q b.r0) (uiz q b.r3) (uf5 q mv.tn) (atom12 q gate.cross3) z2 J0 (atom43 q fit.area) (by change ((-108829)+(q.x1+((-1)*q.x27+(q.x4+q.x5))))<=0;dsimp only [q];linarith only [fit.gap]) (h7 q fit.width) (LF5177 q prices) (BF9015 q band) (BF9016 q band) H5 a10 a19 a35 a65 z7 z4 w1 y6 y5 w2 w6 p7 y9 y1 S8 y2 H1 z8 y3 y7 z1 j3 J5 z5 C5 D4 D6 X0 X7 H2 (uhm q b.n0 ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have fst:2*(x 17+x 14)<=2*x 16+x 1-4\/4*(x 17+x 14)<=4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
    rcases mv.roof.fst with e|e
    ·left
     linear_combination e+mv.roof.low
    ·right
     linear_combination e+3*mv.roof.low
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have h9:=band.triple64x73 rfl
   have a11:=atom11 q gate.crossFour73
   have a17:=atom17 q failB
   have a65:=atom65 q h9
   have z4:=udr q b.p10
   have w1:=ug9 q b.p12
   have w7:=ud8 q r.r0
   have y6:=ueo q b.p11
   have y5:=ueR q b.p17
   have w2:=ueE q r.r6
   have w6:=uk5 q r.r7
   have p7:=ume q cut
   have j6:=uft q boost0
   have y9:=uej q band.cc
   have y1:=udW q r.dn
   have J9:=uiY q bound
   have S6:=uid q gm
   have j2:=ug3 q jn
   have z8:=ueb q band.cap
   have S7:=umJ q ln
   have y3:=udX q b.p9
   have y7:=udY q b.p16
   have D6:=uAf9 q prices
   have X0:=uAyF q prices
   have X7:=uAyk q prices
   have H2:=uwu q fst
   by_contra! bad
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   exact done68 (z:=q) (atom0 q bad5) (uiy q b.r0) (ugu q r.ht) (ueC q b.p14) (atom4817 q failB) (LF6142 q prices) (guard77x9640 q gate.nqFour76) (BF9005 q band) (BF9015 q band) (BF9016 q band) (atom2 q bad3) (atom4 q bad2) (atom6 q bad6) (atom11 q gate.crossFour73) a17 a65 z4 w1 w7 y6 y5 w2 w6 p7 j6 y9 y1 J9 S6 j2 z8 S7 y3 y7 D6 X0 X7 H2
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have h9:=band.triple64x73 rfl
   have a10:=atom10 q gate.crossFour68
   have a17:=atom17 q failB
   have a35:=atom35 q fit.volume
   have a43:=atom43 q fit.area
   have a65:=atom65 q h9
   have w7:=ud8 q r.r0
   have w2:=ueE q r.r6
   have w6:=uk5 q r.r7
   have p7:=ume q cut
   have j6:=uft q boost0
   have y9:=uej q band.cc
   have y1:=udW q r.dn
   have p1:=ugu q r.ht
   have y2:=udy q r.un
   have L6:=uiE q gn
   have p5:=ufd q r.ha
   have j2:=ug3 q jn
   have L7:=uge q lm
   have p6:=ufe q r.sn
   have y3:=udX q b.p9
   have y7:=udY q b.p16
   have z1:=uhS q b.p13
   have y4:=udh q b.n0
   have M6:=give92 q prices
   have D4:=uAxJ q prices
   have D6:=uAf9 q prices
   by_contra! bad
   exact done69 (z:=q) (ueR q b.p17) (atom19 q gate.short41b) (payR3013744000 q prices) (ueb q band.cap) (ueC q b.p14) (udt q b.n3) (atom792411 q failB) (atom792429 q failB) (atom792431 q failB) (octPrice77 q band) (uiz q b.r3) (ulq q jt) (atom180591 q failB) a10 a17 a35 a43 a65 w7 w2 w6 p7 (ugM q bad) j6 y9 y1 p1 y2 L6 p5 j2 L7 p6 y3 y7 z1 y4 M6 D4 D6
theorem uDfV {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 {heavy:ℚ} (w:uiR .f 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23) heavy):Fits60 x z:=by
 obtain⟨joint,cr,xr,sr,band,fee,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have L5:=tight rfl
 norm_num at L5
 have fine512:=band.fine512 (by decide)
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a30:=atom30 q fine512
 have z7:=udf q b.p15
 have z4:=udr q b.p10
 have y6:=ueo q b.p11
 have y5:=ueR q b.p17
 have z6:=uiy q b.r0
 have z9:=uiz q b.r3
 have w3:=um4 q cut
 have w5:=unM q mn
 have w4:=uAR1 q L5
 have y1:=udW q (le_refl 0)
 have z3:=ui6 q ht
 have y2:=udy q (le_refl 0)
 have z8:=ueb q band.cap
 have y3:=udX q b.p9
 have y7:=udY q b.p16
 have p0:=ud3 q b.p8
 have z1:=uhS q b.p13
 have y8:=ueC q b.p14
 have y4:=udh q b.n0
 have z5:=ueh q b.n1
 have z2:=udt q b.n3
 have h0:=uAfm q (by simpa only [q,y0] using prices)
 have p2:=uAfo q (by simpa only [q,y0] using prices)
 have L9:=uCLe q (by simpa only [q,y0] using prices)
 have j4:=uAgQ q (by simpa only [q,y0] using prices)
 have h8:=uAgT q (by simpa only [q,y0] using prices)
 have j5:=uAyx q (by simpa only [q,y0] using prices)
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2G (z:=q) (payR24022568000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) (udh q b.n0) (uCLe q (by simpa only [q,y0] using prices)) (LF6202 q (by simpa only [q,y0] using prices)) (BF9003 q geo.tr.2) y5 (uiN q b.p16) (usA q geo.tr.2) (u2A q geo.tr.1) (uCFt q band) a19 z7 z4 y6 w3 w5 w4 (ugS q bad) y1 z3 y2 y3 (ubz q pos) p0 y8 z2 p2 h8 j5
  ·exact uB2H (z:=q) (payR24022568000 q (by simpa only [q,y0] using prices)) (udh q b.n0) (uCGD q band) (uf5 q (le_refl 0)) (ueI q band.xx) (LF6202 q (by simpa only [q,mul_zero,add_zero] using prices)) (uCFb q band) (uCFt q band) (BF8033 q band) a19 z7 z4 y6 y5 w3 w5 w4 (ugS q bad) y1 z3 y2 y3 p0 y8 z2 p2 h8 j5
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2I (z:=q) (payR12016429000 q (by simpa only [q,y0] using prices)) (ueR q b.p17) (uqA q b.hz) (uCLe q (by simpa only [q,y0] using prices)) (atom18 q gate.short63) z5 j4 (BF9010 q band) a20 a30 z7 z4 y6 w3 w5 w4 (uf9 q bad) y1 z3 y2 y3 (ubz q pos) p0 y8 y4 h0 j5
  ·exact uB2J (z:=q) (payR12016429000 q (by simpa only [q,y0] using prices)) (uiy q b.r0) (uej q band.cc) (udY q b.p16) (uqA q b.hz) (uCLe q (by simpa only [q,y0] using prices)) (atom18 q gate.short63) z5 j4 (BF9010 q band) a20 a30 z7 z4 y6 y5 w3 w5 w4 (uf9 q bad) y1 z3 y2 y3 p0 y8 y4 h0 j5
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2K (z:=q) a13 a30 (atom34 q bad) z7 z4 y6 w3 w5 w4 y1 z3 y2 y3 (ubz q pos) p0 y8 y4 z2 p2 L9
  ·exact uB2L (z:=q) (atom11130 q gate.crossEven73x77) a13 a30 (atom34 q bad) z7 z4 y6 y5 z6 w3 w5 w4 y1 z3 y2 y3 y7 y8 y4 z2 p2 L9
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2M (z:=q) (payR12016429000 q (by simpa only [q,y0] using prices)) (payR24022568000 q (by simpa only [q,y0] using prices)) (udh q b.n0) (atom9 q gate.crossPlus73) a19 (ug9 q b.p12) y5 (uiN q b.p16) (ujf q b.p13) (ueI q band.xx) (uqA q b.hz) (LF6202 q (by simpa only [q,y0] using prices)) (BF9002 q geo.tr.1) j4 (uCFb q band) a20 a30 z7 z4 y6 w3 w5 w4 (ugA q bad) y1 z3 y2 y3 (ubz q pos) p0 y8 p2 h8 j5
  ·exact uB2N (z:=q) (payR12016429000 q (by simpa only [q,y0] using prices)) (uiy q b.r0) (payR24022568000 q (by simpa only [q,y0] using prices)) (udY q b.p16) a19 (uej q band.cc) y4 (BF8033 q band) (half77 q band) (ueI q band.xx) (LF6202 q (by simpa only [q,mul_zero,add_zero] using prices)) (guard77x9642 q gate.cross22) (guard77x9640 q gate.nqFour76) (atom9 q gate.crossPlus73) (uqA q b.hz) j4 (uCFb q band) a20 a30 z7 z4 y6 y5 w3 w5 w4 (ugA q bad) y1 z3 y2 y3 p0 y8 p2 h8 j5
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2O (z:=q) (payR12016429000 q (by simpa only [q,y0] using prices)) (ueR q b.p17) (payR24022568000 q (by simpa only [q,y0] using prices)) (uAfo q (by simpa only [q,y0] using prices)) (uqG q geo.tr.1) (atom11130 q gate.crossEven73x77) (atom140972 q gate.crossRear9) (atom12 q gate.cross3) z5 j4 (uCFb q band) (atom11 q gate.crossFour73) a13 a30 z7 z4 y6 w3 w5 w4 (ugL q bad) y1 z3 y2 y3 (ubz q pos) p0 y8 y4 h0 j5
  ·exact uB2P (z:=q) (payR12016429000 q (by simpa only [q,y0] using prices)) (uiy q b.r0) (payR24022568000 q (by simpa only [q,y0] using prices)) (udY q b.p16) (uAfo q (by simpa only [q,y0] using prices)) (atom6800000 q gate.new6800000) (uCFt q band) (half1024Top79 q band) (atom11130 q gate.crossEven73x77) (atom140972 q gate.crossRear9) (atom12 q gate.cross3) (uej q band.cc) z5 j4 (LF6168 q (by simpa only [q,y0] using prices)) (uCFb q band) (atom11 q gate.crossFour73) a13 a30 z7 z4 y6 y5 w3 w5 w4 (ugL q bad) y1 z3 y2 y3 p0 y8 y4 h0 j5
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2Q (z:=q) (payR12016429000 q (by simpa only [q,y0] using prices)) (ueR q b.p17) (uiN q b.p16) (uqG q geo.tr.1) (uAvQ q geo.tr.2) (atom11130 q gate.crossEven73x77) (atom12 q gate.cross3) j5 (uCFb q band) a13 a30 z7 z4 y6 w3 w5 w4 (ugK q bad) y1 z3 y2 y3 (ubz q pos) p0 y8 y4 z2 p2 L9
  ·exact uB2R (z:=q) (payR12016429000 q (by simpa only [q,y0] using prices)) (atom11130 q gate.crossEven73x77) (uCGD q band) (atom12 q gate.cross3) (uej q band.cc) j5 (uCFb q band) a13 a30 z7 z4 y6 y5 z6 w3 w5 w4 (ugK q bad) y1 z3 y2 y3 y7 y8 y4 z2 p2 L9
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2S (z:=q) (usA q geo.tr.2) (ug9 q b.p12) y5 (uiN q b.p16) (ujf q b.p13) (atom11130 q gate.crossEven73x77) (uCGD q band) (BF9002 q geo.tr.1) a13 a30 z7 z4 y6 w3 w5 w4 (ugJ q bad) y1 z3 y2 y3 (ubz q pos) p0 y8 y4 z2 p2 L9
  ·exact uB2T (z:=q) (payR12016429000 q (by simpa only [q,y0] using prices)) (LF6202 q (by simpa only [q,y0] using prices)) (BF8033 q band) (atom11130 q gate.crossEven73x77) (atom12 q gate.cross3) a13 a30 z7 z4 y6 y5 z6 w3 w5 w4 (ugJ q bad) y1 z3 y2 y3 y7 y8 y4 z2 p2 L9
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2U (z:=q) (payR24022568000 q (by simpa only [q,y0] using prices)) (udt q b.n3) (atom9 q gate.crossPlus73) a19 (ug9 q b.p12) y5 (uiN q b.p16) (ujf q b.p13) (uqA q b.hz) (BF9002 q geo.tr.1) (half77 q band) (LF6202 q (by simpa only [q,y0] using prices)) (uf5 q le_rfl) (BF9010 q band) a20 a30 z7 z4 y6 w3 w5 w4 (ugC q bad) y1 z3 y2 y3 (ubz q pos) p0 y8 y4 p2 j5
  ·exact uB2V (z:=q) (atom19 q gate.short41b) (payR24022568000 q (by simpa only [q,y0] using prices)) (udt q b.n3) (atom18 q gate.short63) (uej q band.cc) (ueI q band.xx) (boost77x241060 q (by simpa only [q,y0] using prices)) (half77 q band) (gridBand791153 q band) (uf5 q le_rfl) (LF6202 q (by simpa only [q,y0] using prices)) (BF9010 q band) a20 a30 z7 z4 y6 y5 w3 w5 w4 (ugC q bad) y1 z3 y2 y3 p0 y8 y4 p2 j5
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2W (z:=q) (atom11130 q gate.crossEven73x77) (payR12016429000 q (by simpa only [q,y0] using prices)) (payR24022568000 q (by simpa only [q,y0] using prices)) (ueh q b.n1) (udt q b.n3) a13 a30 y6 y5 z6 w3 w5 w4 (ugE q bad) y1 z3 y2 y3 (ubz q pos) y7 y4 p2 L9 j4 h8
  ·exact uB2X (z:=q) (atom11130 q gate.crossEven73x77) (payR12016429000 q (by simpa only [q,y0] using prices)) (payR24022568000 q (by simpa only [q,y0] using prices)) (ueh q b.n1) a13 a30 y6 z6 z9 w3 w5 w4 (ugE q bad) y1 z3 y2 z8 y3 y7 z1 y4 z2 L9 j4 h8
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBtP (z:=q) (payR24022568000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) (ueh q b.n1) (uCLe q (by simpa only [q,y0] using prices)) a19 a30 y6 y5 z6 w3 w5 w4 (ugB q bad) y1 y2 y3 (ubz q pos) y7 y4 z2 h0 p2 j4
  ·exact uBtQ (z:=q) (payR24022568000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) (ueh q b.n1) (uCLe q (by simpa only [q,y0] using prices)) a19 a30 y6 y5 z6 z9 w3 w5 w4 (ugB q bad) y1 y2 y3 y7 z1 y4 z2 h0 p2 j4
 ·by_contra! bad
  have h4:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have J3:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have p3:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2Y (z:=q) (payR12016429000 q (by simpa only [q,y0] using prices)) (payR24022568000 q (by simpa only [q,y0] using prices)) (uqA q b.hz) (uAfo q (by simpa only [q,y0] using prices)) (atom18 q gate.short63) (atom4822 q h4) (atom4824 q J3) (LF6169 q (by simpa only [q,mul_zero,add_zero] using prices)) (usA q geo.tr.2) (ug9 q b.p12) (ujf q b.p13) (uiN q b.p16) y5 (BF9002 q geo.tr.1) (ulDWide q b.n3 h4) a30 j5 (LF5178 q (by simpa only [q,y0] using spprices)) a20 z7 z4 y6 w3 w5 w4 (uhRWide q b.n3 p3) y1 z3 y2 y3 (ubz q pos) p0 y8 y4 z5 h0
  ·exact uB2Z (z:=q) (payR24022568000 q (by simpa only [q,y0] using prices)) (atom18 q gate.short63) (atom4822 q h4) (atom4824 q J3) (uf5 q le_rfl) (LF6168 q (by simpa only [q,y0] using prices)) (LF6169 q (by simpa only [q,y0] using prices)) (BF9010 q band) (ulDWide q b.n3 h4) a30 j5 (LF5178 q (by simpa only [q,y0] using spprices)) a20 z7 z4 y6 y5 w3 w5 w4 (uhRWide q b.n3 p3) y1 z3 y2 y3 p0 y8 y4 z5 h0
 ·by_contra! bad
  obtain⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2a (z:=q) (atom11130 q gate.crossEven73x77) (payR12016429000 q (by simpa only [q,y0] using prices)) (payR24022568000 q (by simpa only [q,y0] using prices)) (ud3 q b.p8) (ueh q b.n1) (udt q b.n3) a13 a30 y6 y5 z6 w3 w5 w4 (ugj q badL) y1 z3 y2 z8 y3 (ubz q pos) y7 y4 h0 L9 j5
  ·exact uB2b (z:=q) (atom11130 q gate.crossEven73x77) (payR12016429000 q (by simpa only [q,y0] using prices)) (payR24022568000 q (by simpa only [q,y0] using prices)) (ueh q b.n1) a13 a30 y6 z6 z9 w3 w5 w4 (ugj q badL) y1 z3 y2 y3 y7 z1 y8 y4 z2 h0 L9 j5
theorem uCYF {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=boost) (boostT:boost<=50*dt)
 (ri:ufj x) (le:lossE x)
 {heavy:ℚ} (w:uiR .f 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23) heavy):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain⟨joint,cr,xr,sr,band,fee,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have L5:=tight rfl
 norm_num at L5
 have fine512:=band.fine512 (by decide)
 have J2:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=atom10 q gate.crossFour68
 have a19:=atom19 q gate.short41b
 have a30:=atom30 q fine512
 have M2:=urv q r.r2
 have z7:=udf q b.p15
 have S4:=ue8 q r.r3
 have z4:=udr q b.p10
 have w1:=ug9 q b.p12
 have w7:=ud8 q r.r0
 have H3:=uen q r.r4
 have y6:=ueo q b.p11
 have y5:=ueR q b.p17
 have w2:=ueE q r.r6
 have w3:=um4 q cut
 have w5:=unM q mn
 have w4:=uAR1 q L5
 have y1:=udW q r.dn
 have S8:=ujr q J2
 have j9:=uf5 q r.tn
 have p1:=ugu q r.ht
 have y2:=udy q r.un
 have p5:=ufd q r.ha
 have z8:=ueb q band.cap
 have p6:=ufe q r.sn
 have y3:=udX q b.p9
 have y7:=udY q b.p16
 have S0:=uiN q b.p16
 have p0:=ud3 q b.p8
 have G1:=ujf q b.p13
 have y8:=ueC q b.p14
 have j3:=ug5 q rfl
 have y4:=udh q b.n0
 have z5:=ueh q b.n1
 have z2:=udt q b.n3
 have h0:=uAfm q prices
 have p2:=uAfo q prices
 have D5:=uAxe q prices
 have S2:=uAgH q prices
 have j4:=uAgQ q prices
 have h8:=uAgT q prices
 have C9:=uml q geo.tr.1
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact done70 (z:=q) (ugD78a q mv.dn mv.tn (w0 mv.dn bad)) (payR24022568000 q prices) (boost77x241323 q spprices) (ujr q J2) (uf5 q r.tn) (ug5 q rfl) (ueh q b.n1) (ugD77a q mv.dn mv.tn (w0 mv.dn bad)) (uz4 q r.r5) w1 y5 S0 p0 G1 (uqA q b.hz) h0 p2 (uAyx q prices) C9 (half77 q band) (BF9010 q band) a10 a19 a30 z7 S4 H3 w3 w5 w4 (ugDOld77 q mv.dn mv.tn (w0 mv.dn bad)) p1 y2 p5 p6 y3 (ubz q pos) y8 y4 z2 j4 h8
  ·exact done71 (z:=q) (ugD78a q mv.dn mv.tn (w0 mv.dn bad)) (ugD144 q bad) (payR24022568000 q prices) (uqA q b.hz) (atom6800016 q gate.new6800016) (half1024Top79 q band) (atom11 q gate.crossFour73) (uej q band.cc) j9 z5 (LF6169 q prices) (boost77x241323 q spprices) (LF6202 q prices) (BF9010 q band) a10 a19 a30 z7 S4 w7 H3 w2 w3 w5 w4 (ugDOld77 q mv.dn mv.tn (w0 mv.dn bad)) p1 y2 p5 p6 y3 y7 y8 y4 z2 j4 h8
 ·by_contra! bad
  exact done72 (z:=q) (unM q mn) (payR24022568000 q prices) (ujr q J2) (ug5 q rfl) (ueh q b.n1) a19 a30 z7 z4 y6 y5 w3 w4 (ugb q bad) y1 j9 y2 z8 y3 p0 y8 z2 j4 h8
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact done73 (z:=q) (payR12016429000 q prices) (payR12023326000 q prices) (payR24022568000 q prices) (ueb q band.cap) (uqA q b.hz) (LF6065 q prices) a30 M2 z7 z4 w1 y6 y5 w3 w5 w4 y1 S8 j9 y2 y3 (ubz q pos) S0 p0 G1 y8 j3 y4 z5 z2 h0 p2 D5 S2 j4 h8 C9 (uhm q b.n0 ⟨ht,bad⟩)
  ·exact done74 (z:=q) (payR12016429000 q prices) (payR12023326000 q prices) (payR24022568000 q prices) (ueb q band.cap) (uqA q b.hz) (uAyx q prices) (LF6065 q prices) (ueI q band.xx) (LF5274 q prices) (LF5275 q prices) a30 z7 z4 y6 y5 w3 w5 w4 y1 S8 j9 y2 y3 p0 y8 j3 y4 z5 z2 h0 p2 D5 S2 j4 h8 (uhm q b.n0 ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have L5:=tight rfl
   norm_num at L5
   have a17:=atom17 q failB
   have z7:=udf q b.p15
   have S4:=ue8 q r.r3
   have w7:=ud8 q r.r0
   have H3:=uen q r.r4
   have w2:=ueE q r.r6
   have w3:=um4 q cut
   have w5:=unM q mn
   have w4:=uAR1 q L5
   have j6:=uft q boost0
   have y1:=udW q r.dn
   have J9:=uiY q bound
   have L6:=uiE q gn
   have p5:=ufd q r.ha
   have j2:=ug3 q jn
   have L7:=uge q lm
   have p6:=ufe q r.sn
   have y3:=udX q b.p9
   have y7:=udY q b.p16
   have y8:=ueC q b.p14
   have y4:=udh q b.n0
   have z5:=ueh q b.n1
   have h0:=uAfm q prices
   have D5:=uAxe q prices
   have S2:=uAgH q prices
   have j4:=uAgQ q prices
   by_contra! bad
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact done75 (z:=q) (payR12023326000 q prices) (payR24022568000 q prices) (atom792431 q failB) (urv q r.r2) (uz4 q r.r5) (ug9 q b.p12) (ueR q b.p17) (uiN q b.p16) (ud3 q b.p8) (ujf q b.p13) (atom180567 q failB) (BF9002 q geo.tr.1) (uf5 q r.tn) (atom4817 q failB) (LF6065 q prices) (udr q b.p10) (udt q b.n3) (atom6 q bad6) (atom7 q bad7) (umJ q ln) (uid q gm) (LF5274 q prices) (LF5275 q prices) (atom30 q fine512) (atom2 q bad3) (ueI q band.xx) (LF5276 q prices) (BF8033 q band) (atom3 q bad4) a17 z7 S4 H3 w3 w5 w4 j6 y1 J9 L6 p5 j2 L7 p6 y3 (ubz q pos) y8 y4 z5 h0 D5 S2 j4
   ·exact done76 (z:=q) (payR12023326000 q prices) (uz4 q r.r5) (payR24022568000 q prices) (uej q band.cc) (uiN q b.p16) (ujf q b.p13) (atom792431 q failB) (uqG q geo.tr.1) (half1024Top79 q band) (atom4818 q bad8) (LF6169 q prices) (atom791719 q failB) (atom792416 q failB) (atom792419 q failB) (uf5 q r.tn) (atom4817 q failB) (LF6065 q prices) (udr q b.p10) (udt q b.n3) (atom6 q bad6) (atom7 q bad7) (umJ q ln) (uid q gm) (LF5274 q prices) (LF5275 q prices) (atom30 q fine512) (ud3 q b.p8) (atom2 q bad3) (ueI q band.xx) (LF5276 q prices) (BF8033 q band) (atom3 q bad4) a17 z7 S4 w7 H3 w2 w3 w5 w4 j6 y1 J9 L6 p5 j2 L7 p6 y3 y7 y8 y4 z5 h0 D5 S2 j4
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have L5:=tight rfl
   norm_num at L5
   have a10:=atom10 q gate.crossFour68
   have z7:=udf q b.p15
   have z4:=udr q b.p10
   have w7:=ud8 q r.r0
   have y6:=ueo q b.p11
   have y5:=ueR q b.p17
   have w2:=ueE q r.r6
   have w3:=um4 q cut
   have w5:=unM q mn
   have w4:=uAR1 q L5
   have y1:=udW q r.dn
   have p1:=ugu q r.ht
   have y2:=udy q r.un
   have j2:=ug3 q jn
   have y3:=udX q b.p9
   have y7:=udY q b.p16
   have p0:=ud3 q b.p8
   have y8:=ueC q b.p14
   have y4:=udh q b.n0
   have z2:=udt q b.n3
   have p2:=uAfo q prices
   have S2:=uAgH q prices
   have h8:=uAgT q prices
   have j5:=uAyx q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact done77 (z:=q) (payR12023326000 q prices) (uen q r.r4) (ueE q r.r6) (atom19 q gate.short41b) (payR24022568000 q prices) (ujr q J2) (uf5 q r.tn) (atom30 q fine512) (udY q b.p16) (ug5 q rfl) (uCFb q band) (uCFt q band) (uz4 q r.r5) (ug9 q b.p12) y5 (ufd q r.ha) (ufe q r.sn) (uiN q b.p16) (ujf q b.p13) (ueI q band.xx) (LF6202 q prices) (BF9002 q geo.tr.1) a10 z7 z4 w7 y6 w3 w5 w4 (ugM q bad) y1 p1 y2 j2 y3 (ubz q pos) p0 y8 y4 z2 p2 S2 h8 j5
   ·exact done78 (z:=q) (payR12023326000 q prices) (atom19 q gate.short41b) (payR24022568000 q prices) (ujr q J2) (uf5 q r.tn) (atom30 q fine512) (ug5 q rfl) (LF6065 q prices) (payJB465900 q prices) (guard77x9640 q gate.nqFour76) a10 z7 z4 w7 y5 w2 w3 w5 w4 (ugM q bad) y1 p1 y2 j2 y3 y7 p0 y8 y4 z2 p2 S2 h8 j5
end ProximityPrize.SubmissionBinaryLower.ucl
