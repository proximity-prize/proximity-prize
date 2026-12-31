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
set_option maxHeartbeats 90000000
private theorem useAtom78x5003 (q:Site74) (h:q.x1+3*(q.x4+q.x5)≤348200) : F5003 q:=by
 change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))≤0
 linarith only[h]
private theorem useAtom78x5043 (q:Site74) (h:q.x4+q.x5≤20272) : F5043 q:=by
 change ((-20272)+(q.x4+q.x5))≤0
 linarith only[h]
private theorem useAtom78x5237 (q:Site74) (h:2*q.x1+4*(q.x4+q.x5)<3*q.x27+32500) : F5237 q:=by
 change ((-32500)+(2*q.x1+((-3)*q.x27+(4*q.x4+4*q.x5))))<0
 linarith only[h]
private theorem shift76 (d:Line53) (g:ℤ): d.total g 0 0 = d.total g 0 (2*0+0):=by norm_num
theorem uDfR {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:upy x) (le:uo1 x)
 (aux:T60.uAYk 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) z (x 15) (x 16) (x 17) (x 19))
 (w:upH .even 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
 obtain ⟨joint,cr,band,⟨flat,bill⟩,prices⟩:=aux.2.1 (by decide)
 let xr:ℚ:=0
 let sr:ℚ:=0
 have fee:Fee53 .even ((x 18-x 19)/2) (x 15-2*x 19) 0 sr:=rfl
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have eb76:F9045 q:=by cases flat with | false => right;have e:=bill ⟨0,0,0,50000000,0,0,0,0,-50000000,50000000,50000000,-100000000⟩ (by exact ⟨by intro h;first | contradiction | decide,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (1048578+((-4)*q.x15+((-2)*q.x16+((-3)*q.x17+(2*q.x18+(q.x19+((-2)*q.x27+((-4)*q.x4+((-4)*q.x5+2*q.x8)))))))))≤0;dsimp only [q];linarith only [e] | true => left;have e:=bill ⟨-100000000,0,25000000,25000000,0,-25000000,25000000,0,0,0,-50000000,0⟩ (by exact ⟨by intro h;first | contradiction | decide,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (1048576+((-2)*q.cr+((-1)*q.x10+((-2)*q.x14+((-2)*q.x15+((-2)*q.x17+(q.x18+(q.x19+(4*q.x27+(-8)*q.x4)))))))))≤0;dsimp only [q];linarith only [e]
 have h256:F186616 q:=by
  have e:=bill ⟨-75000000,-175000000,50000000,37500000,-62500000,-50000000,12500000,100000000,0,0,0,0⟩ ⟨by intro h;decide,⟨rfl,rfl⟩⟩
  norm_num [T60.EvenLine74.total] at e
  change (4194304+((-2)*q.cr+((-16)*q.joint+((-4)*q.x10+((-8)*q.x14+(4*q.x15+((-6)*q.x17+(4*q.x18+((-18)*q.x19+((-16)*q.x4+((-4)*q.x5+28*q.x6)))))))))))≤0
  dsimp only [q]
  linarith only [e]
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
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a12:=atom12 q gate.cross3
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a29:=atom29 q fine256
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a127:=ueo q b.p11
 have a129:=uwd q b.r2
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a139:=uoP q b.r1
 have a140:=uiz q b.r3
 have a160:=um2 q cut
 have a161:=upi q mn
 have a264:=u1h q b.cor
 have a272:=uAZo q le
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
 have a345:=uuE q rfl
 have a346:=ug5 q rfl
 have a347:=uqA q b.hz
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a378:=give31 q (by simpa only [q,shift76] using prices)
 have a501:=uCJB q (by simpa only [q,shift76] using prices) rfl (by norm_num [q])
 have a547:=uCJi q (by simpa only [q,shift76] using prices) rfl
 have a550:=uCJk q (by simpa only [q,shift76] using prices) rfl
 have a765:=uAxw q (by simpa only [q,shift76] using prices)
 have a790:=uAyB q (by simpa only [q,shift76] using prices)
 have a839:=uCLt q (by simpa only [q,shift76] using prices)
 have a957:=uCL8 q (by simpa only [q,shift76] using prices)
 have a981:=uwv q shift
 have a986:=u4T q geo.tr.1
 have a991:=uyj q geo.tr.1
 constructor
 ·by_contra! bad
  exact uB1b (z:=q) a10 a19 a29 a127 a130 a134 a140 a160 (ugS q bad) a293 a294 a300 a302 a320 a327 a333 a348 a350 a378 a790
 ·by_contra! bad
  exact uB1c (z:=q) (guard77x9642 q gate.cross22) a161 a29 a790 (LF6209 q (by simpa only [q,shift76] using prices)) (LF6210 q (by simpa only [q,shift76] using prices)) a118 a307 (LF6211 q (by simpa only [q,shift76] using prices)) a122 a378 (LF6212 q (by simpa only [q,shift76] using prices)) (LF6213 q (by simpa only [q,shift76] using prices)) a341 a140 a981 (BF9003 q geo.tr.2) (BF9032 q band) (BF9033 q band) a9 a20 a127 a129 a130 a134 a160 (uf9 q bad) a264 a293 a294 a300 a302 a320 a327 a333 a346 a348 a349 a550
 ·by_contra! bad
  exact uB1d (z:=q) a115 a122 a140 a161 a307 a320 (uiN q b.p16) (ud3 q b.p8) (ujf q b.p13) (by have e:=bill ⟨-100000000,-175000000,50000000,37500000,-87500000,-50000000,12500000,175000000,0,0,0,37500000⟩ (by exact ⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.EvenLine74.total] at e;change (4194304+((-2)*q.cr+((-28)*q.joint+((-4)*q.x10+((-8)*q.x14+(8*q.x15+((-6)*q.x17+(4*q.x18+((-26)*q.x19+(3*q.x27+((-16)*q.x4+(28*q.x6+(-3)*q.x8))))))))))))≤0;dsimp only [q];linarith only [e]) (by have e:=bill ⟨-18625000,-149750000,46531250,34218750,-34812500,-46062500,11406250,11218750,0,0,0,-7406250⟩ (by exact ⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.EvenLine74.total] at e;change (1545601024+((-730)*q.cr+((-718)*q.joint+((-1489)*q.x10+((-2948)*q.x14+(38*q.x15+((-2190)*q.x17+(1474*q.x18+((-3740)*q.x19+((-237)*q.x27+((-6400)*q.x4+((-5208)*q.x5+(9584*q.x6+237*q.x8)))))))))))))≤0;dsimp only [q];linarith only [e]) (by have e:=bill ⟨-54400000,-161600000,46800000,34000000,-34800000,-46000000,11600000,62800000,0,0,0,-7200000⟩ (by exact ⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.EvenLine74.total] at e;change (120586240+((-58)*q.cr+((-314)*q.joint+((-117)*q.x10+((-230)*q.x14+(4*q.x15+((-170)*q.x17+(115*q.x18+((-293)*q.x19+((-18)*q.x27+((-500)*q.x4+((-228)*q.x5+(808*q.x6+18*q.x8)))))))))))))≤0;dsimp only [q];linarith only [e]) (by have e:=bill ⟨-25120000,-91480000,46680000,34040000,-34940000,-46080000,600000000,33560000,0,0,0,-7220000⟩ (by exact ⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.EvenLine74.total] at e;change (2415919104+((-60000)*q.cr+((-3356)*q.joint+((-2334)*q.x10+((-4608)*q.x14+(90*q.x15+((-3404)*q.x17+(2304*q.x18+((-5888)*q.x19+((-361)*q.x27+((-10000)*q.x4+((-7488)*q.x5+(9148*q.x6+361*q.x8)))))))))))))≤0;dsimp only [q];linarith only [e]) a981 a986 (BF9062 q band) (by cases flat with | false => right;exact (by have e:=bill ⟨-46875000,-52500000,625000,50000000,-625000,0,600000000,47500000,-50000000,50000000,50000000,-99375000⟩ (by exact ⟨by intro h;decide,rfl,rfl,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (83886240+((-1920)*q.cr+((-152)*q.joint+((-1)*q.x10+((-318)*q.x15+((-160)*q.x16+((-240)*q.x17+(160*q.x18+(76*q.x19+((-159)*q.x27+((-320)*q.x4+((-170)*q.x5+(168*q.x6+159*q.x8)))))))))))))≤0;dsimp only [q];linarith only [e]) | true => left;exact (by have e:=bill ⟨-100000000,0,25000000,25000000,0,-25000000,25000000,0,0,0,-50000000,0⟩ (by exact ⟨(by intro h;cases h),rfl⟩);norm_num [T60.EvenLine74.total] at e;change (1048576+((-2)*q.cr+((-1)*q.x10+((-2)*q.x14+((-2)*q.x15+((-2)*q.x17+(1*q.x18+(1*q.x19+(4*q.x27+(-8)*q.x4)))))))))≤0;dsimp only [q];linarith only [e])) a118 a790 (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF18176 q gate.crossEven75x77) a341 (LF6015 q (by simpa only [q,shift76] using prices)) (LF6211 q (by simpa only [q,shift76] using prices)) (atom11130 q gate.crossEven73x77) (LF6016 q (by simpa only [q,shift76] using prices)) a348 a378 (LF5052 q (by simpa only [q,shift76] using prices)) (LF5051 q (by simpa only [q,shift76] using prices)) (uf5 q le_rfl) a12 (LF5047 q (by simpa only [q,shift76] using prices)) (BF8040 q band) a13 a29 (atom34 q bad) a127 a129 a130 a134 a139 a160 a274 a293 a294 a300 a302 a327 a333 a349 a350 a765 a839
 ·by_contra! bad
  exact uB1e (z:=q) a29 (uf5 q (le_refl 0)) a341 (by have e:=bill ⟨-100000000,-175000000,50000000,37500000,-87500000,-50000000,12500000,175000000,0,0,0,37500000⟩ (by exact ⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.EvenLine74.total] at e;change (4194304+((-2)*q.cr+((-28)*q.joint+((-4)*q.x10+((-8)*q.x14+(8*q.x15+((-6)*q.x17+(4*q.x18+((-26)*q.x19+(3*q.x27+((-16)*q.x4+(28*q.x6+(-3)*q.x8))))))))))))≤0;dsimp only [q];linarith only [e]) (by have e:=bill ⟨-54400000,-161600000,46800000,34000000,-34800000,-46000000,11600000,62800000,0,0,0,-7200000⟩ (by exact ⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.EvenLine74.total] at e;change (120586240+((-58)*q.cr+((-314)*q.joint+((-117)*q.x10+((-230)*q.x14+(4*q.x15+((-170)*q.x17+(115*q.x18+((-293)*q.x19+((-18)*q.x27+((-500)*q.x4+((-228)*q.x5+(808*q.x6+18*q.x8)))))))))))))≤0;dsimp only [q];linarith only [e]) (uAFG q band) a11 (LF6210 q (by simpa only [q,shift76] using prices)) (LF6211 q (by simpa only [q,shift76] using prices)) a9 a20 a127 a130 a134 a140 a160 (ugA q bad) a293 a294 a300 a302 a307 a320 a327 a333 a346 a348 a378 a550 a957
 ·by_contra! bad
  have he615:F488615 q:=by
   have e:=bill ⟨-25000000,-175000000,50000000,37500000,-12500000,-50000000,12500000,0,0,0,0,0⟩ ⟨by intro;decide,by exact ⟨rfl,rfl⟩⟩
   dsimp only [F488615,RationalRows.holds,coords,R488615,RationalRows.qval,RationalRows.coord,q]
   norm_num [T60.EvenLine74.total] at e
   linear_combination (1/12500000:ℚ)*e
  exact uB1f (z:=q) a9 (uf5 q (le_refl 0)) (LF6209 q (by simpa only [q,shift76] using prices)) (LF6210 q (by simpa only [q,shift76] using prices)) (LF6211 q (by simpa only [q,shift76] using prices)) (by have e:=bill ⟨-54400000,-161600000,46800000,34000000,-34800000,-46000000,11600000,62800000,0,0,0,-7200000⟩ (by exact ⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.EvenLine74.total] at e;change (120586240+((-58)*q.cr+((-314)*q.joint+((-117)*q.x10+((-230)*q.x14+(4*q.x15+((-170)*q.x17+(115*q.x18+((-293)*q.x19+((-18)*q.x27+((-500)*q.x4+((-228)*q.x5+(808*q.x6+18*q.x8)))))))))))))≤0;dsimp only [q];linarith only [e]) (uAFG q band) (atom11130 q gate.crossEven73x77) (atom140972 q gate.crossRear9) he615 (guard77x9640 q gate.nqFour76) a29 a349 (LF6015 q (by simpa only [q,shift76] using prices)) a307 a320 a839 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨rfl,rfl,by constructor <;> intros <;> (have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [Line53.price,Line53.val];first | exact u.q.hc | done)⟩⟩;norm_num [Line53.total] at h;change (-1)*q.cr≤0;dsimp only [q];linarith only [h]) (LF5052 q (by simpa only [q,shift76] using prices)) (LF5050 q (by simpa only [q,shift76] using prices)) (atom11 q gate.crossFour73) a12 a13 a127 a130 a134 a139 a140 a160 (ugL q bad) a293 a294 a300 a302 a327 a333 a341 a345 a348 a501
 ·by_contra! bad
  exact uB1g (z:=q) a129 a161 (atom140972 q gate.crossRear9) (BF9003 q geo.tr.2) a115 a118 a122 (ujf q b.p13) h256 eb76 a341 (LF6209 q (by simpa only [q,shift76] using prices)) (LF6210 q (by simpa only [q,shift76] using prices)) (LF6211 q (by simpa only [q,shift76] using prices)) (atom11130 q gate.crossEven73x77) a12 (LF6015 q (by simpa only [q,shift76] using prices)) (LF6016 q (by simpa only [q,shift76] using prices)) (LF6195 q (by simpa only [q,shift76] using prices)) (LF6197 q (by simpa only [q,shift76] using prices)) (LF6196 q (by simpa only [q,shift76] using prices)) (BF9017 q gate.crossEven75) (LF5052 q (by simpa only [q,shift76] using prices)) (LF5050 q (by simpa only [q,shift76] using prices)) (uf5 q le_rfl) (LF5047 q (by simpa only [q,shift76] using prices)) (BF8040 q band) a13 a29 a127 a130 a134 a139 a140 a160 (ugK q bad) a293 a294 a300 a302 a327 a333 a348 a349 a350 a765 a839
 ·by_contra! bad
  exact uB1h (z:=q) (uiN q b.p16) (by have e:=bill ⟨-18625000,-149750000,46531250,34218750,-34812500,-46062500,11406250,11218750,0,0,0,-7406250⟩ (by exact ⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.EvenLine74.total] at e;change (1545601024+((-730)*q.cr+((-718)*q.joint+((-1489)*q.x10+((-2948)*q.x14+(38*q.x15+((-2190)*q.x17+(1474*q.x18+((-3740)*q.x19+((-237)*q.x27+((-6400)*q.x4+((-5208)*q.x5+(9584*q.x6+237*q.x8)))))))))))))≤0;dsimp only [q];linarith only [e]) (by have e:=bill ⟨-54400000,-161600000,46800000,34000000,-34800000,-46000000,11600000,62800000,0,0,0,-7200000⟩ (by exact ⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.EvenLine74.total] at e;change (120586240+((-58)*q.cr+((-314)*q.joint+((-117)*q.x10+((-230)*q.x14+(4*q.x15+((-170)*q.x17+(115*q.x18+((-293)*q.x19+((-18)*q.x27+((-500)*q.x4+((-228)*q.x5+(808*q.x6+18*q.x8)))))))))))))≤0;dsimp only [q];linarith only [e]) (by have e:=bill ⟨-25120000,-91480000,46680000,34040000,-34940000,-46080000,600000000,33560000,0,0,0,-7220000⟩ (by exact ⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.EvenLine74.total] at e;change (2415919104+((-60000)*q.cr+((-3356)*q.joint+((-2334)*q.x10+((-4608)*q.x14+(90*q.x15+((-3404)*q.x17+(2304*q.x18+((-5888)*q.x19+((-361)*q.x27+((-10000)*q.x4+((-7488)*q.x5+(9148*q.x6+361*q.x8)))))))))))))≤0;dsimp only [q];linarith only [e]) a986 (BF9002 q geo.tr.1) (BF9066 q band) (BF18176 q gate.crossEven75x77) (shapeU791835 q band) a118 a122 (uf5 q (le_refl 0)) a320 (LF6211 q (by simpa only [q,shift76] using prices)) (boost77x162035 q (by simpa only [q,mul_zero,add_zero] using prices)) (BF9032 q band) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9003 q geo.tr.2) a274 a349 (atom11130 q gate.crossEven73x77) a161 a307 a341 (LF5052 q (by simpa only [q,shift76] using prices)) (uAya q (by simpa only [q,shift76] using prices)) (LF6015 q (by simpa only [q,shift76] using prices)) (LF6016 q (by simpa only [q,shift76] using prices)) a12 a13 a29 a127 a130 a134 a139 a140 a160 (ugJ q bad) a293 a294 a300 a302 a327 a333 a348 a350 a765 a839
 ·by_contra! bad
  exact uB1i (z:=q) a11 a29 a341 (by have e:=bill ⟨-65000000,-167500000,48750000,35000000,-51250000,-47500000,11250000,65000000,0,0,0,-2500000⟩ (by exact ⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.EvenLine74.total] at e;change (39845888+((-18)*q.cr+((-104)*q.joint+((-39)*q.x10+((-76)*q.x14+(26*q.x15+((-56)*q.x17+(38*q.x18+((-146)*q.x19+((-2)*q.x27+((-160)*q.x4+((-56)*q.x5+(268*q.x6+2*q.x8)))))))))))))≤0;dsimp only [q];linarith only [e]) (by have e:=bill ⟨-100000000,-175000000,50000000,37500000,-87500000,-50000000,12500000,175000000,0,0,0,37500000⟩ (by exact ⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.EvenLine74.total] at e;change (4194304+((-2)*q.cr+((-28)*q.joint+((-4)*q.x10+((-8)*q.x14+(8*q.x15+((-6)*q.x17+(4*q.x18+((-26)*q.x19+(3*q.x27+((-16)*q.x4+(28*q.x6+(-3)*q.x8))))))))))))≤0;dsimp only [q];linarith only [e]) (by have e:=bill ⟨-54400000,-161600000,46800000,34000000,-34800000,-46000000,11600000,62800000,0,0,0,-7200000⟩ (by exact ⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.EvenLine74.total] at e;change (120586240+((-58)*q.cr+((-314)*q.joint+((-117)*q.x10+((-230)*q.x14+(4*q.x15+((-170)*q.x17+(115*q.x18+((-293)*q.x19+((-18)*q.x27+((-500)*q.x4+((-228)*q.x5+(808*q.x6+18*q.x8)))))))))))))≤0;dsimp only [q];linarith only [e]) (uAFG q band) (LF5049 q (by simpa only [q,shift76] using prices)) a9 a20 a127 a130 a134 a140 a160 (ugC q bad) a293 a294 a300 a302 a307 a320 a327 a333 a346 a348 a378 a547 a550
 ·by_contra! bad
  exact uB1j (z:=q) a10 (LF5049 q (by simpa only [q,shift76] using prices)) (LF5047 q (by simpa only [q,shift76] using prices)) (LF5050 q (by simpa only [q,shift76] using prices)) a12 a29 a122 a127 a130 a134 a139 a160 a161 (ugE q bad) a293 a294 a300 a302 a320 a327 a333 a341 a345 a348 a350 a501 a765 a790 a991
 ·by_contra! bad
  exact uBtL (z:=q) a10 a13 a19 a122 a127 a130 a134 a139 a140 a160 a161 (ugB q bad) a272 a293 a294 a300 a302 a320 a327 a333 a341 a347 a348 a350 a765 a790 a957 a981 a986
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  exact uB1k (z:=q) (atom4823 q badx6) (atom18 q gate.short63) (ud3 q b.p8) a550 (LF6211 q (by simpa only [q,shift76] using prices)) a333 a293 (LF6210 q (by simpa only [q,shift76] using prices)) a981 (BF9003 q geo.tr.2) (BF9062 q band) a378 (uf5 q le_rfl) (LF5051 q (by simpa only [q,shift76] using prices)) (LF5046 q (by simpa only [q,shift76] using prices)) a29 (LF5049 q (by simpa only [q,shift76] using prices)) (BF8040 q band) a9 a20 a115 a118 a127 a130 a134 a160 a161 (uhRWide q b.n3 badx6) a294 a300 a302 a320 a327 a346 a348 a349 a547 a790 a957
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  exact uB1l (z:=q) (atom140972 q gate.crossRear9) (split145014 q gate.cross145014) a122 a127 a134 a139 a161 (LF6210 q (by simpa only [q,shift76] using prices)) (u2A q geo.tr.1) (LF6015 q (by simpa only [q,shift76] using prices)) (LF6016 q (by simpa only [q,shift76] using prices)) a12 a160 (uf5 q le_rfl) (LF5047 q (by simpa only [q,shift76] using prices)) (LF5050 q (by simpa only [q,shift76] using prices)) a13 a29 a130 a140 (umf q badR) (ugj q badL) a293 a294 a300 a302 a320 a327 a333 a341 a348 a349 a350 a765 a839
theorem uCYB {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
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
 have fine256:=band.fine256 (by decide)
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a19:=atom19 q gate.short41b
 have a21:=atom21 q fit.spread
 have a29:=atom29 q fine256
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
 have a160:=um2 q cut
 have a161:=upi q mn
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
 have a638:=uAxC q prices
 have a688:=uAxT q prices
 have a765:=uAxw q prices
 have a841:=uAya q prices
 have a849:=uAyd q prices
 have a926:=uAgn q prices
 have a929:=uAzA q prices
 have a980:=uwu q fst
 have a987:=uAAn q geo.tr.2
 have a991:=uyj q geo.tr.1
 have a992:=uAe0 q band
 constructor
 ·by_contra! bad
  exact done50 (z:=q) (uAFG q band) (uz4 q r.r5) (ugD78a q mv.dn mv.tn bad) (BF9002 q geo.tr.1) (LF6209 q prices) (LF6210 q prices) (LF6211 q prices) (LF6212 q prices) (guard77x9640 q gate.nqFour76) (ugD77a q mv.dn mv.tn bad) (boost77x157542 q prices) (boost77x162035 q prices) (atom12 q gate.cross3) (LF6195 q prices) (LF6196 q prices) (LF6016 q prices) a161 (uADr q mv.roof.lphi) (LF6197 q prices) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) a350 a765 (LF5046 q prices) (LF5047 q prices) (LF5048 q prices) a274 (LF5049 q prices) a29 a320 a349 (LF5050 q prices) a298 (give31 q prices) (LF5051 q prices) (LF5052 q prices) a992 a10 (atom11 q gate.crossFour73) a43 a125 a126 a130 a133 a138 a160 (ugDOld77 q mv.dn mv.tn bad) a293 a294 a301 a302 a305 a307 a313 a327 a333 a341 a348 a841
 ·by_contra! bad
  exact done51 (z:=q) a298 (boost77x162035 q prices) (uiy q b.r0) (uiz q b.r3) a160 a29 a293 a294 a302 a307 a349 a765 (atom8 q gate.cross15) (uCL8 q prices) (LF5052 q prices) (LF6015 q prices) a19 a43 a127 a130 a133 a138 a161 (ugb q bad) a274 a304 a320 a327 a333 a350
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done52 (z:=q) (LF5050 q prices) (LF6015 q prices) (LF6209 q prices) (guard77x9640 q gate.nqFour76) (uiy q b.r0) (uiz q b.r3) (LF5052 q prices) a9 a10 (atom11 q gate.crossFour73) a21 a29 a35 a115 a118 a122 a127 a130 a133 a138 a160 a161 a274 a293 a294 a298 a302 a304 a320 a327 a332 a333 a341 a348 a349 a350 a638 a688 a765 a849 a926 a929 a980 a992 a991 a987 (utf q ⟨ht,bad⟩)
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
   have fine256:=band.fine256 (by decide)
   have a17:=atom17 q failB
   have a29:=atom29 q fine256
   have a115:=udf q b.p15
   have a118:=udr q b.p10
   have a122:=ug9 q b.p12
   have a127:=ueo q b.p11
   have a130:=ueR q b.p17
   have a133:=ueE q r.r6
   have a138:=uk5 q r.r7
   have a160:=um2 q cut
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a295:=uiY q bound
   have a296:=uid q gm
   have a304:=ujs q r.ixn
   have a306:=ug3 q jn
   have a311:=umJ q ln
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a349:=ueh q b.n1
   have a638:=uAxC q prices
   have a688:=uAxT q prices
   have a841:=uAya q prices
   have a849:=uAyd q prices
   have a926:=uAgn q prices
   have a929:=uAzA q prices
   have a980:=uwu q fst
   have a991:=uyj q geo.tr.1
   have a992:=uAe0 q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   exact done53 (z:=q) (boost77x157542 q prices) (atom180627 q failB) (boost77x162035 q prices) (ud8 q r.r0) (uhS q b.p13) (udt q b.n3) (atom4817 q failB) (LF6016 q prices) (LF6209 q prices) (LF6210 q prices) (LF6211 q prices) (uiy q b.r0) (LF5052 q prices) (uiz q b.r3) (atom3 q bad4) (atom6 q bad6) a17 a29 a115 a118 a122 a127 a130 a133 a138 a160 a285 a293 a294 a295 a296 a304 a306 a311 a320 a327 a341 a348 a349 a638 a688 a841 a849 a926 a929 a980 a992 a991
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a10:=atom10 q gate.crossFour68
   have a17:=atom17 q failB
   have a35:=atom35 q fit.volume
   have a43:=atom43 q fit.area
   have a125:=ud8 q r.r0
   have a133:=ueE q r.r6
   have a138:=uk5 q r.r7
   have a160:=um2 q cut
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
   have a678:=uCKy q prices
   have a790:=uAyB q prices
   have a926:=uAgn q prices
   by_contra! bad
   exact done54 (z:=q) (uqA q b.hz) (atom4817 q failB) (LF6016 q prices) (atom12 q gate.cross3) (uwd q b.r2) (atom29 q fine256) (uf5 q r.tn) (ueb q band.cap) (uAyd q prices) (useAtom78x5043 q fit.low) (useAtom78x5003 q fit.range) a10 a17 a35 a43 a125 a133 a138 a160 (ugM q bad) a285 a293 a294 a301 a302 a303 a305 a306 a312 a313 a327 a333 a341 a348 a350 a678 a790 a926
theorem uDfS {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:upy x) (le:uo1 x)
 (aux:T60.uAYk 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) z (x 15) (x 16) (x 17) (x 19))
 (w:upH .even 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
 have easy:=T60.uDeG b gate geo.degrees aux
 obtain ⟨joint,cr,band,⟨flat,bill⟩,cut629,prices⟩:=aux.1 rfl
 let xr:ℚ:=0
 let sr:ℚ:=0
 have fee:Fee53 .even ((x 18-x 19)/2) (x 15-2*x 19) 0 sr:=rfl
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have eb76:F9052 q:=by cases flat with | false => left;exact ⟨(by have e:=bill ⟨-69018393,-44923180,12344199,10117405,-20912516,-8568324,6701436,20912519,-8519910,8519916,8519918,-10068987⟩ (by unfold T60.EvenLine74.eligible;rw[if_neg (by decide)];refine ⟨by decide,?_⟩;right;right;right;right;right;right;left;rfl);norm_num [T60.EvenLine74.total] at e;change (17918329094620+((-13402872)*q.cr+((-41825038)*q.joint+((-12344199)*q.x10+((-17136648)*q.x14+(4550390*q.x15+((-17039836)*q.x16+((-28754728)*q.x17+(25608152*q.x18+((-80503488)*q.x19+((-10068987)*q.x27+((-200000000)*q.x4+((-61963214)*q.x5+(89846360*q.x6+10068987*q.x8))))))))))))))≤0;dsimp only [q];linarith only [e]),⟨(by have e:=bill ⟨0,0,0,0,0,0,0,0,0,100000000,0,0⟩ (by unfold T60.EvenLine74.eligible;rw[if_neg (by decide)];refine ⟨by decide,?_⟩;right;right;right;right;right;right;right;right;left;rfl);norm_num [T60.EvenLine74.total] at e;change ((-1)*q.x15+((-1)*q.x4+(-1)*q.x5))≤0;dsimp only [q];linarith only [e]),(by have e:=bill ⟨-88854999,-25572708,7840745,5078427,-12579181,-4738443,5035925,19793090,-5439642,5439648,5439650,-5779622⟩ (by unfold T60.EvenLine74.eligible;rw[if_neg (by decide)];refine ⟨by decide,?_⟩;right;right;right;right;right;right;right;left;rfl);norm_num [T60.EvenLine74.total] at e;change (10672506536260+((-10071850)*q.cr+((-39586180)*q.joint+((-7840745)*q.x10+((-9476886)*q.x14+(4122212*q.x15+((-10879300)*q.x16+((-15596504)*q.x17+(15617735*q.x18+((-50337955)*q.x19+((-5779622)*q.x27+((-200000000)*q.x4+((-22290002)*q.x5+(51145416*q.x6+5779622*q.x8))))))))))))))≤0;dsimp only [q];linarith only [e])⟩⟩ | true => right;exact (by have e:=bill ⟨-96000000,0,22000000,26000000,0,-26000000,4000000,0,0,0,-48000000,0⟩ (by unfold T60.EvenLine74.eligible;rw[if_pos rfl]);norm_num [T60.EvenLine74.total] at e;change (13631488+((-4)*q.cr+((-11)*q.x10+((-26)*q.x14+((-26)*q.x15+((-26)*q.x17+(13*q.x18+(13*q.x19+(48*q.x27+((-100)*q.x4+(-4)*q.x5))))))))))≤0;dsimp only [q];linarith only [e])
 have cash78:F173080 q:=by cases flat with | false => left;have e:=bill ⟨-26291000,-103499000,31976000,24806000,-56081000,-24108000,8364000,56082000,-16925000,16927000,16927000,-17623000⟩ (by unfold T60.EvenLine74.eligible;rw[if_neg (by decide)];refine ⟨by decide,?_⟩;right;right;right;right;right;right;right;right;right;rfl);norm_num [T60.EvenLine74.total] at e;change (43026252862+((-16728)*q.cr+((-112164)*q.joint+((-31976)*q.x10+((-48216)*q.x14+(28696*q.x15+((-33854)*q.x16+((-66539)*q.x17+(57960*q.x18+((-215745)*q.x19+(17623*q.x20+((-200000)*q.x4+((-147418)*q.x5+206998*q.x6)))))))))))))≤0;dsimp only [q];linarith only [e] | true => right;exact (by have e:=bill ⟨-96000000,0,22000000,26000000,0,-26000000,4000000,0,0,0,-48000000,0⟩ (by unfold T60.EvenLine74.eligible;rw[if_pos rfl]);norm_num [T60.EvenLine74.total] at e;change (13631488+((-4)*q.cr+((-11)*q.x10+((-26)*q.x14+((-26)*q.x15+((-26)*q.x17+(13*q.x18+(13*q.x19+(48*q.x27+((-100)*q.x4+(-4)*q.x5))))))))))≤0;dsimp only [q];linarith only [e])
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
 have a8:=atom8 q gate.cross15
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a12:=atom12 q gate.cross3
 have a13:=atom13 q gate.crossEven73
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
 have a293:=uej q band.cc
 have a294:=udW q (le_refl 0)
 have a298:=uf5 q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a307:=ueb q band.cap
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a330:=uiN q b.p16
 have a333:=uhS q b.p13
 have a341:=ueC q b.p14
 have a345:=uuE q rfl
 have a346:=ug5 q rfl
 have a347:=uqA q b.hz
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a353:=give4 q (by simpa only [q,shift76] using prices)
 have a423:=give77 q (by simpa only [q,shift76] using prices)
 have a601:=uCKN q (by simpa only [q,shift76] using prices) rfl (by norm_num [q])
 have a671:=uCKu q (by simpa only [q,shift76] using prices) rfl
 have a703:=uAxY q (by simpa only [q,shift76] using prices)
 have a712:=uCLF q (by simpa only [q,shift76] using prices)
 have a763:=uAxv q (by simpa only [q,shift76] using prices)
 have a786:=uCLg q (by simpa only [q,shift76] using prices)
 have a799:=uCLo q (by simpa only [q,shift76] using prices)
 have a880:=uCL2 q (by simpa only [q,shift76] using prices)
 have a981:=uwv q shift
 have a986:=u4T q geo.tr.1
 have a991:=uyj q geo.tr.1
 have a994:=uww q geo.tr.2
 have a1013:=u2A q geo.tr.1
 have a1066:=uAva q geo.tr.1
 have a1088:=uAev q geo.tr.2
 have a1089:=uATa q band
 have a1090:=u7N q band
 have a1094:=uAew q band
 have a1095:=uCFd q geo.tr.1
 have a1096:=uCFe q band
 have a1097:=uCFf q band
 constructor
 ·by_contra! bad
  exact uB1m (z:=q) (boost77x155897 q (by simpa only [q,mul_zero,add_zero] using prices)) (LF6152 q (by simpa only [q,shift76] using prices)) (guard77x9642 q gate.cross22) a1097 (uCKv q (by simpa only [q,shift76] using prices)) a8 a10 a19 a118 a122 a127 a130 a134 a136 a137 a140 (ugS q bad) a293 a294 a300 a302 a307 a320 a327 a330 a333 a346 a348 a350 a423 a671 a703 a763 a981 a1089 a1013 a994
 ·by_contra! bad
  exact uB1n (z:=q) (atom18 q gate.short63) (LF5167 q (by simpa only [q,shift76] using prices)) a137 a1097 a9 a20 a127 a130 a134 a136 a140 (uf9 q bad) a293 a294 a298 a300 a302 a307 a320 a327 a333 a341 a348 a349 a353 a423 a763 a1094
 ·exact easy.1
 ·by_contra! bad
  exact uB1o (z:=q) a9 (LF5167 q (by simpa only [q,shift76] using prices)) (uCKv q (by simpa only [q,shift76] using prices)) a1097 a8 (atom11 q gate.crossFour73) a19 a127 a130 a134 a136 a140 (ugA q bad) a293 a294 a300 a302 a307 a320 a327 a333 a346 a348 a353 a423 a671 a703 a763 a799 a880 a1094
 ·by_contra! bad
  exact uB1p (z:=q) (u3r q ri) a350 (LF6149 q (by simpa only [q,shift76] using prices)) (atom11130 q gate.crossEven73x77) (boost77x152621 q (by simpa only [q,shift76] using prices)) (u4S q band) (by cases flat with | false => right;exact ⟨(by have e:=bill ⟨-66640000,-166640000,52080000,31280000,55760000,-47920000,12480000,-5760000,0,0,0,0⟩ (by unfold T60.EvenLine74.eligible;rw[if_neg (by decide)];exact ⟨by decide,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (628097024+((-312)*q.cr+(144*q.joint+((-651)*q.x10+((-1198)*q.x14+((-2176)*q.x15+((-782)*q.x17+(599*q.x18+(2971*q.x19+((-2500)*q.x4+((-834)*q.x5+4166*q.x6)))))))))))≤0;dsimp only [q];linarith only [e]),(by have e:=bill ⟨0,0,16000000,16000000,-32000000,-20000000,4000000,-88000000,4000000,0,0,72000000⟩ (by unfold T60.EvenLine74.eligible;rw[if_neg (by decide)];exact ⟨by decide,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (4194304+((-2)*q.cr+(44*q.joint+((-4)*q.x10+((-10)*q.x14+(8*q.x15+((-8)*q.x17+(4*q.x18+((-28)*q.x19+(18*q.x27+((-50)*q.x4+((-50)*q.x5+(-18)*q.x8))))))))))))≤0;dsimp only [q];linarith only [e]),(by have e:=bill ⟨-41250000,-76000000,31250000,21500000,-58750000,-27500000,8250000,58750000,-6000000,6000000,6000000,0⟩ (by unfold T60.EvenLine74.eligible;rw[if_neg (by decide)];exact ⟨by decide,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (140509232+((-66)*q.cr+((-470)*q.joint+((-125)*q.x10+((-220)*q.x14+(250*q.x15+((-48)*q.x16+((-196)*q.x17+(158*q.x18+((-902)*q.x19+((-800)*q.x4+((-470)*q.x5+608*q.x6))))))))))))≤0;dsimp only [q];linarith only [e])⟩ | true => left;exact (by have e:=bill ⟨-96000000,0,22000000,26000000,0,-26000000,4000000,0,0,0,-48000000,0⟩ (by unfold T60.EvenLine74.eligible;rw[if_pos rfl]);norm_num [T60.EvenLine74.total] at e;change (13631488+((-4)*q.cr+((-11)*q.x10+((-26)*q.x14+((-26)*q.x15+((-26)*q.x17+(13*q.x18+(13*q.x19+(48*q.x27+((-100)*q.x4+(-4)*q.x5))))))))))≤0;dsimp only [q];linarith only [e])) (LF6135 q (by simpa only [q,shift76] using prices)) (guard77x9640 q gate.nqFour76) (atom140972 q gate.crossRear9) (LF6151 q (by simpa only [q,shift76] using prices)) a1097 a12 a298 (uCKv q (by simpa only [q,shift76] using prices)) a341 a9 a1089 (atom11 q gate.crossFour73) a127 a130 a134 a136 a140 (ugL q bad) a293 a294 a300 a302 a307 a320 a327 a333 a345 a348 a349 a601 a763 a880
 ·exact easy.2.1
 ·exact easy.2.2
 ·by_contra! bad
  exact uB1q (z:=q) (atom18 q gate.short63) a20 (uwd q b.r2) a353 (LF5167 q (by simpa only [q,shift76] using prices)) (LF6135 q (by simpa only [q,shift76] using prices)) (boost77x173228 q (by simpa only [q,shift76] using prices)) (BF8001 q band) (BF9051 q band) a8 a9 a10 a19 a118 a122 a127 a130 a134 a136 a137 a140 (ugC q bad) a293 a294 a300 a302 a307 a320 a327 a330 a346 a348 a350 a423 a671 a703 a763 a799 a1089 a1095 a994
 ·by_contra! bad
  exact uB1r (z:=q) a763 (LF5054 q (by simpa only [q,shift76] using prices)) a140 a9 (atom11 q gate.crossFour73) a12 a122 a127 a130 a134 a136 a137 a139 (ugE q bad) a293 a294 a300 a302 a307 a320 a327 a333 a341 a345 a347 a348 a353 a601 a703 a880 a991
 ·by_contra! bad
  exact uBtM (z:=q) a10 a118 a347 a1088 a8 (atom11 q gate.crossFour73) a12 a19 a122 a127 a130 a134 a136 a137 a139 a140 (ugB q bad) a293 a294 a300 a302 a307 a320 a327 a333 a341 a348 a350 a703 a763 a786 a981 a986
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  exact uB1s (z:=q) a13 a341 a880 (LF5054 q (by simpa only [q,shift76] using prices)) (boost77x173228 q (by simpa only [q,shift76] using prices)) (by cases flat with | false => right;exact ⟨(by have e:=bill ⟨-66640000,-166640000,52080000,31280000,55760000,-47920000,12480000,-5760000,0,0,0,0⟩ (by unfold T60.EvenLine74.eligible;rw[if_neg (by decide)];exact ⟨by decide,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (628097024+((-312)*q.cr+(144*q.joint+((-651)*q.x10+((-1198)*q.x14+((-2176)*q.x15+((-782)*q.x17+(599*q.x18+(2971*q.x19+((-2500)*q.x4+((-834)*q.x5+4166*q.x6)))))))))))≤0;dsimp only [q];linarith only [e]),(by have e:=bill ⟨0,0,16000000,16000000,-32000000,-20000000,4000000,-88000000,4000000,0,0,72000000⟩ (by unfold T60.EvenLine74.eligible;rw[if_neg (by decide)];exact ⟨by decide,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (4194304+((-2)*q.cr+(44*q.joint+((-4)*q.x10+((-10)*q.x14+(8*q.x15+((-8)*q.x17+(4*q.x18+((-28)*q.x19+(18*q.x27+((-50)*q.x4+((-50)*q.x5+(-18)*q.x8))))))))))))≤0;dsimp only [q];linarith only [e]),(by have e:=bill ⟨-41250000,-76000000,31250000,21500000,-58750000,-27500000,8250000,58750000,-6000000,6000000,6000000,0⟩ (by unfold T60.EvenLine74.eligible;rw[if_neg (by decide)];exact ⟨by decide,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (140509232+((-66)*q.cr+((-470)*q.joint+((-125)*q.x10+((-220)*q.x14+(250*q.x15+((-48)*q.x16+((-196)*q.x17+(158*q.x18+((-902)*q.x19+((-800)*q.x4+((-470)*q.x5+608*q.x6))))))))))))≤0;dsimp only [q];linarith only [e])⟩ | true => left;exact (by have e:=bill ⟨-96000000,0,22000000,26000000,0,-26000000,4000000,0,0,0,-48000000,0⟩ (by unfold T60.EvenLine74.eligible;rw[if_pos rfl]);norm_num [T60.EvenLine74.total] at e;change (13631488+((-4)*q.cr+((-11)*q.x10+((-26)*q.x14+((-26)*q.x15+((-26)*q.x17+(13*q.x18+(13*q.x19+(48*q.x27+((-100)*q.x4+(-4)*q.x5))))))))))≤0;dsimp only [q];linarith only [e])) a11 (atom18 q gate.short63) (ud3 q b.p8) (guard77x9642 q gate.cross22) (boost77x155897 q (by simpa only [q,mul_zero,add_zero] using prices)) (boost77x157887 q (by simpa only [q,mul_zero,add_zero] using prices)) (BF9026 q band) (BF9051 q band) a347 (guard77x9640 q gate.nqFour76) a293 (atom4823 q badx6) (LF6135 q (by simpa only [q,shift76] using prices)) (BF9047 q band) a298 (LF5167 q (by simpa only [q,shift76] using prices)) (BF8041 q band) a9 a19 a20 a115 a118 a127 a130 a134 a136 a137 (uhRWide q b.n3 badx6) a294 a300 a302 a307 a320 a327 a348 a349 a353 a423 a763 a1096 a1094 a1097
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  exact uB1t (z:=q) a10 (u1h q b.cor) (BF8001 q band) (by cases flat with | false => right;exact ⟨(by have e:=bill ⟨-66640000,-166640000,52080000,31280000,55760000,-47920000,12480000,-5760000,0,0,0,0⟩ (by unfold T60.EvenLine74.eligible;rw[if_neg (by decide)];exact ⟨by decide,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (628097024+((-312)*q.cr+(144*q.joint+((-651)*q.x10+((-1198)*q.x14+((-2176)*q.x15+((-782)*q.x17+(599*q.x18+(2971*q.x19+((-2500)*q.x4+((-834)*q.x5+4166*q.x6)))))))))))≤0;dsimp only [q];linarith only [e]),(by have e:=bill ⟨0,0,16000000,16000000,-32000000,-20000000,4000000,-88000000,4000000,0,0,72000000⟩ (by unfold T60.EvenLine74.eligible;rw[if_neg (by decide)];exact ⟨by decide,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (4194304+((-2)*q.cr+(44*q.joint+((-4)*q.x10+((-10)*q.x14+(8*q.x15+((-8)*q.x17+(4*q.x18+((-28)*q.x19+(18*q.x27+((-50)*q.x4+((-50)*q.x5+(-18)*q.x8))))))))))))≤0;dsimp only [q];linarith only [e]),(by have e:=bill ⟨-41250000,-76000000,31250000,21500000,-58750000,-27500000,8250000,58750000,-6000000,6000000,6000000,0⟩ (by unfold T60.EvenLine74.eligible;rw[if_neg (by decide)];exact ⟨by decide,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (140509232+((-66)*q.cr+((-470)*q.joint+((-125)*q.x10+((-220)*q.x14+(250*q.x15+((-48)*q.x16+((-196)*q.x17+(158*q.x18+((-902)*q.x19+((-800)*q.x4+((-470)*q.x5+608*q.x6))))))))))))≤0;dsimp only [q];linarith only [e])⟩ | true => left;exact (by have e:=bill ⟨-96000000,0,22000000,26000000,0,-26000000,4000000,0,0,0,-48000000,0⟩ (by unfold T60.EvenLine74.eligible;rw[if_pos rfl]);norm_num [T60.EvenLine74.total] at e;change (13631488+((-4)*q.cr+((-11)*q.x10+((-26)*q.x14+((-26)*q.x15+((-26)*q.x17+(13*q.x18+(13*q.x19+(48*q.x27+((-100)*q.x4+(-4)*q.x5))))))))))≤0;dsimp only [q];linarith only [e])) (by cases flat with | false => right;exact (by have e:=bill ⟨-21750000,-115000000,32000000,25750000,-53750000,-21750000,8500000,55500000,-22500000,22500000,22500000,-26500000⟩ (by unfold T60.EvenLine74.eligible;rw[if_neg (by decide)];exact ⟨by decide,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (185598132+((-68)*q.cr+((-444)*q.joint+((-128)*q.x10+((-174)*q.x14+(44*q.x15+((-180)*q.x16+((-296)*q.x17+(267*q.x18+((-831)*q.x19+((-106)*q.x27+((-800)*q.x4+((-626)*q.x5+(920*q.x6+106*q.x8))))))))))))))≤0;dsimp only [q];linarith only [e]) | true => left;exact (by have e:=bill ⟨-96000000,0,22000000,26000000,0,-26000000,4000000,0,0,0,-48000000,0⟩ (by unfold T60.EvenLine74.eligible;rw[if_pos rfl]);norm_num [T60.EvenLine74.total] at e;change (13631488+((-4)*q.cr+((-11)*q.x10+((-26)*q.x14+((-26)*q.x15+((-26)*q.x17+(13*q.x18+(13*q.x19+(48*q.x27+((-100)*q.x4+(-4)*q.x5))))))))))≤0;dsimp only [q];linarith only [e])) (charge790369 q cut629) a115 (LF6135 q (by simpa only [q,shift76] using prices)) (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) (atom140972 q gate.crossRear9) (boost77x152621 q (by simpa only [q,mul_zero,add_zero] using prices)) (boost77x154135 q (by simpa only [q,mul_zero,add_zero] using prices)) (boost77x154477 q (by simpa only [q,mul_zero,add_zero] using prices)) (boost77x154665 q (by simpa only [q,mul_zero,add_zero] using prices)) (boost77x155462 q (by simpa only [q,mul_zero,add_zero] using prices)) (boost77x155897 q (by simpa only [q,mul_zero,add_zero] using prices)) (boost77x156739 q (by simpa only [q,mul_zero,add_zero] using prices)) (boost77x157887 q (by simpa only [q,mul_zero,add_zero] using prices)) (boost77x159161 q (by simpa only [q,mul_zero,add_zero] using prices)) (boost77x173228 q (by simpa only [q,mul_zero,add_zero] using prices)) (boost77x173731 q (by simpa only [q,mul_zero,add_zero] using prices)) (contour77 q band) (split145002 q gate.cross145002) cash78 (LF6149 q (by simpa only [q,shift76] using prices)) (LF6150 q (by simpa only [q,shift76] using prices)) (LF6151 q (by simpa only [q,shift76] using prices)) (LF6152 q (by simpa only [q,shift76] using prices)) (LF6153 q (by simpa only [q,shift76] using prices)) (LF5167 q (by simpa only [q,shift76] using prices)) (uCLG q (by simpa only [q,shift76] using prices)) (by have e75:=ri;unfold upy qDegree uDegree yDegree at e75;change (41943040+((-40)*q.x10+((-80)*q.x14+((-45)*q.x15+((-60)*q.x17+(30*q.x18+((-200)*q.x4+((-184)*q.x5+176*q.x6))))))))≤0;dsimp only [q];linarith only [e75]) a139 (ud3 q b.p8) (ujf q b.p13) a981 a986 a991 a994 a1013 a1066 a1088 a1095 (BF9000 q (by rcases geo.degrees.first with e|e;left;unfold terminalSmall.uAoe at e;linarith only[e];right;unfold terminalSmall.uAof at e;linarith only[e])) (BF9001 q shift) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF9047 q band) (BF9014 q band) (BF9026 q band) (BF9017 q gate.crossEven75) (BF9051 q band) eb76 (uCKv q (by simpa only [q,shift76] using prices)) (LF5054 q (by simpa only [q,shift76] using prices)) (uwd q b.r2) a423 a1090 (BF8002 q band) a12 a13 a118 a122 a127 a130 a134 a136 a137 a140 (umf q badR) (ugj q badL) a293 a294 a298 a300 a302 a307 a320 a327 a330 a333 a341 a345 a348 a349 a350 a601 a671 a703 a712 a763 a880 a981 a1090 a1066 a1088
theorem uCYC {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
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
 have a12:=atom12 q gate.cross3
 have a19:=atom19 q gate.short41b
 have a35:=atom35 q fit.volume
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a125:=ud8 q r.r0
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a136:=umC q cut
 have a138:=uk5 q r.r7
 have a293:=uej q band.cc
 have a294:=udW q r.dn
 have a297:=ujr q hoff
 have a298:=uf5 q r.tn
 have a301:=ugu q r.ht
 have a302:=udy q r.un
 have a304:=ujs q r.ixn
 have a305:=ufd q r.ha
 have a307:=ueb q band.cap
 have a313:=ufe q r.sn
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a330:=uiN q b.p16
 have a333:=uhS q b.p13
 have a341:=ueC q b.p14
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a353:=give4 q prices
 have a452:=uAwR q prices
 have a594:=uCKH q prices
 have a600:=uCKM q prices
 have a672:=uCKv q prices
 have a703:=uAxY q prices
 have a713:=uCLG q prices
 have a763:=uAxv q prices
 have a771:=uAx0 q prices
 have a808:=uAyH q prices
 have a818:=uAyN q prices
 have a974:=uwt q band
 have a975:=u4R q ex32
 have a976:=u4S q band
 have a986:=u4T q geo.tr.1
 have a993:=uCGH q band
 have a994:=uww q geo.tr.2
 constructor
 ·by_contra! bad
  exact done55 (z:=q) a986 (ugD78a q mv.dn mv.tn bad) (uz4 q r.r5) (uiz q b.r3) (LF6135 q prices) (guard77x9640 q gate.nqFour76) (boost77x156587 q prices) (boost77x156988 q prices) (boost77x161497 q prices) (u2A q geo.tr.1) a12 (uon q (by have hv:=band.mn;norm_num at hv;exact hv)) (LF6235 q prices) (uADr q r.r1) (uwd q b.r2) (LF6236 q prices) a976 (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) a133 (LF5053 q prices) a349 (uen q r.r4) (LF5054 q prices) a974 (BF8005 q band) a10 (atom11 q gate.crossFour73) a35 a125 a130 a136 a138 (ugDOld77 q mv.dn mv.tn bad) a293 a294 a301 a302 a305 a307 a313 a320 a327 a333 a348 a350 a353 a594
 ·by_contra! bad
  exact done56 (z:=q) (uiy q b.r0) (uiz q b.r3) (LF5054 q prices) a8 a10 a127 a130 a133 a136 a138 (ugb q bad) a293 a294 a302 a304 a307 a320 a327 a333 a349 a350 a353 a600 a763
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done57 (z:=q) (lift78x232015 q prices) (step77x32 q band) (guard77x9640 q gate.nqFour76) (boost77x20461 q prices) (boost77x20463 q prices) (boost77x173228 q prices) (BF8007 q band) (LF5268 q prices) (LF5267 q prices) (LF5167 q prices) (LF5054 q prices) (uiy q b.r0) (uiz q b.r3) a8 a9 a10 (atom11 q gate.crossFour73) a12 a19 a35 a115 a118 a122 a127 a130 a133 a136 a138 a293 a294 a297 a298 a302 a304 a307 a320 a327 a330 a333 a341 a346 a349 a350 a353 a452 a672 a703 a713 a763 a771 a808 a818 a974 a975 a976 a993 a986 a994 (utf q ⟨ht,bad⟩)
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
   have ex32:(x 15-2*x 19)<2048∨2048<(x 15-2*x 19)∨((x 18-x 19)/2)<0∨0<((x 18-x 19)/2)∨joint≤1800∨cr≤0:=by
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
   have a117:=ue8 q r.r3
   have a118:=udr q b.p10
   have a120:=uADr q r.r1
   have a122:=ug9 q b.p12
   have a125:=ud8 q r.r0
   have a127:=ueo q b.p11
   have a130:=ueR q b.p17
   have a133:=ueE q r.r6
   have a136:=umC q cut
   have a137:=uon q mn
   have a138:=uk5 q r.r7
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a296:=uid q gm
   have a301:=ugu q r.ht
   have a302:=udy q r.un
   have a306:=ug3 q jn
   have a307:=ueb q band.cap
   have a311:=umJ q ln
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a333:=uhS q b.p13
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a349:=ueh q b.n1
   have a350:=udt q b.n3
   have a452:=uAwR q prices
   have a771:=uAx0 q prices
   have a808:=uAyH q prices
   have a818:=uAyN q prices
   have a974:=uwt q band
   have a975:=u4R q ex32
   have a976:=u4S q band
   have a980:=uwu q fst
   have a981:=uwv q shift
   have a995:=uAvm q geo.tr.1
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   exact done58 (z:=q) (uiY q bound) (liftEven5879 q prices) (lift78x232012 q prices) (lift78x232015 q prices) (lift78x232018 q prices) (lift78x232019 q prices) (atom4818 q bad8) (boost77x157887 q prices) (atom180567 q failB) (atom180591 q failB) (uz4 q r.r5) (uiN q b.p16) (uqA q b.hz) (uCLG q prices) (LF5054 q prices) (LF6135 q prices) (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) (boost77x20460 q prices) (boost77x20461 q prices) (boost77x20463 q prices) (boost77x20464 q prices) (boost77x39604 q prices) (atom140972 q gate.crossRear9) (boost77x154665 q prices) (boost77x156739 q prices) (uAAn q geo.tr.2) (usA q geo.tr.2) (u2A q geo.tr.1) (uCFF q band) (uAeu q geo.tr.1) (BF8006 q band) (BF8008 q band) (BF8014 q band) (BF8020 q mv.roof.sh) (BF9051 q band) (step77x32 q band) (rectPrice77 q band) (stairPrice77x32 q band) (uwd q b.r2) (LF6248 q prices) (atom10 q gate.crossFour68) (give4 q prices) (uAxY q prices) (uAxv q prices) (atom8 q gate.cross15) (atom4817 q failB) (uen q r.r4) (ujr q hoff) (ug5 q rfl) (LF5167 q prices) (uge q lm) (uf5 q r.tn) a981 (uCGH q band) (uww q geo.tr.2) (BF9023 q band) (BF9014 q band) (ufd q r.ha) (ufe q r.sn) (atom6 q bad6) (LF5267 q prices) (LF5268 q prices) (uiz q b.r3) (uiy q b.r0) (BF8050 q band) (BF8007 q band) (atom0 q bad5) (atom2 q bad3) (atom4 q bad2) (atom5 q bad0) (atom7 q bad7) a9 (atom11 q gate.crossFour73) a12 a13 a17 a19 a35 a117 a118 a120 a122 a125 a127 a130 a133 a136 a137 a138 a285 a293 a294 a296 a301 a302 a306 a307 a311 a320 a327 a333 a341 a348 a349 a350 a452 a771 a808 a818 a980 a981 a974 a975 a976 a995
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have a8:=atom8 q gate.cross15
   have a9:=atom9 q gate.crossPlus73
   have a17:=atom17 q failB
   have a35:=atom35 q fit.volume
   have a43:=atom43 q fit.area
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a130:=ueR q b.p17
   have a133:=ueE q r.r6
   have a136:=umC q cut
   have a138:=uk5 q r.r7
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a299:=ulq q jt
   have a301:=ugu q r.ht
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a305:=ufd q r.ha
   have a307:=ueb q band.cap
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a327:=udY q b.p16
   have a333:=uhS q b.p13
   have a348:=udh q b.n0
   have a858:=uCLz q prices
   by_contra! bad
   exact done59 (z:=q) (atom10 q gate.crossFour68) (ujs q r.ixn) (BF9003 q geo.tr.2) (ug9 q b.p12) (uiy q b.r0) (ug3 q jn) (udt q b.n3) (boost77x155897 q prices) (atom19 q gate.short41b) (ue8 q r.r3) (udr q b.p10) (uADr q r.r1) (uz4 q r.r5) (ueo q b.p11) (uiz q b.r3) (udX q b.p9) (uiN q b.p16) (ueC q b.p14) (give77 q prices) (uCKv q prices) (uAxY q prices) (LF6152 q prices) (guard77x9640 q gate.nqFour76) (boost77x20461 q prices) (boost77x20463 q prices) (u4S q band) (uAAn q geo.tr.2) (usA q geo.tr.2) (u2A q geo.tr.1) (BF8001 q band) (BF8020 q mv.roof.sh) (BF9051 q band) (stairPrice77x32 q band) a8 a9 a17 a35 a43 a125 a126 a130 a133 a136 a138 (ugM q bad) a285 a293 a294 a299 a301 a302 a303 a305 a307 a312 a313 a327 a333 a348 a858
theorem uDfT {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:upy x) (le:uo1 x)
 (aux:T60.uAYk 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) z (x 15) (x 16) (x 17) (x 19)) (w:upH .even 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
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
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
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
 have a174:=um3 q cut
 have a175:=un3 q mn
 have a272:=uAZo q le
 have a293:=uej q band.cc
 have a294:=udW q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a307:=ueb q band.cap
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a333:=uhS q b.p13
 have a341:=ueC q b.p14
 have a345:=uuE q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a378:=give32 q (by simpa only [q,shift76] using prices)
 have a433:=give87 q (by simpa only [q,shift76] using prices) rfl (by norm_num [q])
 have a790:=uAyC q (by simpa only [q,shift76] using prices)
 have a839:=uCLu q (by simpa only [q,shift76] using prices)
 have a900:=uAgg q (by simpa only [q,shift76] using prices)
 have a936:=uAzC q (by simpa only [q,shift76] using prices)
 have a956:=uAzK q (by simpa only [q,shift76] using prices)
 have a981:=uwv q shift
 have a986:=u4T q geo.tr.1
 have a991:=uyj q geo.tr.1
 constructor
 ·by_contra! bad
  exact uB1u (z:=q) a10 a19 a30 a127 a130 a134 a140 a174 (ugS q bad) a293 a294 a300 a302 a320 a327 a333 a348 a350 a378 a790
 ·by_contra! bad
  exact uB1v (z:=q) (atom18 q gate.short63) (LF5170 q (by simpa only [q,shift76] using prices)) (uf5 q le_rfl) a293 (give86 q (by simpa only [q,shift76] using prices)) (BF9046 q band) a20 a127 a130 a134 a140 a174 a175 (uf9 q bad) a294 a300 a302 a320 a327 a333 a341 a345 a348 a349 a433 a900 a956
 ·by_contra! bad
  exact uB1w (z:=q) a122 a140 (LF5171 q (by simpa only [q,shift76] using prices)) (LF6134 q (by simpa only [q,shift76] using prices)) (lift78x232180 q (by simpa only [q,shift76] using prices)) a981 a118 a320 (boost77x39635 q (by simpa only [q,mul_zero,add_zero] using prices)) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF18176 q gate.crossEven75x77) (u3r q ri) a790 (LF5173 q (by simpa only [q,shift76] using prices)) (LF6133 q (by simpa only [q,shift76] using prices)) (atom11130 q gate.crossEven73x77) a349 (LF5170 q (by simpa only [q,shift76] using prices)) (uf5 q le_rfl) (give86 q (by simpa only [q,shift76] using prices)) a12 (BF9046 q band) a307 a378 a936 (LF5168 q (by simpa only [q,shift76] using prices)) (LF5169 q (by simpa only [q,shift76] using prices)) a13 a30 (atom34 q bad) a127 a130 a134 a139 a174 a293 a294 a300 a302 a327 a333 a341 a345 a348 a350 a433 a839 a900
 ·by_contra! bad
  exact uB1x (z:=q) (atom18 q gate.short63) a30 a293 (LF6134 q (by simpa only [q,shift76] using prices)) (boost77x39635 q (by simpa only [q,mul_zero,add_zero] using prices)) (uATb q band) (guard77x9642 q gate.cross22) a956 (LF6133 q (by simpa only [q,shift76] using prices)) (guard77x9640 q gate.nqFour76) a9 a20 a127 a130 a134 a140 a174 a175 (ugA q bad) a294 a300 a302 a307 a320 a327 a333 a341 a345 a348 a378 a433
 ·by_contra! bad
  exact uB1y (z:=q) (atom11 q gate.crossFour73) (atom140972 q gate.crossRear9) (guard77x9640 q gate.nqFour76) (atom11130 q gate.crossEven73x77) (boost77x39635 q (by simpa only [q,shift76] using prices)) (BF8051 q band) a13 (LF5171 q (by simpa only [q,shift76] using prices)) (uf5 q le_rfl) a293 (BF9046 q band) a30 (give86 q (by simpa only [q,shift76] using prices)) (LF5170 q (by simpa only [q,shift76] using prices)) a12 a127 a130 a134 a140 a174 a175 (ugL q bad) a294 a300 a302 a307 a320 a327 a333 a341 a345 a348 a378 a433 a839
 ·by_contra! bad
  exact uB1z (z:=q) a12 a115 a118 (uwd q b.r2) a140 (ujf q b.p13) (boost77x39635 q (by simpa only [q,mul_zero,add_zero] using prices)) (lift78x232180 q (by simpa only [q,shift76] using prices)) (by have e:=bill ⟨-54400000,-161600000,46800000,34000000,-34800000,-46000000,11600000,62800000,0,0,0,-7200000⟩ (by exact ⟨by intro h;decide,Or.inr (Or.inl rfl)⟩);norm_num [T60.EvenLine74.total] at e;change (120586240+((-58)*q.cr+((-314)*q.joint+((-117)*q.x10+((-230)*q.x14+(4*q.x15+((-170)*q.x17+(115*q.x18+((-293)*q.x19+((-18)*q.x27+((-500)*q.x4+((-228)*q.x5+(808*q.x6+18*q.x8)))))))))))))≤0;dsimp only [q];linarith only [e]) (BF9002 q geo.tr.1) (BF9003 q geo.tr.2) (BF18176 q gate.crossEven75x77) (split145014 q gate.cross145014) (bandU791444 q band) (by cases flat with | false => right;exact (by have e:=bill ⟨-32800000,-100400000,400000,50000000,-400000,-400000,600000000,100000000,-49600000,49600000,49600000,-99200000⟩ ⟨(by intro hh;decide),Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))⟩;norm_num [T60.EvenLine74.total] at e;change (131072248+((-3000)*q.cr+((-500)*q.joint+((-1)*q.x10+((-2)*q.x14+((-496)*q.x15+((-248)*q.x16+((-374)*q.x17+(249*q.x18+(121*q.x19+((-248)*q.x27+((-500)*q.x4+((-336)*q.x5+(502*q.x6+248*q.x8))))))))))))))≤0;dsimp only [q];linarith only [e]) | true => left;exact (by have e:=bill ⟨-100000000,-100000000,25000000,25000000,0,-25000000,600000000,0,0,0,-50000000,0⟩ ⟨(by intro hh;cases hh),Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))⟩;norm_num [T60.EvenLine74.total] at e;change (1048576+((-48)*q.cr+((-1)*q.x10+((-2)*q.x14+((-2)*q.x15+((-2)*q.x17+(1*q.x18+(1*q.x19+(4*q.x27+((-8)*q.x4+8*q.x6))))))))))≤0;dsimp only [q];linarith only [e])) a122 a175 a320 (LF5170 q (by simpa only [q,shift76] using prices)) (LF6134 q (by simpa only [q,shift76] using prices)) (atom11130 q gate.crossEven73x77) a981 (BF9041 q band) a349 (uf5 q le_rfl) (by have e75:=ri;unfold upy qDegree uDegree yDegree at e75;change (41943040+((-40)*q.x10+((-80)*q.x14+((-45)*q.x15+((-60)*q.x17+(30*q.x18+((-200)*q.x4+((-184)*q.x5+176*q.x6))))))))≤0;dsimp only [q];linarith only [e75]) (LF5169 q (by simpa only [q,shift76] using prices)) (LF5171 q (by simpa only [q,shift76] using prices)) (give86 q (by simpa only [q,shift76] using prices)) (BF8042 q band) a13 a30 a127 a130 a134 a139 a174 (ugK q bad) a293 a294 a300 a302 a327 a333 a341 a345 a348 a350 a433 a839 a900
 ·by_contra! bad
  exact uB10 (z:=q) (boost77x39634 q (by simpa only [q,shift76] using prices)) (by have e:=bill ⟨-54400000,-161600000,46800000,34000000,-34800000,-46000000,11600000,62800000,0,0,0,-7200000⟩ (by exact ⟨by intro h;decide,Or.inr (Or.inl rfl)⟩);norm_num [T60.EvenLine74.total] at e;change (120586240+((-58)*q.cr+((-314)*q.joint+((-117)*q.x10+((-230)*q.x14+(4*q.x15+((-170)*q.x17+(115*q.x18+((-293)*q.x19+((-18)*q.x27+((-500)*q.x4+((-228)*q.x5+(808*q.x6+18*q.x8)))))))))))))≤0;dsimp only [q];linarith only [e]) (lift78x232180 q (by simpa only [q,mul_zero,add_zero] using prices)) (uf5 q (le_refl 0)) (atom11130 q gate.crossEven73x77) (boost77x39635 q (by simpa only [q,shift76] using prices)) a378 (LF5171 q (by simpa only [q,shift76] using prices)) (LF5169 q (by simpa only [q,shift76] using prices)) a790 (BF9046 q band) (BF9041 q band) a12 a13 a30 a127 a130 a134 a139 a140 a174 (ugJ q bad) a293 a294 a300 a302 a327 a333 a345 a348 a350 a433 a839
 ·by_contra! bad
  exact uB11 (z:=q) (atom11 q gate.crossFour73) (LF5172 q (by simpa only [q,shift76] using prices)) (boost77x39635 q (by simpa only [q,mul_zero,add_zero] using prices)) (by have e:=bill ⟨-100000000,-175000000,50000000,37500000,-87500000,-50000000,12500000,175000000,0,0,0,37500000⟩ (by exact ⟨by intro h;decide,Or.inl rfl⟩);norm_num [T60.EvenLine74.total] at e;change (4194304+((-2)*q.cr+((-28)*q.joint+((-4)*q.x10+((-8)*q.x14+(8*q.x15+((-6)*q.x17+(4*q.x18+((-26)*q.x19+(3*q.x27+((-16)*q.x4+(28*q.x6+(-3)*q.x8))))))))))))≤0;dsimp only [q];linarith only [e]) (by have e:=bill ⟨-54400000,-161600000,46800000,34000000,-34800000,-46000000,11600000,62800000,0,0,0,-7200000⟩ (by exact ⟨by intro h;decide,Or.inr (Or.inl rfl)⟩);norm_num [T60.EvenLine74.total] at e;change (120586240+((-58)*q.cr+((-314)*q.joint+((-117)*q.x10+((-230)*q.x14+(4*q.x15+((-170)*q.x17+(115*q.x18+((-293)*q.x19+((-18)*q.x27+((-500)*q.x4+((-228)*q.x5+(808*q.x6+18*q.x8)))))))))))))≤0;dsimp only [q];linarith only [e]) (uATb q band) a9 a20 a30 a127 a130 a134 a140 a174 (ugC q bad) a293 a294 a300 a302 a320 a327 a333 a341 a345 a348 a378 a433
 ·by_contra! bad
  exact uB12 (z:=q) a12 a30 a122 a127 a130 a134 a139 a174 a175 (ugE q bad) a293 a294 a300 a302 a320 a327 a333 a341 a345 a348 a350 a433 a790 a900 a991
 ·by_contra! bad
  exact uBtN (z:=q) a10 a13 a122 a127 a130 a134 a139 a174 a175 (ugB q bad) a272 a293 a294 a300 a302 a320 a327 a333 a341 a345 a348 a350 a433 a790 a900 a936 a956 a981 a986
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  exact uB13 (z:=q) (atom4823 q badx6) (atom18 q gate.short63) (ud3 q b.p8) (give86 q (by simpa only [q,shift76] using prices)) (LF6133 q (by simpa only [q,shift76] using prices)) (LF6134 q (by simpa only [q,shift76] using prices)) a9 (uf5 q le_rfl) (LF5172 q (by simpa only [q,shift76] using prices)) (LF5173 q (by simpa only [q,shift76] using prices)) a293 a30 (BF8042 q band) a20 a115 a118 a127 a130 a134 a174 a175 (uhRWide q b.n3 badx6) a294 a300 a302 a320 a327 a341 a345 a348 a349 a433 a900 a956
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  exact uB14 (z:=q) (lift78x232180 q (by simpa only [q,shift76] using prices)) a790 (LF5169 q (by simpa only [q,shift76] using prices)) (boost77x39634 q (by simpa only [q,mul_zero,add_zero] using prices)) (atom140972 q gate.crossRear9) a139 (guard77x9640 q gate.nqFour76) (boost77x39635 q (by simpa only [q,mul_zero,add_zero] using prices)) a122 a127 a134 a175 (LF5170 q (by simpa only [q,shift76] using prices)) (u2A q geo.tr.1) a13 a174 a349 (LF5171 q (by simpa only [q,shift76] using prices)) (give86 q (by simpa only [q,shift76] using prices)) (uf5 q le_rfl) a12 a30 a130 a140 (umf q badR) (ugj q badL) a293 a294 a300 a302 a320 a327 a333 a341 a345 a348 a350 a433 a839 a900
theorem uCYD {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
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
 have a19:=atom19 q gate.short41b
 have a30:=atom30 q fine512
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
 have a174:=um3 q cut
 have a175:=un3 q mn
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
 have a333:=uhS q b.p13
 have a341:=ueC q b.p14
 have a347:=uqA q b.hz
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a432:=give86 q prices
 have a675:=uAxO q prices
 have a676:=uAxP q prices
 have a736:=uAxl q prices
 have a846:=uAyc q prices
 have a869:=uAyj q prices
 have a877:=uAgV q prices
 have a900:=uAgg q prices
 have a936:=uAzC q prices
 have a956:=uAzK q prices
 have a980:=uwu q fst
 have a981:=uwv q shift
 have a995:=uAvm q geo.tr.1
 have a996:=uCGI q band
 have a997:=uATc q geo.tr.2
 constructor
 ·by_contra! bad
  exact done60 (z:=q) (uADr q r.r1) a995 (ugD78a q mv.dn mv.tn bad) (BF9041 q band) (uz4 q r.r5) a956 (LF6133 q prices) (guard77x9640 q gate.nqFour76) (ugD77a q mv.dn mv.tn bad) (u2A q geo.tr.1) (LF5170 q prices) (LF6128 q prices) (LF6129 q prices) a349 (LF5168 q prices) (LF5172 q prices) a320 a293 (uiY q bound) a304 (LF5173 q prices) a30 a996 a10 (atom11 q gate.crossFour73) a125 a126 a130 a133 a138 a174 a175 (ugDOld77 q mv.dn mv.tn bad) a294 a301 a302 a305 a307 a313 a327 a333 a341 a348 a350 a936
 ·by_contra! bad
  exact done61 (z:=q) a19 a30 (uiy q b.r0) (uiz q b.r3) a307 a349 (LF5169 q prices) a8 a43 a127 a130 a133 a138 a174 a175 (ugb q bad) a274 a294 a302 a304 a320 a327 a333 a341 a350 a432 a900 a956
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done62 (z:=q) (LF6129 q prices) (LF6133 q prices) (boost77x29015 q prices) (BF8051 q band) (LF6203 q prices) (LF6163 q prices) (uiy q b.r0) (LF5271 q prices) (LF5170 q prices) (LF5171 q prices) a348 (by change ((-1)*q.x20+((-1)*q.x27+q.x8))≤0;dsimp only [q];ring_nf <;> norm_num) (give87 q prices rfl (by dsimp only[q];linarith only[ht,hu])) (LF5169 q prices) (uiz q b.r3) a8 a19 a30 a35 a115 a118 a122 a127 a130 a133 a138 a174 a175 a293 a294 a298 a302 a304 a320 a327 a333 a341 a347 a349 a350 a432 a675 a676 a736 a846 a869 a877 a900 a956 a980 a981 a996 a995 a997 (utf q ⟨ht,bad⟩)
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
   have fine512:=band.fine512 (by decide)
   have a13:=atom13 q gate.crossEven73
   have a17:=atom17 q failB
   have a30:=atom30 q fine512
   have a118:=udr q b.p10
   have a122:=ug9 q b.p12
   have a125:=ud8 q r.r0
   have a127:=ueo q b.p11
   have a130:=ueR q b.p17
   have a133:=ueE q r.r6
   have a138:=uk5 q r.r7
   have a174:=um3 q cut
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a295:=uiY q bound
   have a296:=uid q gm
   have a302:=udy q r.un
   have a306:=ug3 q jn
   have a311:=umJ q ln
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a349:=ueh q b.n1
   have a350:=udt q b.n3
   have a432:=give86 q prices
   have a675:=uAxO q prices
   have a736:=uAxl q prices
   have a846:=uAyc q prices
   have a869:=uAyj q prices
   have a877:=uAgV q prices
   have a900:=uAgg q prices
   have a980:=uwu q fst
   have a998:=uAvn q band
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   exact done63 (z:=q) (ueb q band.cap) (LF6129 q prices) (atom180627 q failB) (LF6133 q prices) (boost77x29015 q prices) (boost77x39634 q prices) (LF6163 q prices) (LF6164 q prices) (atom4817 q failB) (atom11 q gate.crossFour73) (uwd q b.r2) (uiy q b.r0) (LF5169 q prices) (LF5171 q prices) (atom12 q gate.cross3) (atom6 q bad6) (LF5272 q prices) (LF5170 q prices) (BF8051 q band) (atom2 q bad3) (atom3 q bad4) (atom7 q bad7) a13 a17 a30 a118 a122 a125 a127 a130 a133 a138 a174 a285 a293 a294 a295 a296 a302 a306 a311 a320 a327 a341 a348 a349 a350 a432 a675 a736 a846 a869 a877 a900 a980 a998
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
   have a174:=um3 q cut
   have a175:=un3 q mn
   have a285:=uft q boost0
   have a294:=udW q r.dn
   have a302:=udy q r.un
   have a303:=uiE q gn
   have a305:=ufd q r.ha
   have a306:=ug3 q jn
   have a307:=ueb q band.cap
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a327:=udY q b.p16
   have a333:=uhS q b.p13
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a676:=uAxP q prices
   have a790:=uAyC q prices
   have a877:=uAgV q prices
   by_contra! bad
   exact done64 (z:=q) (atom27 q fit.size) (uz4 q r.r5) (ueR q b.p17) (udX q b.p9) (atom4817 q failB) (LF6133 q prices) (guard77x9640 q gate.nqFour76) (boost77x39634 q prices) (boost77x39635 q prices) (atom12 q gate.cross3) (by change (2+(2*q.ix+((-1)*q.x1+q.x9)))≤0;dsimp only [q];linarith only [mv.roof.lbs]) (udf q b.p15) (uAyc q prices) (ujf q b.p13) (uADr q mv.roof.lphi) (uej q band.cc) (LF5171 q prices) (urv q mv.roof.ldeg) (uiN q b.p16) (uwu q fst) (uwv q shift) (uAvm q geo.tr.1) (uCGI q band) (uATc q geo.tr.2) (uwd q b.r2) (uiY q bound) (uf5 q r.tn) (atom30 q fine512) (useAtom78x5043 q fit.low) (useAtom78x5237 q fit.width) (useAtom78x5003 q fit.range) (LF5170 q prices) a9 a10 a17 a43 a125 a126 a133 a138 a174 a175 (ugM q bad) a285 a294 a302 a303 a305 a306 a307 a312 a313 a327 a333 a341 a348 a676 a790 a877
theorem uDfU {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:upy x) (le:uo1 x)
 (aux:T60.uAYk 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) z (x 15) (x 16) (x 17) (x 19))
 (w:upH .even 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
 obtain ⟨joint,cr,band,⟨flat,bill⟩,prices⟩:=aux.2.1 (by decide)
 let xr:ℚ:=0
 let sr:ℚ:=0
 have fee:Fee53 .even ((x 18-x 19)/2) (x 15-2*x 19) 0 sr:=rfl
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have eb76:F9045 q:=by cases flat with | false => right;have e:=bill ⟨0,0,0,50000000,0,0,0,0,-50000000,50000000,50000000,-100000000⟩ (by exact ⟨by intro h;first | contradiction | decide,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (1048578+((-4)*q.x15+((-2)*q.x16+((-3)*q.x17+(2*q.x18+(q.x19+((-2)*q.x27+((-4)*q.x4+((-4)*q.x5+2*q.x8)))))))))≤0;dsimp only [q];linarith only [e] | true => left;have e:=bill ⟨-100000000,0,25000000,25000000,0,-25000000,25000000,0,0,0,-50000000,0⟩ (by exact ⟨by intro h;first | contradiction | decide,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (1048576+((-2)*q.cr+((-1)*q.x10+((-2)*q.x14+((-2)*q.x15+((-2)*q.x17+(q.x18+(q.x19+(4*q.x27+(-8)*q.x4)))))))))≤0;dsimp only [q];linarith only [e]
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have triple:=band.triple64x73 rfl
 have a9:=atom9 q gate.crossPlus73
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a65:=atom65 q triple
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a139:=uoP q b.r1
 have a140:=uiz q b.r3
 have a143:=ume q cut
 have a144:=uph q mn
 have a293:=uej q band.cc
 have a294:=udW q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a307:=ueb q band.cap
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a333:=uhS q b.p13
 have a341:=ueC q b.p14
 have a345:=uuE q rfl
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a383:=give37 q (by simpa only [q,shift76] using prices)
 have a407:=give61 q (by simpa only [q,shift76] using prices)
 have a408:=give62 q (by simpa only [q,shift76] using prices)
 have a425:=give79 q (by simpa only [q,shift76] using prices)
 have a437:=give91 q (by simpa only [q,shift76] using prices) rfl
 have a450:=uCIg q (by simpa only [q,shift76] using prices)
 have a455:=uCIj q (by simpa only [q,shift76] using prices)
 have a470:=uCIp q (by simpa only [q,shift76] using prices) rfl
 have a660:=uCKn q (by simpa only [q,shift76] using prices) rfl (by norm_num [q])
 have a700:=uAxX q (by simpa only [q,shift76] using prices)
 have a788:=uAx7 q (by simpa only [q,shift76] using prices)
 have a857:=uCLy q (by simpa only [q,shift76] using prices)
 constructor
 ·by_contra! bad
  exact uB15 (z:=q) (atom8 q gate.cross15) a350 a383 (give92 q (by simpa only [q,shift76] using prices)) a9 a19 a65 a127 a130 a134 a140 a143 (ugS q bad) a293 a294 a300 a302 a320 a327 a333 a345 a348 a437 a660 a788
 ·by_contra! bad
  exact uB16 (z:=q) a9 a20 a65 a127 a130 a134 a140 a143 (uf9 q bad) a293 a294 a302 a320 a327 a333 a348 a349 a407 a408 a700
 ·by_contra! bad
  exact uB17 (z:=q) (by have e75:=ri;unfold upy qDegree uDegree yDegree at e75;change (41943040+((-40)*q.x10+((-80)*q.x14+((-45)*q.x15+((-60)*q.x17+(30*q.x18+((-200)*q.x4+((-184)*q.x5+176*q.x6))))))))≤0;dsimp only [q];linarith only [e75]) a115 a118 (ug9 q b.p12) (ujf q b.p13) eb76 (atom12 q gate.cross3) a348 (uAxJ q (by simpa only [q,shift76] using prices)) a788 a857 (uf5 q le_rfl) (LF5174 q (by simpa only [q,shift76] using prices)) a144 a341 (BF8022 q band) (BF8030 q band) (BF8043 q gate.crossEven75) a13 (atom34 q bad) a65 a127 a130 a134 a140 a143 a293 a294 a300 a302 a307 a320 a327 a333 a345 a349 a350 a455 a660
 ·by_contra! bad
  exact uB18 (z:=q) a341 a348 a383 (LF5177 q (by simpa only [q,shift76] using prices)) (LF6142 q (by simpa only [q,shift76] using prices)) (by have e:=bill ⟨-65000000,-167500000,48750000,35000000,-51250000,-47500000,11250000,65000000,0,0,0,-2500000⟩ (by exact ⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.EvenLine74.total] at e;change (39845888+((-18)*q.cr+((-104)*q.joint+((-39)*q.x10+((-76)*q.x14+(26*q.x15+((-56)*q.x17+(38*q.x18+((-146)*q.x19+((-2)*q.x27+((-160)*q.x4+((-56)*q.x5+(268*q.x6+2*q.x8)))))))))))))≤0;dsimp only [q];linarith only [e]) (by have e:=bill ⟨-100000000,-175000000,50000000,37500000,-87500000,-50000000,12500000,175000000,0,0,0,37500000⟩ (by exact ⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.EvenLine74.total] at e;change (4194304+((-2)*q.cr+((-28)*q.joint+((-4)*q.x10+((-8)*q.x14+(8*q.x15+((-6)*q.x17+(4*q.x18+((-26)*q.x19+(3*q.x27+((-16)*q.x4+(28*q.x6+(-3)*q.x8))))))))))))≤0;dsimp only [q];linarith only [e]) (BF8022 q band) (quadPrice76 q band) (octPrice77 q band) (atom8 q gate.cross15) a19 (uAxJ q (by simpa only [q,shift76] using prices)) a9 a65 a127 a130 a134 a140 a143 (ugA q bad) a293 a294 a300 a302 a307 a320 a327 a333 a346 a407 a437 a660 a700
 ·by_contra! bad
  exact uB19 (z:=q) (uwd q b.r2) a144 a341 a383 a857 (atom140972 q gate.crossRear9) (BF8022 q band) (quadPrice76 q band) (atom11 q gate.crossFour73) a65 a127 a130 a134 a139 a140 a143 (ugL q bad) a293 a294 a300 a302 a307 a327 a333 a345 a348 a425 a660 a700
 ·by_contra! bad
  exact uB2A (z:=q) (atom140972 q gate.crossRear9) (BF9003 q geo.tr.2) (atom11130 q gate.crossEven73x77) (atom12 q gate.cross3) (uwd q b.r2) a857 (by have e75:=ri;unfold upy qDegree uDegree yDegree at e75;change (41943040+((-40)*q.x10+((-80)*q.x14+((-45)*q.x15+((-60)*q.x17+(30*q.x18+((-200)*q.x4+((-184)*q.x5+176*q.x6))))))))≤0;dsimp only [q];linarith only [e75]) a115 a118 (ug9 q b.p12) (ujf q b.p13) a700 eb76 a139 a307 a348 (uf5 q le_rfl) (uAxJ q (by simpa only [q,shift76] using prices)) (LF5174 q (by simpa only [q,shift76] using prices)) a144 a341 (BF8022 q band) (BF8030 q band) (BF8043 q gate.crossEven75) a13 a65 a127 a130 a134 a140 a143 (ugK q bad) a293 a294 a300 a302 a320 a327 a333 a345 a350 a425 a450 a455 a660
 ·by_contra! bad
  exact uB2B (z:=q) a144 (boost77x160742 q (by simpa only [q,mul_zero,add_zero] using prices)) (by have e75:=ri;unfold upy qDegree uDegree yDegree at e75;change (41943040+((-40)*q.x10+((-80)*q.x14+((-45)*q.x15+((-60)*q.x17+(30*q.x18+((-200)*q.x4+((-184)*q.x5+176*q.x6))))))))≤0;dsimp only [q];linarith only [e75]) a115 a118 (ug9 q b.p12) a700 (ujf q b.p13) a425 (BF9017 q gate.crossEven75) eb76 (atom12 q gate.cross3) a349 a350 a788 a857 (uf5 q le_rfl) (uAxJ q (by simpa only [q,shift76] using prices)) (LF5174 q (by simpa only [q,shift76] using prices)) a341 (BF8022 q band) (BF8030 q band) a13 a65 a127 a130 a134 a140 a143 (ugJ q bad) a293 a294 a300 a302 a307 a320 a327 a333 a345 a348 a450 a455 a660
 ·by_contra! bad
  exact uB2C (z:=q) a11 (by have e:=bill ⟨-65000000,-167500000,48750000,35000000,-51250000,-47500000,11250000,65000000,0,0,0,-2500000⟩ (by exact ⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.EvenLine74.total] at e;change (39845888+((-18)*q.cr+((-104)*q.joint+((-39)*q.x10+((-76)*q.x14+(26*q.x15+((-56)*q.x17+(38*q.x18+((-146)*q.x19+((-2)*q.x27+((-160)*q.x4+((-56)*q.x5+(268*q.x6+2*q.x8)))))))))))))≤0;dsimp only [q];linarith only [e]) (by have e:=bill ⟨-100000000,-175000000,50000000,37500000,-87500000,-50000000,12500000,175000000,0,0,0,37500000⟩ (by exact ⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.EvenLine74.total] at e;change (4194304+((-2)*q.cr+((-28)*q.joint+((-4)*q.x10+((-8)*q.x14+(8*q.x15+((-6)*q.x17+(4*q.x18+((-26)*q.x19+(3*q.x27+((-16)*q.x4+(28*q.x6+(-3)*q.x8))))))))))))≤0;dsimp only [q];linarith only [e]) a13 a345 a660 a700 a857 (give92 q (by simpa only [q,shift76] using prices)) a19 a788 (LF5177 q (by simpa only [q,shift76] using prices)) (uf5 q le_rfl) (atom8 q gate.cross15) (BF9015 q band) (BF9016 q band) eb76 a9 a65 a127 a130 a134 a140 a143 (ugC q bad) a293 a294 a300 a302 a307 a320 a327 a333 a346 a348 a383 a407 a437
 ·by_contra! bad
  exact uB2D (z:=q) (atom12 q gate.cross3) a127 a13 a134 a143 a144 (ui6 q rfl) (ug9 q b.p12) (BF8003 q geo.tr.1) (atom11 q gate.crossFour73) a65 a130 a140 (ugE q bad) a293 a294 a302 a320 a327 a333 a341 a345 a348 a350 a450 a660 a700 a788 a857
 ·by_contra! bad
  exact uBtO (z:=q) (atom11 q gate.crossFour73) a127 a134 a139 a143 (uqA q b.hz) a857 (uAxJ q (by simpa only [q,shift76] using prices)) (uf5 q le_rfl) (atom12 q gate.cross3) (ug9 q b.p12) a13 (give92 q (by simpa only [q,shift76] using prices)) (BF8003 q geo.tr.1) a10 a65 a130 a140 (ugB q bad) a293 a294 a300 a302 a320 a327 a333 a341 a346 a348 a350 a408 a470 a660 a788
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  exact uB2E (z:=q) a19 (ud3 q b.p8) (atom4823 q badx6) (guard77x9642 q gate.cross22) a13 a345 a660 a857 a333 a408 (LF6142 q (by simpa only [q,shift76] using prices)) (give92 q (by simpa only [q,shift76] using prices)) (ug9 q b.p12) (uwd q b.r2) (ujf q b.p13) (BF9000 q (by rcases geo.degrees.first with e|e;left;unfold terminalSmall.uAoe at e;linarith only[e];right;unfold terminalSmall.uAof at e;linarith only[e])) (BF9001 q (by rcases geo.degrees.shifted with e|e;left;unfold terminalSmall.ut8 at e;linarith only[e];right;unfold terminalSmall.umR at e;linarith only[e])) (BF9003 q geo.tr.2) (BF9016 q band) (BF9008 q band) eb76 (uf5 q le_rfl) (LF5177 q (by simpa only [q,shift76] using prices)) a9 a20 a65 a115 a118 a127 a130 a134 a143 a144 (uhRWide q b.n3 badx6) a294 a300 a302 a320 a327 a348 a349 a407 a700
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  exact uB2F (z:=q) a383 a788 (atom11130 q gate.crossEven73x77) (boost77x160742 q (by simpa only [q,mul_zero,add_zero] using prices)) (by have e:=bill ⟨-65000000,-167500000,48750000,35000000,-51250000,-47500000,11250000,65000000,0,0,0,-2500000⟩ (by exact ⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.EvenLine74.total] at e;change (39845888+((-18)*q.cr+((-104)*q.joint+((-39)*q.x10+((-76)*q.x14+(26*q.x15+((-56)*q.x17+(38*q.x18+((-146)*q.x19+((-2)*q.x27+((-160)*q.x4+((-56)*q.x5+(268*q.x6+2*q.x8)))))))))))))≤0;dsimp only [q];linarith only [e]) (quadPrice76 q band) (octPrice77 q band) (fourGrid78 q band) (split145002 q gate.cross145002) (guard77x9640 q gate.nqFour76) (atom140972 q gate.crossRear9) a139 (u2A q geo.tr.1) a127 a134 a143 a144 a350 (uAxJ q (by simpa only [q,shift76] using prices)) (by have e75:=ri;unfold upy qDegree uDegree yDegree at e75;change (41943040+((-40)*q.x10+((-80)*q.x14+((-45)*q.x15+((-60)*q.x17+(30*q.x18+((-200)*q.x4+((-184)*q.x5+176*q.x6))))))))≤0;dsimp only [q];linarith only [e75]) (atom12 q gate.cross3) (ug9 q b.p12) (uwd q b.r2) eb76 a348 a425 (LF5174 q (by simpa only [q,shift76] using prices)) a13 a65 a130 a140 (umf q badR) (ugj q badL) a293 a294 a300 a302 a320 a327 a333 a341 a345 a349 a450 a455 a660 a857
theorem uCYE {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:upy x) (le:uo1 x)
 (aux:T60.uAYk 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) z (x 15) (x 16) (x 17) (x 19))
 (w:upH .even 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,band,⟨flat,bill⟩,prices⟩:=aux.2.1 (by decide)
 let xr:ℚ:=0
 let sr:ℚ:=0
 have fee:Fee53 .even ((x 18-x 19)/2) (x 15-2*x 19) 0 sr:=rfl
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have eb76:F9045 q:=by cases flat with | false => right;have e:=bill ⟨0,0,0,50000000,0,0,0,0,-50000000,50000000,50000000,-100000000⟩ (by exact ⟨by intro h;first | contradiction | decide,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (1048578+((-4)*q.x15+((-2)*q.x16+((-3)*q.x17+(2*q.x18+(q.x19+((-2)*q.x27+((-4)*q.x4+((-4)*q.x5+2*q.x8)))))))))≤0;dsimp only [q];linarith only [e] | true => left;have e:=bill ⟨-100000000,0,25000000,25000000,0,-25000000,25000000,0,0,0,-50000000,0⟩ (by exact ⟨by intro h;first | contradiction | decide,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (1048576+((-2)*q.cr+((-1)*q.x10+((-2)*q.x14+((-2)*q.x15+((-2)*q.x17+(q.x18+(q.x19+(4*q.x27+(-8)*q.x4)))))))))≤0;dsimp only [q];linarith only [e]
 have fst:2*(x 17+x 14)≤2*x 16+x 1-4∨4*(x 17+x 14)≤4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
  rcases mv.roof.fst with e|e
  ·left
   linear_combination e+mv.roof.low
  ·right
   linear_combination e+3*mv.roof.low
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have triple:=band.triple64x73 rfl
 have hoff:x 8-z-(2*dt+du)≤x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=atom10 q gate.crossFour68
 have a11:=atom11 q gate.crossFour73
 have a19:=atom19 q gate.short41b
 have a35:=atom35 q fit.volume
 have a65:=atom65 q triple
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a125:=ud8 q r.r0
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a138:=uk5 q r.r7
 have a143:=ume q cut
 have a274:=u3r q ri
 have a293:=uej q band.cc
 have a294:=udW q r.dn
 have a297:=ujr q hoff
 have a301:=ugu q r.ht
 have a302:=udy q r.un
 have a304:=ujs q r.ixn
 have a305:=ufd q r.ha
 have a307:=ueb q band.cap
 have a313:=ufe q r.sn
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a333:=uhS q b.p13
 have a346:=ug5 q rfl
 have a347:=uqA q b.hz
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a471:=uCIq q prices
 have a659:=uAxJ q prices
 have a700:=uAxX q prices
 have a768:=uAf9 q prices
 have a788:=uAx7 q prices
 have a801:=uAyF q prices
 have a870:=uAyk q prices
 have a980:=uwu q fst
 constructor
 ·by_contra! bad
  exact done65 (z:=q) a659 (BF9002 q geo.tr.1) (ugD187a q mv.dn bad) (ue8 q r.r3) (uADr q r.r1) (uz4 q r.r5) (uen q r.r4) a274 (ueC q b.p14) a349 (LF5177 q prices) (guard77x9640 q gate.nqFour76) a980 (uAAn q geo.tr.2) (usA q geo.tr.2) (u2A q geo.tr.1) (uCFM q band) (BF8004 q geo.tr.2) (BF8020 q mv.roof.sh) (BF8022 q band) a307 (LF6258 q prices) a10 (atom11 q gate.crossFour73) a65 a125 a130 a133 a138 a143 (ugDOld77 q mv.dn mv.tn bad) a293 a294 a301 a302 a305 a313 a320 a327 a333 a348 a350 a700 a788
 ·by_contra! bad
  exact done66 (z:=q) (uiy q b.r0) (uiz q b.r3) a301 a659 (atom8 q gate.cross15) a10 a35 a65 a127 a130 a138 a143 (ugb q bad) a274 a293 a294 a302 a304 a307 a320 a327 a333 a349 a350 a471 a700
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact done67 (z:=q) (by have e:=bill ⟨26400000,-174400000,49600000,37600000,-87200000,-50400000,13600000,86400000,0,0,0,13600000⟩ (by exact ⟨by intro h;decide,rfl,rfl⟩);norm_num [T60.EvenLine74.total] at e;change (66060288+((-34)*q.cr+((-216)*q.joint+((-62)*q.x10+((-126)*q.x14+(124*q.x15+((-94)*q.x17+(63*q.x18+((-405)*q.x19+(17*q.x27+((-250)*q.x4+((-316)*q.x5+(436*q.x6+(-17)*q.x8)))))))))))))≤0;dsimp only [q];linarith only [e]) (ueC q b.p14) (guard77x9640 q gate.nqFour76) (BF9005 q band) (BF9008 q band) (BF9015 q band) (BF9016 q band) (BF8020 q mv.roof.sh) (uiy q b.r0) (uiz q b.r3) (uf5 q mv.tn) (atom12 q gate.cross3) a350 a788 (atom43 q fit.area) (by change ((-108829)+(q.x1+((-1)*q.x27+(q.x4+q.x5))))≤0;dsimp only [q];linarith only [fit.gap]) (useAtom78x5237 q fit.width) (LF5177 q prices) (BF9015 q band) (BF9016 q band) eb76 a10 a19 a35 a65 a115 a118 a122 a127 a130 a133 a138 a143 a293 a294 a297 a302 a304 a307 a320 a327 a333 a346 a347 a349 a471 a659 a768 a801 a870 a980 (uhm q ⟨ht,bad⟩)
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
   have triple:=band.triple64x73 rfl
   have a11:=atom11 q gate.crossFour73
   have a17:=atom17 q failB
   have a65:=atom65 q triple
   have a118:=udr q b.p10
   have a122:=ug9 q b.p12
   have a125:=ud8 q r.r0
   have a127:=ueo q b.p11
   have a130:=ueR q b.p17
   have a133:=ueE q r.r6
   have a138:=uk5 q r.r7
   have a143:=ume q cut
   have a285:=uft q boost0
   have a293:=uej q band.cc
   have a294:=udW q r.dn
   have a295:=uiY q bound
   have a296:=uid q gm
   have a306:=ug3 q jn
   have a307:=ueb q band.cap
   have a311:=umJ q ln
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a768:=uAf9 q prices
   have a801:=uAyF q prices
   have a870:=uAyk q prices
   have a980:=uwu q fst
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   exact done68 (z:=q) (atom0 q bad5) (uiy q b.r0) (ugu q r.ht) (ueC q b.p14) (atom4817 q failB) (LF6142 q prices) (guard77x9640 q gate.nqFour76) (BF9005 q band) (BF9015 q band) (BF9016 q band) (atom2 q bad3) (atom4 q bad2) (atom6 q bad6) (atom11 q gate.crossFour73) a17 a65 a118 a122 a125 a127 a130 a133 a138 a143 a285 a293 a294 a295 a296 a306 a307 a311 a320 a327 a768 a801 a870 a980
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have triple:=band.triple64x73 rfl
   have a10:=atom10 q gate.crossFour68
   have a17:=atom17 q failB
   have a35:=atom35 q fit.volume
   have a43:=atom43 q fit.area
   have a65:=atom65 q triple
   have a125:=ud8 q r.r0
   have a133:=ueE q r.r6
   have a138:=uk5 q r.r7
   have a143:=ume q cut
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
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a333:=uhS q b.p13
   have a348:=udh q b.n0
   have a438:=give92 q prices
   have a659:=uAxJ q prices
   have a768:=uAf9 q prices
   by_contra! bad
   exact done69 (z:=q) (uiz q b.r3) (ulq q jt) (atom180591 q failB) a10 a17 a35 a43 a65 a125 a133 a138 a143 (ugM q bad) a285 a293 a294 a301 a302 a303 a305 a306 a312 a313 a320 a327 a333 a348 a438 a659 a768
theorem uDfV {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (b:Plain53 x z)
 (ri:ufj x) (le:lossE x)
 (w:uiR .f 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Fits60 x z:=by
 obtain ⟨joint,cr,xr,sr,band,fee,pay78,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have tFee:=tight rfl
 norm_num at tFee
 have fine512:=band.fine512 (by decide)
 have a11:=atom11 q gate.crossFour73
 have a13:=atom13 q gate.crossEven73
 have a19:=atom19 q gate.short41b
 have a20:=atom20 q gate.wr72
 have a30:=atom30 q fine512
 have a115:=udf q b.p15
 have a118:=udr q b.p10
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a134:=uiy q b.r0
 have a140:=uiz q b.r3
 have a189:=um4 q cut
 have a190:=unM q mn
 have a234:=uAR1 q tFee
 have a294:=udW q (le_refl 0)
 have a300:=ui6 q ht
 have a302:=udy q (le_refl 0)
 have a307:=ueb q band.cap
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a331:=ud3 q b.p8
 have a333:=uhS q b.p13
 have a341:=ueC q b.p14
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a545:=uAfm q (by simpa only [q,shift76] using prices)
 have a560:=uAfo q (by simpa only [q,shift76] using prices)
 have a784:=uCLe q (by simpa only [q,shift76] using prices)
 have a856:=uAgQ q (by simpa only [q,shift76] using prices)
 have a862:=uAgT q (by simpa only [q,shift76] using prices)
 have a906:=uAyx q (by simpa only [q,shift76] using prices)
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2G (z:=q) (LF6202 q (by simpa only [q,shift76] using prices)) (BF9003 q geo.tr.2) a130 (uiN q b.p16) (usA q geo.tr.2) (u2A q geo.tr.1) (uCFt q band) a19 a115 a118 a127 a189 a190 a234 (ugS q bad) a294 a300 a302 a320 (ubz q pos) a331 a341 a350 a560 a862 a906
  ·exact uB2H (z:=q) (uCGD q band) (uf5 q (le_refl 0)) (ueI q band.xx) (LF6202 q (by simpa only [q,mul_zero,add_zero] using prices)) (uCFb q band) (uCFt q band) (BF8033 q band) a19 a115 a118 a127 a130 a189 a190 a234 (ugS q bad) a294 a300 a302 a320 a331 a341 a350 a560 a862 a906
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2I (z:=q) (atom18 q gate.short63) a349 a856 (BF9010 q band) a20 a30 a115 a118 a127 a189 a190 a234 (uf9 q bad) a294 a300 a302 a320 (ubz q pos) a331 a341 a348 a545 a906
  ·exact uB2J (z:=q) (atom18 q gate.short63) a349 a856 (BF9010 q band) a20 a30 a115 a118 a127 a130 a189 a190 a234 (uf9 q bad) a294 a300 a302 a320 a331 a341 a348 a545 a906
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2K (z:=q) a13 a30 (atom34 q bad) a115 a118 a127 a189 a190 a234 a294 a300 a302 a320 (ubz q pos) a331 a341 a348 a350 a560 a784
  ·exact uB2L (z:=q) a13 a30 (atom34 q bad) a115 a118 a127 a130 a134 a189 a190 a234 a294 a300 a302 a320 a327 a341 a348 a350 a560 a784
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2M (z:=q) (atom9 q gate.crossPlus73) a19 (ug9 q b.p12) a130 (uiN q b.p16) (ujf q b.p13) (ueI q band.xx) (uqA q b.hz) (LF6202 q (by simpa only [q,shift76] using prices)) (BF9002 q geo.tr.1) a856 (uCFb q band) a20 a30 a115 a118 a127 a189 a190 a234 (ugA q bad) a294 a300 a302 a320 (ubz q pos) a331 a341 a560 a862 a906
  ·exact uB2N (z:=q) a19 (uej q band.cc) a348 (BF8033 q band) (half77 q band) (ueI q band.xx) (LF6202 q (by simpa only [q,mul_zero,add_zero] using prices)) (guard77x9642 q gate.cross22) (guard77x9640 q gate.nqFour76) (atom9 q gate.crossPlus73) (uqA q b.hz) a856 (uCFb q band) a20 a30 a115 a118 a127 a130 a189 a190 a234 (ugA q bad) a294 a300 a302 a320 a331 a341 a560 a862 a906
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2O (z:=q) (atom11130 q gate.crossEven73x77) (atom140972 q gate.crossRear9) (atom12 q gate.cross3) a349 a856 (uCFb q band) (atom11 q gate.crossFour73) a13 a30 a115 a118 a127 a189 a190 a234 (ugL q bad) a294 a300 a302 a320 (ubz q pos) a331 a341 a348 a545 a906
  ·exact uB2P (z:=q) (atom11130 q gate.crossEven73x77) (atom140972 q gate.crossRear9) (atom12 q gate.cross3) (uej q band.cc) a349 a856 (LF6168 q (by simpa only [q,shift76] using prices)) (uCFb q band) (atom11 q gate.crossFour73) a13 a30 a115 a118 a127 a130 a189 a190 a234 (ugL q bad) a294 a300 a302 a320 a331 a341 a348 a545 a906
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2Q (z:=q) (atom11130 q gate.crossEven73x77) (atom12 q gate.cross3) a906 (uCFb q band) a13 a30 a115 a118 a127 a189 a190 a234 (ugK q bad) a294 a300 a302 a320 (ubz q pos) a331 a341 a348 a350 a560 a784
  ·exact uB2R (z:=q) (atom11130 q gate.crossEven73x77) (uCGD q band) (atom12 q gate.cross3) (uej q band.cc) a906 (uCFb q band) a13 a30 a115 a118 a127 a130 a134 a189 a190 a234 (ugK q bad) a294 a300 a302 a320 a327 a341 a348 a350 a560 a784
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2S (z:=q) (ug9 q b.p12) a130 (uiN q b.p16) (ujf q b.p13) (atom11130 q gate.crossEven73x77) (uCGD q band) (BF9002 q geo.tr.1) a13 a30 a115 a118 a127 a189 a190 a234 (ugJ q bad) a294 a300 a302 a320 (ubz q pos) a331 a341 a348 a350 a560 a784
  ·exact uB2T (z:=q) (LF6202 q (by simpa only [q,shift76] using prices)) (BF8033 q band) (atom11130 q gate.crossEven73x77) (atom12 q gate.cross3) a13 a30 a115 a118 a127 a130 a134 a189 a190 a234 (ugJ q bad) a294 a300 a302 a320 a327 a341 a348 a350 a560 a784
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2U (z:=q) (atom9 q gate.crossPlus73) a19 (ug9 q b.p12) a130 (uiN q b.p16) (ujf q b.p13) (uqA q b.hz) (BF9002 q geo.tr.1) (half77 q band) (LF6202 q (by simpa only [q,shift76] using prices)) (uf5 q le_rfl) (BF9010 q band) a20 a30 a115 a118 a127 a189 a190 a234 (ugC q bad) a294 a300 a302 a320 (ubz q pos) a331 a341 a348 a560 a906
  ·exact uB2V (z:=q) (atom18 q gate.short63) (uej q band.cc) (ueI q band.xx) (boost77x241060 q (by simpa only [q,shift76] using prices)) (half77 q band) (gridBand791153 q band) (uf5 q le_rfl) (LF6202 q (by simpa only [q,shift76] using prices)) (BF9010 q band) a20 a30 a115 a118 a127 a130 a189 a190 a234 (ugC q bad) a294 a300 a302 a320 a331 a341 a348 a560 a906
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2W (z:=q) a13 a30 a127 a130 a134 a189 a190 a234 (ugE q bad) a294 a300 a302 a320 (ubz q pos) a327 a348 a560 a784 a856 a862
  ·exact uB2X (z:=q) a13 a30 a127 a134 a140 a189 a190 a234 (ugE q bad) a294 a300 a302 a307 a320 a327 a333 a348 a350 a784 a856 a862
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uBtP (z:=q) a19 a30 a127 a130 a134 a189 a190 a234 (ugB q bad) a294 a302 a320 (ubz q pos) a327 a348 a350 a545 a560 a856
  ·exact uBtQ (z:=q) a19 a30 a127 a130 a134 a140 a189 a190 a234 (ugB q bad) a294 a302 a320 a327 a333 a348 a350 a545 a560 a856
 ·by_contra! bad
  have badx23:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  have bad75:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) bad
  have badx6:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) bad)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2Y (z:=q) (atom18 q gate.short63) (atom4822 q badx23) (atom4824 q bad75) (LF6169 q (by simpa only [q,mul_zero,add_zero] using prices)) (usA q geo.tr.2) (ug9 q b.p12) (ujf q b.p13) (uiN q b.p16) a130 (BF9002 q geo.tr.1) (ulDWide q b.n3 badx23) a30 a906 (LF5178 q (by simpa only [q,shift76] using spprices)) a20 a115 a118 a127 a189 a190 a234 (uhRWide q b.n3 badx6) a294 a300 a302 a320 (ubz q pos) a331 a341 a348 a349 a545
  ·exact uB2Z (z:=q) (atom18 q gate.short63) (atom4822 q badx23) (atom4824 q bad75) (uf5 q le_rfl) (LF6168 q (by simpa only [q,shift76] using prices)) (LF6169 q (by simpa only [q,shift76] using prices)) (BF9010 q band) (ulDWide q b.n3 badx23) a30 a906 (LF5178 q (by simpa only [q,shift76] using spprices)) a20 a115 a118 a127 a130 a189 a190 a234 (uhRWide q b.n3 badx6) a294 a300 a302 a320 a331 a341 a348 a349 a545
 ·by_contra! bad
  obtain ⟨badL,badR⟩:=bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact uB2a (z:=q) a13 a30 a127 a130 a134 a189 a190 a234 (ugj q badL) a294 a300 a302 a307 a320 (ubz q pos) a327 a348 a545 a784 a906
  ·exact uB2b (z:=q) a13 a30 a127 a134 a140 a189 a190 a234 (ugj q badL) a294 a300 a302 a320 a327 a333 a341 a348 a350 a545 a784 a906
theorem uCYF {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ} (geo:Geo74 x) (gate:StableGuard63 x z)
 (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db) (boost0:0≤boost) (boostT:boost≤50*dt)
 (ri:ufj x) (le:lossE x)
 (w:uiR .f 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost (x 23)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have b:=mv.core.uii
 have r:=mv.base53
 obtain ⟨joint,cr,xr,sr,band,fee,pay78,tight,_,prices,spprices⟩:=w
 let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have cut:=band.cutAll73 (by decide)
 norm_num at cut
 have tFee:=tight rfl
 norm_num at tFee
 have fine512:=band.fine512 (by decide)
 have hoff:x 8-z-(2*dt+du)≤x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=atom10 q gate.crossFour68
 have a19:=atom19 q gate.short41b
 have a30:=atom30 q fine512
 have a114:=urv q r.r2
 have a115:=udf q b.p15
 have a117:=ue8 q r.r3
 have a118:=udr q b.p10
 have a122:=ug9 q b.p12
 have a125:=ud8 q r.r0
 have a126:=uen q r.r4
 have a127:=ueo q b.p11
 have a130:=ueR q b.p17
 have a133:=ueE q r.r6
 have a189:=um4 q cut
 have a190:=unM q mn
 have a234:=uAR1 q tFee
 have a294:=udW q r.dn
 have a297:=ujr q hoff
 have a298:=uf5 q r.tn
 have a301:=ugu q r.ht
 have a302:=udy q r.un
 have a305:=ufd q r.ha
 have a307:=ueb q band.cap
 have a313:=ufe q r.sn
 have a320:=udX q b.p9
 have a327:=udY q b.p16
 have a330:=uiN q b.p16
 have a331:=ud3 q b.p8
 have a332:=ujf q b.p13
 have a341:=ueC q b.p14
 have a346:=ug5 q rfl
 have a348:=udh q b.n0
 have a349:=ueh q b.n1
 have a350:=udt q b.n3
 have a545:=uAfm q prices
 have a560:=uAfo q prices
 have a709:=uAxe q prices
 have a819:=uAgH q prices
 have a856:=uAgQ q prices
 have a862:=uAgT q prices
 have a966:=uml q geo.tr.1
 constructor
 ·by_contra! bad
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact done70 (z:=q) (uz4 q r.r5) a122 a130 a330 a331 a332 (uqA q b.hz) a545 a560 (uAyx q prices) a966 (half77 q band) (BF9010 q band) a10 a19 a30 a115 a117 a126 a189 a190 a234 (ugDOld77 q mv.dn mv.tn bad) a301 a302 a305 a313 a320 (ubz q pos) a341 a348 a350 a856 a862
  ·exact done71 (z:=q) (atom11 q gate.crossFour73) (uej q band.cc) a298 a349 (LF6169 q prices) (boost77x241323 q spprices) (LF6202 q prices) (BF9010 q band) a10 a19 a30 a115 a117 a125 a126 a133 a189 a190 a234 (ugDOld77 q mv.dn mv.tn bad) a301 a302 a305 a313 a320 a327 a341 a348 a350 a856 a862
 ·by_contra! bad
  exact done72 (z:=q) a19 a30 a115 a118 a127 a130 a189 a234 (ugb q bad) a294 a298 a302 a307 a320 a331 a341 a350 a856 a862
 ·intro hd ht hu hi
  by_contra bad0
  obtain ⟨h1,h2⟩:=not_or.mp bad0
  have bad:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact done73 (z:=q) (LF6065 q prices) a30 a114 a115 a118 a122 a127 a130 a189 a190 a234 a294 a297 a298 a302 a320 (ubz q pos) a330 a331 a332 a341 a346 a348 a349 a350 a545 a560 a709 a819 a856 a862 a966 (uhm q ⟨ht,bad⟩)
  ·exact done74 (z:=q) (uAyx q prices) (LF6065 q prices) (ueI q band.xx) (LF5274 q prices) (LF5275 q prices) a30 a115 a118 a127 a130 a189 a190 a234 a294 a297 a298 a302 a320 a331 a341 a346 a348 a349 a350 a545 a560 a709 a819 a856 a862 (uhm q ⟨ht,bad⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have tFee:=tight rfl
   norm_num at tFee
   have a17:=atom17 q failB
   have a115:=udf q b.p15
   have a117:=ue8 q r.r3
   have a125:=ud8 q r.r0
   have a126:=uen q r.r4
   have a133:=ueE q r.r6
   have a189:=um4 q cut
   have a190:=unM q mn
   have a234:=uAR1 q tFee
   have a285:=uft q boost0
   have a294:=udW q r.dn
   have a295:=uiY q bound
   have a303:=uiE q gn
   have a305:=ufd q r.ha
   have a306:=ug3 q jn
   have a312:=uge q lm
   have a313:=ufe q r.sn
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a349:=ueh q b.n1
   have a545:=uAfm q prices
   have a709:=uAxe q prices
   have a819:=uAgH q prices
   have a856:=uAgQ q prices
   by_contra! bad
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,bad11⟩:=bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact done75 (z:=q) (urv q r.r2) (uz4 q r.r5) (ug9 q b.p12) (ueR q b.p17) (uiN q b.p16) (ud3 q b.p8) (ujf q b.p13) (atom180567 q failB) (BF9002 q geo.tr.1) (uf5 q r.tn) (atom4817 q failB) (LF6065 q prices) (udr q b.p10) (udt q b.n3) (atom6 q bad6) (atom7 q bad7) (umJ q ln) (uid q gm) (LF5274 q prices) (LF5275 q prices) (atom30 q fine512) (atom2 q bad3) (ueI q band.xx) (LF5276 q prices) (BF8033 q band) (atom3 q bad4) a17 a115 a117 a126 a189 a190 a234 a285 a294 a295 a303 a305 a306 a312 a313 a320 (ubz q pos) a341 a348 a349 a545 a709 a819 a856
   ·exact done76 (z:=q) (atom4818 q bad8) (LF6169 q prices) (atom791719 q failB) (atom792416 q failB) (atom792419 q failB) (uf5 q r.tn) (atom4817 q failB) (LF6065 q prices) (udr q b.p10) (udt q b.n3) (atom6 q bad6) (atom7 q bad7) (umJ q ln) (uid q gm) (LF5274 q prices) (LF5275 q prices) (atom30 q fine512) (ud3 q b.p8) (atom2 q bad3) (ueI q band.xx) (LF5276 q prices) (BF8033 q band) (atom3 q bad4) a17 a115 a117 a125 a126 a133 a189 a190 a234 a285 a294 a295 a303 a305 a306 a312 a313 a320 a327 a341 a348 a349 a545 a709 a819 a856
  ·let q:Site74:=⟨0,back,boost,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have cut:=band.cutAll73 (by decide)
   norm_num at cut
   have tFee:=tight rfl
   norm_num at tFee
   have a10:=atom10 q gate.crossFour68
   have a115:=udf q b.p15
   have a118:=udr q b.p10
   have a125:=ud8 q r.r0
   have a127:=ueo q b.p11
   have a130:=ueR q b.p17
   have a133:=ueE q r.r6
   have a189:=um4 q cut
   have a190:=unM q mn
   have a234:=uAR1 q tFee
   have a294:=udW q r.dn
   have a301:=ugu q r.ht
   have a302:=udy q r.un
   have a306:=ug3 q jn
   have a320:=udX q b.p9
   have a327:=udY q b.p16
   have a331:=ud3 q b.p8
   have a341:=ueC q b.p14
   have a348:=udh q b.n0
   have a350:=udt q b.n3
   have a560:=uAfo q prices
   have a819:=uAgH q prices
   have a862:=uAgT q prices
   have a906:=uAyx q prices
   by_contra! bad
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact done77 (z:=q) (uz4 q r.r5) (ug9 q b.p12) a130 (ufd q r.ha) (ufe q r.sn) (uiN q b.p16) (ujf q b.p13) (ueI q band.xx) (LF6202 q prices) (BF9002 q geo.tr.1) a10 a115 a118 a125 a127 a189 a190 a234 (ugM q bad) a294 a301 a302 a306 a320 (ubz q pos) a331 a341 a348 a350 a560 a819 a862 a906
   ·exact done78 (z:=q) (LF6065 q prices) (payJB465900 q prices) (guard77x9640 q gate.nqFour76) a10 a115 a118 a125 a130 a133 a189 a190 a234 (ugM q bad) a294 a301 a302 a306 a320 a327 a331 a341 a348 a350 a560 a819 a862 a906
end ProximityPrize.SubmissionBinaryLower.ucl
