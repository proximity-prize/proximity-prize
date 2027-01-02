import ProximityPrize.SubmissionBinaryLower.Pay81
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
open jZ jZ.jY BetaKernel.Table oG.Frame
set_option maxRecDepth 16000
private theorem w0 {x t a i:ℚ} (h:0<=x) (g:1640000<139*x+187*t+90*a+183*i):1640000<147*x+187*t+90*a+183*i:=by linarith
set_option maxHeartbeats 2200000
private theorem h5 (q:iW) (h:q.x1+3*(q.x4+q.x5)<=348200):akG q:=by
 change ((-348200)+(q.x1+(3*q.x4+3*q.x5)))<=0
 linarith only[h]
private theorem h6 (q:iW) (h:q.x4+q.x5<=20272):aE8 q:=by
 change ((-20272)+(q.x4+q.x5))<=0
 linarith only[h]
private theorem h7 (q:iW) (h:2*q.x1+4*(q.x4+q.x5)<3*q.x27+32500):b2V q:=by
 change ((-32500)+(2*q.x1+((-3)*q.x27+(4*q.x4+4*q.x5))))<0
 linarith only[h]
private theorem y0 (d:jA) (g:ℤ):d.total g 0 0=d.total g 0 (2*0+0):=by norm_num
theorem mIO {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (b:apm x z)
 (ri:upy x) (le:uo1 x)
 (aux:T60.bEN 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) z (x 15) (x 16) (x 17) (x 19) (x 23))
 (w:upH .even 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):aei x z:=by
 obtain⟨joint,cr,band,⟨flat,OZ⟩,prices⟩:=aux.2.1 (by decide)
 let xr:ℚ:=0
 let sr:ℚ:=0
 have kO:aNE .even ((x 18-x 19)/2) (x 15-2*x 19) 0 sr:=rfl
 let q:iW:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have H5:aZW q:=by cases flat with | false=>right;have e:=OZ ⟨0,0,0,50000000,0,0,0,0,-50000000,50000000,50000000,-100000000⟩ (by exact⟨by intro h;first | contradiction | decide,rfl⟩);norm_num [T60.acF.total] at e;change (1048578+((-4)*q.x15+((-2)*q.x16+((-3)*q.x17+(2*q.x18+(q.x19+((-2)*q.x27+((-4)*q.x4+((-4)*q.x5+2*q.x8)))))))))<=0;dsimp only [q];linarith only [e] | true=>left;have e:=OZ ⟨-100000000,0,25000000,25000000,0,-25000000,25000000,0,0,0,-50000000,0⟩ (by exact⟨by intro h;first | contradiction | decide,rfl⟩);norm_num [T60.acF.total] at e;change (1048576+((-2)*q.cr+((-1)*q.x10+((-2)*q.x14+((-2)*q.x15+((-2)*q.x17+(q.x18+(q.x19+(4*q.x27+(-8)*q.x4)))))))))<=0;dsimp only [q];linarith only [e]
 have F0:fU8 q:=by
  have e:=OZ ⟨-75000000,-175000000,50000000,37500000,-62500000,-50000000,12500000,100000000,0,0,0,0⟩ ⟨by intro h;decide,⟨rfl,rfl⟩⟩
  norm_num [T60.acF.total] at e
  change (4194304+((-2)*q.cr+((-16)*q.joint+((-4)*q.x10+((-8)*q.x14+(4*q.x15+((-6)*q.x17+(4*q.x18+((-18)*q.x19+((-16)*q.x4+((-4)*q.x5+28*q.x6)))))))))))<=0
  dsimp only [q]
  linarith only [e]
 have ht:(0:ℚ)=0:=rfl
 have p4:x 11+4<=x 1+x 13\/x 11+2<=2*x 12+2*x 13:=by
  rcases geo.degrees.Xd with e|e
  ·left
   unfold lZ.ut8 at e
   linear_combination e
  ·right
   unfold lZ.umR at e
   linear_combination e
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have fine256:=band.fine256 (by decide)
 have a9:=aeZ q gate.crossPlus73
 have a10:=aba q gate.crossFour68
 have a11:=Lc q gate.crossFour73
 have a12:=aar q gate.cross3
 have a13:=amB q gate.crossEven73
 have a19:=Sx q gate.short41b
 have a20:=ajC q gate.wr72
 have a29:=aAd q fine256
 have z7:=TZ q b.kJ
 have z4:=TC q b.kM
 have w1:=Vj q b.p12
 have y6:=ueo q b.p11
 have Q8:=uwd q b.r2
 have y5:=Sm q b.lG
 have z6:=VJ q b.r0
 have w9:=uoP q b.r1
 have z9:=uiz q b.r3
 have j0:=um2 q jS
 have H6:=upi q mn
 have M4:=u1h q b.cor
 have Q9:=eiy q le
 have H9:=u3r q ri
 have y9:=QY q band.cc
 have y1:=Tq q (le_refl 0)
 have z3:=ui6 q ht
 have y2:=udy q (le_refl 0)
 have z8:=RL q band.cap
 have y3:=TM q b.p9
 have y7:=OS q b.lH
 have z1:=uhS q b.mI
 have y8:=Ql q b.kU
 have w8:=uuE q rfl
 have j3:=ug5 q rfl
 have J5:=Np q b.hz
 have y4:=Ss q b.n0
 have z5:=O2 q b.n1
 have z2:=Ot q b.n3
 have H4:=eBO q (by simpa only [q,y0] using prices)
 have C6:=lTw q (by simpa only [q,y0] using prices) rfl (by norm_num [q])
 have C7:=lTT q (by simpa only [q,y0] using prices) rfl
 have G7:=lTV q (by simpa only [q,y0] using prices) rfl
 have L8:=hME q (by simpa only [q,y0] using prices)
 have h3:=hMP q (by simpa only [q,y0] using prices)
 have L3:=lVE q (by simpa only [q,y0] using prices)
 have X9:=hVK q (by simpa only [q,y0] using prices)
 have j7:=uwv q p4
 have L4:=u4T q geo.tr.1
 have J1:=uyj q geo.tr.1
 constructor
 ·by_contra! jR
  exact k5Z (z:=q) a10 a19 a29 y6 y5 z6 z9 j0 (ugS q jR) y9 y1 z3 y2 y3 y7 z1 y4 z2 H4 h3
 ·by_contra! jR
  exact k50 (z:=q) (adB q gate.short63) (bFi q (by simpa only [q,y0] using prices)) (Np q b.hz) (ad7 q gate.cross22) H6 a29 h3 (cwW q (by simpa only [q,y0] using prices)) (b1H q (by simpa only [q,y0] using prices)) z4 z8 (btq q (by simpa only [q,y0] using prices)) w1 H4 (f6B q (by simpa only [q,y0] using prices)) (i2t q (by simpa only [q,y0] using prices)) y8 z9 j7 (afG q geo.tr.2) (aRf q band) (cdZ q band) a9 a20 y6 Q8 y5 z6 j0 (uf9 q jR) M4 y9 y1 z3 y2 y3 y7 z1 j3 y4 z5 G7
 ·by_contra! jR
  exact k51 (z:=q) (⟨⟨bFi q (by simpa only [q,y0] using prices),payRN1h256E q (by simpa only [q,y0] using prices)⟩,⟨bFf q band,bsc q band⟩⟩) z7 w1 z9 H6 z8 y3 (VB q b.lH) (UK q b.p8) (ujf q b.mI) (by have e:=OZ ⟨-100000000,-175000000,50000000,37500000,-87500000,-50000000,12500000,175000000,0,0,0,37500000⟩ (by exact⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.acF.total] at e;change (4194304+((-2)*q.cr+((-28)*q.joint+((-4)*q.x10+((-8)*q.x14+(8*q.x15+((-6)*q.x17+(4*q.x18+((-26)*q.x19+(3*q.x27+((-16)*q.x4+(28*q.x6+(-3)*q.x8))))))))))))<=0;dsimp only [q];linarith only [e]) (by have e:=OZ ⟨-18625000,-149750000,46531250,34218750,-34812500,-46062500,11406250,11218750,0,0,0,-7406250⟩ (by exact⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.acF.total] at e;change (1545601024+((-730)*q.cr+((-718)*q.joint+((-1489)*q.x10+((-2948)*q.x14+(38*q.x15+((-2190)*q.x17+(1474*q.x18+((-3740)*q.x19+((-237)*q.x27+((-6400)*q.x4+((-5208)*q.x5+(9584*q.x6+237*q.x8)))))))))))))<=0;dsimp only [q];linarith only [e]) (by have e:=OZ ⟨-54400000,-161600000,46800000,34000000,-34800000,-46000000,11600000,62800000,0,0,0,-7200000⟩ (by exact⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.acF.total] at e;change (120586240+((-58)*q.cr+((-314)*q.joint+((-117)*q.x10+((-230)*q.x14+(4*q.x15+((-170)*q.x17+(115*q.x18+((-293)*q.x19+((-18)*q.x27+((-500)*q.x4+((-228)*q.x5+(808*q.x6+18*q.x8)))))))))))))<=0;dsimp only [q];linarith only [e]) (by have e:=OZ ⟨-25120000,-91480000,46680000,34040000,-34940000,-46080000,600000000,33560000,0,0,0,-7220000⟩ (by exact⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.acF.total] at e;change (2415919104+((-60000)*q.cr+((-3356)*q.joint+((-2334)*q.x10+((-4608)*q.x14+(90*q.x15+((-3404)*q.x17+(2304*q.x18+((-5888)*q.x19+((-361)*q.x27+((-10000)*q.x4+((-7488)*q.x5+(9148*q.x6+361*q.x8)))))))))))))<=0;dsimp only [q];linarith only [e]) j7 L4 (a9g q band) (by cases flat with | false=>right;exact(by have e:=OZ ⟨-46875000,-52500000,625000,50000000,-625000,0,600000000,47500000,-50000000,50000000,50000000,-99375000⟩ (by exact⟨by intro h;decide,rfl,rfl,rfl⟩);norm_num [T60.acF.total] at e;change (83886240+((-1920)*q.cr+((-152)*q.joint+((-1)*q.x10+((-318)*q.x15+((-160)*q.x16+((-240)*q.x17+(160*q.x18+(76*q.x19+((-159)*q.x27+((-320)*q.x4+((-170)*q.x5+(168*q.x6+159*q.x8)))))))))))))<=0;dsimp only [q];linarith only [e]) | true=>left;exact(by have e:=OZ ⟨-100000000,0,25000000,25000000,0,-25000000,25000000,0,0,0,-50000000,0⟩ (by exact⟨(by intro h;cases h),rfl⟩);norm_num [T60.acF.total] at e;change (1048576+((-2)*q.cr+((-1)*q.x10+((-2)*q.x14+((-2)*q.x15+((-2)*q.x17+(1*q.x18+(1*q.x19+(4*q.x27+(-8)*q.x4)))))))))<=0;dsimp only [q];linarith only [e])) z4 h3 (acQ q geo.tr.1) (afG q geo.tr.2) (aZw q gate.crossEven75x77) y8 (cec q (by simpa only [q,y0] using prices)) (btq q (by simpa only [q,y0] using prices)) (Nb q gate.crossEven73x77) (bHs q (by simpa only [q,y0] using prices)) y4 H4 (b1q q (by simpa only [q,y0] using prices)) (ezF q (by simpa only [q,y0] using prices)) (HA q le_rfl) a12 (cUl q (by simpa only [q,y0] using prices)) (dD3 q band) a13 a29 (ahs q jR) y6 Q8 y5 z6 w9 j0 H9 y9 y1 z3 y2 y7 z1 z5 z2 L8 L3
 ·by_contra! jR
  exact k52 (z:=q) (bFi q (by simpa only [q,y0] using prices)) a29 (HA q (le_refl 0)) y8 (by have e:=OZ ⟨-100000000,-175000000,50000000,37500000,-87500000,-50000000,12500000,175000000,0,0,0,37500000⟩ (by exact⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.acF.total] at e;change (4194304+((-2)*q.cr+((-28)*q.joint+((-4)*q.x10+((-8)*q.x14+(8*q.x15+((-6)*q.x17+(4*q.x18+((-26)*q.x19+(3*q.x27+((-16)*q.x4+(28*q.x6+(-3)*q.x8))))))))))))<=0;dsimp only [q];linarith only [e]) (by have e:=OZ ⟨-54400000,-161600000,46800000,34000000,-34800000,-46000000,11600000,62800000,0,0,0,-7200000⟩ (by exact⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.acF.total] at e;change (120586240+((-58)*q.cr+((-314)*q.joint+((-117)*q.x10+((-230)*q.x14+(4*q.x15+((-170)*q.x17+(115*q.x18+((-293)*q.x19+((-18)*q.x27+((-500)*q.x4+((-228)*q.x5+(808*q.x6+18*q.x8)))))))))))))<=0;dsimp only [q];linarith only [e]) (aJA q band) a11 (b1H q (by simpa only [q,y0] using prices)) (btq q (by simpa only [q,y0] using prices)) a9 a20 y6 y5 z6 z9 j0 (ugA q jR) y9 y1 z3 y2 z8 y3 y7 z1 j3 y4 H4 G7 X9
 ·by_contra! jR
  have M1:eut q:=by
   have e:=OZ ⟨-25000000,-175000000,50000000,37500000,-12500000,-50000000,12500000,0,0,0,0,0⟩ ⟨by intro;decide,by exact⟨rfl,rfl⟩⟩
   dsimp only [eut,RationalRows.iV,coords,dBQ,RationalRows.Ct,RationalRows.coord,q]
   norm_num [T60.acF.total] at e
   linear_combination (1/12500000:ℚ)*e
  exact k53 (z:=q) (bFi q (by simpa only [q,y0] using prices)) (Np q b.hz) a9 (HA q (le_refl 0)) (cwW q (by simpa only [q,y0] using prices)) (b1H q (by simpa only [q,y0] using prices)) (btq q (by simpa only [q,y0] using prices)) (by have e:=OZ ⟨-54400000,-161600000,46800000,34000000,-34800000,-46000000,11600000,62800000,0,0,0,-7200000⟩ (by exact⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.acF.total] at e;change (120586240+((-58)*q.cr+((-314)*q.joint+((-117)*q.x10+((-230)*q.x14+(4*q.x15+((-170)*q.x17+(115*q.x18+((-293)*q.x19+((-18)*q.x27+((-500)*q.x4+((-228)*q.x5+(808*q.x6+18*q.x8)))))))))))))<=0;dsimp only [q];linarith only [e]) (aJA q band) (Nb q gate.crossEven73x77) (abq q gate.crossRear9) M1 (NT q gate.nqFour76) a29 z5 (cec q (by simpa only [q,y0] using prices)) z8 y3 L3 (by have h:=prices ⟨0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨rfl,rfl,by constructor<;>intros<;>(have u:= ‹uba _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _›;norm_num [jA.MS,jA.val];first | exact u.q.hc | done)⟩⟩;norm_num [jA.total] at h;change (-1)*q.cr<=0;dsimp only [q];linarith only [h]) (b1q q (by simpa only [q,y0] using prices)) (cwu q (by simpa only [q,y0] using prices)) (Lc q gate.crossFour73) a12 a13 y6 y5 z6 w9 z9 j0 (ugL q jR) y9 y1 z3 y2 y7 z1 y8 w8 y4 C6
 ·by_contra! jR
  exact k54 (z:=q) (bFi q (by simpa only [q,y0] using prices)) (RL q band.cap) (TM q b.p9) Q8 H6 (abq q gate.crossRear9) (afG q geo.tr.2) z7 z4 w1 (ujf q b.mI) F0 H5 y8 (cwW q (by simpa only [q,y0] using prices)) (b1H q (by simpa only [q,y0] using prices)) (btq q (by simpa only [q,y0] using prices)) (Nb q gate.crossEven73x77) a12 (cec q (by simpa only [q,y0] using prices)) (bHs q (by simpa only [q,y0] using prices)) (f6w q (by simpa only [q,y0] using prices)) (f6y q (by simpa only [q,y0] using prices)) (f6x q (by simpa only [q,y0] using prices)) (asv q gate.crossEven75) (b1q q (by simpa only [q,y0] using prices)) (cwu q (by simpa only [q,y0] using prices)) (HA q le_rfl) (cUl q (by simpa only [q,y0] using prices)) (dD3 q band) a13 a29 y6 y5 z6 w9 z9 j0 (ugK q jR) y9 y1 z3 y2 y7 z1 y4 z5 z2 L8 L3
 ·by_contra! jR
  exact k55 (z:=q) (⟨ujf q b.mI,dw2 q gate.blH⟩) (TZ q b.kJ) (bFi q (by simpa only [q,y0] using prices)) (UK q b.p8) (cbF q gate.aDA) H5 (VB q b.lH) (by have e:=OZ ⟨-18625000,-149750000,46531250,34218750,-34812500,-46062500,11406250,11218750,0,0,0,-7406250⟩ (by exact⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.acF.total] at e;change (1545601024+((-730)*q.cr+((-718)*q.joint+((-1489)*q.x10+((-2948)*q.x14+(38*q.x15+((-2190)*q.x17+(1474*q.x18+((-3740)*q.x19+((-237)*q.x27+((-6400)*q.x4+((-5208)*q.x5+(9584*q.x6+237*q.x8)))))))))))))<=0;dsimp only [q];linarith only [e]) (by have e:=OZ ⟨-54400000,-161600000,46800000,34000000,-34800000,-46000000,11600000,62800000,0,0,0,-7200000⟩ (by exact⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.acF.total] at e;change (120586240+((-58)*q.cr+((-314)*q.joint+((-117)*q.x10+((-230)*q.x14+(4*q.x15+((-170)*q.x17+(115*q.x18+((-293)*q.x19+((-18)*q.x27+((-500)*q.x4+((-228)*q.x5+(808*q.x6+18*q.x8)))))))))))))<=0;dsimp only [q];linarith only [e]) (by have e:=OZ ⟨-25120000,-91480000,46680000,34040000,-34940000,-46080000,600000000,33560000,0,0,0,-7220000⟩ (by exact⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.acF.total] at e;change (2415919104+((-60000)*q.cr+((-3356)*q.joint+((-2334)*q.x10+((-4608)*q.x14+(90*q.x15+((-3404)*q.x17+(2304*q.x18+((-5888)*q.x19+((-361)*q.x27+((-10000)*q.x4+((-7488)*q.x5+(9148*q.x6+361*q.x8)))))))))))))<=0;dsimp only [q];linarith only [e]) L4 (acQ q geo.tr.1) (bic q band) (aZw q gate.crossEven75x77) (cPq q band) z4 w1 (HA q (le_refl 0)) y3 (btq q (by simpa only [q,y0] using prices)) (cOy q (by simpa only [q,mul_zero,add_zero] using prices)) (aRf q band) (az9 q (by rcases geo.degrees.Xd with e|e;left;unfold lZ.ut8 at e;linarith only[e];right;unfold lZ.umR at e;linarith only[e])) (afG q geo.tr.2) H9 z5 (Nb q gate.crossEven73x77) H6 z8 y8 (b1q q (by simpa only [q,y0] using prices)) (fxu q (by simpa only [q,y0] using prices)) (cec q (by simpa only [q,y0] using prices)) (bHs q (by simpa only [q,y0] using prices)) a12 a13 a29 y6 y5 z6 w9 z9 j0 (ugJ q jR) y9 y1 z3 y2 y7 z1 y4 z2 L8 L3
 ·by_contra! jR
  exact k56 (z:=q) (⟨⟨⟨HA q le_rfl,⟨fIU q gate.apT,payVZ8110 q (by simpa only [q,y0] using prices)⟩⟩,⟨payVZ8122 q (by simpa only [q,y0] using prices),⟨proofY47 q gate.bhL,proofY52 q gate.aM3⟩⟩⟩,bsc q band⟩) (bFi q (by simpa only [q,y0] using prices)) a11 a29 y8 (by have e:=OZ ⟨-65000000,-167500000,48750000,35000000,-51250000,-47500000,11250000,65000000,0,0,0,-2500000⟩ (by exact⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.acF.total] at e;change (39845888+((-18)*q.cr+((-104)*q.joint+((-39)*q.x10+((-76)*q.x14+(26*q.x15+((-56)*q.x17+(38*q.x18+((-146)*q.x19+((-2)*q.x27+((-160)*q.x4+((-56)*q.x5+(268*q.x6+2*q.x8)))))))))))))<=0;dsimp only [q];linarith only [e]) (by have e:=OZ ⟨-100000000,-175000000,50000000,37500000,-87500000,-50000000,12500000,175000000,0,0,0,37500000⟩ (by exact⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.acF.total] at e;change (4194304+((-2)*q.cr+((-28)*q.joint+((-4)*q.x10+((-8)*q.x14+(8*q.x15+((-6)*q.x17+(4*q.x18+((-26)*q.x19+(3*q.x27+((-16)*q.x4+(28*q.x6+(-3)*q.x8))))))))))))<=0;dsimp only [q];linarith only [e]) (by have e:=OZ ⟨-54400000,-161600000,46800000,34000000,-34800000,-46000000,11600000,62800000,0,0,0,-7200000⟩ (by exact⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.acF.total] at e;change (120586240+((-58)*q.cr+((-314)*q.joint+((-117)*q.x10+((-230)*q.x14+(4*q.x15+((-170)*q.x17+(115*q.x18+((-293)*q.x19+((-18)*q.x27+((-500)*q.x4+((-228)*q.x5+(808*q.x6+18*q.x8)))))))))))))<=0;dsimp only [q];linarith only [e]) (aJA q band) (dEg q (by simpa only [q,y0] using prices)) a9 a20 y6 y5 z6 z9 j0 (ugC q jR) y9 y1 z3 y2 z8 y3 y7 z1 j3 y4 H4 C7 G7
 ·by_contra! jR
  exact k57 (z:=q) (Nb q gate.crossEven73x77) (bFi q (by simpa only [q,y0] using prices)) (Np q b.hz) (bHs q (by simpa only [q,y0] using prices)) (btq q (by simpa only [q,y0] using prices)) a10 (dEg q (by simpa only [q,y0] using prices)) (cUl q (by simpa only [q,y0] using prices)) (cwu q (by simpa only [q,y0] using prices)) a12 a29 w1 y6 y5 z6 w9 j0 H6 (ugE q jR) y9 y1 z3 y2 y3 y7 z1 y8 w8 y4 z2 C6 L8 h3 J1
 ·by_contra! jR
  exact lDl (z:=q) (Nb q gate.crossEven73x77) (aAd q fine256) (bHs q (by simpa only [q,y0] using prices)) (btq q (by simpa only [q,y0] using prices)) a10 a13 a19 w1 y6 y5 z6 w9 z9 j0 H6 (ugB q jR) Q9 y9 y1 z3 y2 y3 y7 z1 y8 J5 y4 z2 L8 h3 X9 j7 L4
 ·by_contra! jR
  have h4:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have J3:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have p3:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  exact k58 (z:=q) (bFi q (by simpa only [q,y0] using prices)) (azd q p3) (adB q gate.short63) (UK q b.p8) G7 (btq q (by simpa only [q,y0] using prices)) z1 y9 (b1H q (by simpa only [q,y0] using prices)) j7 (afG q geo.tr.2) (a9g q band) H4 (HA q le_rfl) (ezF q (by simpa only [q,y0] using prices)) (f4Q q (by simpa only [q,y0] using prices)) a29 (dEg q (by simpa only [q,y0] using prices)) (dD3 q band) a9 a20 z7 z4 y6 y5 z6 j0 H6 (ajp q b.n3 p3) y1 z3 y2 y3 y7 j3 y4 z5 C7 h3 X9
 ·by_contra! jR
  obtain⟨badL,badR,badN⟩:=jR
  exact k59 (z:=q) (⟨⟨cbF q gate.aDA,dw2 q gate.blH⟩,⟨payRN1h256E q (by simpa only [q,y0] using prices),payVZ8116 q (by simpa only [q,y0] using prices)⟩⟩) (uwd q b.r2) (bFi q (by simpa only [q,y0] using prices)) (btq q (by simpa only [q,y0] using prices)) (uwv q p4) (abq q gate.crossRear9) (bhE q gate.cross145014) w1 y6 z6 w9 H6 (b1H q (by simpa only [q,y0] using prices)) (u2A q geo.tr.1) (cec q (by simpa only [q,y0] using prices)) (bHs q (by simpa only [q,y0] using prices)) a12 j0 (HA q le_rfl) (cUl q (by simpa only [q,y0] using prices)) (cwu q (by simpa only [q,y0] using prices)) a13 a29 y5 z9 (umf q badR) (ugj q badL) y9 y1 z3 y2 y3 y7 z1 y8 y4 z5 z2 L8 L3
theorem l3I {x:ℕ→ℚ} {z ee db dt du ix sl back lI:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (fit:aei x z) (mv:al5 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=lI) (boostT:lI<=50*dt)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back lI:=by
 have b:=mv.core.uii
 have r:=mv.ao1
 obtain⟨joint,cr,xr,sr,band,kO,prices⟩:=w
 let q:iW:=⟨0,back,lI,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have fst:2*(x 17+x 14)<=2*x 16+x 1-4\/4*(x 17+x 14)<=4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
  rcases mv.Ov.fst with e|e
  ·left
   linear_combination e+mv.Ov.low
  ·right
   linear_combination e+3*mv.Ov.low
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have fine256:=band.fine256 (by decide)
 have a9:=aeZ q gate.crossPlus73
 have a10:=aba q gate.crossFour68
 have a11:=Lc q gate.crossFour73
 have a19:=Sx q gate.short41b
 have a21:=dGK q fit.aUZ
 have a29:=aAd q fine256
 have a35:=aAe q fit.volume
 have a43:=aAf q fit.aoy
 have z7:=TZ q b.kJ
 have z4:=TC q b.kM
 have w1:=Vj q b.p12
 have w7:=ud8 q r.r0
 have H3:=uen q r.r4
 have y6:=ueo q b.p11
 have y5:=Sm q b.lG
 have w2:=ueE q r.r6
 have w6:=uk5 q r.r7
 have j0:=um2 q jS
 have H6:=upi q mn
 have H9:=u3r q ri
 have y9:=QY q band.cc
 have y1:=Tq q r.dn
 have j9:=HA q r.tn
 have p1:=ugu q r.ht
 have y2:=udy q r.un
 have H1:=ujs q r.ixn
 have p5:=ufd q r.ha
 have z8:=RL q band.cap
 have p6:=ufe q r.sn
 have y3:=TM q b.p9
 have y7:=OS q b.lH
 have G1:=ujf q b.mI
 have z1:=uhS q b.mI
 have y8:=Ql q b.kU
 have y4:=Ss q b.n0
 have z5:=O2 q b.n1
 have z2:=Ot q b.n3
 have K4:=hLW q prices
 have K7:=hMj q prices
 have L8:=hME q prices
 have X3:=fxu q prices
 have X5:=fxx q prices
 have D9:=fsS q prices
 have X8:=hNt q prices
 have H2:=uwu q fst
 have N6:=aUj q geo.tr.2
 have J1:=uyj q geo.tr.1
 have Q2:=dse q band
 constructor
 ·by_contra! jR
  exact i62 (z:=q) (⟨cs8 q gate.aLp,proofY197 q (by dsimp only[q];linarith only[jR,mv.dn])⟩) (fEE q prices) (aJA q band) (uz4 q r.r5) (ana q mv.dn mv.tn (w0 mv.dn jR)) (acQ q geo.tr.1) (cwW q prices) (b1H q prices) (btq q prices) (f6B q prices) (NT q gate.nqFour76) (aZP q mv.dn mv.tn (w0 mv.dn jR)) (fDo q prices) (cOy q prices) (aar q gate.cross3) (f6w q prices) (f6x q prices) (bHs q prices) H6 (atm q mv.Ov.lphi) (f6y q prices) (az9 q (by rcases geo.degrees.Xd with e|e;left;unfold lZ.ut8 at e;linarith only[e];right;unfold lZ.umR at e;linarith only[e])) z2 L8 (f4Q q prices) (cUl q prices) (i11 q prices) H9 (dEg q prices) a29 y3 z5 (cwu q prices) j9 (eBO q prices) (ezF q prices) (b1q q prices) Q2 a10 (Lc q gate.crossFour73) a43 w7 H3 y5 w2 w6 j0 (ahl q mv.dn mv.tn (w0 mv.dn jR)) y9 y1 p1 y2 p5 z8 p6 y7 z1 y8 y4 X3
 ·by_contra! jR
  exact i63 (z:=q) j9 (cOy q prices) (VJ q b.r0) (uiz q b.r3) j0 a29 y9 y1 y2 z8 z5 L8 (afA q gate.cross15) (hVK q prices) (b1q q prices) (cec q prices) a19 a43 y6 y5 w2 w6 H6 (ugb q jR) H9 H1 y3 y7 z1 z2
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have jR:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact i64 (z:=q) (cOy q prices) (Sx q gate.short41b) (fEE q prices) (fEG q prices) (bHs q prices) (afA q gate.cross15) (cwu q prices) (cec q prices) (cwW q prices) (NT q gate.nqFour76) (VJ q b.r0) (uiz q b.r3) (b1q q prices) a9 a10 (Lc q gate.crossFour73) a21 a29 a35 z7 z4 w1 y6 y5 w2 w6 j0 H6 H9 y9 y1 j9 y2 H1 y3 y7 G1 z1 y8 y4 z5 z2 K4 K7 L8 X5 D9 X8 H2 Q2 J1 N6 (utf q b.n0 ⟨ht,jR⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have fst:2*(x 17+x 14)<=2*x 16+x 1-4\/4*(x 17+x 14)<=4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
    rcases mv.Ov.fst with e|e
    ·left
     linear_combination e+mv.Ov.low
    ·right
     linear_combination e+3*mv.Ov.low
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have fine256:=band.fine256 (by decide)
   have a17:=aek q failB
   have a29:=aAd q fine256
   have z7:=TZ q b.kJ
   have z4:=TC q b.kM
   have w1:=Vj q b.p12
   have y6:=ueo q b.p11
   have y5:=Sm q b.lG
   have w2:=ueE q r.r6
   have w6:=uk5 q r.r7
   have j0:=um2 q jS
   have j6:=uft q boost0
   have y9:=QY q band.cc
   have y1:=Tq q r.dn
   have J9:=uiY q bound
   have S6:=uid q gm
   have H1:=ujs q r.ixn
   have j2:=ug3 q jn
   have S7:=umJ q ln
   have y3:=TM q b.p9
   have y7:=OS q b.lH
   have y8:=Ql q b.kU
   have y4:=Ss q b.n0
   have z5:=O2 q b.n1
   have K4:=hLW q prices
   have K7:=hMj q prices
   have X3:=fxu q prices
   have X5:=fxx q prices
   have D9:=fsS q prices
   have X8:=hNt q prices
   have H2:=uwu q fst
   have J1:=uyj q geo.tr.1
   have Q2:=dse q band
   by_contra! jR
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
   exact i65 (z:=q) (⟨⟨⟨proofI10700_15188_410000000_8450_2444_42500_1100_0 q badA,proofK31H31X0 q jn failB⟩,⟨avc q failB,⟨payRN6h256E q prices,payRN7h256E q prices⟩⟩⟩,bsc q band⟩) (fEG q prices) (fDo q prices) (az4 q failB) (cOy q prices) (ud8 q r.r0) (uhS q b.mI) (Ot q b.n3) (af5 q failB) (bHs q prices) (cwW q prices) (b1H q prices) (btq q prices) (VJ q b.r0) (b1q q prices) (uiz q b.r3) (anP q bad4) (ain q bad6) a17 a29 z7 z4 w1 y6 y5 w2 w6 j0 j6 y9 y1 J9 S6 H1 j2 S7 y3 y7 y8 y4 z5 K4 K7 X3 X5 D9 X8 H2 Q2 J1
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have a10:=aba q gate.crossFour68
   have a17:=aek q failB
   have a35:=aAe q fit.volume
   have a43:=aAf q fit.aoy
   have w7:=ud8 q r.r0
   have w2:=ueE q r.r6
   have w6:=uk5 q r.r7
   have j0:=um2 q jS
   have j6:=uft q boost0
   have y9:=QY q band.cc
   have y1:=Tq q r.dn
   have p1:=ugu q r.ht
   have y2:=udy q r.un
   have L6:=uiE q gn
   have p5:=ufd q r.ha
   have j2:=ug3 q jn
   have L7:=uge q lm
   have p6:=ufe q r.sn
   have y7:=OS q b.lH
   have z1:=uhS q b.mI
   have y8:=Ql q b.kU
   have y4:=Ss q b.n0
   have z2:=Ot q b.n3
   have N1:=lU0 q prices
   have h3:=hMP q prices
   have D9:=fsS q prices
   by_contra! jR
   exact i66 (z:=q) (bFi q prices) (eBO q prices) (a2a q failB) (NT q gate.nqFour76) (Np q b.hz) (af5 q failB) (bHs q prices) (aar q gate.cross3) (uwd q b.r2) (aAd q fine256) (HA q r.tn) (RL q band.cap) (fxx q prices) (h6 q fit.low) (h5 q fit.range) a10 a17 a35 a43 w7 w2 w6 j0 (ugM q jR) j6 y9 y1 p1 y2 L6 p5 j2 L7 p6 y7 z1 y8 y4 z2 N1 h3 D9
theorem mIP {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (b:apm x z)
 (ri:upy x) (le:uo1 x)
 (aux:T60.bEN 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) z (x 15) (x 16) (x 17) (x 19) (x 23))
 (w:upH .even 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):aei x z:=by
 have C2:=T60.mHK b gate geo.degrees aux
 obtain⟨joint,cr,band,⟨flat,OZ⟩,even16,cut629,prices⟩:=aux.1 rfl
 let xr:ℚ:=0
 let sr:ℚ:=0
 have kO:aNE .even ((x 18-x 19)/2) (x 15-2*x 19) 0 sr:=rfl
 let q:iW:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have H5:ge9 q:=by cases flat with | false=>left;exact⟨(by have e:=OZ ⟨-69018393,-44923180,12344199,10117405,-20912516,-8568324,6701436,20912519,-8519910,8519916,8519918,-10068987⟩ (by unfold T60.acF.eligible;rw[if_neg (by decide)];refine⟨by decide,?_⟩;right;right;right;right;right;right;left;rfl);norm_num [T60.acF.total] at e;change (17918329094620+((-13402872)*q.cr+((-41825038)*q.joint+((-12344199)*q.x10+((-17136648)*q.x14+(4550390*q.x15+((-17039836)*q.x16+((-28754728)*q.x17+(25608152*q.x18+((-80503488)*q.x19+((-10068987)*q.x27+((-200000000)*q.x4+((-61963214)*q.x5+(89846360*q.x6+10068987*q.x8))))))))))))))<=0;dsimp only [q];linarith only [e]),⟨(by have e:=OZ ⟨0,0,0,0,0,0,0,0,0,100000000,0,0⟩ (by unfold T60.acF.eligible;rw[if_neg (by decide)];refine⟨by decide,?_⟩;right;right;right;right;right;right;right;right;left;rfl);norm_num [T60.acF.total] at e;change ((-1)*q.x15+((-1)*q.x4+(-1)*q.x5))<=0;dsimp only [q];linarith only [e]),(by have e:=OZ ⟨-88854999,-25572708,7840745,5078427,-12579181,-4738443,5035925,19793090,-5439642,5439648,5439650,-5779622⟩ (by unfold T60.acF.eligible;rw[if_neg (by decide)];refine⟨by decide,?_⟩;right;right;right;right;right;right;right;left;rfl);norm_num [T60.acF.total] at e;change (10672506536260+((-10071850)*q.cr+((-39586180)*q.joint+((-7840745)*q.x10+((-9476886)*q.x14+(4122212*q.x15+((-10879300)*q.x16+((-15596504)*q.x17+(15617735*q.x18+((-50337955)*q.x19+((-5779622)*q.x27+((-200000000)*q.x4+((-22290002)*q.x5+(51145416*q.x6+5779622*q.x8))))))))))))))<=0;dsimp only [q];linarith only [e])⟩⟩ | true=>right;exact(by have e:=OZ ⟨-96000000,0,22000000,26000000,0,-26000000,4000000,0,0,0,-48000000,0⟩ (by unfold T60.acF.eligible;rw[if_pos rfl]);norm_num [T60.acF.total] at e;change (13631488+((-4)*q.cr+((-11)*q.x10+((-26)*q.x14+((-26)*q.x15+((-26)*q.x17+(13*q.x18+(13*q.x19+(48*q.x27+((-100)*q.x4+(-4)*q.x5))))))))))<=0;dsimp only [q];linarith only [e])
 have C1:fUY q:=by cases flat with | false=>left;have e:=OZ ⟨-26291000,-103499000,31976000,24806000,-56081000,-24108000,8364000,56082000,-16925000,16927000,16927000,-17623000⟩ (by unfold T60.acF.eligible;rw[if_neg (by decide)];refine⟨by decide,?_⟩;right;right;right;right;right;right;right;right;right;rfl);norm_num [T60.acF.total] at e;change (43026252862+((-16728)*q.cr+((-112164)*q.joint+((-31976)*q.x10+((-48216)*q.x14+(28696*q.x15+((-33854)*q.x16+((-66539)*q.x17+(57960*q.x18+((-215745)*q.x19+(17623*q.x20+((-200000)*q.x4+((-147418)*q.x5+206998*q.x6)))))))))))))<=0;dsimp only [q];linarith only [e] | true=>right;exact(by have e:=OZ ⟨-96000000,0,22000000,26000000,0,-26000000,4000000,0,0,0,-48000000,0⟩ (by unfold T60.acF.eligible;rw[if_pos rfl]);norm_num [T60.acF.total] at e;change (13631488+((-4)*q.cr+((-11)*q.x10+((-26)*q.x14+((-26)*q.x15+((-26)*q.x17+(13*q.x18+(13*q.x19+(48*q.x27+((-100)*q.x4+(-4)*q.x5))))))))))<=0;dsimp only [q];linarith only [e])
 have ht:(0:ℚ)=0:=rfl
 have p4:x 11+4<=x 1+x 13\/x 11+2<=2*x 12+2*x 13:=by
  rcases geo.degrees.Xd with e|e
  ·left
   unfold lZ.ut8 at e
   linear_combination e
  ·right
   unfold lZ.umR at e
   linear_combination e
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have a8:=afA q gate.cross15
 have a9:=aeZ q gate.crossPlus73
 have a10:=aba q gate.crossFour68
 have a11:=Lc q gate.crossFour73
 have a12:=aar q gate.cross3
 have a13:=amB q gate.crossEven73
 have a19:=Sx q gate.short41b
 have a20:=ajC q gate.wr72
 have z7:=TZ q b.kJ
 have z4:=TC q b.kM
 have w1:=Vj q b.p12
 have y6:=ueo q b.p11
 have y5:=Sm q b.lG
 have z6:=VJ q b.r0
 have j8:=umC q jS
 have J4:=uon q mn
 have w9:=uoP q b.r1
 have z9:=uiz q b.r3
 have y9:=QY q band.cc
 have y1:=Tq q (le_refl 0)
 have j9:=HA q (le_refl 0)
 have z3:=ui6 q ht
 have y2:=udy q (le_refl 0)
 have z8:=RL q band.cap
 have y3:=TM q b.p9
 have y7:=OS q b.lH
 have S0:=VB q b.lH
 have z1:=uhS q b.mI
 have y8:=Ql q b.kU
 have w8:=uuE q rfl
 have j3:=ug5 q rfl
 have J5:=Np q b.hz
 have y4:=Ss q b.n0
 have z5:=O2 q b.n1
 have z2:=Ot q b.n3
 have J6:=eKO q (by simpa only [q,y0] using prices)
 have S9:=f9M q (by simpa only [q,y0] using prices)
 have K3:=lUs q (by simpa only [q,y0] using prices) rfl (by norm_num [q])
 have G8:=lUX q (by simpa only [q,y0] using prices) rfl
 have S1:=dsR q (by simpa only [q,y0] using prices)
 have N2:=hVL q (by simpa only [q,y0] using prices)
 have H7:=fxo q (by simpa only [q,y0] using prices)
 have N4:=lVt q (by simpa only [q,y0] using prices)
 have C8:=lVz q (by simpa only [q,y0] using prices)
 have D8:=lU4 q (by simpa only [q,y0] using prices)
 have j7:=uwv q p4
 have L4:=u4T q geo.tr.1
 have J1:=uyj q geo.tr.1
 have G0:=uww q geo.tr.2
 have Q4:=u2A q geo.tr.1
 have Q5:=hKy q geo.tr.1
 have D0:=bxK q geo.tr.2
 have D1:=eeP q band
 have Q6:=u7N q band
 have D2:=frs q band
 have Q7:=lQC q geo.tr.1
 have C4:=lQD q band
 have J8:=cag q band
 constructor
 ·by_contra! jR
  exact k6a (z:=q) (⟨J5,eoj q gate.aJN⟩) (ca7 q (by simpa only [q,mul_zero,add_zero] using prices)) (duJ q (by simpa only [q,mul_zero,add_zero] using prices)) (ez2 q (by simpa only [q,y0] using prices)) (ad7 q gate.cross22) J8 (cNw q (by simpa only [q,y0] using prices)) a8 a10 a19 z4 w1 y6 y5 z6 j8 J4 z9 (ugS q jR) y9 y1 z3 y2 z8 y3 y7 S0 z1 j3 y4 z2 S9 G8 S1 H7 j7 D1 Q4 G0
 ·by_contra! jR
  exact k6b (z:=q) (ca1 q (by simpa only [q,y0] using prices)) (emW q (by simpa only [q,y0] using prices)) (Np q b.hz) (cee q (by simpa only [q,y0] using prices)) (adB q gate.short63) (cd7 q (by simpa only [q,y0] using prices)) J4 J8 a9 a20 y6 y5 z6 j8 z9 (uf9 q jR) y9 y1 j9 z3 y2 z8 y3 y7 z1 y8 y4 z5 J6 S9 H7 D2
 ·exact C2.1
 ·by_contra! jR
  exact k6c (z:=q) (ca1 q (by simpa only [q,y0] using prices)) (ca7 q (by simpa only [q,mul_zero,add_zero] using prices)) a9 (cd7 q (by simpa only [q,y0] using prices)) (cNw q (by simpa only [q,y0] using prices)) J8 a8 (Lc q gate.crossFour73) a19 y6 y5 z6 j8 z9 (ugA q jR) y9 y1 z3 y2 z8 y3 y7 z1 j3 y4 J6 S9 G8 S1 H7 C8 D8 D2
 ·by_contra! jR
  exact k6d (z:=q) (uon q mn) (ca1 q (by simpa only [q,y0] using prices)) (hVL q (by simpa only [q,y0] using prices)) (u3r q ri) z2 (ezY q (by simpa only [q,y0] using prices)) (Nb q gate.crossEven73x77) (fDg q (by simpa only [q,y0] using prices)) (u4S q band) (by cases flat with | false=>right;exact⟨(by have e:=OZ ⟨-66640000,-166640000,52080000,31280000,55760000,-47920000,12480000,-5760000,0,0,0,0⟩ (by unfold T60.acF.eligible;rw[if_neg (by decide)];exact⟨by decide,rfl⟩);norm_num [T60.acF.total] at e;change (628097024+((-312)*q.cr+(144*q.joint+((-651)*q.x10+((-1198)*q.x14+((-2176)*q.x15+((-782)*q.x17+(599*q.x18+(2971*q.x19+((-2500)*q.x4+((-834)*q.x5+4166*q.x6)))))))))))<=0;dsimp only [q];linarith only [e]),(by have e:=OZ ⟨0,0,16000000,16000000,-32000000,-20000000,4000000,-88000000,4000000,0,0,72000000⟩ (by unfold T60.acF.eligible;rw[if_neg (by decide)];exact⟨by decide,rfl⟩);norm_num [T60.acF.total] at e;change (4194304+((-2)*q.cr+(44*q.joint+((-4)*q.x10+((-10)*q.x14+(8*q.x15+((-8)*q.x17+(4*q.x18+((-28)*q.x19+(18*q.x27+((-50)*q.x4+((-50)*q.x5+(-18)*q.x8))))))))))))<=0;dsimp only [q];linarith only [e]),(by have e:=OZ ⟨-41250000,-76000000,31250000,21500000,-58750000,-27500000,8250000,58750000,-6000000,6000000,6000000,0⟩ (by unfold T60.acF.eligible;rw[if_neg (by decide)];exact⟨by decide,rfl⟩);norm_num [T60.acF.total] at e;change (140509232+((-66)*q.cr+((-470)*q.joint+((-125)*q.x10+((-220)*q.x14+(250*q.x15+((-48)*q.x16+((-196)*q.x17+(158*q.x18+((-902)*q.x19+((-800)*q.x4+((-470)*q.x5+608*q.x6))))))))))))<=0;dsimp only [q];linarith only [e])⟩ | true=>left;exact(by have e:=OZ ⟨-96000000,0,22000000,26000000,0,-26000000,4000000,0,0,0,-48000000,0⟩ (by unfold T60.acF.eligible;rw[if_pos rfl]);norm_num [T60.acF.total] at e;change (13631488+((-4)*q.cr+((-11)*q.x10+((-26)*q.x14+((-26)*q.x15+((-26)*q.x17+(13*q.x18+(13*q.x19+(48*q.x27+((-100)*q.x4+(-4)*q.x5))))))))))<=0;dsimp only [q];linarith only [e])) (cee q (by simpa only [q,y0] using prices)) (NT q gate.nqFour76) (abq q gate.crossRear9) (ezZ q (by simpa only [q,y0] using prices)) J8 a12 j9 (cNw q (by simpa only [q,y0] using prices)) y8 a9 D1 (Lc q gate.crossFour73) y6 y5 z6 j8 z9 (ugL q jR) y9 y1 z3 y2 z8 y3 y7 z1 w8 y4 z5 K3 H7 D8
 ·exact C2.2.1
 ·exact C2.2.2
 ·by_contra! jR
  exact k6e (z:=q) (⟨⟨⟨⟨ca1 q (by simpa only [q,y0] using prices),J5⟩,⟨cbG q gate.aBO,⟨ad7 q gate.cross22,proofY48 q gate.bOo⟩⟩⟩,⟨cNq q band,cag q band⟩⟩,⟨aDJ q band,⟨(by rcases geo.tr.2 with q81|q81|q81;left;exact ⟨proofY149 q (by dsimp only[q];linarith only[q81.1]),⟨proofY150 q (by dsimp only[q];linarith only[q81.1]),proofY151 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;left;exact ⟨proofY152 q (by dsimp only[q];linarith only[q81.1]),⟨proofY153 q (by dsimp only[q];linarith only[q81.1]),proofY154 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;right;exact ⟨proofY155 q (by dsimp only[q];linarith only[q81.1]),⟨proofY156 q (by dsimp only[q];linarith only[q81.1]),proofY157 q (by dsimp only[q];linarith only[q81.2])⟩⟩),(by rcases geo.degrees.Xd with q81|q81;left;exact proofY138 q q81;right;exact proofY139 q q81)⟩⟩⟩) (adB q gate.short63) a20 (uwd q b.r2) J6 (cd7 q (by simpa only [q,y0] using prices)) (cee q (by simpa only [q,y0] using prices)) (ca7 q (by simpa only [q,y0] using prices)) (bAc q band) (aAZ q band) a8 a9 a10 a19 z4 w1 y6 y5 z6 j8 J4 z9 (ugC q jR) y9 y1 z3 y2 z8 y3 y7 S0 j3 y4 z2 S9 G8 S1 H7 C8 D1 Q7 G0
 ·by_contra! jR
  exact k6f (z:=q) (Nb q gate.crossEven73x77) (uwd q b.r2) (Ot q b.n3) (ezY q (by simpa only [q,y0] using prices)) H7 (cd6 q (by simpa only [q,y0] using prices)) z9 a9 (Lc q gate.crossFour73) a12 w1 y6 y5 z6 j8 J4 w9 (ugE q jR) y9 y1 z3 y2 z8 y3 y7 z1 y8 w8 J5 y4 J6 K3 S1 D8 J1
 ·by_contra! jR
  exact lDm (z:=q) a10 z4 J5 D0 a8 (Lc q gate.crossFour73) a12 a19 w1 y6 y5 z6 j8 J4 w9 z9 (ugB q jR) y9 y1 z3 y2 z8 y3 y7 z1 y8 y4 z2 S1 H7 N4 j7 L4
 ·by_contra! jR
  have h4:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have J3:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have p3:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  exact k6g (z:=q) (⟨⟨⟨⟨w1,⟨S0,ujf q b.mI⟩⟩,⟨⟨amy q h4,payVZ8125 q (by simpa only [q,y0] using prices)⟩,⟨proofY459 q (by dsimp only[q];linarith only[even16]),proofY47 q gate.bhL⟩⟩⟩,⟨aDJ q band,(by rcases geo.tr.2 with q81|q81|q81;left;exact ⟨proofY149 q (by dsimp only[q];linarith only[q81.1]),⟨proofY150 q (by dsimp only[q];linarith only[q81.1]),proofY151 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;left;exact ⟨proofY152 q (by dsimp only[q];linarith only[q81.1]),⟨proofY153 q (by dsimp only[q];linarith only[q81.1]),proofY154 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;right;exact ⟨proofY155 q (by dsimp only[q];linarith only[q81.1]),⟨proofY156 q (by dsimp only[q];linarith only[q81.1]),proofY157 q (by dsimp only[q];linarith only[q81.2])⟩⟩)⟩⟩,⟨(by rcases geo.degrees.Xd with q81|q81;left;exact proofY138 q q81;right;exact proofY139 q q81),⟨(by rcases band.r81x1024x199 rfl with q81|q81|q81|q81;left;exact proofY281 q q81;right;left;exact proofY282 q q81;right;right;left;exact proofY283 q q81;right;right;right;exact proofY284 q q81),(by rcases band.r83s192 rfl with q81|q81|q81|q81;left;exact proofY308 q q81;right;left;exact proofY309 q q81;right;right;left;exact proofY310 q q81;right;right;right;exact proofY311 q q81)⟩⟩⟩) (aba q gate.crossFour68) (Nb q gate.crossEven73x77) (uiz q b.r3) (emv q (by simpa only [q,y0] using prices)) (ca1 q (by simpa only [q,y0] using prices)) (du1 q (by simpa only [q,y0] using prices)) (emW q (by simpa only [q,y0] using prices)) (du2 q (by simpa only [q,y0] using prices)) (uhS q b.mI) (fIU q gate.apT) (cbG q gate.aBO) (dsR q (by simpa only [q,y0] using prices)) (u2A q geo.tr.1) (aIz q band) (bsr q band) a13 y8 D8 (cd6 q (by simpa only [q,y0] using prices)) (ca7 q (by simpa only [q,y0] using prices)) (by cases flat with | false=>right;exact⟨(by have e:=OZ ⟨-66640000,-166640000,52080000,31280000,55760000,-47920000,12480000,-5760000,0,0,0,0⟩ (by unfold T60.acF.eligible;rw[if_neg (by decide)];exact⟨by decide,rfl⟩);norm_num [T60.acF.total] at e;change (628097024+((-312)*q.cr+(144*q.joint+((-651)*q.x10+((-1198)*q.x14+((-2176)*q.x15+((-782)*q.x17+(599*q.x18+(2971*q.x19+((-2500)*q.x4+((-834)*q.x5+4166*q.x6)))))))))))<=0;dsimp only [q];linarith only [e]),(by have e:=OZ ⟨0,0,16000000,16000000,-32000000,-20000000,4000000,-88000000,4000000,0,0,72000000⟩ (by unfold T60.acF.eligible;rw[if_neg (by decide)];exact⟨by decide,rfl⟩);norm_num [T60.acF.total] at e;change (4194304+((-2)*q.cr+(44*q.joint+((-4)*q.x10+((-10)*q.x14+(8*q.x15+((-8)*q.x17+(4*q.x18+((-28)*q.x19+(18*q.x27+((-50)*q.x4+((-50)*q.x5+(-18)*q.x8))))))))))))<=0;dsimp only [q];linarith only [e]),(by have e:=OZ ⟨-41250000,-76000000,31250000,21500000,-58750000,-27500000,8250000,58750000,-6000000,6000000,6000000,0⟩ (by unfold T60.acF.eligible;rw[if_neg (by decide)];exact⟨by decide,rfl⟩);norm_num [T60.acF.total] at e;change (140509232+((-66)*q.cr+((-470)*q.joint+((-125)*q.x10+((-220)*q.x14+(250*q.x15+((-48)*q.x16+((-196)*q.x17+(158*q.x18+((-902)*q.x19+((-800)*q.x4+((-470)*q.x5+608*q.x6))))))))))))<=0;dsimp only [q];linarith only [e])⟩ | true=>left;exact(by have e:=OZ ⟨-96000000,0,22000000,26000000,0,-26000000,4000000,0,0,0,-48000000,0⟩ (by unfold T60.acF.eligible;rw[if_pos rfl]);norm_num [T60.acF.total] at e;change (13631488+((-4)*q.cr+((-11)*q.x10+((-26)*q.x14+((-26)*q.x15+((-26)*q.x17+(13*q.x18+(13*q.x19+(48*q.x27+((-100)*q.x4+(-4)*q.x5))))))))))<=0;dsimp only [q];linarith only [e])) a11 (adB q gate.short63) (UK q b.p8) (ad7 q gate.cross22) (duJ q (by simpa only [q,mul_zero,add_zero] using prices)) (emu q (by simpa only [q,mul_zero,add_zero] using prices)) (aRd q band) (aAZ q band) J5 (NT q gate.nqFour76) y9 (azd q p3) (cee q (by simpa only [q,y0] using prices)) (cT8 q band) j9 (cd7 q (by simpa only [q,y0] using prices)) (dD4 q band) a9 a19 a20 z7 z4 y6 y5 z6 j8 J4 (ajp q b.n3 p3) y1 z3 y2 z8 y3 y7 y4 z5 J6 S9 H7 C4 D2 J8
 ·by_contra! jR
  obtain⟨badL,badR,badN⟩:=jR
  exact k6h (z:=q) (⟨⟨⟨⟨dw2 q gate.blH,atom6818268 q badN⟩,⟨proofY10 q b.mI,proofY12 q b.kJ⟩⟩,⟨⟨proofY14 q b.lH,proofY15 q b.lG⟩,⟨proofY24 q b.r0,proofY25 q b.r1⟩⟩⟩,⟨(by rcases band.r81x1024x199 rfl with q81|q81|q81|q81;left;exact proofY281 q q81;right;left;exact proofY282 q q81;right;right;left;exact proofY283 q q81;right;right;right;exact proofY284 q q81),(by rcases band.r83s192 rfl with q81|q81|q81|q81;left;exact proofY308 q q81;right;left;exact proofY309 q q81;right;right;left;exact proofY310 q q81;right;right;right;exact proofY311 q q81)⟩⟩) (Lc q gate.crossFour73) (ca1 q (by simpa only [q,y0] using prices)) (emW q (by simpa only [q,y0] using prices)) (du2 q (by simpa only [q,y0] using prices)) (cbF q gate.aDA) (eoj q gate.aJN) (by cases flat with | false=>right;exact⟨(by have e:=OZ ⟨-66640000,-166640000,52080000,31280000,55760000,-47920000,12480000,-5760000,0,0,0,0⟩ (by unfold T60.acF.eligible;rw[if_neg (by decide)];exact⟨by decide,rfl⟩);norm_num [T60.acF.total] at e;change (628097024+((-312)*q.cr+(144*q.joint+((-651)*q.x10+((-1198)*q.x14+((-2176)*q.x15+((-782)*q.x17+(599*q.x18+(2971*q.x19+((-2500)*q.x4+((-834)*q.x5+4166*q.x6)))))))))))<=0;dsimp only [q];linarith only [e]),(by have e:=OZ ⟨0,0,16000000,16000000,-32000000,-20000000,4000000,-88000000,4000000,0,0,72000000⟩ (by unfold T60.acF.eligible;rw[if_neg (by decide)];exact⟨by decide,rfl⟩);norm_num [T60.acF.total] at e;change (4194304+((-2)*q.cr+(44*q.joint+((-4)*q.x10+((-10)*q.x14+(8*q.x15+((-8)*q.x17+(4*q.x18+((-28)*q.x19+(18*q.x27+((-50)*q.x4+((-50)*q.x5+(-18)*q.x8))))))))))))<=0;dsimp only [q];linarith only [e]),(by have e:=OZ ⟨-41250000,-76000000,31250000,21500000,-58750000,-27500000,8250000,58750000,-6000000,6000000,6000000,0⟩ (by unfold T60.acF.eligible;rw[if_neg (by decide)];exact⟨by decide,rfl⟩);norm_num [T60.acF.total] at e;change (140509232+((-66)*q.cr+((-470)*q.joint+((-125)*q.x10+((-220)*q.x14+(250*q.x15+((-48)*q.x16+((-196)*q.x17+(158*q.x18+((-902)*q.x19+((-800)*q.x4+((-470)*q.x5+608*q.x6))))))))))))<=0;dsimp only [q];linarith only [e]),(by have e:=OZ ⟨-65205425,-50792810,13726885,11669680,-23608695,-9881894,4489085,44576268,-10121806,10121814,10121817,-11909560⟩ (by unfold T60.acF.eligible;rw[if_neg (by decide)];exact⟨by decide,rfl⟩);norm_num [T60.acF.total] at e;change (20975419974834+(((-8978170)*q.cr)+(((-89152536)*q.joint)+(((-13726885)*q.x10)+(((-19763788)*q.x14)+((3634402*q.x15)+(((-20243634)*q.x16)+(((-33461177)*q.x17)+((30125517*q.x18)+(((-91099120)*q.x19)+(((-11909560)*q.x27)+(((-200000000)*q.x4)+(((-69589150)*q.x5)+((101585620*q.x6)+(11909560*q.x8)))))))))))))))<=0;dsimp only [q];linarith only [e]),(by have e:=OZ ⟨-63932219,-50832651,16247297,12209019,-29226210,-12978998,4960598,44144004,-7458862,7458870,7458873,-6688851⟩ (by unfold T60.acF.eligible;rw[if_neg (by decide)];exact⟨by decide,rfl⟩);norm_num [T60.acF.total] at e;change (21430664405106+(((-9921196)*q.cr)+(((-88288008)*q.joint)+(((-16247297)*q.x10)+(((-25957996)*q.x14)+((19116642*q.x15)+(((-14917746)*q.x16)+(((-31876911)*q.x17)+((27896733*q.x18)+(((-112924662)*q.x19)+(((-6688851)*q.x27)+(((-200000000)*q.x4)+(((-72135562)*q.x5)+((101665302*q.x6)+(6688851*q.x8)))))))))))))))<=0;dsimp only [q];linarith only [e]),(by have e:=OZ ⟨-61816237,-49845752,20243904,13895713,-38183558,-17939739,5783968,46271734,-4044052,4044060,4044063,5⟩ (by unfold T60.acF.eligible;rw[if_neg (by decide)];exact⟨by decide,rfl⟩);norm_num [T60.acF.total] at e;change (23051683719742+(((-11567936)*q.cr)+(((-92543468)*q.joint)+(((-20243904)*q.x10)+(((-35879478)*q.x14)+((40487570*q.x15)+(((-8088126)*q.x16)+(((-31835489)*q.x17)+((26027854*q.x18)+(((-146926597)*q.x19)+((5*q.x27)+(((-200000000)*q.x4)+(((-76367526)*q.x5)+((99691504*q.x6)+((-5)*q.x8)))))))))))))))<=0;dsimp only [q];linarith only [e]),(by have e:=OZ ⟨-61638710,-49660227,20360844,13911419,-38361085,-18000327,5817380,46539025,-4088934,4088942,4088945,5⟩ (by unfold T60.acF.eligible;rw[if_neg (by decide)];exact⟨by decide,rfl⟩);norm_num [T60.acF.total] at e;change (23162277120226+(((-11634760)*q.cr)+(((-93078050)*q.joint)+(((-20360844)*q.x10)+(((-36000654)*q.x14)+((40721448*q.x15)+(((-8177890)*q.x16)+(((-31911783)*q.x17)+((26178206*q.x18)+(((-147710763)*q.x19)+((5*q.x27)+(((-200000000)*q.x4)+(((-76722580)*q.x5)+((99320454*q.x6)+((-5)*q.x8)))))))))))))))<=0;dsimp only [q];linarith only [e]),(by have e:=OZ ⟨-57025491,-49655542,20223781,13862720,-38132815,-17909119,5778219,46225739,-4046426,4046434,4046437,5⟩ (by unfold T60.acF.eligible;rw[if_neg (by decide)];exact⟨by decide,rfl⟩);norm_num [T60.acF.total] at e;change (23022065646794+(((-11556438)*q.cr)+(((-92451478)*q.joint)+(((-20223781)*q.x10)+(((-35818238)*q.x14)+((40447322*q.x15)+(((-8092874)*q.x16)+(((-31771877)*q.x17)+((26001982*q.x18)+(((-146761365)*q.x19)+((5*q.x27)+(((-200000000)*q.x4)+(((-85949018)*q.x5)+((99311084*q.x6)+((-5)*q.x8)))))))))))))))<=0;dsimp only [q];linarith only [e])⟩ | true=>left;exact(by have e:=OZ ⟨-96000000,0,22000000,26000000,0,-26000000,4000000,0,0,0,-48000000,0⟩ (by unfold T60.acF.eligible;rw[if_pos rfl]);norm_num [T60.acF.total] at e;change (13631488+((-4)*q.cr+((-11)*q.x10+((-26)*q.x14+((-26)*q.x15+((-26)*q.x17+(13*q.x18+(13*q.x19+(48*q.x27+((-100)*q.x4+(-4)*q.x5))))))))))<=0;dsimp only [q];linarith only [e])) (aIz q band) a10 (u1h q b.cor) (bAc q band) (by cases flat with | false=>right;exact⟨(by have e:=OZ ⟨-66640000,-166640000,52080000,31280000,55760000,-47920000,12480000,-5760000,0,0,0,0⟩ (by unfold T60.acF.eligible;rw[if_neg (by decide)];exact⟨by decide,rfl⟩);norm_num [T60.acF.total] at e;change (628097024+((-312)*q.cr+(144*q.joint+((-651)*q.x10+((-1198)*q.x14+((-2176)*q.x15+((-782)*q.x17+(599*q.x18+(2971*q.x19+((-2500)*q.x4+((-834)*q.x5+4166*q.x6)))))))))))<=0;dsimp only [q];linarith only [e]),(by have e:=OZ ⟨0,0,16000000,16000000,-32000000,-20000000,4000000,-88000000,4000000,0,0,72000000⟩ (by unfold T60.acF.eligible;rw[if_neg (by decide)];exact⟨by decide,rfl⟩);norm_num [T60.acF.total] at e;change (4194304+((-2)*q.cr+(44*q.joint+((-4)*q.x10+((-10)*q.x14+(8*q.x15+((-8)*q.x17+(4*q.x18+((-28)*q.x19+(18*q.x27+((-50)*q.x4+((-50)*q.x5+(-18)*q.x8))))))))))))<=0;dsimp only [q];linarith only [e]),(by have e:=OZ ⟨-41250000,-76000000,31250000,21500000,-58750000,-27500000,8250000,58750000,-6000000,6000000,6000000,0⟩ (by unfold T60.acF.eligible;rw[if_neg (by decide)];exact⟨by decide,rfl⟩);norm_num [T60.acF.total] at e;change (140509232+((-66)*q.cr+((-470)*q.joint+((-125)*q.x10+((-220)*q.x14+(250*q.x15+((-48)*q.x16+((-196)*q.x17+(158*q.x18+((-902)*q.x19+((-800)*q.x4+((-470)*q.x5+608*q.x6))))))))))))<=0;dsimp only [q];linarith only [e])⟩ | true=>left;exact(by have e:=OZ ⟨-96000000,0,22000000,26000000,0,-26000000,4000000,0,0,0,-48000000,0⟩ (by unfold T60.acF.eligible;rw[if_pos rfl]);norm_num [T60.acF.total] at e;change (13631488+((-4)*q.cr+((-11)*q.x10+((-26)*q.x14+((-26)*q.x15+((-26)*q.x17+(13*q.x18+(13*q.x19+(48*q.x27+((-100)*q.x4+(-4)*q.x5))))))))))<=0;dsimp only [q];linarith only [e])) (by cases flat with | false=>right;exact(by have e:=OZ ⟨-21750000,-115000000,32000000,25750000,-53750000,-21750000,8500000,55500000,-22500000,22500000,22500000,-26500000⟩ (by unfold T60.acF.eligible;rw[if_neg (by decide)];exact⟨by decide,rfl⟩);norm_num [T60.acF.total] at e;change (185598132+((-68)*q.cr+((-444)*q.joint+((-128)*q.x10+((-174)*q.x14+(44*q.x15+((-180)*q.x16+((-296)*q.x17+(267*q.x18+((-831)*q.x19+((-106)*q.x27+((-800)*q.x4+((-626)*q.x5+(920*q.x6+106*q.x8))))))))))))))<=0;dsimp only [q];linarith only [e]) | true=>left;exact(by have e:=OZ ⟨-96000000,0,22000000,26000000,0,-26000000,4000000,0,0,0,-48000000,0⟩ (by unfold T60.acF.eligible;rw[if_pos rfl]);norm_num [T60.acF.total] at e;change (13631488+((-4)*q.cr+((-11)*q.x10+((-26)*q.x14+((-26)*q.x15+((-26)*q.x17+(13*q.x18+(13*q.x19+(48*q.x27+((-100)*q.x4+(-4)*q.x5))))))))))<=0;dsimp only [q];linarith only [e])) (in4 q cut629) z7 (cee q (by simpa only [q,y0] using prices)) (NT q gate.nqFour76) (Nb q gate.crossEven73x77) (abq q gate.crossRear9) (fDg q (by simpa only [q,mul_zero,add_zero] using prices)) (ifM q (by simpa only [q,mul_zero,add_zero] using prices)) (ifN q (by simpa only [q,mul_zero,add_zero] using prices)) (fDk q (by simpa only [q,mul_zero,add_zero] using prices)) (ifO q (by simpa only [q,mul_zero,add_zero] using prices)) (duJ q (by simpa only [q,mul_zero,add_zero] using prices)) (fDn q (by simpa only [q,mul_zero,add_zero] using prices)) (emu q (by simpa only [q,mul_zero,add_zero] using prices)) (emv q (by simpa only [q,mul_zero,add_zero] using prices)) (ca7 q (by simpa only [q,mul_zero,add_zero] using prices)) (ifX q (by simpa only [q,mul_zero,add_zero] using prices)) (bsr q band) (cto q gate.cross145002) C1 (ezY q (by simpa only [q,y0] using prices)) (i2o q (by simpa only [q,y0] using prices)) (ezZ q (by simpa only [q,y0] using prices)) (ez2 q (by simpa only [q,y0] using prices)) (i2p q (by simpa only [q,y0] using prices)) (cd7 q (by simpa only [q,y0] using prices)) (fyg q (by simpa only [q,y0] using prices)) (by have e75:=ri;unfold upy kH nJ jH at e75;change (41943040+((-40)*q.x10+((-80)*q.x14+((-45)*q.x15+((-60)*q.x17+(30*q.x18+((-200)*q.x4+((-184)*q.x5+176*q.x6))))))))<=0;dsimp only [q];linarith only [e75]) w9 (UK q b.p8) (ujf q b.mI) j7 L4 J1 G0 Q4 Q5 D0 Q7 (bHn q (by rcases geo.degrees.first with e|e;left;unfold lZ.aQN at e;linarith only[e];right;unfold lZ.aQO at e;linarith only[e])) (az9 q p4) (acQ q geo.tr.1) (afG q geo.tr.2) (cT8 q band) (aJW q band) (aRd q band) (asv q gate.crossEven75) (aAZ q band) H5 (cNw q (by simpa only [q,y0] using prices)) (cd6 q (by simpa only [q,y0] using prices)) (uwd q b.r2) S9 Q6 (cwh q band) a12 a13 z4 w1 y6 y5 z6 j8 J4 z9 (umf q badR) (ugj q badL) y9 y1 j9 z3 y2 z8 y3 y7 S0 z1 y8 w8 y4 z5 z2 K3 G8 S1 N2 H7 D8 j7 Q6 Q5 D0
theorem l3J {x:ℕ→ℚ} {z ee db dt du ix sl back lI:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (fit:aei x z) (mv:al5 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=lI) (boostT:lI<=50*dt)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 32 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back lI:=by
 have b:=mv.core.uii
 have r:=mv.ao1
 obtain⟨joint,cr,xr,sr,band,kO,prices⟩:=w
 let q:iW:=⟨0,back,lI,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have C3:(x 15-2*x 19)<2048\/2048<(x 15-2*x 19)\/((x 18-x 19)/2)<0\/0<((x 18-x 19)/2)\/joint<=1800\/cr<=0:=by
  rcases lt_trichotomy (x 15-2*x 19) 2048 with h|h|h
  ·exact .inl h
  ·rcases lt_trichotomy ((x 18-x 19)/2) 0 with z0|z0|z0
   ·exact .inr (.inr (.inl z0))
   ·exact .inr (.inr (.inr (.inr (band.extra32x71 rfl h z0))))
   ·exact .inr (.inr (.inr (.inl z0)))
  ·exact .inr (.inl h)
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have J2:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a8:=afA q gate.cross15
 have a9:=aeZ q gate.crossPlus73
 have a10:=aba q gate.crossFour68
 have a11:=Lc q gate.crossFour73
 have a12:=aar q gate.cross3
 have a19:=Sx q gate.short41b
 have a35:=aAe q fit.volume
 have z7:=TZ q b.kJ
 have z4:=TC q b.kM
 have w1:=Vj q b.p12
 have w7:=ud8 q r.r0
 have y6:=ueo q b.p11
 have y5:=Sm q b.lG
 have w2:=ueE q r.r6
 have j8:=umC q jS
 have w6:=uk5 q r.r7
 have y9:=QY q band.cc
 have y1:=Tq q r.dn
 have S8:=ujr q J2
 have j9:=HA q r.tn
 have p1:=ugu q r.ht
 have y2:=udy q r.un
 have H1:=ujs q r.ixn
 have p5:=ufd q r.ha
 have z8:=RL q band.cap
 have p6:=ufe q r.sn
 have y3:=TM q b.p9
 have y7:=OS q b.lH
 have S0:=VB q b.lH
 have z1:=uhS q b.mI
 have y8:=Ql q b.kU
 have j3:=ug5 q rfl
 have y4:=Ss q b.n0
 have z5:=O2 q b.n1
 have z2:=Ot q b.n3
 have J6:=eKO q prices
 have K2:=hLg q prices
 have M8:=lUn q prices
 have M9:=lUr q prices
 have N0:=cNw q prices
 have S1:=dsR q prices
 have N3:=fyg q prices
 have H7:=fxo q prices
 have K9:=hLL q prices
 have X1:=hMV q prices
 have X2:=hM3 q prices
 have Q0:=uwt q band
 have C0:=u4R q C3
 have Q1:=u4S q band
 have L4:=u4T q geo.tr.1
 have N7:=hVx q band
 have G0:=uww q geo.tr.2
 constructor
 ·by_contra! jR
  exact i67 (z:=q) (⟨cs8 q gate.aLp,⟨irj q gate.bhL,proofY197 q (by dsimp only[q];linarith only[jR,mv.dn])⟩⟩) (du1 q prices) (du2 q prices) L4 (ana q mv.dn mv.tn (w0 mv.dn jR)) (uz4 q r.r5) (uiz q b.r3) (cee q prices) (NT q gate.nqFour76) (ifP q prices) (ifQ q prices) (ifR q prices) (u2A q geo.tr.1) a12 (uon q (by have hv:=band.mn;norm_num at hv;exact hv)) (i2C q prices) (atm q r.r1) (uwd q b.r2) (i2D q prices) Q1 (az9 q (by rcases geo.degrees.Xd with e|e;left;unfold lZ.ut8 at e;linarith only[e];right;unfold lZ.umR at e;linarith only[e])) w2 (i12 q prices) z5 (uen q r.r4) (cd6 q prices) Q0 (bPZ q band) a10 (Lc q gate.crossFour73) a35 w7 y5 j8 w6 (ahl q mv.dn mv.tn (w0 mv.dn jR)) y9 y1 p1 y2 p5 z8 p6 y3 y7 z1 y4 z2 J6 M8
 ·by_contra! jR
  exact i68 (z:=q) (du1 q prices) (VJ q b.r0) (uiz q b.r3) (cd6 q prices) a8 a10 y6 y5 w2 j8 w6 (ugb q jR) y9 y1 y2 H1 z8 y3 y7 z1 z5 z2 J6 M9 H7
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have jR:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact i69 (z:=q) (⟨⟨⟨⟨iij q prices,ezY q prices⟩,⟨cs8 q gate.aLp,irj q gate.bhL⟩⟩,⟨⟨irk q gate.bOo,cbG q gate.aBO⟩,⟨fIV q gate.aM3,⟨hVL q prices,ad7 q gate.cross22⟩⟩⟩⟩,proofCredit q b.n0 ⟨ht,jR⟩⟩) (ca1 q prices) (fEM q prices) (em1 q prices) (ezZ q prices) (fIl q prices) (fGC q prices) (aDJ q band) (NT q gate.nqFour76) (enh q prices) (eni q prices) (ca7 q prices) (bia q band) (f5U q prices) (f5T q prices) (cd7 q prices) (cd6 q prices) (VJ q b.r0) (uiz q b.r3) a8 a9 a10 (Lc q gate.crossFour73) a12 a19 a35 z7 z4 w1 y6 y5 w2 j8 w6 y9 y1 S8 j9 y2 H1 z8 y3 y7 S0 z1 y8 j3 z5 z2 J6 K2 N0 S1 N3 H7 K9 X1 X2 Q0 C0 Q1 N7 L4 G0 (utf q b.n0 ⟨ht,jR⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have p4:x 11+4<=x 1+x 13\/x 11+2<=2*x 12+2*x 13:=by
    rcases geo.degrees.Xd with e|e
    ·left
     unfold lZ.ut8 at e
     linear_combination e
    ·right
     unfold lZ.umR at e
     linear_combination e
   have fst:2*(x 17+x 14)<=2*x 16+x 1-4\/4*(x 17+x 14)<=4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
    rcases mv.Ov.fst with e|e
    ·left
     linear_combination e+mv.Ov.low
    ·right
     linear_combination e+3*mv.Ov.low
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
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have a9:=aeZ q gate.crossPlus73
   have a11:=Lc q gate.crossFour73
   have a12:=aar q gate.cross3
   have a13:=amB q gate.crossEven73
   have a17:=aek q failB
   have a19:=Sx q gate.short41b
   have a35:=aAe q fit.volume
   have S4:=ue8 q r.r3
   have z4:=TC q b.kM
   have M3:=atm q r.r1
   have w1:=Vj q b.p12
   have w7:=ud8 q r.r0
   have y6:=ueo q b.p11
   have y5:=Sm q b.lG
   have w2:=ueE q r.r6
   have j8:=umC q jS
   have J4:=uon q mn
   have w6:=uk5 q r.r7
   have j6:=uft q boost0
   have y9:=QY q band.cc
   have y1:=Tq q r.dn
   have S6:=uid q gm
   have p1:=ugu q r.ht
   have y2:=udy q r.un
   have j2:=ug3 q jn
   have z8:=RL q band.cap
   have S7:=umJ q ln
   have y3:=TM q b.p9
   have y7:=OS q b.lH
   have z1:=uhS q b.mI
   have y8:=Ql q b.kU
   have y4:=Ss q b.n0
   have z5:=O2 q b.n1
   have z2:=Ot q b.n3
   have K2:=hLg q prices
   have K9:=hLL q prices
   have X1:=hMV q prices
   have X2:=hM3 q prices
   have Q0:=uwt q band
   have C0:=u4R q C3
   have Q1:=u4S q band
   have H2:=uwu q fst
   have j7:=uwv q p4
   have Q3:=fxh q geo.tr.1
   by_contra! jR
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
   exact i7a (z:=q) (⟨⟨⟨⟨⟨proofI12500_17722_410000000_9500_3555_42500_0_0 q badG,⟨proofK16H16X0 q jn failB,aPn q bad1⟩⟩,⟨ca1 q prices,⟨ca7 q prices,aGa q bad9⟩⟩⟩,⟨⟨cs8 q gate.aLp,⟨irj q gate.bhL,az5 q failB⟩⟩,⟨⟨aMZ q failB,aHe q failB⟩,⟨payRN0h32E q prices,payRN7h32E q prices⟩⟩⟩⟩,cdQ q band⟩,⟨enK q band,(by rcases band.r81x2048x159 rfl with q81|q81|q81|q81;left;exact proofY285 q q81;right;left;exact proofY286 q q81;right;right;left;exact proofY287 q q81;right;right;right;exact proofY288 q q81)⟩⟩) (emv q prices) (du1 q prices) (du2 q prices) (fEM q prices) (em1 q prices) (iij q prices) (bhF q failB) (a2a q failB) (uiY q bound) (fIl q prices) (ilX q prices) (fGC q prices) (ilY q prices) (ilZ q prices) (ap8 q bad8) (emu q prices) (anK q failB) (am8 q failB) (uz4 q r.r5) (VB q b.lH) (Np q b.hz) (fyg q prices) (cd6 q prices) (cee q prices) (NT q gate.nqFour76) (Nb q gate.crossEven73x77) (ijp q prices) (enh q prices) (eni q prices) (ijq q prices) (ijt q prices) (abq q gate.crossRear9) (fDk q prices) (fDn q prices) (aUj q geo.tr.2) (usA q geo.tr.2) (u2A q geo.tr.1) (fx6 q band) (blA q geo.tr.1) (bdE q band) (bAd q band) (bP1 q band) (bAe q mv.Ov.sh) (aAZ q band) (aDJ q band) (aIz q band) (aQU q band) (uwd q b.r2) (i2F q prices) (aba q gate.crossFour68) (eKO q prices) (dsR q prices) (fxo q prices) (afA q gate.cross15) (af5 q failB) (uen q r.r4) (ujr q J2) (ug5 q rfl) (cd7 q prices) (uge q lm) (HA q r.tn) j7 (hVx q band) (uww q geo.tr.2) (cT7 q band) (aJW q band) (ufd q r.ha) (ufe q r.sn) (ain q bad6) (f5T q prices) (f5U q prices) (uiz q b.r3) (VJ q b.r0) (f4x q band) (bia q band) (ara q bad5) (aiR q bad3) (aPo q bad2) (aLU q bad0) (aiI q bad7) a9 (Lc q gate.crossFour73) a12 a13 a17 a19 a35 S4 z4 M3 w1 w7 y6 y5 w2 j8 J4 w6 j6 y9 y1 S6 p1 y2 j2 z8 S7 y3 y7 z1 y8 y4 z5 z2 K2 K9 X1 X2 H2 j7 Q0 C0 Q1 Q3
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have a8:=afA q gate.cross15
   have a9:=aeZ q gate.crossPlus73
   have a17:=aek q failB
   have a35:=aAe q fit.volume
   have a43:=aAf q fit.aoy
   have w7:=ud8 q r.r0
   have H3:=uen q r.r4
   have y5:=Sm q b.lG
   have w2:=ueE q r.r6
   have j8:=umC q jS
   have w6:=uk5 q r.r7
   have j6:=uft q boost0
   have y9:=QY q band.cc
   have y1:=Tq q r.dn
   have M5:=ulq q jt
   have p1:=ugu q r.ht
   have y2:=udy q r.un
   have L6:=uiE q gn
   have p5:=ufd q r.ha
   have z8:=RL q band.cap
   have L7:=uge q lm
   have p6:=ufe q r.sn
   have y7:=OS q b.lH
   have z1:=uhS q b.mI
   have y4:=Ss q b.n0
   have N5:=lVH q prices
   by_contra! jR
   exact i7b (z:=q) (ca1 q prices) (ca7 q prices) (em1 q prices) (aba q gate.crossFour68) (ujs q r.ixn) (afG q geo.tr.2) (Vj q b.p12) (VJ q b.r0) (ug3 q jn) (Ot q b.n3) (duJ q prices) (Sx q gate.short41b) (ue8 q r.r3) (TC q b.kM) (atm q r.r1) (uz4 q r.r5) (ueo q b.p11) (uiz q b.r3) (TM q b.p9) (VB q b.lH) (Ql q b.kU) (f9M q prices) (cNw q prices) (dsR q prices) (ez2 q prices) (NT q gate.nqFour76) (enh q prices) (eni q prices) (u4S q band) (aUj q geo.tr.2) (usA q geo.tr.2) (u2A q geo.tr.1) (bAc q band) (bAe q mv.Ov.sh) (aAZ q band) (aQU q band) a8 a9 a17 a35 a43 w7 H3 y5 w2 j8 w6 (ugM q jR) j6 y9 y1 M5 p1 y2 L6 p5 z8 L7 p6 y7 z1 y4 N5
theorem mIQ {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (b:apm x z)
 (ri:upy x) (le:uo1 x)
 (aux:T60.bEN 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) z (x 15) (x 16) (x 17) (x 19) (x 23)) (w:upH .even 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):aei x z:=by
 obtain⟨joint,cr,band,⟨flat,OZ⟩,prices⟩:=aux.2.2 (by decide)
 have evenextra0 : 4194304+(-2)*cr+(-28)*joint+(-4)*(x 10)+(-8)*(x 14)+(8)*(x 15)+(-6)*(x 17)+(4)*(x 18)+(-26)*(x 19)+(3)*z+(-16)*(x 4)+(28)*(x 6)+(-3)*(x 8)<=0:=by have h:=OZ ⟨-100000000,-175000000,50000000,37500000,-87500000,-50000000,12500000,175000000,0,0,0,37500000⟩ ⟨by intro;decide,.inl rfl⟩;norm_num[T60.acF.total] at h;linarith only[h]
 have evenextra1 : 120586240+(-58)*cr+(-314)*joint+(-117)*(x 10)+(-230)*(x 14)+(4)*(x 15)+(-170)*(x 17)+(115)*(x 18)+(-293)*(x 19)+(-18)*z+(-500)*(x 4)+(-228)*(x 5)+(808)*(x 6)+(18)*(x 8)<=0:=by have h:=OZ ⟨-54400000,-161600000,46800000,34000000,-34800000,-46000000,11600000,62800000,0,0,0,-7200000⟩ ⟨by intro;decide,.inr (.inl rfl)⟩;norm_num[T60.acF.total] at h;linarith only[h]
 have evenextra2 : 1048576+(-48)*cr+(-1)*(x 10)+(-2)*(x 14)+(-2)*(x 15)+(-2)*(x 17)+(1)*(x 18)+(1)*(x 19)+(4)*z+(-8)*(x 4)+(8)*(x 6)<=0 \/ 131072248+(-3000)*cr+(-500)*joint+(-1)*(x 10)+(-2)*(x 14)+(-496)*(x 15)+(-248)*(x 16)+(-374)*(x 17)+(249)*(x 18)+(121)*(x 19)+(-248)*z+(-500)*(x 4)+(-336)*(x 5)+(502)*(x 6)+(248)*(x 8)<=0:=by
  cases flat with
  | true=>left;have h:=OZ ⟨-100000000,-100000000,25000000,25000000,0,-25000000,600000000,0,0,0,-50000000,0⟩ ⟨(by intro h;cases h),.inr (.inr (.inl ⟨rfl,rfl⟩))⟩;norm_num[T60.acF.total] at h;linarith only[h]
  | false=>right;have h:=OZ ⟨-32800000,-100400000,400000,50000000,-400000,-400000,600000000,100000000,-49600000,49600000,49600000,-99200000⟩ ⟨by intro;decide,.inr (.inr (.inr ⟨rfl,rfl⟩))⟩;norm_num[T60.acF.total] at h;linarith only[h]

 let xr:ℚ:=0
 let sr:ℚ:=0
 have kO:aNE .even ((x 18-x 19)/2) (x 15-2*x 19) 0 sr:=rfl
 let q:iW:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have p4:x 11+4<=x 1+x 13\/x 11+2<=2*x 12+2*x 13:=by
  rcases geo.degrees.Xd with e|e
  ·left
   unfold lZ.ut8 at e
   linear_combination e
  ·right
   unfold lZ.umR at e
   linear_combination e
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have fine512:=band.fine512 (by decide)
 have a9:=aeZ q gate.crossPlus73
 have a10:=aba q gate.crossFour68
 have a12:=aar q gate.cross3
 have a13:=amB q gate.crossEven73
 have a19:=Sx q gate.short41b
 have a20:=ajC q gate.wr72
 have a30:=amC q fine512
 have z7:=TZ q b.kJ
 have z4:=TC q b.kM
 have w1:=Vj q b.p12
 have y6:=ueo q b.p11
 have y5:=Sm q b.lG
 have z6:=VJ q b.r0
 have w9:=uoP q b.r1
 have z9:=uiz q b.r3
 have j1:=um3 q jS
 have H0:=un3 q mn
 have Q9:=eiy q le
 have y9:=QY q band.cc
 have y1:=Tq q (le_refl 0)
 have z3:=ui6 q ht
 have y2:=udy q (le_refl 0)
 have z8:=RL q band.cap
 have y3:=TM q b.p9
 have y7:=OS q b.lH
 have z1:=uhS q b.mI
 have y8:=Ql q b.kU
 have w8:=uuE q rfl
 have y4:=Ss q b.n0
 have z5:=O2 q b.n1
 have z2:=Ot q b.n3
 have H4:=eBP q (by simpa only [q,y0] using prices)
 have L0:=f9O q (by simpa only [q,y0] using prices) rfl (by norm_num [q])
 have h3:=hMQ q (by simpa only [q,y0] using prices)
 have L3:=lVF q (by simpa only [q,y0] using prices)
 have H8:=fsN q (by simpa only [q,y0] using prices)
 have G9:=hNu q (by simpa only [q,y0] using prices)
 have S3:=hNy q (by simpa only [q,y0] using prices)
 have j7:=uwv q p4
 have L4:=u4T q geo.tr.1
 have J1:=uyj q geo.tr.1
 constructor
 ·by_contra! jR
  exact k6i (z:=q) a10 a19 a30 y6 y5 z6 z9 j1 (ugS q jR) y9 y1 z3 y2 y3 y7 z1 y4 z2 H4 h3
 ·by_contra! jR
  exact k6j (z:=q) (amC q fine512) (byk q (by simpa only [q,y0] using prices)) (b1t q (by simpa only [q,mul_zero,add_zero] using prices)) (cwS q (by simpa only [q,y0] using prices)) (adB q gate.short63) (bQc q (by simpa only [q,y0] using prices)) (HA q le_rfl) y9 (b1U q (by simpa only [q,y0] using prices)) (aW1 q band) a20 y6 y5 z6 z9 j1 H0 (uf9 q jR) y1 z3 y2 y3 y7 z1 y8 w8 y4 z5 L0 H8 S3
 ·by_contra! jR
  exact k6k (z:=q) (⟨⟨⟨z7,ujf q b.mI⟩,⟨dw2 q gate.blH,proofY438 q (by dsimp only[q];linarith only[evenextra1])⟩⟩,⟨btl q band,(by rcases evenextra2 with q81|q81;left;exact proofY439 q (by dsimp only[q];linarith only[q81]);right;exact proofY440 q (by dsimp only[q];linarith only[q81]))⟩⟩) (un3 q mn) (VB q b.lH) (brH q (by simpa only [q,y0] using prices)) (cOS q (by simpa only [q,y0] using prices)) w1 z9 (b1s q (by simpa only [q,y0] using prices)) (cwS q (by simpa only [q,y0] using prices)) (dv9 q (by simpa only [q,y0] using prices)) j7 z4 y3 (bYr q (by simpa only [q,mul_zero,add_zero] using prices)) (acQ q geo.tr.1) (afG q geo.tr.2) (aZw q gate.crossEven75x77) (u3r q ri) h3 (b1t q (by simpa only [q,y0] using prices)) (bHt q (by simpa only [q,y0] using prices)) (Nb q gate.crossEven73x77) z5 (bQc q (by simpa only [q,y0] using prices)) (HA q le_rfl) (b1U q (by simpa only [q,y0] using prices)) a12 (aW1 q band) z8 H4 G9 (f5m q (by simpa only [q,y0] using prices)) (cd9 q (by simpa only [q,y0] using prices)) a13 a30 (ahs q jR) y6 y5 z6 w9 j1 y9 y1 z3 y2 y7 z1 y8 w8 y4 z2 L0 L3 H8
 ·by_contra! jR
  exact k6l (z:=q) (Sx q gate.short41b) (byk q (by simpa only [q,y0] using prices)) (adB q gate.short63) a30 y9 (cwS q (by simpa only [q,y0] using prices)) (bYr q (by simpa only [q,mul_zero,add_zero] using prices)) (aK2 q band) (ad7 q gate.cross22) S3 (bHt q (by simpa only [q,y0] using prices)) (NT q gate.nqFour76) a9 a20 y6 y5 z6 z9 j1 H0 (ugA q jR) y1 z3 y2 z8 y3 y7 z1 y8 w8 y4 H4 L0
 ·by_contra! jR
  exact k6m (z:=q) (byk q (by simpa only [q,y0] using prices)) (brH q (by simpa only [q,y0] using prices)) (Lc q gate.crossFour73) (abq q gate.crossRear9) (NT q gate.nqFour76) (Nb q gate.crossEven73x77) (bYr q (by simpa only [q,y0] using prices)) (btl q band) a13 (b1s q (by simpa only [q,y0] using prices)) (HA q le_rfl) y9 (aW1 q band) a30 (b1U q (by simpa only [q,y0] using prices)) (bQc q (by simpa only [q,y0] using prices)) a12 y6 y5 z6 z9 j1 H0 (ugL q jR) y1 z3 y2 z8 y3 y7 z1 y8 w8 y4 H4 L0 L3
 ·by_contra! jR
  exact k6n (z:=q) (⟨⟨⟨VB q b.lH,⟨bHt q (by simpa only [q,y0] using prices),payRN0h512E q (by simpa only [q,y0] using prices)⟩⟩,emQ q band⟩,⟨ihK q band,(by rcases geo.degrees.first with q81|q81;left;exact proofY136 q (by have ht81:=q81;unfold lZ.aQN at ht81;dsimp only[q];linarith only[ht81]);right;exact proofY137 q (by have ht81:=q81;unfold lZ.aQO at ht81;dsimp only[q];linarith only[ht81]))⟩⟩) (byk q (by simpa only [q,y0] using prices)) (eBP q (by simpa only [q,y0] using prices)) (brH q (by simpa only [q,y0] using prices)) (cOS q (by simpa only [q,y0] using prices)) (b1t q (by simpa only [q,y0] using prices)) a12 z7 z4 (uwd q b.r2) z9 (ujf q b.mI) (bYr q (by simpa only [q,mul_zero,add_zero] using prices)) (dv9 q (by simpa only [q,y0] using prices)) (by have e:=OZ ⟨-54400000,-161600000,46800000,34000000,-34800000,-46000000,11600000,62800000,0,0,0,-7200000⟩ (by exact⟨by intro h;decide,Or.inr (Or.inl rfl)⟩);norm_num [T60.acF.total] at e;change (120586240+((-58)*q.cr+((-314)*q.joint+((-117)*q.x10+((-230)*q.x14+(4*q.x15+((-170)*q.x17+(115*q.x18+((-293)*q.x19+((-18)*q.x27+((-500)*q.x4+((-228)*q.x5+(808*q.x6+18*q.x8)))))))))))))<=0;dsimp only [q];linarith only [e]) (acQ q geo.tr.1) (afG q geo.tr.2) (aZw q gate.crossEven75x77) (bhE q gate.cross145014) (bOh q band) (by cases flat with | false=>right;exact(by have e:=OZ ⟨-32800000,-100400000,400000,50000000,-400000,-400000,600000000,100000000,-49600000,49600000,49600000,-99200000⟩ ⟨(by intro hh;decide),Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))⟩;norm_num [T60.acF.total] at e;change (131072248+((-3000)*q.cr+((-500)*q.joint+((-1)*q.x10+((-2)*q.x14+((-496)*q.x15+((-248)*q.x16+((-374)*q.x17+(249*q.x18+(121*q.x19+((-248)*q.x27+((-500)*q.x4+((-336)*q.x5+(502*q.x6+248*q.x8))))))))))))))<=0;dsimp only [q];linarith only [e]) | true=>left;exact(by have e:=OZ ⟨-100000000,-100000000,25000000,25000000,0,-25000000,600000000,0,0,0,-50000000,0⟩ ⟨(by intro hh;cases hh),Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))⟩;norm_num [T60.acF.total] at e;change (1048576+((-48)*q.cr+((-1)*q.x10+((-2)*q.x14+((-2)*q.x15+((-2)*q.x17+(1*q.x18+(1*q.x19+(4*q.x27+((-8)*q.x4+8*q.x6))))))))))<=0;dsimp only [q];linarith only [e])) w1 H0 y3 (bQc q (by simpa only [q,y0] using prices)) (cwS q (by simpa only [q,y0] using prices)) (Nb q gate.crossEven73x77) j7 (bP3 q band) z5 (HA q le_rfl) (by have e75:=ri;unfold upy kH nJ jH at e75;change (41943040+((-40)*q.x10+((-80)*q.x14+((-45)*q.x15+((-60)*q.x17+(30*q.x18+((-200)*q.x4+((-184)*q.x5+176*q.x6))))))))<=0;dsimp only [q];linarith only [e75]) (cd9 q (by simpa only [q,y0] using prices)) (b1s q (by simpa only [q,y0] using prices)) (b1U q (by simpa only [q,y0] using prices)) (ezi q band) a13 a30 y6 y5 z6 w9 j1 (ugK q jR) y9 y1 z3 y2 y7 z1 y8 w8 y4 z2 L0 L3 H8
 ·by_contra! jR
  exact k5o (z:=q) (⟨⟨⟨⟨z7,z4⟩,⟨w1,⟨uwd q b.r2,UK q b.p8⟩⟩⟩,⟨⟨ujf q b.mI,ezT q (by simpa only [q,y0] using prices)⟩,⟨cwS q (by simpa only [q,y0] using prices),⟨dw2 q gate.blH,fsN q (by simpa only [q,y0] using prices)⟩⟩⟩⟩,⟨(by rcases geo.tr.2 with q81|q81|q81;left;exact ⟨proofY149 q (by dsimp only[q];linarith only[q81.1]),⟨proofY150 q (by dsimp only[q];linarith only[q81.1]),proofY151 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;left;exact ⟨proofY152 q (by dsimp only[q];linarith only[q81.1]),⟨proofY153 q (by dsimp only[q];linarith only[q81.1]),proofY154 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;right;exact ⟨proofY155 q (by dsimp only[q];linarith only[q81.1]),⟨proofY156 q (by dsimp only[q];linarith only[q81.1]),proofY157 q (by dsimp only[q];linarith only[q81.2])⟩⟩),(by rcases evenextra2 with q81|q81;left;exact proofY439 q (by dsimp only[q];linarith only[q81]);right;exact proofY440 q (by dsimp only[q];linarith only[q81]))⟩⟩) (un3 q mn) (byk q (by simpa only [q,y0] using prices)) (TM q b.p9) (O2 q b.n1) (cOS q (by simpa only [q,y0] using prices)) (bHt q (by simpa only [q,y0] using prices)) (u2A q geo.tr.1) (uwv q p4) (brH q (by simpa only [q,y0] using prices)) (by have e:=OZ ⟨-54400000,-161600000,46800000,34000000,-34800000,-46000000,11600000,62800000,0,0,0,-7200000⟩ (by exact⟨by intro h;decide,Or.inr (Or.inl rfl)⟩);norm_num [T60.acF.total] at e;change (120586240+((-58)*q.cr+((-314)*q.joint+((-117)*q.x10+((-230)*q.x14+(4*q.x15+((-170)*q.x17+(115*q.x18+((-293)*q.x19+((-18)*q.x27+((-500)*q.x4+((-228)*q.x5+(808*q.x6+18*q.x8)))))))))))))<=0;dsimp only [q];linarith only [e]) (dv9 q (by simpa only [q,mul_zero,add_zero] using prices)) (HA q (le_refl 0)) (Nb q gate.crossEven73x77) (bYr q (by simpa only [q,y0] using prices)) H4 (b1s q (by simpa only [q,y0] using prices)) (cd9 q (by simpa only [q,y0] using prices)) h3 (aW1 q band) (bP3 q band) a12 a13 a30 y6 y5 z6 w9 z9 j1 (ugJ q jR) y9 y1 z3 y2 y7 z1 w8 y4 z2 L0 L3
 ·by_contra! jR
  exact k5p (z:=q) (byk q (by simpa only [q,y0] using prices)) (Lc q gate.crossFour73) (ezG q (by simpa only [q,y0] using prices)) (bYr q (by simpa only [q,mul_zero,add_zero] using prices)) (by have e:=OZ ⟨-100000000,-175000000,50000000,37500000,-87500000,-50000000,12500000,175000000,0,0,0,37500000⟩ (by exact⟨by intro h;decide,Or.inl rfl⟩);norm_num [T60.acF.total] at e;change (4194304+((-2)*q.cr+((-28)*q.joint+((-4)*q.x10+((-8)*q.x14+(8*q.x15+((-6)*q.x17+(4*q.x18+((-26)*q.x19+(3*q.x27+((-16)*q.x4+(28*q.x6+(-3)*q.x8))))))))))))<=0;dsimp only [q];linarith only [e]) (by have e:=OZ ⟨-54400000,-161600000,46800000,34000000,-34800000,-46000000,11600000,62800000,0,0,0,-7200000⟩ (by exact⟨by intro h;decide,Or.inr (Or.inl rfl)⟩);norm_num [T60.acF.total] at e;change (120586240+((-58)*q.cr+((-314)*q.joint+((-117)*q.x10+((-230)*q.x14+(4*q.x15+((-170)*q.x17+(115*q.x18+((-293)*q.x19+((-18)*q.x27+((-500)*q.x4+((-228)*q.x5+(808*q.x6+18*q.x8)))))))))))))<=0;dsimp only [q];linarith only [e]) (aK2 q band) a9 a20 a30 y6 y5 z6 z9 j1 (ugC q jR) y9 y1 z3 y2 y3 y7 z1 y8 w8 y4 H4 L0
 ·by_contra! jR
  exact k5q (z:=q) (Nb q gate.crossEven73x77) (eiy q le) (byk q (by simpa only [q,y0] using prices)) (brH q (by simpa only [q,mul_zero,add_zero] using prices)) (cOS q (by simpa only [q,y0] using prices)) (bHt q (by simpa only [q,y0] using prices)) a12 a30 w1 y6 y5 z6 w9 j1 H0 (ugE q jR) y9 y1 z3 y2 y3 y7 z1 y8 w8 y4 z2 L0 h3 H8 J1
 ·by_contra! jR
  exact lDn (z:=q) (aar q gate.cross3) (uiz q b.r3) (Sx q gate.short41b) (amC q fine512) (RL q band.cap) (eBP q (by simpa only [q,y0] using prices)) (brH q (by simpa only [q,mul_zero,add_zero] using prices)) (b1t q (by simpa only [q,mul_zero,add_zero] using prices)) a10 a13 w1 y6 y5 z6 w9 j1 H0 (ugB q jR) Q9 y9 y1 z3 y2 y3 y7 z1 y8 w8 y4 z2 L0 h3 H8 G9 S3 j7 L4
 ·by_contra! jR
  have h4:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have J3:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have p3:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  exact k5r (z:=q) (byk q (by simpa only [q,y0] using prices)) (azd q p3) (adB q gate.short63) (UK q b.p8) (b1U q (by simpa only [q,y0] using prices)) (bHt q (by simpa only [q,y0] using prices)) (cwS q (by simpa only [q,y0] using prices)) a9 (HA q le_rfl) (ezG q (by simpa only [q,y0] using prices)) (b1t q (by simpa only [q,y0] using prices)) y9 a30 (ezi q band) a20 z7 z4 y6 y5 z6 j1 H0 (ajp q b.n3 p3) y1 z3 y2 y3 y7 y8 w8 y4 z5 L0 H8 S3
 ·by_contra! jR
  obtain⟨badL,badR,badN⟩:=jR
  exact k5s (z:=q) (cbF q gate.aDA) (byk q (by simpa only [q,y0] using prices)) (cOS q (by simpa only [q,y0] using prices)) (bHt q (by simpa only [q,y0] using prices)) (dv9 q (by simpa only [q,y0] using prices)) h3 (cd9 q (by simpa only [q,y0] using prices)) (brH q (by simpa only [q,mul_zero,add_zero] using prices)) (abq q gate.crossRear9) w9 (NT q gate.nqFour76) (bYr q (by simpa only [q,mul_zero,add_zero] using prices)) w1 y6 z6 H0 (bQc q (by simpa only [q,y0] using prices)) (u2A q geo.tr.1) a13 j1 z5 (b1s q (by simpa only [q,y0] using prices)) (b1U q (by simpa only [q,y0] using prices)) (HA q le_rfl) a12 a30 y5 z9 (umf q badR) (ugj q badL) y9 y1 z3 y2 y3 y7 z1 y8 w8 y4 z2 L0 L3 H8
theorem l3K {x:ℕ→ℚ} {z ee db dt du ix sl back lI:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (fit:aei x z) (mv:al5 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=lI) (boostT:lI<=50*dt)
 (ri:upy x) (le:uo1 x)
 (w:upH .even 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back lI:=by
 have b:=mv.core.uii
 have r:=mv.ao1
 obtain⟨joint,cr,xr,sr,band,kO,prices⟩:=w
 let q:iW:=⟨0,back,lI,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have p4:x 11+4<=x 1+x 13\/x 11+2<=2*x 12+2*x 13:=by
  rcases geo.degrees.Xd with e|e
  ·left
   unfold lZ.ut8 at e
   linear_combination e
  ·right
   unfold lZ.umR at e
   linear_combination e
 have fst:2*(x 17+x 14)<=2*x 16+x 1-4\/4*(x 17+x 14)<=4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
  rcases mv.Ov.fst with e|e
  ·left
   linear_combination e+mv.Ov.low
  ·right
   linear_combination e+3*mv.Ov.low
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have fine512:=band.fine512 (by decide)
 have a8:=afA q gate.cross15
 have a10:=aba q gate.crossFour68
 have a11:=Lc q gate.crossFour73
 have a19:=Sx q gate.short41b
 have a30:=amC q fine512
 have a35:=aAe q fit.volume
 have a43:=aAf q fit.aoy
 have z7:=TZ q b.kJ
 have z4:=TC q b.kM
 have w1:=Vj q b.p12
 have w7:=ud8 q r.r0
 have H3:=uen q r.r4
 have y6:=ueo q b.p11
 have y5:=Sm q b.lG
 have w2:=ueE q r.r6
 have w6:=uk5 q r.r7
 have j1:=um3 q jS
 have H0:=un3 q mn
 have H9:=u3r q ri
 have y9:=QY q band.cc
 have y1:=Tq q r.dn
 have j9:=HA q r.tn
 have p1:=ugu q r.ht
 have y2:=udy q r.un
 have H1:=ujs q r.ixn
 have p5:=ufd q r.ha
 have z8:=RL q band.cap
 have p6:=ufe q r.sn
 have y3:=TM q b.p9
 have y7:=OS q b.lH
 have z1:=uhS q b.mI
 have y8:=Ql q b.kU
 have J5:=Np q b.hz
 have y4:=Ss q b.n0
 have z5:=O2 q b.n1
 have z2:=Ot q b.n3
 have G4:=b1U q prices
 have K5:=hMc q prices
 have K6:=hMe q prices
 have K8:=hMw q prices
 have X4:=fxw q prices
 have X6:=hNb q prices
 have D7:=fsG q prices
 have H8:=fsN q prices
 have G9:=hNu q prices
 have S3:=hNy q prices
 have H2:=uwu q fst
 have j7:=uwv q p4
 have Q3:=fxh q geo.tr.1
 have M0:=hVy q band
 have N8:=cM6 q geo.tr.2
 constructor
 ·by_contra! jR
  exact i7c (z:=q) (TC q b.kM) (aPf q (w0 mv.dn jR)) (HA q r.tn) (Np q b.hz) (brH q prices) (cwS q prices) (cs8 q gate.aLp) (bxK q geo.tr.2) (uwv q p4) (atm q r.r1) Q3 (ana q mv.dn mv.tn (w0 mv.dn jR)) (bP3 q band) (uz4 q r.r5) S3 (bHt q prices) (NT q gate.nqFour76) (aZP q mv.dn mv.tn (w0 mv.dn jR)) (u2A q geo.tr.1) (bQc q prices) (i2n q prices) (ezT q prices) z5 (f5m q prices) (ezG q prices) y3 y9 (uiY q bound) H1 (b1t q prices) a30 M0 a10 (Lc q gate.crossFour73) w7 H3 y5 w2 w6 j1 H0 (ahl q mv.dn mv.tn (w0 mv.dn jR)) y1 p1 y2 p5 z8 p6 y7 z1 y8 y4 z2 G9
 ·by_contra! jR
  exact i7d (z:=q) (HA q r.tn) (brH q prices) (b1t q prices) a19 a30 (VJ q b.r0) (uiz q b.r3) z8 z5 (cd9 q prices) a8 a43 y6 y5 w2 w6 j1 H0 (ugb q jR) H9 y1 y2 H1 y3 y7 z1 y8 z2 G4 H8 S3
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have jR:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact i7e (z:=q) (⟨⟨⟨H9,eBP q prices⟩,⟨cOS q prices,irk q gate.bOo⟩⟩,proofCredit q b.n0 ⟨ht,jR⟩⟩) (byk q prices) (RL q band.cap) (brH q prices) (b1t q prices) (ezT q prices) (bHt q prices) (enk q prices) (btl q band) (i2r q prices) (f6m q prices) (VJ q b.r0) (i2i q prices) (bQc q prices) (b1s q prices) y4 (by change ((-1)*q.x20+((-1)*q.x27+q.x8))<=0;dsimp only [q];ring_nf<;>norm_num) (f9O q prices rfl (by dsimp only[q];linarith only[ht,hu])) (cd9 q prices) (uiz q b.r3) a8 a19 a30 a35 z7 z4 w1 y6 y5 w2 w6 j1 H0 y9 y1 j9 y2 H1 y3 y7 z1 y8 J5 z5 z2 G4 K5 K6 K8 X4 X6 D7 H8 S3 H2 j7 M0 Q3 N8 (utf q b.n0 ⟨ht,jR⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have fst:2*(x 17+x 14)<=2*x 16+x 1-4\/4*(x 17+x 14)<=4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
    rcases mv.Ov.fst with e|e
    ·left
     linear_combination e+mv.Ov.low
    ·right
     linear_combination e+3*mv.Ov.low
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have fine512:=band.fine512 (by decide)
   have a13:=amB q gate.crossEven73
   have a17:=aek q failB
   have a30:=amC q fine512
   have z4:=TC q b.kM
   have w1:=Vj q b.p12
   have w7:=ud8 q r.r0
   have y6:=ueo q b.p11
   have y5:=Sm q b.lG
   have w2:=ueE q r.r6
   have w6:=uk5 q r.r7
   have j1:=um3 q jS
   have j6:=uft q boost0
   have y9:=QY q band.cc
   have y1:=Tq q r.dn
   have J9:=uiY q bound
   have S6:=uid q gm
   have y2:=udy q r.un
   have j2:=ug3 q jn
   have S7:=umJ q ln
   have y3:=TM q b.p9
   have y7:=OS q b.lH
   have y8:=Ql q b.kU
   have y4:=Ss q b.n0
   have z5:=O2 q b.n1
   have z2:=Ot q b.n3
   have G4:=b1U q prices
   have K5:=hMc q prices
   have K8:=hMw q prices
   have X4:=fxw q prices
   have X6:=hNb q prices
   have D7:=fsG q prices
   have H8:=fsN q prices
   have H2:=uwu q fst
   have N9:=cpT q band
   by_contra! jR
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
   exact i7f (z:=q) (⟨byk q prices,⟨b1t q prices,avc q failB⟩⟩) (uiz q b.r3) (RL q band.cap) (ezT q prices) (az4 q failB) (bHt q prices) (enk q prices) (brH q prices) (f6m q prices) (i2q q prices) (af5 q failB) (Lc q gate.crossFour73) (uwd q b.r2) (VJ q b.r0) (cd9 q prices) (b1s q prices) (aar q gate.cross3) (ain q bad6) (i2j q prices) (bQc q prices) (btl q band) (aiR q bad3) (anP q bad4) (aiI q bad7) a13 a17 a30 z4 w1 w7 y6 y5 w2 w6 j1 j6 y9 y1 J9 S6 y2 j2 S7 y3 y7 y8 y4 z5 z2 G4 K5 K8 X4 X6 D7 H8 H2 N9
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have a9:=aeZ q gate.crossPlus73
   have a10:=aba q gate.crossFour68
   have a17:=aek q failB
   have a43:=aAf q fit.aoy
   have w7:=ud8 q r.r0
   have H3:=uen q r.r4
   have w2:=ueE q r.r6
   have w6:=uk5 q r.r7
   have j1:=um3 q jS
   have H0:=un3 q mn
   have j6:=uft q boost0
   have y1:=Tq q r.dn
   have y2:=udy q r.un
   have L6:=uiE q gn
   have p5:=ufd q r.ha
   have j2:=ug3 q jn
   have z8:=RL q band.cap
   have L7:=uge q lm
   have p6:=ufe q r.sn
   have y7:=OS q b.lH
   have z1:=uhS q b.mI
   have y8:=Ql q b.kU
   have y4:=Ss q b.n0
   have K6:=hMe q prices
   have h3:=hMQ q prices
   have D7:=fsG q prices
   by_contra! jR
   exact i7g (z:=q) (enk q prices) (byk q prices) (Np q b.hz) (bhF q failB) (btx q fit.size) (uz4 q r.r5) (Sm q b.lG) (TM q b.p9) (af5 q failB) (bHt q prices) (NT q gate.nqFour76) (brH q prices) (bYr q prices) (aar q gate.cross3) (by change (2+(2*q.ix+((-1)*q.x1+q.x9)))<=0;dsimp only [q];linarith only [mv.Ov.lbs]) (TZ q b.kJ) (fxw q prices) (ujf q b.mI) (atm q mv.Ov.lphi) (QY q band.cc) (b1s q prices) (urv q mv.Ov.ldeg) (VB q b.lH) (uwu q fst) (uwv q p4) (fxh q geo.tr.1) (hVy q band) (cM6 q geo.tr.2) (uwd q b.r2) (uiY q bound) (HA q r.tn) (amC q fine512) (h6 q fit.low) (h7 q fit.width) (h5 q fit.range) (bQc q prices) a9 a10 a17 a43 w7 H3 w2 w6 j1 H0 (ugM q jR) j6 y1 y2 L6 p5 j2 z8 L7 p6 y7 z1 y8 y4 K6 h3 D7
theorem mIR {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (b:apm x z)
 (ri:upy x) (le:uo1 x)
 (aux:T60.bEN 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) z (x 15) (x 16) (x 17) (x 19) (x 23))
 (w:upH .even 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):aei x z:=by
 obtain⟨joint,cr,band,⟨flat,OZ⟩,prices⟩:=aux.2.1 (by decide)
 have more15x64 : 1048576+(-2)*cr+(-1)*(x 10)+(-2)*(x 14)+(-2)*(x 15)+(-2)*(x 17)+(1)*(x 18)+(1)*(x 19)+(4)*z+(-8)*(x 4)<=0 \/ 21175042753532+(-8550508)*cr+(-53532562)*joint+(-15706844)*(x 10)+(-22119374)*(x 14)+(12718248)*(x 15)+(-18269180)*(x 16)+(-31679324)*(x 17)+(29328667)*(x 18)+(-104713667)*(x 19)+(-9346821)*z+(-200000000)*(x 4)+(-72925738)*(x 5)+(101207952)*(x 6)+(9346821)*(x 8)<=0:=by
  cases flat with
  | true=>left;have e:=OZ ⟨-100000000,0,25000000,25000000,0,-25000000,25000000,0,0,0,-50000000,0⟩ ⟨(by intro h;cases h),rfl⟩;norm_num[T60.acF.total] at e;linarith only[e]
  | false=>right;have e:=OZ ⟨-63537131,-50603976,15706844,11272367,-26766081,-11059687,4275254,26766281,-9134390,9134590,9134590,-9346821⟩ ⟨(by intro;decide),(by (repeat first | rw[if_pos (by decide)] | rw[if_neg (by decide)]);exact ⟨rfl,rfl,rfl⟩)⟩;norm_num[T60.acF.total] at e;linarith only[e]
 let xr:ℚ:=0
 let sr:ℚ:=0
 have kO:aNE .even ((x 18-x 19)/2) (x 15-2*x 19) 0 sr:=rfl
 let q:iW:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have H5:aZW q:=by cases flat with | false=>right;have e:=OZ ⟨0,0,0,50000000,0,0,0,0,-50000000,50000000,50000000,-100000000⟩ (by exact⟨by intro h;first | contradiction | decide,rfl⟩);norm_num [T60.acF.total] at e;change (1048578+((-4)*q.x15+((-2)*q.x16+((-3)*q.x17+(2*q.x18+(q.x19+((-2)*q.x27+((-4)*q.x4+((-4)*q.x5+2*q.x8)))))))))<=0;dsimp only [q];linarith only [e] | true=>left;have e:=OZ ⟨-100000000,0,25000000,25000000,0,-25000000,25000000,0,0,0,-50000000,0⟩ (by exact⟨by intro h;first | contradiction | decide,rfl⟩);norm_num [T60.acF.total] at e;change (1048576+((-2)*q.cr+((-1)*q.x10+((-2)*q.x14+((-2)*q.x15+((-2)*q.x17+(q.x18+(q.x19+(4*q.x27+(-8)*q.x4)))))))))<=0;dsimp only [q];linarith only [e]
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have h9:=band.triple64x73 rfl
 have a9:=aeZ q gate.crossPlus73
 have a10:=aba q gate.crossFour68
 have a11:=Lc q gate.crossFour73
 have a13:=amB q gate.crossEven73
 have a19:=Sx q gate.short41b
 have a20:=ajC q gate.wr72
 have a65:=aE6 q h9
 have z7:=TZ q b.kJ
 have z4:=TC q b.kM
 have y6:=ueo q b.p11
 have y5:=Sm q b.lG
 have z6:=VJ q b.r0
 have w9:=uoP q b.r1
 have z9:=uiz q b.r3
 have p7:=ume q jS
 have S5:=uph q mn
 have y9:=QY q band.cc
 have y1:=Tq q (le_refl 0)
 have z3:=ui6 q ht
 have y2:=udy q (le_refl 0)
 have z8:=RL q band.cap
 have y3:=TM q b.p9
 have y7:=OS q b.lH
 have z1:=uhS q b.mI
 have y8:=Ql q b.kU
 have w8:=uuE q rfl
 have j3:=ug5 q rfl
 have y4:=Ss q b.n0
 have z5:=O2 q b.n1
 have z2:=Ot q b.n3
 have D3:=i8G q (by simpa only [q,y0] using prices)
 have G2:=i8J q (by simpa only [q,y0] using prices)
 have K0:=i8K q (by simpa only [q,y0] using prices)
 have G3:=cVs q (by simpa only [q,y0] using prices)
 have K1:=i8S q (by simpa only [q,y0] using prices) rfl
 have G5:=lS6 q (by simpa only [q,y0] using prices)
 have G6:=lS8 q (by simpa only [q,y0] using prices)
 have M7:=lTd q (by simpa only [q,y0] using prices) rfl
 have L1:=lUQ q (by simpa only [q,y0] using prices) rfl (by norm_num [q])
 have L2:=fxl q (by simpa only [q,y0] using prices)
 have J0:=hLQ q (by simpa only [q,y0] using prices)
 have J7:=lVG q (by simpa only [q,y0] using prices)
 constructor
 ·by_contra! jR
  exact k5t (z:=q) (aba q gate.crossFour68) (blW q (by simpa only [q,y0] using prices)) (RL q band.cap) (cVs q (by simpa only [q,y0] using prices)) (afA q gate.cross15) z2 D3 (cVt q (by simpa only [q,y0] using prices)) a9 a19 a65 y6 y5 z6 z9 p7 (ugS q jR) y9 y1 z3 y2 y3 y7 z1 w8 y4 K1 L1 J0
 ·by_contra! jR
  exact k5u (z:=q) (blW q (by simpa only [q,y0] using prices)) (RL q band.cap) (cVs q (by simpa only [q,y0] using prices)) a9 a20 a65 y6 y5 z6 z9 p7 (uf9 q jR) y9 y1 y2 y3 y7 z1 y4 z5 G2 K0 L2
 ·by_contra! jR
  exact k5v (z:=q) (⟨⟨du9 q (by simpa only [q,y0] using prices),cbF q gate.aDA⟩,(by rcases geo.tr.2 with q81|q81|q81;left;exact ⟨proofY149 q (by dsimp only[q];linarith only[q81.1]),⟨proofY150 q (by dsimp only[q];linarith only[q81.1]),proofY151 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;left;exact ⟨proofY152 q (by dsimp only[q];linarith only[q81.1]),⟨proofY153 q (by dsimp only[q];linarith only[q81.1]),proofY154 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;right;exact ⟨proofY155 q (by dsimp only[q];linarith only[q81.1]),⟨proofY156 q (by dsimp only[q];linarith only[q81.1]),proofY157 q (by dsimp only[q];linarith only[q81.2])⟩⟩)⟩) (Nb q gate.crossEven73x77) (uoP q b.r1) (blW q (by simpa only [q,y0] using prices)) (crw q (by simpa only [q,y0] using prices)) (fxl q (by simpa only [q,y0] using prices)) (by have e75:=ri;unfold upy kH nJ jH at e75;change (41943040+((-40)*q.x10+((-80)*q.x14+((-45)*q.x15+((-60)*q.x17+(30*q.x18+((-200)*q.x4+((-184)*q.x5+176*q.x6))))))))<=0;dsimp only [q];linarith only [e75]) z7 z4 (Vj q b.p12) (ujf q b.mI) H5 (aar q gate.cross3) y4 (cad q (by simpa only [q,y0] using prices)) J0 J7 (HA q le_rfl) (dEs q (by simpa only [q,y0] using prices)) S5 y8 (avH q band) (b1n q band) (cwl q gate.crossEven75) a13 (ahs q jR) a65 y6 y5 z6 z9 p7 y9 y1 z3 y2 z8 y3 y7 z1 w8 z5 z2 G6 L1
 ·by_contra! jR
  exact k5w (z:=q) (aba q gate.crossFour68) (blW q (by simpa only [q,y0] using prices)) (cVs q (by simpa only [q,y0] using prices)) y8 y4 D3 (cUm q (by simpa only [q,y0] using prices)) (ceg q (by simpa only [q,y0] using prices)) (by have e:=OZ ⟨-65000000,-167500000,48750000,35000000,-51250000,-47500000,11250000,65000000,0,0,0,-2500000⟩ (by exact⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.acF.total] at e;change (39845888+((-18)*q.cr+((-104)*q.joint+((-39)*q.x10+((-76)*q.x14+(26*q.x15+((-56)*q.x17+(38*q.x18+((-146)*q.x19+((-2)*q.x27+((-160)*q.x4+((-56)*q.x5+(268*q.x6+2*q.x8)))))))))))))<=0;dsimp only [q];linarith only [e]) (by have e:=OZ ⟨-100000000,-175000000,50000000,37500000,-87500000,-50000000,12500000,175000000,0,0,0,37500000⟩ (by exact⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.acF.total] at e;change (4194304+((-2)*q.cr+((-28)*q.joint+((-4)*q.x10+((-8)*q.x14+(8*q.x15+((-6)*q.x17+(4*q.x18+((-26)*q.x19+(3*q.x27+((-16)*q.x4+(28*q.x6+(-3)*q.x8))))))))))))<=0;dsimp only [q];linarith only [e]) (avH q band) (auK q band) (aF7 q band) (afA q gate.cross15) a19 (cad q (by simpa only [q,y0] using prices)) a9 a65 y6 y5 z6 z9 p7 (ugA q jR) y9 y1 z3 y2 z8 y3 y7 z1 j3 G2 K1 L1 L2
 ·by_contra! jR
  exact k5x (z:=q) (⟨⟨⟨⟨z4,cad q (by simpa only [q,y0] using prices)⟩,⟨cbF q gate.aDA,payVZ810 q (by simpa only [q,y0] using prices)⟩⟩,aJK q band⟩,⟨(by rcases geo.tr.2 with q81|q81|q81;left;exact ⟨proofY149 q (by dsimp only[q];linarith only[q81.1]),⟨proofY150 q (by dsimp only[q];linarith only[q81.1]),proofY151 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;left;exact ⟨proofY152 q (by dsimp only[q];linarith only[q81.1]),⟨proofY153 q (by dsimp only[q];linarith only[q81.1]),proofY154 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;right;exact ⟨proofY155 q (by dsimp only[q];linarith only[q81.1]),⟨proofY156 q (by dsimp only[q];linarith only[q81.1]),proofY157 q (by dsimp only[q];linarith only[q81.2])⟩⟩),(by rcases geo.degrees.Xd with q81|q81;left;exact proofY138 q q81;right;exact proofY139 q q81)⟩⟩) (Vj q b.p12) (blW q (by simpa only [q,y0] using prices)) (crw q (by simpa only [q,y0] using prices)) (TM q b.p9) (O2 q b.n1) (ceg q (by simpa only [q,y0] using prices)) (u2A q geo.tr.1) (aF7 q band) (uwd q b.r2) S5 y8 D3 J7 (abq q gate.crossRear9) (avH q band) (auK q band) (Lc q gate.crossFour73) a65 y6 y5 z6 w9 z9 p7 (ugL q jR) y9 y1 z3 y2 z8 y7 z1 w8 y4 G3 L1 L2
 ·by_contra! jR
  exact k6y (z:=q) (blW q (by simpa only [q,y0] using prices)) (crw q (by simpa only [q,y0] using prices)) (du9 q (by simpa only [q,y0] using prices)) (O2 q b.n1) (abq q gate.crossRear9) (afG q geo.tr.2) (Nb q gate.crossEven73x77) (aar q gate.cross3) (uwd q b.r2) J7 (by have e75:=ri;unfold upy kH nJ jH at e75;change (41943040+((-40)*q.x10+((-80)*q.x14+((-45)*q.x15+((-60)*q.x17+(30*q.x18+((-200)*q.x4+((-184)*q.x5+176*q.x6))))))))<=0;dsimp only [q];linarith only [e75]) z7 z4 (Vj q b.p12) (ujf q b.mI) L2 H5 w9 z8 y4 (HA q le_rfl) (cad q (by simpa only [q,y0] using prices)) (dEs q (by simpa only [q,y0] using prices)) S5 y8 (avH q band) (b1n q band) (cwl q gate.crossEven75) a13 a65 y6 y5 z6 z9 p7 (ugK q jR) y9 y1 z3 y2 y3 y7 z1 w8 z2 G3 G5 G6 L1
 ·by_contra! jR
  exact k6z (z:=q) (⟨⟨uwd q b.r2,cbF q gate.aDA⟩,(by rcases geo.tr.2 with q81|q81|q81;left;exact ⟨proofY149 q (by dsimp only[q];linarith only[q81.1]),⟨proofY150 q (by dsimp only[q];linarith only[q81.1]),proofY151 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;left;exact ⟨proofY152 q (by dsimp only[q];linarith only[q81.1]),⟨proofY153 q (by dsimp only[q];linarith only[q81.1]),proofY154 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;right;exact ⟨proofY155 q (by dsimp only[q];linarith only[q81.1]),⟨proofY156 q (by dsimp only[q];linarith only[q81.1]),proofY157 q (by dsimp only[q];linarith only[q81.2])⟩⟩)⟩) (Nb q gate.crossEven73x77) (uoP q b.r1) (abq q gate.crossRear9) (blW q (by simpa only [q,y0] using prices)) (crw q (by simpa only [q,y0] using prices)) (du9 q (by simpa only [q,y0] using prices)) (UK q b.p8) S5 (fDu q (by simpa only [q,mul_zero,add_zero] using prices)) (by have e75:=ri;unfold upy kH nJ jH at e75;change (41943040+((-40)*q.x10+((-80)*q.x14+((-45)*q.x15+((-60)*q.x17+(30*q.x18+((-200)*q.x4+((-184)*q.x5+176*q.x6))))))))<=0;dsimp only [q];linarith only [e75]) z7 z4 (Vj q b.p12) L2 (ujf q b.mI) G3 (asv q gate.crossEven75) H5 (aar q gate.cross3) z5 z2 J0 J7 (HA q le_rfl) (cad q (by simpa only [q,y0] using prices)) (dEs q (by simpa only [q,y0] using prices)) y8 (avH q band) (b1n q band) a13 a65 y6 y5 z6 z9 p7 (ugJ q jR) y9 y1 z3 y2 z8 y3 y7 z1 w8 y4 G5 G6 L1
 ·by_contra! jR
  exact k6A (z:=q) (aba q gate.crossFour68) (blW q (by simpa only [q,y0] using prices)) (Ot q b.n3) a11 (by have e:=OZ ⟨-65000000,-167500000,48750000,35000000,-51250000,-47500000,11250000,65000000,0,0,0,-2500000⟩ (by exact⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.acF.total] at e;change (39845888+((-18)*q.cr+((-104)*q.joint+((-39)*q.x10+((-76)*q.x14+(26*q.x15+((-56)*q.x17+(38*q.x18+((-146)*q.x19+((-2)*q.x27+((-160)*q.x4+((-56)*q.x5+(268*q.x6+2*q.x8)))))))))))))<=0;dsimp only [q];linarith only [e]) (by have e:=OZ ⟨-100000000,-175000000,50000000,37500000,-87500000,-50000000,12500000,175000000,0,0,0,37500000⟩ (by exact⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.acF.total] at e;change (4194304+((-2)*q.cr+((-28)*q.joint+((-4)*q.x10+((-8)*q.x14+(8*q.x15+((-6)*q.x17+(4*q.x18+((-26)*q.x19+(3*q.x27+((-16)*q.x4+(28*q.x6+(-3)*q.x8))))))))))))<=0;dsimp only [q];linarith only [e]) a13 w8 L1 L2 J7 (cVt q (by simpa only [q,y0] using prices)) a19 J0 (cUm q (by simpa only [q,y0] using prices)) (HA q le_rfl) (afA q gate.cross15) (auj q band) (avf q band) H5 a9 a65 y6 y5 z6 z9 p7 (ugC q jR) y9 y1 z3 y2 z8 y3 y7 z1 j3 y4 D3 G2 K1
 ·by_contra! jR
  exact k6B (z:=q) (Nb q gate.crossEven73x77) (uoP q b.r1) (abq q gate.crossRear9) (blW q (by simpa only [q,y0] using prices)) (crw q (by simpa only [q,y0] using prices)) (du9 q (by simpa only [q,y0] using prices)) (fEQ q (by simpa only [q,y0] using prices)) (RL q band.cap) (cVs q (by simpa only [q,y0] using prices)) (ceg q (by simpa only [q,y0] using prices)) (aar q gate.cross3) y6 a13 z6 p7 S5 (ui6 q rfl) (Vj q b.p12) (bdD q geo.tr.1) (Lc q gate.crossFour73) a65 y5 z9 (ugE q jR) y9 y1 y2 y3 y7 z1 y8 w8 y4 z2 G5 L1 L2 J0 J7
 ·by_contra! jR
  exact lDo (z:=q) (blW q (by simpa only [q,y0] using prices)) (ceg q (by simpa only [q,y0] using prices)) (NT q gate.nqFour76) (Lc q gate.crossFour73) y6 z6 w9 p7 (Np q b.hz) J7 (cad q (by simpa only [q,y0] using prices)) (HA q le_rfl) (aar q gate.cross3) (Vj q b.p12) a13 (cVt q (by simpa only [q,y0] using prices)) (bdD q geo.tr.1) a10 a65 y5 z9 (ugB q jR) y9 y1 z3 y2 y3 y7 z1 y8 j3 y4 z2 K0 M7 L1 J0
 ·by_contra! jR
  have h4:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have J3:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have p3:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  exact k6C (z:=q) (aba q gate.crossFour68) a19 (UK q b.p8) (azd q p3) (ad7 q gate.cross22) a13 w8 L1 J7 z1 K0 (ceg q (by simpa only [q,y0] using prices)) (cVt q (by simpa only [q,y0] using prices)) (Vj q b.p12) (uwd q b.r2) (ujf q b.mI) (bHn q (by rcases geo.degrees.first with e|e;left;unfold lZ.aQN at e;linarith only[e];right;unfold lZ.aQO at e;linarith only[e])) (az9 q (by rcases geo.degrees.Xd with e|e;left;unfold lZ.ut8 at e;linarith only[e];right;unfold lZ.umR at e;linarith only[e])) (afG q geo.tr.2) (avf q band) (bm4 q band) H5 (HA q le_rfl) (cUm q (by simpa only [q,y0] using prices)) a9 a20 a65 z7 z4 y6 y5 z6 p7 S5 (ajp q b.n3 p3) y1 z3 y2 y3 y7 y4 z5 G2 L2
 ·by_contra! jR
  obtain⟨badL,badR,badN⟩:=jR
  exact k6D (z:=q) (⟨⟨⟨⟨z4,⟨UK q b.p8,cs8 q gate.aLp⟩⟩,⟨cbF q gate.aDA,⟨payVZ8124 q (by simpa only [q,y0] using prices),payVZ8126 q (by simpa only [q,y0] using prices)⟩⟩⟩,(by rcases gate.cross145000 with q81|q81;left;exact proofY170 q q81;right;exact proofY171 q q81)⟩,⟨(by rcases geo.tr.2 with q81|q81|q81;left;exact ⟨proofY149 q (by dsimp only[q];linarith only[q81.1]),⟨proofY150 q (by dsimp only[q];linarith only[q81.1]),proofY151 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;left;exact ⟨proofY152 q (by dsimp only[q];linarith only[q81.1]),⟨proofY153 q (by dsimp only[q];linarith only[q81.1]),proofY154 q (by dsimp only[q];linarith only[q81.2])⟩⟩;right;right;exact ⟨proofY155 q (by dsimp only[q];linarith only[q81.1]),⟨proofY156 q (by dsimp only[q];linarith only[q81.1]),proofY157 q (by dsimp only[q];linarith only[q81.2])⟩⟩),⟨(by rcases geo.degrees.Xd with q81|q81;left;exact proofY138 q q81;right;exact proofY139 q q81),(by rcases more15x64 with q81|q81;left;exact proofY457 q (by dsimp only[q];linarith only[q81]);right;exact proofY458 q (by dsimp only[q];linarith only[q81]))⟩⟩⟩) (blW q (by simpa only [q,y0] using prices)) (crw q (by simpa only [q,y0] using prices)) (du9 q (by simpa only [q,y0] using prices)) (RL q band.cap) (dw2 q gate.blH) D3 J0 (Nb q gate.crossEven73x77) (fDu q (by simpa only [q,mul_zero,add_zero] using prices)) (by have e:=OZ ⟨-65000000,-167500000,48750000,35000000,-51250000,-47500000,11250000,65000000,0,0,0,-2500000⟩ (by exact⟨by intro h;decide,⟨rfl,by decide⟩⟩);norm_num [T60.acF.total] at e;change (39845888+((-18)*q.cr+((-104)*q.joint+((-39)*q.x10+((-76)*q.x14+(26*q.x15+((-56)*q.x17+(38*q.x18+((-146)*q.x19+((-2)*q.x27+((-160)*q.x4+((-56)*q.x5+(268*q.x6+2*q.x8)))))))))))))<=0;dsimp only [q];linarith only [e]) (auK q band) (aF7 q band) (bcL q band) (cto q gate.cross145002) (NT q gate.nqFour76) (abq q gate.crossRear9) w9 (u2A q geo.tr.1) y6 z6 p7 S5 z2 (cad q (by simpa only [q,y0] using prices)) (by have e75:=ri;unfold upy kH nJ jH at e75;change (41943040+((-40)*q.x10+((-80)*q.x14+((-45)*q.x15+((-60)*q.x17+(30*q.x18+((-200)*q.x4+((-184)*q.x5+176*q.x6))))))))<=0;dsimp only [q];linarith only [e75]) (aar q gate.cross3) (Vj q b.p12) (uwd q b.r2) H5 y4 G3 (dEs q (by simpa only [q,y0] using prices)) a13 a65 y5 z9 (umf q badR) (ugj q badL) y9 y1 z3 y2 y3 y7 z1 y8 w8 z5 G5 G6 L1 J7
theorem l3L {x:ℕ→ℚ} {z ee db dt du ix sl back lI:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (fit:aei x z) (mv:al5 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=lI) (boostT:lI<=50*dt)
 (ri:upy x) (le:uo1 x)
 (aux:T60.bEN 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) z (x 15) (x 16) (x 17) (x 19) (x 23))
 (w:upH .even 64 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back lI:=by
 have b:=mv.core.uii
 have r:=mv.ao1
 obtain⟨joint,cr,band,⟨flat,OZ⟩,prices⟩:=aux.2.1 (by decide)
 let xr:ℚ:=0
 let sr:ℚ:=0
 have kO:aNE .even ((x 18-x 19)/2) (x 15-2*x 19) 0 sr:=rfl
 let q:iW:=⟨0,back,lI,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have H5:aZW q:=by cases flat with | false=>right;have e:=OZ ⟨0,0,0,50000000,0,0,0,0,-50000000,50000000,50000000,-100000000⟩ (by exact⟨by intro h;first | contradiction | decide,rfl⟩);norm_num [T60.acF.total] at e;change (1048578+((-4)*q.x15+((-2)*q.x16+((-3)*q.x17+(2*q.x18+(q.x19+((-2)*q.x27+((-4)*q.x4+((-4)*q.x5+2*q.x8)))))))))<=0;dsimp only [q];linarith only [e] | true=>left;have e:=OZ ⟨-100000000,0,25000000,25000000,0,-25000000,25000000,0,0,0,-50000000,0⟩ (by exact⟨by intro h;first | contradiction | decide,rfl⟩);norm_num [T60.acF.total] at e;change (1048576+((-2)*q.cr+((-1)*q.x10+((-2)*q.x14+((-2)*q.x15+((-2)*q.x17+(q.x18+(q.x19+(4*q.x27+(-8)*q.x4)))))))))<=0;dsimp only [q];linarith only [e]
 have fst:2*(x 17+x 14)<=2*x 16+x 1-4\/4*(x 17+x 14)<=4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
  rcases mv.Ov.fst with e|e
  ·left
   linear_combination e+mv.Ov.low
  ·right
   linear_combination e+3*mv.Ov.low
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have h9:=band.triple64x73 rfl
 have J2:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=aba q gate.crossFour68
 have a11:=Lc q gate.crossFour73
 have a19:=Sx q gate.short41b
 have a35:=aAe q fit.volume
 have a65:=aE6 q h9
 have z7:=TZ q b.kJ
 have z4:=TC q b.kM
 have w1:=Vj q b.p12
 have w7:=ud8 q r.r0
 have y6:=ueo q b.p11
 have y5:=Sm q b.lG
 have w2:=ueE q r.r6
 have w6:=uk5 q r.r7
 have p7:=ume q jS
 have H9:=u3r q ri
 have y9:=QY q band.cc
 have y1:=Tq q r.dn
 have S8:=ujr q J2
 have p1:=ugu q r.ht
 have y2:=udy q r.un
 have H1:=ujs q r.ixn
 have p5:=ufd q r.ha
 have z8:=RL q band.cap
 have p6:=ufe q r.sn
 have y3:=TM q b.p9
 have y7:=OS q b.lH
 have z1:=uhS q b.mI
 have j3:=ug5 q rfl
 have J5:=Np q b.hz
 have y4:=Ss q b.n0
 have z5:=O2 q b.n1
 have z2:=Ot q b.n3
 have C5:=lTe q prices
 have D4:=cad q prices
 have L2:=fxl q prices
 have D6:=frC q prices
 have J0:=hLQ q prices
 have X0:=hMT q prices
 have X7:=hNc q prices
 have H2:=uwu q fst
 constructor
 ·by_contra! jR
  exact i7h (z:=q) (aar q gate.cross3) (fEQ q prices) (ceg q prices) D4 (acQ q geo.tr.1) (i1g q mv.dn (w0 mv.dn jR)) (ue8 q r.r3) (atm q r.r1) (uz4 q r.r5) (uen q r.r4) H9 (Ql q b.kU) z5 (cUm q prices) (NT q gate.nqFour76) H2 (aUj q geo.tr.2) (usA q geo.tr.2) (u2A q geo.tr.1) (aMM q band) (aNn q geo.tr.2) (bAe q mv.Ov.sh) (avH q band) z8 (i2J q prices) a10 (Lc q gate.crossFour73) a65 w7 y5 w2 w6 p7 (ahl q mv.dn mv.tn (w0 mv.dn jR)) y9 y1 p1 y2 p5 p6 y3 y7 z1 y4 z2 L2 J0
 ·by_contra! jR
  exact i7i (z:=q) (VJ q b.r0) (uiz q b.r3) p1 D4 (afA q gate.cross15) a10 a35 a65 y6 y5 w6 p7 (ugb q jR) H9 y9 y1 y2 H1 z8 y3 y7 z1 z5 z2 C5 L2
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have jR:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  exact i7j (z:=q) (iig q prices) (blW q prices) (afA q gate.cross15) (by have e:=OZ ⟨26400000,-174400000,49600000,37600000,-87200000,-50400000,13600000,86400000,0,0,0,13600000⟩ (by exact⟨by intro h;decide,rfl,rfl⟩);norm_num [T60.acF.total] at e;change (66060288+((-34)*q.cr+((-216)*q.joint+((-62)*q.x10+((-126)*q.x14+(124*q.x15+((-94)*q.x17+(63*q.x18+((-405)*q.x19+(17*q.x27+((-250)*q.x4+((-316)*q.x5+(436*q.x6+(-17)*q.x8)))))))))))))<=0;dsimp only [q];linarith only [e]) (Ql q b.kU) (NT q gate.nqFour76) (aIH q band) (bm4 q band) (auj q band) (avf q band) (bAe q mv.Ov.sh) (VJ q b.r0) (uiz q b.r3) (HA q mv.tn) (aar q gate.cross3) z2 J0 (aAf q fit.aoy) (by change ((-108829)+(q.x1+((-1)*q.x27+(q.x4+q.x5))))<=0;dsimp only [q];linarith only [fit.gap]) (h7 q fit.width) (cUm q prices) (auj q band) (avf q band) H5 a10 a19 a35 a65 z7 z4 w1 y6 y5 w2 w6 p7 y9 y1 S8 y2 H1 z8 y3 y7 z1 j3 J5 z5 C5 D4 D6 X0 X7 H2 (uhm q b.n0 ⟨ht,jR⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have fst:2*(x 17+x 14)<=2*x 16+x 1-4\/4*(x 17+x 14)<=4*x 16+2*(x 9+x 1-x 13)-x 12-7:=by
    rcases mv.Ov.fst with e|e
    ·left
     linear_combination e+mv.Ov.low
    ·right
     linear_combination e+3*mv.Ov.low
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have h9:=band.triple64x73 rfl
   have a11:=Lc q gate.crossFour73
   have a17:=aek q failB
   have a65:=aE6 q h9
   have z4:=TC q b.kM
   have w1:=Vj q b.p12
   have w7:=ud8 q r.r0
   have y6:=ueo q b.p11
   have y5:=Sm q b.lG
   have w2:=ueE q r.r6
   have w6:=uk5 q r.r7
   have p7:=ume q jS
   have j6:=uft q boost0
   have y9:=QY q band.cc
   have y1:=Tq q r.dn
   have J9:=uiY q bound
   have S6:=uid q gm
   have j2:=ug3 q jn
   have z8:=RL q band.cap
   have S7:=umJ q ln
   have y3:=TM q b.p9
   have y7:=OS q b.lH
   have D6:=frC q prices
   have X0:=hMT q prices
   have X7:=hNc q prices
   have H2:=uwu q fst
   by_contra! jR
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
   exact i7k (z:=q) (⟨⟨⟨⟨⟨⟨proofI12500_17722_410000000_9500_3555_42500_0_0 q badG,proofK16H16X0 q jn failB⟩,⟨proofK19H19X0 q jn failB,proofK22H22X0 q jn failB⟩⟩,⟨⟨proofK26H26X0 q jn failB,anK q failB⟩,⟨anP q bad4,⟨iig q prices,blW q prices⟩⟩⟩⟩,⟨⟨⟨udy q r.un,uhS q b.mI⟩,⟨Ss q b.n0,⟨O2 q b.n1,cs8 q gate.aLp⟩⟩⟩,⟨⟨cbG q gate.aBO,fIV q gate.aM3⟩,⟨az5 q failB,⟨payRN24h64E q prices,proofY45 q gate.aDA⟩⟩⟩⟩⟩,(by rcases auK q band with q81|q81|q81|q81|q81|q81;left;exact q81;right;left;exact q81;right;right;left;exact ⟨⟨q81.1,q81.2.1⟩,⟨q81.2.2.1,q81.2.2.2⟩⟩;right;right;right;left;exact q81;right;right;right;right;left;exact q81;right;right;right;right;right;exact q81)⟩,⟨aJK q band,⟨(by rcases aF7 q band with q81|q81|q81|q81|q81|q81|q81|q81|q81|q81|q81;left;exact q81;right;left;exact q81;right;right;left;exact q81;right;right;right;left;exact ⟨⟨q81.1,q81.2.1⟩,⟨q81.2.2.1,⟨q81.2.2.2.1,q81.2.2.2.2⟩⟩⟩;right;right;right;right;left;exact q81;right;right;right;right;right;left;exact q81;right;right;right;right;right;right;left;exact q81;right;right;right;right;right;right;right;left;exact q81;right;right;right;right;right;right;right;right;left;exact q81;right;right;right;right;right;right;right;right;right;left;exact q81;right;right;right;right;right;right;right;right;right;right;exact q81),(by rcases mv.Ov.sh with q81|q81;left;exact proofY160 q q81;right;exact proofY161 q q81)⟩⟩⟩) (ara q bad5) (VJ q b.r0) (ugu q r.ht) (Ql q b.kU) (af5 q failB) (ceg q prices) (NT q gate.nqFour76) (aIH q band) (auj q band) (avf q band) (aiR q bad3) (aPo q bad2) (ain q bad6) (Lc q gate.crossFour73) a17 a65 z4 w1 w7 y6 y5 w2 w6 p7 j6 y9 y1 J9 S6 j2 z8 S7 y3 y7 D6 X0 X7 H2
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have h9:=band.triple64x73 rfl
   have a10:=aba q gate.crossFour68
   have a17:=aek q failB
   have a35:=aAe q fit.volume
   have a43:=aAf q fit.aoy
   have a65:=aE6 q h9
   have w7:=ud8 q r.r0
   have w2:=ueE q r.r6
   have w6:=uk5 q r.r7
   have p7:=ume q jS
   have j6:=uft q boost0
   have y9:=QY q band.cc
   have y1:=Tq q r.dn
   have p1:=ugu q r.ht
   have y2:=udy q r.un
   have L6:=uiE q gn
   have p5:=ufd q r.ha
   have j2:=ug3 q jn
   have L7:=uge q lm
   have p6:=ufe q r.sn
   have y3:=TM q b.p9
   have y7:=OS q b.lH
   have z1:=uhS q b.mI
   have y4:=Ss q b.n0
   have M6:=cVt q prices
   have D4:=cad q prices
   have D6:=frC q prices
   by_contra! jR
   exact i7l (z:=q) (Sm q b.lG) (Sx q gate.short41b) (blW q prices) (RL q band.cap) (Ql q b.kU) (Ot q b.n3) (bhF q failB) (aM0 q failB) (avc q failB) (aF7 q band) (uiz q b.r3) (ulq q jt) (am8 q failB) a10 a17 a35 a43 a65 w7 w2 w6 p7 (ugM q jR) j6 y9 y1 p1 y2 L6 p5 j2 L7 p6 y3 y7 z1 y4 M6 D4 D6
theorem mIS {x:ℕ→ℚ} {z back:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (b:apm x z)
 (ri:ufj x) (le:afU x)
 {heavy:ℚ} (w:uiR .f 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23) heavy):aei x z:=by
 obtain⟨joint,cr,xr,sr,band,kO,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:iW:=⟨0,back,0,0,cr,0,0,0,0,0,0,joint,0,0,0,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have ht:(0:ℚ)=0:=rfl
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have L5:=tight rfl
 norm_num at L5
 have fine512:=band.fine512 (by decide)
 have a11:=Lc q gate.crossFour73
 have a13:=amB q gate.crossEven73
 have a19:=Sx q gate.short41b
 have a20:=ajC q gate.wr72
 have a30:=amC q fine512
 have z7:=TZ q b.kJ
 have z4:=TC q b.kM
 have y6:=ueo q b.p11
 have y5:=Sm q b.lG
 have z6:=VJ q b.r0
 have z9:=uiz q b.r3
 have w3:=um4 q jS
 have w5:=unM q mn
 have w4:=ec7 q L5
 have y1:=Tq q (le_refl 0)
 have z3:=ui6 q ht
 have y2:=udy q (le_refl 0)
 have z8:=RL q band.cap
 have y3:=TM q b.p9
 have y7:=OS q b.lH
 have p0:=UK q b.p8
 have z1:=uhS q b.mI
 have y8:=Ql q b.kU
 have y4:=Ss q b.n0
 have z5:=O2 q b.n1
 have z2:=Ot q b.n3
 have h0:=fr5 q (by simpa only [q,y0] using prices)
 have p2:=cNi q (by simpa only [q,y0] using prices)
 have L9:=cNy q (by simpa only [q,y0] using prices)
 have j4:=fsB q (by simpa only [q,y0] using prices)
 have h8:=fsE q (by simpa only [q,y0] using prices)
 have j5:=ejp q (by simpa only [q,y0] using prices)
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k6E (z:=q) (aMV q (by simpa only [q,y0] using prices)) (Np q b.hz) (Ss q b.n0) (cNy q (by simpa only [q,y0] using prices)) (bQe q (by simpa only [q,y0] using prices)) (afG q geo.tr.2) y5 (VB q b.lH) (usA q geo.tr.2) (u2A q geo.tr.1) (aK4 q band) a19 z7 z4 y6 w3 w5 w4 (ugS q jR) y1 z3 y2 y3 (EH q pos) p0 y8 z2 p2 h8 j5
  ·exact k6F (z:=q) (aMV q (by simpa only [q,y0] using prices)) (Ss q b.n0) (bb0 q band) (HA q (le_refl 0)) (QG q band.xx) (bQe q (by simpa only [q,mul_zero,add_zero] using prices)) (aK3 q band) (aK4 q band) (aS5 q band) a19 z7 z4 y6 y5 w3 w5 w4 (ugS q jR) y1 z3 y2 y3 p0 y8 z2 p2 h8 j5
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k6G (z:=q) (a8u q (by simpa only [q,y0] using prices)) (Sm q b.lG) (Np q b.hz) (cNy q (by simpa only [q,y0] using prices)) (adB q gate.short63) z5 j4 (aW0 q band) a20 a30 z7 z4 y6 w3 w5 w4 (uf9 q jR) y1 z3 y2 y3 (EH q pos) p0 y8 y4 h0 j5
  ·exact k6H (z:=q) (a8u q (by simpa only [q,y0] using prices)) (VJ q b.r0) (QY q band.cc) (OS q b.lH) (Np q b.hz) (cNy q (by simpa only [q,y0] using prices)) (adB q gate.short63) z5 j4 (aW0 q band) a20 a30 z7 z4 y6 y5 w3 w5 w4 (uf9 q jR) y1 z3 y2 y3 p0 y8 y4 h0 j5
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k6I (z:=q) (⟨Nb q gate.crossEven73x77,a8u q (by simpa only [q,y0] using prices)⟩) a13 a30 (ahs q jR) z7 z4 y6 w3 w5 w4 y1 z3 y2 y3 (EH q pos) p0 y8 y4 z2 p2 L9
  ·exact k6J (z:=q) (⟨a8u q (by simpa only [q,y0] using prices),ejy q band⟩) (Nb q gate.crossEven73x77) a13 a30 (ahs q jR) z7 z4 y6 y5 z6 w3 w5 w4 y1 z3 y2 y3 y7 y8 y4 z2 p2 L9
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k6K (z:=q) (a8u q (by simpa only [q,y0] using prices)) (aMV q (by simpa only [q,y0] using prices)) (Ss q b.n0) (aeZ q gate.crossPlus73) a19 (Vj q b.p12) y5 (VB q b.lH) (ujf q b.mI) (QG q band.xx) (Np q b.hz) (bQe q (by simpa only [q,y0] using prices)) (acQ q geo.tr.1) j4 (aK3 q band) a20 a30 z7 z4 y6 w3 w5 w4 (ugA q jR) y1 z3 y2 y3 (EH q pos) p0 y8 p2 h8 j5
  ·exact k6L (z:=q) (a8u q (by simpa only [q,y0] using prices)) (VJ q b.r0) (aMV q (by simpa only [q,y0] using prices)) (OS q b.lH) a19 (QY q band.cc) y4 (aS5 q band) (a2x q band) (QG q band.xx) (bQe q (by simpa only [q,mul_zero,add_zero] using prices)) (ad7 q gate.cross22) (NT q gate.nqFour76) (aeZ q gate.crossPlus73) (Np q b.hz) j4 (aK3 q band) a20 a30 z7 z4 y6 y5 w3 w5 w4 (ugA q jR) y1 z3 y2 y3 p0 y8 p2 h8 j5
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k6M (z:=q) (a8u q (by simpa only [q,y0] using prices)) (Sm q b.lG) (aMV q (by simpa only [q,y0] using prices)) (cNi q (by simpa only [q,y0] using prices)) (uqG q geo.tr.1) (Nb q gate.crossEven73x77) (abq q gate.crossRear9) (aar q gate.cross3) z5 j4 (aK3 q band) (Lc q gate.crossFour73) a13 a30 z7 z4 y6 w3 w5 w4 (ugL q jR) y1 z3 y2 y3 (EH q pos) p0 y8 y4 h0 j5
  ·exact k6N (z:=q) (a8u q (by simpa only [q,y0] using prices)) (VJ q b.r0) (aMV q (by simpa only [q,y0] using prices)) (OS q b.lH) (cNi q (by simpa only [q,y0] using prices)) (cs8 q gate.aLp) (aK4 q band) (crO q band) (Nb q gate.crossEven73x77) (abq q gate.crossRear9) (aar q gate.cross3) (QY q band.cc) z5 j4 (f6o q (by simpa only [q,y0] using prices)) (aK3 q band) (Lc q gate.crossFour73) a13 a30 z7 z4 y6 y5 w3 w5 w4 (ugL q jR) y1 z3 y2 y3 p0 y8 y4 h0 j5
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k6O (z:=q) (a8u q (by simpa only [q,y0] using prices)) (Sm q b.lG) (VB q b.lH) (uqG q geo.tr.1) (bER q geo.tr.2) (Nb q gate.crossEven73x77) (aar q gate.cross3) j5 (aK3 q band) a13 a30 z7 z4 y6 w3 w5 w4 (ugK q jR) y1 z3 y2 y3 (EH q pos) p0 y8 y4 z2 p2 L9
  ·exact k6P (z:=q) (⟨⟨z5,⟨payRN1h1024F q (by simpa only [q,y0] using prices),proofY94 q band.xx⟩⟩,crO q band⟩) (a8u q (by simpa only [q,y0] using prices)) (Nb q gate.crossEven73x77) (bb0 q band) (aar q gate.cross3) (QY q band.cc) j5 (aK3 q band) a13 a30 z7 z4 y6 y5 z6 w3 w5 w4 (ugK q jR) y1 z3 y2 y3 y7 y8 y4 z2 p2 L9
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k6Q (z:=q) (a8u q (by simpa only [q,y0] using prices)) (usA q geo.tr.2) (Vj q b.p12) y5 (VB q b.lH) (ujf q b.mI) (Nb q gate.crossEven73x77) (bb0 q band) (acQ q geo.tr.1) a13 a30 z7 z4 y6 w3 w5 w4 (ugJ q jR) y1 z3 y2 y3 (EH q pos) p0 y8 y4 z2 p2 L9
  ·exact k6R (z:=q) (a8u q (by simpa only [q,y0] using prices)) (bQe q (by simpa only [q,y0] using prices)) (aS5 q band) (Nb q gate.crossEven73x77) (aar q gate.cross3) a13 a30 z7 z4 y6 y5 z6 w3 w5 w4 (ugJ q jR) y1 z3 y2 y3 y7 y8 y4 z2 p2 L9
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k6S (z:=q) (aMV q (by simpa only [q,y0] using prices)) (Ot q b.n3) (aeZ q gate.crossPlus73) a19 (Vj q b.p12) y5 (VB q b.lH) (ujf q b.mI) (Np q b.hz) (acQ q geo.tr.1) (a2x q band) (bQe q (by simpa only [q,y0] using prices)) (HA q le_rfl) (aW0 q band) a20 a30 z7 z4 y6 w3 w5 w4 (ugC q jR) y1 z3 y2 y3 (EH q pos) p0 y8 y4 p2 j5
  ·exact k6T (z:=q) (Sx q gate.short41b) (aMV q (by simpa only [q,y0] using prices)) (Ot q b.n3) (adB q gate.short63) (QY q band.cc) (QG q band.xx) (if3 q (by simpa only [q,y0] using prices)) (a2x q band) (cOH q band) (HA q le_rfl) (bQe q (by simpa only [q,y0] using prices)) (aW0 q band) a20 a30 z7 z4 y6 y5 w3 w5 w4 (ugC q jR) y1 z3 y2 y3 p0 y8 y4 p2 j5
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k6U (z:=q) (Nb q gate.crossEven73x77) (a8u q (by simpa only [q,y0] using prices)) (aMV q (by simpa only [q,y0] using prices)) (O2 q b.n1) (Ot q b.n3) a13 a30 y6 y5 z6 w3 w5 w4 (ugE q jR) y1 z3 y2 y3 (EH q pos) y7 y4 p2 L9 j4 h8
  ·exact k6V (z:=q) (Nb q gate.crossEven73x77) (a8u q (by simpa only [q,y0] using prices)) (aMV q (by simpa only [q,y0] using prices)) (O2 q b.n1) a13 a30 y6 z6 z9 w3 w5 w4 (ugE q jR) y1 z3 y2 z8 y3 y7 z1 y4 z2 L9 j4 h8
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact lDp (z:=q) (aMV q (by simpa only [q,y0] using prices)) (Np q b.hz) (O2 q b.n1) (cNy q (by simpa only [q,y0] using prices)) a19 a30 y6 y5 z6 w3 w5 w4 (ugB q jR) y1 y2 y3 (EH q pos) y7 y4 z2 h0 p2 j4
  ·exact lDq (z:=q) (aMV q (by simpa only [q,y0] using prices)) (Np q b.hz) (O2 q b.n1) (cNy q (by simpa only [q,y0] using prices)) a19 a30 y6 y5 z6 z9 w3 w5 w4 (ugB q jR) y1 y2 y3 y7 z1 y4 z2 h0 p2 j4
 ·by_contra! jR
  have h4:=le_trans (add_le_add (le_refl _) (le_trans (le_max_right (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  have J3:=le_trans (add_le_add (le_refl _) (le_max_right _ _)) jR
  have p3:=le_trans (add_le_add (le_refl _) (le_trans (le_max_left (x 6) (x 23)) (le_max_right (0:ℚ) _))) (le_trans (add_le_add (le_refl _) (le_max_left _ _)) jR)
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k6W (z:=q) (a8u q (by simpa only [q,y0] using prices)) (aMV q (by simpa only [q,y0] using prices)) (Np q b.hz) (cNi q (by simpa only [q,y0] using prices)) (adB q gate.short63) (amy q h4) (amz q J3) (dFe q (by simpa only [q,mul_zero,add_zero] using prices)) (usA q geo.tr.2) (Vj q b.p12) (ujf q b.mI) (VB q b.lH) y5 (acQ q geo.tr.1) (amY q b.n3 h4) a30 j5 (f5n q (by simpa only [q,y0] using spprices)) a20 z7 z4 y6 w3 w5 w4 (ajp q b.n3 p3) y1 z3 y2 y3 (EH q pos) p0 y8 y4 z5 h0
  ·exact k6X (z:=q) (aMV q (by simpa only [q,y0] using prices)) (adB q gate.short63) (amy q h4) (amz q J3) (HA q le_rfl) (f6o q (by simpa only [q,y0] using prices)) (dFe q (by simpa only [q,y0] using prices)) (aW0 q band) (amY q b.n3 h4) a30 j5 (f5n q (by simpa only [q,y0] using spprices)) a20 z7 z4 y6 y5 w3 w5 w4 (ajp q b.n3 p3) y1 z3 y2 y3 p0 y8 y4 z5 h0
 ·by_contra! jR
  obtain⟨badL,badR,badN⟩:=jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact k6Y (z:=q) (Nb q gate.crossEven73x77) (a8u q (by simpa only [q,y0] using prices)) (aMV q (by simpa only [q,y0] using prices)) (UK q b.p8) (O2 q b.n1) (Ot q b.n3) a13 a30 y6 y5 z6 w3 w5 w4 (ugj q badL) y1 z3 y2 z8 y3 (EH q pos) y7 y4 h0 L9 j5
  ·exact k6Z (z:=q) (Nb q gate.crossEven73x77) (a8u q (by simpa only [q,y0] using prices)) (aMV q (by simpa only [q,y0] using prices)) (O2 q b.n1) a13 a30 y6 z6 z9 w3 w5 w4 (ugj q badL) y1 z3 y2 y3 y7 z1 y8 y4 z2 h0 L9 j5
theorem l3M {x:ℕ→ℚ} {z ee db dt du ix sl back lI:ℚ} (geo:Geo74 x) (gate:Xu x z)
 (fit:aei x z) (mv:al5 x z ee db dt du ix sl back) (bound:du<=db) (boost0:0<=lI) (boostT:lI<=50*dt)
 (ri:ufj x) (le:afU x)
 {heavy:ℚ} (w:uiR .f 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) lI (x 23) heavy):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back lI:=by
 have b:=mv.core.uii
 have r:=mv.ao1
 obtain⟨joint,cr,xr,sr,band,kO,pay78,tight,_,⟨prices,rich80⟩,spprices⟩:=w
 let q:iW:=⟨0,back,lI,0,cr,db,dt,du,0,ix,0,joint,0,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
 have mn:=band.mn
 norm_num at mn
 have jS:=band.cutAll73 (by decide)
 norm_num at jS
 have L5:=tight rfl
 norm_num at L5
 have fine512:=band.fine512 (by decide)
 have J2:x 8-z-(2*dt+du)<=x 8-z:=sub_le_self _ (add_nonneg (mul_nonneg (by norm_num) mv.tn) mv.un)
 have a10:=aba q gate.crossFour68
 have a19:=Sx q gate.short41b
 have a30:=amC q fine512
 have M2:=urv q r.r2
 have z7:=TZ q b.kJ
 have S4:=ue8 q r.r3
 have z4:=TC q b.kM
 have w1:=Vj q b.p12
 have w7:=ud8 q r.r0
 have H3:=uen q r.r4
 have y6:=ueo q b.p11
 have y5:=Sm q b.lG
 have w2:=ueE q r.r6
 have w3:=um4 q jS
 have w5:=unM q mn
 have w4:=ec7 q L5
 have y1:=Tq q r.dn
 have S8:=ujr q J2
 have j9:=HA q r.tn
 have p1:=ugu q r.ht
 have y2:=udy q r.un
 have p5:=ufd q r.ha
 have z8:=RL q band.cap
 have p6:=ufe q r.sn
 have y3:=TM q b.p9
 have y7:=OS q b.lH
 have S0:=VB q b.lH
 have p0:=UK q b.p8
 have G1:=ujf q b.mI
 have y8:=Ql q b.kU
 have j3:=ug5 q rfl
 have y4:=Ss q b.n0
 have z5:=O2 q b.n1
 have z2:=Ot q b.n3
 have h0:=fr5 q prices
 have p2:=cNi q prices
 have D5:=hMs q prices
 have S2:=fss q prices
 have j4:=fsB q prices
 have h8:=fsE q prices
 have C9:=uml q geo.tr.1
 constructor
 ·by_contra! jR
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact i7m (z:=q) (⟨⟨a8P q gate.aq6,fIV q gate.aM3⟩,⟨cs9 q gate.bsj,proofY197 q (by dsimp only[q];linarith only[jR,mv.dn])⟩⟩) (ana q mv.dn mv.tn (w0 mv.dn jR)) (aMV q prices) (fDQ q spprices) (ujr q J2) (HA q r.tn) (ug5 q rfl) (O2 q b.n1) (aZP q mv.dn mv.tn (w0 mv.dn jR)) (uz4 q r.r5) w1 y5 S0 p0 G1 (Np q b.hz) h0 p2 (ejp q prices) C9 (a2x q band) (aW0 q band) a10 a19 a30 z7 S4 H3 w3 w5 w4 (ahl q mv.dn mv.tn (w0 mv.dn jR)) p1 y2 p5 p6 y3 (EH q pos) y8 y4 z2 j4 h8
  ·exact i7n (z:=q) (⟨⟨S8,j3⟩,⟨a8P q gate.aq6,proofY441 q jR⟩⟩) (ana q mv.dn mv.tn (w0 mv.dn jR)) (bd4 q (by dsimp only[q];linarith only[jR,mv.dn])) (aMV q prices) (Np q b.hz) (cs9 q gate.bsj) (crO q band) (Lc q gate.crossFour73) (QY q band.cc) j9 z5 (dFe q prices) (fDQ q spprices) (bQe q prices) (aW0 q band) a10 a19 a30 z7 S4 w7 H3 w2 w3 w5 w4 (ahl q mv.dn mv.tn (w0 mv.dn jR)) p1 y2 p5 p6 y3 y7 y8 y4 z2 j4 h8
 ·by_contra! jR
  exact i7o (z:=q) (unM q mn) (aMV q prices) (ujr q J2) (ug5 q rfl) (O2 q b.n1) a19 a30 z7 z4 y6 y5 w3 w4 (ugb q jR) y1 j9 y2 z8 y3 p0 y8 z2 j4 h8
 ·intro hd ht hu hi
  by_contra bad0
  obtain⟨h1,h2⟩:=not_or.mp bad0
  have jR:=And.intro (lt_of_not_ge h1) ((not_and_or.mp h2).imp (fun h=>lt_of_not_ge h) (fun h=>(not_and_or.mp h).imp (fun y=>lt_of_not_ge y) (fun y=>lt_of_not_ge y)))
  rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
  ·exact i7p (z:=q) (a8u q prices) (cqZ q prices) (aMV q prices) (RL q band.cap) (Np q b.hz) (cUy q prices) a30 M2 z7 z4 w1 y6 y5 w3 w5 w4 y1 S8 j9 y2 y3 (EH q pos) S0 p0 G1 y8 j3 y4 z5 z2 h0 p2 D5 S2 j4 h8 C9 (uhm q b.n0 ⟨ht,jR⟩)
  ·exact i7q (z:=q) (a8u q prices) (cqZ q prices) (aMV q prices) (RL q band.cap) (Np q b.hz) (ejp q prices) (cUy q prices) (QG q band.xx) (ezK q prices) (ezL q prices) a30 z7 z4 y6 y5 w3 w5 w4 y1 S8 j9 y2 y3 p0 y8 j3 y4 z5 z2 h0 p2 D5 S2 j4 h8 (uhm q b.n0 ⟨ht,jR⟩)
 ·intro j l g jn jt jo ln lm gn gm failB
  constructor
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have L5:=tight rfl
   norm_num at L5
   have a17:=aek q failB
   have z7:=TZ q b.kJ
   have S4:=ue8 q r.r3
   have w7:=ud8 q r.r0
   have H3:=uen q r.r4
   have w2:=ueE q r.r6
   have w3:=um4 q jS
   have w5:=unM q mn
   have w4:=ec7 q L5
   have j6:=uft q boost0
   have y1:=Tq q r.dn
   have J9:=uiY q bound
   have L6:=uiE q gn
   have p5:=ufd q r.ha
   have j2:=ug3 q jn
   have L7:=uge q lm
   have p6:=ufe q r.sn
   have y3:=TM q b.p9
   have y7:=OS q b.lH
   have y8:=Ql q b.kU
   have y4:=Ss q b.n0
   have z5:=O2 q b.n1
   have h0:=fr5 q prices
   have D5:=hMs q prices
   have S2:=fss q prices
   have j4:=fsB q prices
   by_contra! jR
   obtain⟨bad0,bad1,bad2,bad3,bad4,bad5,bad6,bad7,bad8,bad9,bad10,badA,badB,badC,badD,badE,badF,badG,badH,badI,bad11⟩:=jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact i7r (z:=q) (cqZ q prices) (aMV q prices) (avc q failB) (urv q r.r2) (uz4 q r.r5) (Vj q b.p12) (Sm q b.lG) (VB q b.lH) (UK q b.p8) (ujf q b.mI) (anK q failB) (acQ q geo.tr.1) (HA q r.tn) (af5 q failB) (cUy q prices) (TC q b.kM) (Ot q b.n3) (ain q bad6) (aiI q bad7) (umJ q ln) (uid q gm) (ezK q prices) (ezL q prices) (amC q fine512) (aiR q bad3) (QG q band.xx) (f5V q prices) (aS5 q band) (anP q bad4) a17 z7 S4 H3 w3 w5 w4 j6 y1 J9 L6 p5 j2 L7 p6 y3 (EH q pos) y8 y4 z5 h0 D5 S2 j4
   ·exact i7s (z:=q) (cqZ q prices) (uz4 q r.r5) (aMV q prices) (QY q band.cc) (VB q b.lH) (ujf q b.mI) (avc q failB) (uqG q geo.tr.1) (crO q band) (ap8 q bad8) (dFe q prices) (az5 q failB) (a2a q failB) (aMZ q failB) (HA q r.tn) (af5 q failB) (cUy q prices) (TC q b.kM) (Ot q b.n3) (ain q bad6) (aiI q bad7) (umJ q ln) (uid q gm) (ezK q prices) (ezL q prices) (amC q fine512) (UK q b.p8) (aiR q bad3) (QG q band.xx) (f5V q prices) (aS5 q band) (anP q bad4) a17 z7 S4 w7 H3 w2 w3 w5 w4 j6 y1 J9 L6 p5 j2 L7 p6 y3 y7 y8 y4 z5 h0 D5 S2 j4
  ·let q:iW:=⟨0,back,lI,0,cr,db,dt,du,g,ix,j,joint,l,0,sl,sr,0,(x 1),(x 10),(x 11),(x 12),(x 13),(x 14),(x 15),(x 16),(x 17),(x 18),(x 19),(x 8-z),(x 23),z,(x 4),(x 5),(x 6),(x 8),(x 9),xr⟩
   have mn:=band.mn
   norm_num at mn
   have jS:=band.cutAll73 (by decide)
   norm_num at jS
   have L5:=tight rfl
   norm_num at L5
   have a10:=aba q gate.crossFour68
   have z7:=TZ q b.kJ
   have z4:=TC q b.kM
   have w7:=ud8 q r.r0
   have y6:=ueo q b.p11
   have y5:=Sm q b.lG
   have w2:=ueE q r.r6
   have w3:=um4 q jS
   have w5:=unM q mn
   have w4:=ec7 q L5
   have y1:=Tq q r.dn
   have p1:=ugu q r.ht
   have y2:=udy q r.un
   have j2:=ug3 q jn
   have y3:=TM q b.p9
   have y7:=OS q b.lH
   have p0:=UK q b.p8
   have y8:=Ql q b.kU
   have y4:=Ss q b.n0
   have z2:=Ot q b.n3
   have p2:=cNi q prices
   have S2:=fss q prices
   have h8:=fsE q prices
   have j5:=ejp q prices
   by_contra! jR
   rcases le_or_gt 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) with pos|neg
   ·exact i7t (z:=q) (cqZ q prices) (uen q r.r4) (ueE q r.r6) (Sx q gate.short41b) (aMV q prices) (ujr q J2) (HA q r.tn) (amC q fine512) (OS q b.lH) (ug5 q rfl) (aK3 q band) (aK4 q band) (uz4 q r.r5) (Vj q b.p12) y5 (ufd q r.ha) (ufe q r.sn) (VB q b.lH) (ujf q b.mI) (QG q band.xx) (bQe q prices) (acQ q geo.tr.1) a10 z7 z4 w7 y6 w3 w5 w4 (ugM q jR) y1 p1 y2 j2 y3 (EH q pos) p0 y8 y4 z2 p2 S2 h8 j5
   ·exact i7u (z:=q) (cqZ q prices) (Sx q gate.short41b) (aMV q prices) (ujr q J2) (HA q r.tn) (amC q fine512) (ug5 q rfl) (cUy q prices) (is4 q prices) (NT q gate.nqFour76) a10 z7 z4 w7 y5 w2 w3 w5 w4 (ugM q jR) y1 p1 y2 j2 y3 y7 p0 y8 y4 z2 p2 S2 h8 j5
end ProximityPrize.SubmissionBinaryLower.ucl
