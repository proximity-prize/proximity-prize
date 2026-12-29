import ProximityPrize.SubmissionBinaryLower.P6Global74
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
import ProximityPrize.SubmissionBinaryLower.P8Pay74x1
import ProximityPrize.SubmissionBinaryLower.F3Contact73
import ProximityPrize.SubmissionBinaryLower.TSpill73
import ProximityPrize.SubmissionBinaryLower.ThinSite69
import ProximityPrize.SubmissionBinaryLower.ZhPayFst73
import ProximityPrize.SubmissionBinaryLower.NoSmall73
import ProximityPrize.SubmissionBinaryLower.ZhPaySd73
import ProximityPrize.SubmissionBinaryLower.HPayNon73
import ProximityPrize.SubmissionBinaryLower.OuterH73
import ProximityPrize.SubmissionBinaryLower.HPayNo73
import ProximityPrize.SubmissionBinaryLower.TJoinBase72
import ProximityPrize.SubmissionBinaryLower.FlatSum72
import ProximityPrize.SubmissionBinaryLower.Bill77Join
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
variable {x:ℕ->ℚ} {z:ℚ} {i b v k r e w g a z0 c d:ℤ}
theorem Account.pe8Integral77 (ac:Account x z i b v k r e w g a z0 c)
 {cr mk pu ou ch j8:ℤ} (dn:d<=0) (fcr:(cr:ℚ)<=x 20) (mc:0<=mk)
 (mix:(cr:ℚ)<=j8) (jy:(j8:ℚ)<=yDegree x) (fch:(ch:ℚ)<=x 9) (fj:(96:ℚ)*j8<=2097152+33*yDegree x+8*((x 18-x 19)/2))
 (lead:(4:ℚ)*mk+2*pu<=x 8-z) (bd:(mk:ℚ)+2*pu+3*ou<=e8JointBudget x)
 (fm:(mk:ℚ)<=x 22) (fp:(pu:ℚ)<=x 24) (fo:(ou:ℚ)<=x 25)
 (hq0:0<=(127)*i+(-22)*b+(-142)*v+(63)*k+(32)*(2*r+e)+(-21)*e+(-45)*(g-w)+(-13)*g+(8)*(a-z0)+(13)*d+(13)*c+(23)*j8+(1)*cr+(7)*mk+(13)*pu+(2)*ch)
 (hq1:0<=(127)*i+(-18)*b+(-132)*v+(61)*k+(31)*(2*r+e)+(-26)*e+(-44)*(g-w)+(-12)*g+(5)*(a-z0)+(12)*d+(14)*c+(22)*j8+(13)*cr+(7)*mk+(6)*pu+(6)*ou+(1)*ch)
 (hq2:0<=(2405928125)*i+(-153185516)*b+(-2199133944)*v+(1130744506)*k+(596444673)*(2*r+e)+(-163895825)*e+(-843997431)*(g-w)+(-221549490)*g+(85480000)*(a-z0)+(221549490)*d+(264120438)*c+(373373934)*cr+(153185516)*mk+(199762774)*pu+(187600720)*ou+(29009481)*ch)
 : E8Integral77 x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have q0:=Int.cast_le (R:=ℚ).mpr hq0
 have q1:=Int.cast_le (R:=ℚ).mpr hq1
 have q2:=Int.cast_le (R:=ℚ).mpr hq2
 have hd:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at q0 q1 q2 hd
 have mn:(0:ℚ)<=(mk:ℚ):=by exact_mod_cast mc
 refine ⟨cr,mk,pu,ou,j8,mn,fcr,mix,jy,fj,lead,bd,fm,fp,fo,?_,?_,?_⟩
 ·linear_combination q0+127*ii-22*ib-142*iv+63/2*ik+32*ir-21*ie +
   45*iw-58*ig+8*ia-8*iz+13*hd+13/4*ic+2*fch
 ·linear_combination q1+127*ii-18*ib-132*iv+61/2*ik+31*ir-26*ie +
   44*iw-56*ig+5*ia-5*iz+12*hd+14/4*ic+fch
 ·linear_combination q2+2405928125*ii-153185516*ib-2199133944*iv +
   1130744506/2*ik+596444673*ir-163895825*ie+843997431*iw -
   1065546921*ig+85480000*ia-85480000*iz+221549490*hd +
   264120438/4*ic+29009481*fch
end ProximityPrize.SubmissionBinaryLower.T60
namespace ProximityPrize.SubmissionBinaryLower.ucl.Bill77
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Scalar77 BetaKernel.Table ube T60
structure EighthUnpaid (x : Point) : Prop where
 prices:E8Prices x
 extra:E8Extra77 x
 thin:0<=x.x20/\x.x20<=286500
 gate:0<=x.degreeGate/\x.degreeGate<=427000
 weight:x.degreeGate<=x.x1
structure Unpaid (x : Point) : Prop where
 pay_41:100000000*x.x1+(255700725*x.x4+(127841514*x.x5+((-121042665)*x.x6+819*x.x7)))<=31731199638881
 pay_63:100000000*x.x1+(253282445*x.x4+(126631962*x.x5+((-118654826)*x.x6+858*x.x7)))<=31768833630448
 pay_CrossEighth64_1:100000000*x.x1+(237497728*x.x4+(118731276*x.x5+((-106700468)*x.x6+((-7312345)*x.z+((-149928)*x.x7)))))<=29650851035673
 pay_CrossEven73:100000000*x.x1+(215209610*x.x4+(107586953*x.x5+((-108253746)*x.x6+((-12429906)*x.z+6619*x.x7))))<=27981487895810
 pay_CrossFour73:100000000*x.x1+(228473269*x.x4+(114222381*x.x5+((-110065081)*x.x6+((-9932674)*x.z+9621*x.x7))))<=28593096706359
 pay_CrossPlan432:100000000*x.x1+(224469470*x.x4+(112221967*x.x5+((-110192577)*x.x6+((-10968671)*x.z+6724*x.x7))))<=28333181477026
 pay_CrossPlus73:100000000*x.x1+(231445844*x.x4+(115710013*x.x5+((-109300709)*x.x6+((-9001939)*x.z+11101*x.x7))))<=28884973485887
 pay_MuTail72:100000000*x.x1+(230568392*x.x4+(115272263*x.x5+((-110495313)*x.x6+((-9620797)*x.z+227*x.x7))))<=28689249790156
 pay_MuTail72_1:100000000*x.x1+(225457845*x.x4+(112717040*x.x5+((-106904585)*x.x6+((-9587880)*x.z+245*x.x7))))<=28743400352673
 pay_NewTail711_3:100000000*x.x1+(239264474*x.x4+(119617315*x.x5+((-109502119)*x.x6+((-7578458)*x.z+3349991*x.x7))))<=29445201807896
 pay_P6Cross74x2:100000000*x.x1+(231626653*x.x4+(115798851*x.x5+((-110058909)*x.x6+((-9166354)*x.z+1937463*x.x7))))<=28830782222384
 pay_TailFinish65:100000000*x.x1+(253722706*x.x4+(126847765*x.x5+((-100902295)*x.x6+((-4780657)*x.z+8615041*x.x7))))<=31348008787848
 pay_TwinPayment64:100000000*x.x1+(248561660*x.x4+(124267880*x.x5+((-102907819)*x.x6+((-5445134)*x.z+7089769*x.x7))))<=30788038233721
 pay_clip_uAQF_0_1:100000000*x.x1+(235875336*x.x4+(117925567*x.x5+((-109033178)*x.x6+((-8039611)*x.z+2941105*x.x7))))<=29258495920543
 pay_global_0_1:100000000*x.x1+(236514613*x.x4+(118245558*x.x5+((-120783535)*x.x6+((-8604190)*x.z+(901*x.x7+(14959478*x.x20+13577263*x.degreeGate))))))<=29306863272647
 pay_CrossFour68:100000000*x.x1+(230397910*x.x4+(115185023*x.x5+((-110870855)*x.x6+((-9709207)*x.z+9754*x.x7))))<=28665707887747
 pay_CrossPlan435:100000000*x.x1+(227636240*x.x4+(113804170*x.x5+((-111324451)*x.x6+((-10541928)*x.z+7848*x.x7))))<=28459469616374
 sharp1d6dfb8eb9:newsharp_1d6dfb8eb9 x
 sharp6d7d2435cf:newsharp_6d7d2435cf x
 eighth:EighthUnpaid x
structure EighthRows (x : Point) : Prop where
 pay_NewTail711_1:100000000*x.x1+(245860325*x.x4+(122916697*x.x5+((-108641381)*x.x6+((-6319769)*x.z+5052038*x.x7))))<=30110893330526
 pay_NewTail711_2:100000000*x.x1+(274742357*x.x4+(137363617*x.x5+(56619*x.x6+((-1333393)*x.z+46344011*x.x7))))<=43405214459397
 pay_P6Cross74x7:100000000*x.x1+(232465859*x.x4+(116219189*x.x5+((-110420642)*x.x6+((-9098323)*x.z+1942065*x.x7))))<=28853892605047
 pay_qt_q1:(((-741)*x.x4+((-741)*x.x5+(327*x.x6+((-826)*x.z+((-31)*x.x7)))) < -323055664)\/((-1)*x.x1+((-1482)*x.x4+((-1482)*x.x5+(654*x.x6+((-1651)*x.z+((-62)*x.x7))))) < -646111329)\/(100000000*x.x1+(237373785*x.x4+(118670360*x.x5+((-106573115)*x.x6+((-7308465)*x.z+((-102133)*x.x7+17963496*x.x20)))))<=29662870451711))
 pay_tier_0_120_165_2:(((-114)*x.x20+((-114)*x.x22+((-5)*x.degreeGate)) < -7000000)\/((-378)*x.x4+((-378)*x.x5+(1618*x.x6+((-378)*x.x7+(3648*x.x20+(3648*x.x22+160*x.degreeGate))))) < -63989653)\/((-1)*x.x1+((-756)*x.x4+((-756)*x.x5+(3236*x.x6+((-756)*x.x7+(7296*x.x20+(7296*x.x22+320*x.degreeGate)))))) < -127979307)\/(100000000*x.x1+(256152468*x.x4+(128067527*x.x5+((-120158531)*x.x6+((-167)*x.x7+(25775014*x.x20+(18180457*x.x22+(33258482*x.x24+6077794*x.degreeGate)))))))<=31818116767707))
 pay_tier_0_165_1040_2:(((-114)*x.x20+((-114)*x.x22+((-5)*x.degreeGate)) < -7578125)\/((-378)*x.x4+((-378)*x.x5+(1618*x.x6+((-378)*x.x7+(3648*x.x20+(3648*x.x22+160*x.degreeGate))))) < -63989653)\/((-1)*x.x1+((-756)*x.x4+((-756)*x.x5+(3236*x.x6+((-756)*x.x7+(7296*x.x20+(7296*x.x22+320*x.degreeGate)))))) < -127979307)\/(100000000*x.x1+(256152710*x.x4+(128067644*x.x5+((-120158817)*x.x6+((-175)*x.x7+(25760264*x.x20+(18176279*x.x22+(33258594*x.x24+6074200*x.degreeGate)))))))<=31821561156871))
 pay_tier_0_55_80_2:(((-114)*x.x20+((-114)*x.x22+((-5)*x.degreeGate)) < -6296875)\/((-378)*x.x4+((-378)*x.x5+(1618*x.x6+((-378)*x.x7+(3648*x.x20+(3648*x.x22+160*x.degreeGate))))) < -63989653)\/((-1)*x.x1+((-756)*x.x4+((-756)*x.x5+(3236*x.x6+((-756)*x.x7+(7296*x.x20+(7296*x.x22+320*x.degreeGate)))))) < -127979307)\/(100000000*x.x1+(256152173*x.x4+(128067384*x.x5+((-120158183)*x.x6+((-158)*x.x7+(25792950*x.x20+(18185537*x.x22+(33258346*x.x24+6082165*x.degreeGate)))))))<=31813928396919))
 pay_tier_0_80_120_6:(((-453)*x.x20+((-187)*x.degreeGate) < -37400000)\/((-832)*x.x4+((-832)*x.x5+(10*x.x6+((-970)*x.z+((-832)*x.x7+(906*x.x20+374*x.degreeGate))))) < -406120793)\/((-1)*x.x1+((-832)*x.x4+((-832)*x.x5+(10*x.x6+((-969)*x.z+((-832)*x.x7+(906*x.x20+374*x.degreeGate)))))) < -406120794)\/(100000000*x.x1+(232649990*x.x4+(116288390*x.x5+((-109662851)*x.x6+((-8885824)*x.z+(37*x.x7+(15324912*x.x20+18515492*x.degreeGate))))))<=28966900772121))
variable {x : Point}
theorem Unpaid.uAE3_0Unpaid (u:Unpaid x):Scalar77.uAE3_0Unpaid x:=
 ⟨⟨u.pay_CrossEven73,u.pay_CrossPlus73⟩,⟨u.pay_MuTail72_1,u.pay_63⟩⟩
theorem Unpaid.uAE3_1Unpaid (u:Unpaid x):Scalar77.uAE3_1Unpaid x:=
 ⟨⟨u.pay_CrossEven73,u.pay_CrossPlus73⟩,⟨u.pay_MuTail72_1,u.pay_63⟩⟩
theorem Unpaid.e8lo63_0_0Unpaid (u:Unpaid x):Scalar77.e8lo63_0_0Unpaid x:=
 ⟨u.pay_P6Cross74x2,u.pay_41⟩
theorem Unpaid.e8lo63_0_1Unpaid (u:Unpaid x) (e:EighthRows x):Scalar77.e8lo63_0_1Unpaid x:=
 ⟨⟨⟨u.pay_CrossEven73,⟨e.pay_NewTail711_1,e.pay_NewTail711_2⟩⟩,⟨u.pay_P6Cross74x2,⟨u.pay_TailFinish65,u.pay_TwinPayment64⟩⟩⟩,⟨⟨u.pay_global_0_1,⟨e.pay_tier_0_55_80_2,e.pay_tier_0_120_165_2⟩⟩,⟨e.pay_tier_0_165_1040_2,⟨e.pay_tier_0_80_120_6,e.pay_qt_q1⟩⟩⟩⟩
theorem Unpaid.e8lo63_0_2Unpaid (u:Unpaid x) (e:EighthRows x):Scalar77.e8lo63_0_2Unpaid x:=
 ⟨u.pay_MuTail72,⟨e.pay_P6Cross74x7,u.pay_global_0_1⟩⟩
theorem Unpaid.e8lo63_1_0Unpaid (u:Unpaid x):Scalar77.e8lo63_1_0Unpaid x:=
 ⟨u.pay_P6Cross74x2,u.pay_41⟩
theorem Unpaid.e8lo63_1_1Unpaid (u:Unpaid x) (e:EighthRows x):Scalar77.e8lo63_1_1Unpaid x:=
 ⟨⟨u.pay_CrossEven73,⟨e.pay_NewTail711_1,u.pay_P6Cross74x2⟩⟩,⟨⟨u.pay_TwinPayment64,u.pay_global_0_1⟩,⟨e.pay_tier_0_55_80_2,e.pay_qt_q1⟩⟩⟩
theorem Unpaid.e8lo63_1_2Unpaid (u:Unpaid x) (e:EighthRows x):Scalar77.e8lo63_1_2Unpaid x:=
 ⟨⟨u.pay_CrossFour73,u.pay_MuTail72⟩,⟨e.pay_P6Cross74x7,u.pay_global_0_1⟩⟩
theorem Unpaid.uAE4_0Unpaid (u:Unpaid x):Scalar77.uAE4_0Unpaid x:=
 ⟨u.pay_CrossEven73,⟨u.pay_CrossPlan432,u.pay_global_0_1⟩⟩
theorem Unpaid.uACp_1Unpaid (u:Unpaid x):Scalar77.uACp_1Unpaid x:=
 ⟨u.pay_P6Cross74x2,u.pay_41⟩
theorem Unpaid.uAQK_1Unpaid (u:Unpaid x):Scalar77.uAQK_1Unpaid x:=
 ⟨u.pay_41,u.pay_63⟩
theorem Unpaid.hPayYes73_1Unpaid (u:Unpaid x):Scalar77.hPayYes73_1Unpaid x:=
 u.pay_41
theorem Unpaid.uAQG_0Unpaid (u:Unpaid x):Scalar77.uAQG_0Unpaid x:=
 ⟨u.pay_CrossEighth64_1,⟨u.pay_63,u.pay_clip_uAQF_0_1⟩⟩
theorem Unpaid.uAQG_1Unpaid (u:Unpaid x):Scalar77.uAQG_1Unpaid x:=
 ⟨u.pay_MuTail72_1,u.pay_63⟩
theorem Unpaid.uACp_0Unpaid (u:Unpaid x):Scalar77.uACp_0Unpaid x:=
 u.pay_41
theorem Unpaid.uAQK_0_h64Unpaid (u:Unpaid x):Scalar77.uAQK_0_h64Unpaid x:=
 u.pay_41
theorem Unpaid.uAQK_0_h128Unpaid (u:Unpaid x):Scalar77.uAQK_0_h128Unpaid x:=
 ⟨u.pay_CrossPlus73,⟨u.pay_41,u.pay_global_0_1⟩⟩
theorem Unpaid.uAQK_0_h256Unpaid (u:Unpaid x):Scalar77.uAQK_0_h256Unpaid x:=
 ⟨u.pay_P6Cross74x2,u.pay_41⟩
theorem Unpaid.uAQK_0_h512Unpaid (u:Unpaid x):Scalar77.uAQK_0_h512Unpaid x:=
 u.pay_41
theorem Unpaid.hPayYes73_0Unpaid (u:Unpaid x):Scalar77.hPayYes73_0Unpaid x:=
 u.pay_41
theorem Unpaid.uAQF_0BasePrices (u:Unpaid x):Scalar77.uAQF_0BasePrices x:=
 ⟨u.pay_NewTail711_3,u.pay_63⟩
theorem Unpaid.uAQF_1BasePrices (u:Unpaid x):Scalar77.uAQF_1BasePrices x:=
 ⟨u.pay_NewTail711_3,u.pay_63⟩
theorem Unpaid.u3lo63_0BasePrices (u:Unpaid x):Scalar77.u3lo63_0BasePrices x:=
 ⟨u.pay_63,⟨u.pay_clip_uAQF_0_1,u.pay_global_0_1⟩⟩
theorem Unpaid.u3lo63_1BasePrices (u:Unpaid x):Scalar77.u3lo63_1BasePrices x:=
 ⟨u.pay_63,⟨u.pay_clip_uAQF_0_1,u.pay_global_0_1⟩⟩
end ProximityPrize.SubmissionBinaryLower.ucl.Bill77
namespace ProximityPrize.SubmissionBinaryLower.ucl.Bill77
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Scalar77 BetaKernel.Table ube T60
structure Common (x : Point) : Prop where
 r0:(-1)*x.x4<=0
 r1:(-1)*x.x5<=0
 r2:(-1)*x.x6<=0
 r3:(-1)*x.x1+(x.x9)<=-2
 r4:(-2)*x.x1+(x.x10+(x.x12))<=-5
 r5:x.x13+((-1)*x.x15+((-2)*x.x16))<=0
 r6:(-1)*x.x18+(x.x19)<=0
 r7:(-1)*x.x11+(2*x.x14+(2*x.x15+(2*x.x16+(x.x17+((-1)*x.x18)))))<=0
 r8:(-1)*x.x15+2*x.x18<=-1
 r9:(-6)*x.x4+((-4)*x.x5+(8*x.x6+((-2)*x.x10+((-2)*x.x14+(x.x18+((-1)*x.x19))))))<=-1048576
 r10:(-17)*x.x1+((-7)*x.x8+(8*x.x11+((-4)*x.x12+((-16)*x.x16+16*x.x17))))<=-52
 r11:(-39)*x.x1+(2*x.x8+(8*x.x10+(14*x.x11+((-14)*x.x13+(4*x.x14+(7*x.x17+7*x.x18))))))<=-108
 r17:(-1)*x.x1+(x.x8)<=0
 r18:(-1)*x.x8+((-1)*x.x9+(x.x15+2*x.x17))<=-1
 r19:(-9)*x.x1+(x.x8+(4*x.x10+(4*x.x14+(x.x15+((-2)*x.x18)))))<=-24
 r21:(-3)*x.x1+(2*x.x11+((-1)*x.x12+((-2)*x.x13+(x.x17+(x.x18)))))<=-9
 r46:(-1)*x.x12<=0
 r54:(-1)*x.x1+(x.z)<=0
 r103:(-22)*x.x1+((-3)*x.x8+(16*x.x11+((-15)*x.x12+((-13)*x.x13+((-6)*x.x16+(9*x.x17+3*x.x18))))))<=-70
 r113:x.x11+((-2)*x.x14+((-2)*x.x15+((-2)*x.x16+((-1)*x.x17+(x.x18)))))<=0
 r115:x.x11+((-2)*x.x13+((-2)*x.x14+(2*x.x16+((-1)*x.x17+(x.x18)))))<=0
 r123:(-1)*x.x11+(2*x.x13+(2*x.x14+((-2)*x.x16+(x.x17+((-1)*x.x18)))))<=0
 r146:(-1)*x.x13+(x.x15+2*x.x16)<=0
variable {x : Point} {q : ℕ → ℚ} {z : ℚ}
theorem Coordinates.cor77 (c:Coordinates x q z) (cor:url q):Cor77 x:=by
 unfold url qDegree uDegree yDegree at cor
 unfold Cor77
 apply (Int.cast_le (R:=ℚ)).mp
 push_cast
 rw [c.c4,c.c5,c.c6,c.c10,c.c14,c.c15,c.c17,c.c18,c.c19]
 linear_combination 2*cor
/-- The accounting rows available before the high-order alternative
has supplied the separate inequality `url`. -/
theorem Coordinates.degreeRows77 (c:Coordinates x q z) (row:DegreeRows q)
 (hz:z<=q 8):Common x:=by
 have split77:=uAAX row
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
 unfold sRow qDegree at s
 have r0:52+8*q 11+16*q 17<=17*q 1+7*q 8+4*q 12+16*q 16:=by
  rcases split77 with cc | ⟨u,t,bb⟩
  ·linear_combination p9+8*p10+8*p13+8*p15+8*cc
  ·unfold terminalSmall.umR at u
   unfold terminalSmall.utU at t
   linear_combination p9+4*u+4*t+4*bb
 have r1:70+16*q 11+9*q 17+3*q 18<=22*q 1+3*q 8+15*q 12+13*q 13+6*q 16:=by
  rcases split77 with cc | ⟨u,t,bb⟩
  ·linear_combination 7*p8+3/2*p9+9/2*p10+3*p13+9/2*p15+3/2*odd+16*cc
  ·unfold terminalSmall.umR at u
   unfold terminalSmall.utU at t
   linear_combination 5*p12-6*p13+3*p16+23/2*u+3/2*t+3*bb
 have r2:9+2*q 11+q 17+q 18<=3*q 1+q 12+2*q 13:=by
  rcases split77 with cc | ⟨u,t,bb⟩
  ·linear_combination 1/2*p9+1/2*p10+1/2*p15+1/2*odd+2*cc
  ·unfold terminalSmall.umR at u
   unfold terminalSmall.utU at t
   linear_combination 1/2*p12-2*p13+p16+u+1/2*bb
 have r3:108+2*q 8+8*q 10+14*q 11+4*q 14+7*q 17+7*q 18<=39*q 1+14*q 13:=by
  rcases split77 with cc | ⟨u,t,bb⟩
  ·linear_combination 9/2*p9+5/2*p10+8*p11+2*p13+5/2*p15-2*p16+9/2*odd+16*cc
  ·unfold terminalSmall.umR at u
   unfold terminalSmall.utU at t
   linear_combination 3/2*p12-20*p13+11*p16+2*p17+3*u+9/2*bb
 constructor
 ·apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  rw [c.c4]
  linear_combination n0
 ·apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  rw [c.c5]
  linear_combination n1
 ·apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  rw [c.c6]
  linear_combination n3
 ·apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  rw [c.c1,c.c9]
  linear_combination p10
 ·apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  rw [c.c1,c.c10,c.c12]
  linear_combination p11
 ·apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  rw [c.c13,c.c15,c.c16]
  linear_combination p13
 ·apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  rw [c.c18,c.c19]
  linear_combination p14
 ·apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  rw [c.c11,c.c14,c.c15,c.c16,c.c17,c.c18]
  linear_combination -p16
 ·apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  rw [c.c15,c.c18]
  linear_combination odd
 ·apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  rw [c.c4,c.c5,c.c6,c.c10,c.c14,c.c18,c.c19]
  linear_combination 2*s
 ·apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  rw [c.c1,c.c8,c.c11,c.c12,c.c16,c.c17]
  linear_combination r0
 ·apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  rw [c.c1,c.c8,c.c10,c.c11,c.c13,c.c14,c.c17,c.c18]
  linear_combination r3
 ·apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  rw [c.c1,c.c8]
  linear_combination p9
 ·apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  rw [c.c8,c.c9,c.c15,c.c17]
  linear_combination p15
 ·apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  rw [c.c1,c.c8,c.c10,c.c14,c.c15,c.c18]
  linear_combination p17
 ·apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  rw [c.c1,c.c11,c.c12,c.c13,c.c17,c.c18]
  linear_combination r2
 ·apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  rw [c.c12]
  linear_combination p8
 ·apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  rw [c.c1,c.den]
  linear_combination hz+p9
 ·apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  rw [c.c1,c.c8,c.c11,c.c12,c.c13,c.c16,c.c17,c.c18]
  linear_combination r1
 ·apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  rw [c.c11,c.c14,c.c15,c.c16,c.c17,c.c18]
  linear_combination p16
 ·apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  rw [c.c11,c.c13,c.c14,c.c16,c.c17,c.c18]
  linear_combination p16-2*p13
 ·apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  rw [c.c11,c.c13,c.c14,c.c16,c.c17,c.c18]
  linear_combination 2*p13-p16
 ·apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  rw [c.c13,c.c15,c.c16]
  linear_combination -p13
structure Second (x : Point) : Prop where
 r41:x.x11+((-2)*x.x12+((-2)*x.x13))<=-2
 r42:(-2)*x.x8+(x.x11+((-4)*x.x14))<=0
 r24:(-4)*x.x1+(x.x12+(2*x.x13+(4*x.x14+((-4)*x.x16+4*x.x17))))<=-11
theorem Coordinates.second (c:Coordinates x q z)
 (a:terminalSmall.umR q) (b:terminalSmall.utU q)
 (d:4*(q 17+q 14-q 16)-4*q 1+2*q 13+q 12+11<=0):Second x:=by
 unfold terminalSmall.umR at a
 unfold terminalSmall.utU at b
 constructor
 ·apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  rw [c.c11,c.c12,c.c13]
  linear_combination a
 ·apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  rw [c.c8,c.c11,c.c14]
  linear_combination b
 ·apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  rw [c.c1,c.c12,c.c13,c.c14,c.c16,c.c17]
  linear_combination d
theorem Coordinates.first (c:Coordinates x q z)
 (h:q 11-q 13-q 1+7/2-q 12/2<=0) :
 (-2)*x.x1+(2*x.x11+((-1)*x.x12+((-2)*x.x13)))<=-7:=by
 apply (Int.cast_le (R:=ℚ)).mp
 push_cast
 rw [c.c1,c.c11,c.c12,c.c13]
 linear_combination 2*h
end ProximityPrize.SubmissionBinaryLower.ucl.Bill77
namespace ProximityPrize.SubmissionBinaryLower.ucl.Bill77
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Scalar77 BetaKernel.Table ube T60
variable {x : Point} {q : ℕ → ℚ} {z : ℚ}
theorem Coordinates.shortRows (c:Coordinates x q z)
 (cap74:(0<=19*(q 10/2)+21*uDegree q-7*yDegree q-17*(qDegree q-q 14)-9*qDegree q+66*(q 4+q 5)-14*q 5-52*q 6+4*q 8-4*z+0+8*(((q 18-q 19)/2)+yDegree q/4)+3*((8*((q 18-q 19)/2)+yDegree q)/16)+6*((2097152+130*yDegree q+12*((q 18-q 19)/2))/240)+6*0+q 9))
 (ht:4*((q 18-q 19)/2)+8<=yDegree q)
 (e0:yDegree q<=120000)
 : ((((-1140)*x.x4+((-780)*x.x5+(1200*x.x6+(120*x.z+((-120)*x.x8+((-240)*x.x10+((-240)*x.x14+((-545)*x.x15+((-360)*x.x17+(198*x.x18+532*x.x19)))))))))<=-310378496)\/((-5280)*x.x4+((-4160)*x.x5+(4160*x.x6+(320*x.z+((-320)*x.x8+((-80)*x.x9+((-760)*x.x10+((-1360)*x.x14+((-1555)*x.x15+((-1680)*x.x17+(648*x.x18+782*x.x19))))))))))<=-1086324736)\/((-12000)*x.x4+((-12360)*x.x5+(12000*x.x6+((-2460)*x.x10+((-1320)*x.x14+((-1445)*x.x15+((-4920)*x.x17+((-2391)*x.x18+361*x.x19)))))))<=-3169845248)))/\
  ((-1)*x.x15+2*x.x18<=-8)/\
  (x.x15+((-2)*x.x19)<=120000):=by
 unfold uDegree yDegree qDegree at cap74
 unfold yDegree at ht
 unfold yDegree at e0
 refine ⟨Or.inr (Or.inl ?_),?_,?_⟩
 ·apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  simp only [c.c4,c.c5,c.c6,c.c8,c.c9,c.c10,c.c14,c.c15,c.c17,c.c18,c.c19,c.den]
  linear_combination 80*cap74
 ·apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  simp only [c.c15,c.c18]
  linear_combination ht
 ·apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  simp only [c.c15,c.c19]
  linear_combination e0
theorem Coordinates.fourthRows (c:Coordinates x q z)
 (short76:239*yDegree q<=16777216+196*((q 18-q 19)/2))
 (j48:48*(x.j:ℚ)<=2097152+8*((q 18-q 19)/2)+17*yDegree q)
 : (239*x.x15+((-98)*x.x18+((-380)*x.x19))<=16777216)/\
  ((-17)*x.x15+((-4)*x.x18+(38*x.x19+48*x.j))<=2097152):=by
 unfold yDegree at short76
 unfold yDegree at j48
 constructor
 ·apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  simp only [c.c15,c.c18,c.c19]
  linear_combination short76
 ·apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  simp only [c.c15,c.c18,c.c19]
  linear_combination j48
theorem Coordinates.riseRow (c:Coordinates x q z)
 (row:0<=5831375680*(q 4+q 5)-5620137451*(q 6)+2617931920*(q 10/2)+1993901250*(uDegree q)-700403130*(yDegree q)-1517298430*(qDegree q-q 14)-1272229840*(qDegree q)+357210430*(q 8)-357210430*(z)+331108450*((q 18-q 19)/2+yDegree q/4))
 : ((-11662751360)*x.x4+((-11662751360)*x.x5+(11240274902*x.x6+(714420860*x.z+((-714420860)*x.x8+((-2617931920)*x.x10+((-3034596860)*x.x14+((-2752550465)*x.x15+((-3987802500)*x.x17+(2458419820*x.x18+((-941121390)*x.x19))))))))))<=-2925032395243520):=by
 unfold uDegree yDegree qDegree at row
 apply (Int.cast_le (R:=ℚ)).mp
 push_cast
 simp only [c.c4,c.c5,c.c6,c.c8,c.c10,c.c14,c.c15,c.c17,c.c18,c.c19,c.den]
 linear_combination 2*row
theorem Coordinates.taxRow (c:Coordinates x q z)
 (row:0<=10009*(q 4+q 5)+564*q 5+(-9998)*q 6+3283*(q 10/2)+4991*uDegree q+(-2092)*yDegree q+(-1724)*(qDegree q-q 14)+(-3277)*qDegree q+101*((q 18-q 19)/2+yDegree q/4))
 : ((-40036)*x.x4+((-42292)*x.x5+(39992*x.x6+((-6566)*x.x10+((-6896)*x.x14+((-11697)*x.x15+((-19964)*x.x17+(9800*x.x18+((-6370)*x.x19))))))))<=-10487857152):=by
 unfold uDegree yDegree qDegree at row
 apply (Int.cast_le (R:=ℚ)).mp
 push_cast
 simp only [c.c4,c.c5,c.c6,c.c10,c.c14,c.c15,c.c17,c.c18,c.c19]
 linear_combination 4*row
theorem Coordinates.middleRow (c:Coordinates x q z)
 (row:0<=300*(q 4+q 5)-375*(q 6)+160*(q 10/2)+123*(uDegree q)-58*(yDegree q)-13*(qDegree q-q 14)-154*(qDegree q)-7*(q 9))
 : ((-600)*x.x4+((-600)*x.x5+(750*x.x6+(14*x.x9+((-160)*x.x10+((-26)*x.x14+((-130)*x.x15+((-246)*x.x17+(167*x.x18+((-153)*x.x19)))))))))<=-175112192):=by
 unfold uDegree yDegree qDegree at row
 apply (Int.cast_le (R:=ℚ)).mp
 push_cast
 simp only [c.c4,c.c5,c.c6,c.c9,c.c10,c.c14,c.c15,c.c17,c.c18,c.c19]
 linear_combination 2*row
theorem Coordinates.flatRow (c:Coordinates x q z)
 (row:0<=307*(q 10/2)+78*uDegree q-255*yDegree q-143*(qDegree q-q 14)-60*qDegree q+770*(q 4+q 5)-292*q 5-450*q 6+2*(q 8-z)+30*((q 18-q 19)/2+yDegree q/4)+4*q 20)
 : ((-1540)*x.x4+((-956)*x.x5+(900*x.x6+(4*x.z+((-8)*x.x20+((-4)*x.x8+((-307)*x.x10+((-286)*x.x14+(339*x.x15+((-156)*x.x17+(173*x.x18+((-1007)*x.x19)))))))))))<=-212860928):=by
 unfold uDegree yDegree qDegree at row
 apply (Int.cast_le (R:=ℚ)).mp
 push_cast
 simp only [c.c4,c.c5,c.c6,c.c8,c.c10,c.c14,c.c15,c.c17,c.c18,c.c19,c.c20,c.den]
 linear_combination 2*row
theorem Coordinates.jointRow (c:Coordinates x q z)
 (row:0<=3250*(q 10/2)+2750*uDegree q-6000*yDegree q-1750*(qDegree q-q 14)-2000*qDegree q+9884*(q 4+q 5)-2288*q 5-7116*q 6+7116*(x.j8:ℚ)+625*((q 18-q 19)/2+yDegree q/4)+2000*(((q 18-q 19)/2+yDegree q/4)/8))
 : ((-39536)*x.x4+((-30384)*x.x5+(28464*x.x6+((-6500)*x.x10+((-7000)*x.x14+(12125*x.x15+((-11000)*x.x17+(5750*x.x18+((-41000)*x.x19+((-28464)*x.j8)))))))))<=-7864320000):=by
 unfold uDegree yDegree qDegree at row
 apply (Int.cast_le (R:=ℚ)).mp
 push_cast
 simp only [c.c4,c.c5,c.c6,c.c10,c.c14,c.c15,c.c17,c.c18,c.c19]
 linear_combination 4*row
theorem Coordinates.eighthRows (c:Coordinates x q z)
 (cap74:((0<=12*(q 10/2)+4*uDegree q-16*yDegree q-4*(qDegree q-q 14)-6*qDegree q+41*(q 4+q 5)-20*q 5-19*q 6+4*0+3*(((q 18-q 19)/2)+yDegree q/4)+2*((q 18-q 19)/2)+19*yDegree q/\0<=12*(q 10/2)+4*uDegree q-16*yDegree q-4*(qDegree q-q 14)-6*qDegree q+41*(q 4+q 5)-20*q 5-19*q 6+4*0+3*(((q 18-q 19)/2)+yDegree q/4)+2*((q 18-q 19)/2)+19*((2097152+33*yDegree q+12*((q 18-q 19)/2))/96))))
 : ((-164)*x.x4+((-84)*x.x5+(76*x.x6+((-24)*x.x10+((-16)*x.x14+((-31)*x.x15+((-16)*x.x17+(10*x.x18+36*x.x19)))))))<=-20971520)/\
  ((-3936)*x.x4+((-2016)*x.x5+(1824*x.x6+((-576)*x.x10+((-384)*x.x14+(453*x.x15+((-384)*x.x17+(126*x.x18+((-1416)*x.x19))))))))<=-463470592):=by
 unfold uDegree yDegree qDegree at cap74
 constructor
 ·apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  simp only [c.c4,c.c5,c.c6,c.c10,c.c14,c.c15,c.c17,c.c18,c.c19]
  linear_combination 4*cap74.1
 ·apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  simp only [c.c4,c.c5,c.c6,c.c10,c.c14,c.c15,c.c17,c.c18,c.c19]
  linear_combination 96*cap74.2
theorem Coordinates.thirdRow (c:Coordinates x q z)
 (cap74:((0<=287*(q 10/2)+217*uDegree q-236*yDegree q-143*(qDegree q-q 14)-168*qDegree q+852*(q 4+q 5)-243*q 5-597*q 6+5*q 8-5*z+90*0+46*(((q 18-q 19)/2)+yDegree q/4)+54*((q 18-q 19)/2)+162*((4*((q 18-q 19)/2)+yDegree q)/32)+259*yDegree q+35*0/\0<=287*(q 10/2)+217*uDegree q-236*yDegree q-143*(qDegree q-q 14)-168*qDegree q+852*(q 4+q 5)-243*q 5-597*q 6+5*q 8-5*z+90*0+46*(((q 18-q 19)/2)+yDegree q/4)+54*((q 18-q 19)/2)+162*((4*((q 18-q 19)/2)+yDegree q)/32)+259*((2097152+33*yDegree q+8*((q 18-q 19)/2))/96)+35*0/\0<=(1000009)*(q 4+q 5)+(-240617)*(q 5)+(-711393)*(q 6)+(341864)*(q 10/2)+(257976)*(uDegree q)+(-176328)*(yDegree q)+(-169881)*(qDegree q-q 14)+(-200290)*(qDegree q)+(106962)*(0)+(54635)*((q 18-q 19)/2+yDegree q/4)+(204005)*((x.j8:ℚ))+(192951)*((2*(q 18-q 19)+yDegree q)/32)+(41946)*(0))\/(0<=10009*(q 4+q 5)+(-2284)*q 5+(-7241)*q 6+2794*(q 10/2)+3303*uDegree q+(-4907)*yDegree q+(-2284)*(qDegree q-q 14)+(-1622)*qDegree q+1096*(((q 18-q 19)/2)+yDegree q/4)+6537*yDegree q+2807*((4*((q 18-q 19)/2)+yDegree q)/32))))
 : ((((-13632)*x.x4+((-9744)*x.x5+(9552*x.x6+(80*x.z+((-80)*x.x8+((-2296)*x.x10+((-2288)*x.x14+((-4105)*x.x15+((-3472)*x.x17+(1526*x.x18+3212*x.x19)))))))))<=-2608857088/\(-81792)*x.x4+((-58464)*x.x5+(57312*x.x6+(480*x.z+((-480)*x.x8+((-13776)*x.x10+((-13728)*x.x14+((-8313)*x.x15+((-20832)*x.x17+(8120*x.x18+((-12326)*x.x19))))))))))<=-15109980160/\(-32000288)*x.x4+((-24300544)*x.x5+(22764576*x.x6+((-5469824)*x.x10+((-5436192)*x.x14+((-3242767)*x.x15+((-8255232)*x.x17+(4662674*x.x18+((-6432372)*x.x19+((-6528160)*x.j8)))))))))<=-6210438823936)\/((-320288)*x.x4+((-247200)*x.x5+(231712*x.x6+((-44704)*x.x10+((-73088)*x.x14+((-169431)*x.x15+((-105696)*x.x17+(39346*x.x18+193820*x.x19)))))))<=-65531805696))):=by
 unfold uDegree yDegree qDegree at cap74
 rcases cap74 with ⟨a,b,d⟩ | h
 ·refine Or.inl ⟨?_,?_,?_⟩
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   simp only [c.c4,c.c5,c.c6,c.c8,c.c10,c.c14,c.c15,c.c17,c.c18,c.c19,c.den]
   linear_combination 16*a
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   simp only [c.c4,c.c5,c.c6,c.c8,c.c10,c.c14,c.c15,c.c17,c.c18,c.c19,c.den]
   linear_combination 96*b
  ·apply (Int.cast_le (R:=ℚ)).mp
   push_cast
   simp only [c.c4,c.c5,c.c6,c.c8,c.c10,c.c14,c.c15,c.c17,c.c18,c.c19,c.den]
   linear_combination 32*d
 ·apply Or.inr
  apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  simp only [c.c4,c.c5,c.c6,c.c8,c.c10,c.c14,c.c15,c.c17,c.c18,c.c19,c.den]
  linear_combination 32*h
theorem Coordinates.flatFee (c:Coordinates x q z)
 (cap74:8*65351<=8*yDegree q+(q 18-q 19)/2/\q 10+6<=2*q 1)
 : Flat77 x:=by
 unfold yDegree at cap74
 constructor
 ·apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  simp only [c.c15,c.c18,c.c19]
  linear_combination 2*cap74.1
 ·left
  apply (Int.cast_le (R:=ℚ)).mp
  push_cast
  simp only [c.c1,c.c10]
  exact cap74.2
end ProximityPrize.SubmissionBinaryLower.ucl.Bill77
namespace ProximityPrize.SubmissionBinaryLower.ucl.Bill77
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Scalar77 BetaKernel.Table ube T60
/-- The order sums common to the site cuts. The branch-specific costs and
marked counts remain attached to the same support and site map. -/
structure Ledger {ι : Type*} (A : Finset ι) (v : ι → Site) (x : Point) : Prop where
 sumi:(∑ a ∈ A,((v a).i))<=x.x4+x.x5
 sumb:(∑ a ∈ A,((v a).b))=x.x5
 sumH:(∑ a ∈ A,((v a).H))=x.x6
 suma:(∑ a ∈ A,((v a).a))=x.x8
 sumj:(∑ a ∈ A,((v a).j))=x.x15
 sumd:(∑ a ∈ A,((v a).d))=x.x19
 sumR:(∑ a ∈ A,((v a).R))=x.x14
 sumK2:(∑ a ∈ A,(2*(v a).K))=x.x10
 sumL:(∑ a ∈ A,((v a).L))=1048576+x.x13-x.x11
 sumz:(∑ a ∈ A,((v a).a%2))=x.z
 sumP:(∑ a ∈ A,((v a).d+2*(v a).C))=x.x17
 sumG:2*(∑ a ∈ A,((v a).G))=1048576+x.x18-x.x19
 sumcost:4*(∑ a ∈ A,((v a).zc))<=2*(x.x18-x.x19)+x.x15-2*x.x19
 sumh:(∑ a ∈ A,((v a).h))=x.x9
variable {x : Point} {q : ℕ → ℚ} {z : ℚ}
variable {ι : Type*} {A : Finset ι} {v : ι → Site}
theorem Coordinates.ledger (c:Coordinates x q z)
 (ac:Account q z (∑ a ∈ A,(v a).i) (∑ a ∈ A,(v a).b) (∑ a ∈ A,(v a).H)
  (∑ a ∈ A,(v a).K) (∑ a ∈ A,((v a).d+(v a).C)) (∑ a ∈ A,(v a).f)
  (∑ a ∈ A,(v a).R) (∑ a ∈ A,(v a).G) (∑ a ∈ A,(v a).a)
  (∑ a ∈ A,(v a).a%2) (∑ a ∈ A,(v a).zc))
 (p13:q 13=q 15+2*q 16)
 (p16:q 11=2*q 15+2*q 16+q 17-q 18+2*q 14)
 (sp:(∑ a ∈ A,((v a).d+2*(v a).C):ℤ)=x.x17)
 (sh:(∑ a ∈ A,(v a).h:ℤ)=x.x9)
 (jf : ∀ a ∈ A,(v a).j=2*(v a).d+(v a).f)
 (lf : ∀ a ∈ A,(v a).L=2*((v a).G-(v a).R)-((v a).j+2*(v a).C)) :
 Ledger A v x:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 unfold qDegree at ig
 unfold uDegree at ir
 unfold yDegree at ie ic
 have sj:=Finset.sum_congr (s₂:=A) rfl jf
 have sl:=Finset.sum_congr (s₂:=A) rfl lf
 have pp:=sp
 simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,<- Finset.mul_sum] at sj sl pp ir
 have hpp:=congrArg (Int.cast (R:=ℚ)) pp
 have hj:=congrArg (Int.cast (R:=ℚ)) sj
 have hl:=congrArg (Int.cast (R:=ℚ)) sl
 simp only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_sub] at ir hpp hj hl
 rw [c.c17] at hpp
 have sd:((∑ a ∈ A,(v a).d:ℤ):ℚ)=q 19:=by
  linear_combination ir-ie-hpp
 have j:((∑ a ∈ A,(v a).j:ℤ):ℚ)=q 15:=by
  linear_combination hj+2*sd+ie
 have uncast {m n:ℤ} (e:(m:ℚ)=n):m=n:=Int.cast_injective e
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,sp,?_,?_,sh⟩
 ·apply (Int.cast_le (R:=ℚ)).mp
  rw [Int.cast_add,c.c4,c.c5]
  exact ii
 ·exact uncast (ib.trans c.c5.symm)
 ·exact uncast (iv.trans c.c6.symm)
 ·exact uncast (ia.trans c.c8.symm)
 ·exact uncast (j.trans c.c15.symm)
 ·exact uncast (sd.trans c.c19.symm)
 ·exact uncast (iw.trans c.c14.symm)
 ·rw [<- Finset.mul_sum]
  apply uncast
  rw [Int.cast_mul,Int.cast_ofNat,c.c10]
  exact ik
 ·apply uncast
  rw [Int.cast_sub,Int.cast_add,Int.cast_ofNat,c.c13,c.c11]
  linear_combination hl+2*ig-2*iw-j-hpp+sd+p16-p13
 ·exact uncast (iz.trans c.den.symm)
 ·apply uncast
  rw [Int.cast_mul,Int.cast_ofNat,Int.cast_sub,Int.cast_add,Int.cast_ofNat,c.c18,c.c19]
  linear_combination 2*ig
 ·apply (Int.cast_le (R:=ℚ)).mp
  simp only [Int.cast_mul,Int.cast_ofNat,Int.cast_add,Int.cast_sub,c.c18,c.c19,c.c15]
  linear_combination ic
theorem Ledger.uAE4_0 (l:Ledger A v x)
 (sumD:(∑ a ∈ A,((v a).D))<=0)
 (sumcost:4*(∑ a ∈ A,((v a).G-(v a).G%8))<=2*(x.x18-x.x19)+x.x15-2*x.x19)
 (sumjoint:(∑ a ∈ A,((if (v a).G > 0 then (v a).f else 0:ℤ)))=x.j)
 : uAE4_0Totals A v x:=
 ⟨l.sumi,l.sumb,l.sumH,l.suma,l.sumj,l.sumd,l.sumR,l.sumK2,l.sumL,l.sumz,l.sumP,sumD,sumcost,sumjoint⟩
theorem Ledger.uACp_1 (l:Ledger A v x)
 (sumD:(∑ a ∈ A,((v a).D))<=0)
 (sumtw:(∑ a ∈ A,((v a).y0))<=0)
 : uACp_1Totals A v x:=
 ⟨l.sumG,l.sumi,l.sumH,l.suma,l.sumj,l.sumd,l.sumK2,l.sumL,l.sumz,l.sumP,sumD,l.sumcost,sumtw,l.sumh,l.sumR⟩
theorem Ledger.uAQK_1 (l:Ledger A v x)
 (sumD:(∑ a ∈ A,((v a).D))<=0)
 (sumtw:(∑ a ∈ A,((v a).y0))<=0)
 : uAQK_1Totals A v x:=
 ⟨l.sumi,l.sumH,l.sumj,l.sumd,l.sumR,l.sumK2,l.sumL,l.sumP,sumD,sumtw⟩
theorem Ledger.hPayYes73_1 (l:Ledger A v x)
 (sumD:(∑ a ∈ A,((v a).D))<=0)
 (sumtw:(∑ a ∈ A,((v a).tw))<=0)
 : hPayYes73_1Totals A v x:=
 ⟨l.sumi,l.sumj,l.sumd,l.sumR,l.sumK2,l.sumL,l.sumP,sumD,sumtw⟩
theorem Ledger.uAQG_0 (l:Ledger A v x)
 (sumD:(∑ a ∈ A,((v a).D))<=0)
 (sumcost:4*(∑ a ∈ A,((v a).G-(v a).G%16))<=2*(x.x18-x.x19)+x.x15-2*x.x19)
 : uAQG_0Totals A v x:=
 ⟨l.sumi,l.sumb,l.sumH,l.sumj,l.sumd,l.sumR,l.sumK2,l.sumL,sumD,sumcost⟩
theorem Ledger.uAQG_1 (l:Ledger A v x)
 (sumD:(∑ a ∈ A,((v a).D))<=0)
 (sumcost:4*(∑ a ∈ A,((v a).G-(v a).G%16))<=2*(x.x18-x.x19)+x.x15-2*x.x19)
 : uAQG_1Totals A v x:=
 ⟨l.sumi,l.sumb,l.sumH,l.sumj,l.sumd,l.sumR,l.sumK2,l.sumL,sumD,sumcost⟩
theorem Ledger.uACp_0 (l:Ledger A v x)
 (sumD:(∑ a ∈ A,((v a).D))<=0)
 (sumtw:(∑ a ∈ A,((v a).y0))<=0)
 : uACp_0Totals A v x:=
 ⟨l.sumi,l.sumH,l.sumj,l.sumd,l.sumR,l.sumK2,l.sumL,l.sumP,sumD,l.sumcost,sumtw⟩
theorem Ledger.uAQK_0_h64 (l:Ledger A v x)
 (sumD:(∑ a ∈ A,((v a).D))<=0)
 (sumtw:(∑ a ∈ A,((v a).y0))<=0)
 (sumbb:2*(∑ a ∈ A,((v a).bb))=x.x18-x.x19)
 : uAQK_0_h64Totals A v x:=
 ⟨l.sumG,l.sumi,l.sumH,l.sumj,l.sumd,l.sumK2,l.sumL,l.sumP,sumD,l.sumcost,sumtw,l.sumR,l.sumb,sumbb⟩
theorem Ledger.uAQK_0_h128 (l:Ledger A v x)
 (sumD:(∑ a ∈ A,((v a).D))<=0)
 (sumtw:(∑ a ∈ A,((v a).y0))<=0)
 (sumbb:2*(∑ a ∈ A,((v a).bb))=x.x18-x.x19)
 (sumso:(∑ a ∈ A,((if (v a).e=0/\(v a).a=1/\(v a).h > 0 then 1 else 0:ℤ)))<=x.x25)
 (sumthin:(∑ a ∈ A,((if (v a).E=1/\((v a).a ≠ 1\/(v a).h ≠ 0) then 1 else 0:ℤ)))<=x.x20)
 : uAQK_0_h128Totals A v x:=
 ⟨l.sumi,l.sumH,l.sumj,l.sumd,l.sumR,l.sumK2,l.sumL,l.sumP,sumD,l.sumcost,sumtw,l.sumG,l.sumb,sumbb,sumso,sumthin⟩
theorem Ledger.uAQK_0_h256 (l:Ledger A v x)
 (sumD:(∑ a ∈ A,((v a).D))<=0)
 (sumtw:(∑ a ∈ A,((v a).y0))<=0)
 (sumE:(∑ a ∈ A,((v a).E))=x.x7)
 : uAQK_0_h256Totals A v x:=
 ⟨l.sumG,l.sumi,l.sumH,l.sumj,l.sumR,l.sumK2,l.sumL,l.sumP,sumD,l.sumcost,sumtw,l.sumb,sumE,l.suma,l.sumd,l.sumz⟩
theorem Ledger.uAQK_0_h512 (l:Ledger A v x)
 (sumD:(∑ a ∈ A,((v a).D))<=0)
 (sumtw:(∑ a ∈ A,((v a).y0))<=0)
 : uAQK_0_h512Totals A v x:=
 ⟨l.sumG,l.sumi,l.sumb,l.sumH,l.sumj,l.sumd,l.sumR,l.sumK2,l.sumL,l.sumP,sumD,l.sumcost,sumtw⟩
theorem Ledger.hPayYes73_0 (l:Ledger A v x)
 (sumD:(∑ a ∈ A,((v a).D))<=0)
 (sumtw:(∑ a ∈ A,((v a).tw))<=0)
 : hPayYes73_0Totals A v x:=
 ⟨l.sumG,l.sumi,l.sumb,l.sumH,l.sumh,l.sumj,l.sumd,l.sumR,l.sumK2,l.sumL,l.sumP,sumD,sumtw⟩
theorem Ledger.uAQF_0 (l:Ledger A v x)
 (sumE:(∑ a ∈ A,((v a).E))=x.x7)
 (sumD:(∑ a ∈ A,((v a).D))<=0)
 (sumcost:4*(∑ a ∈ A,((v a).G-(v a).G%16))<=2*(x.x18-x.x19)+x.x15-2*x.x19)
 (sumthin:(∑ a ∈ A,((if (v a).E=1/\((v a).a ≠ 1\/(v a).h ≠ 0) then 1 else 0:ℤ)))<=x.x20)
 : uAQF_0Totals A v x:=
 ⟨l.sumG,l.sumi,l.sumH,sumE,l.suma,l.sumd,l.sumK2,l.sumL,l.sumz,l.sumP,sumD,sumcost,sumthin,l.sumb,l.sumj,l.sumR⟩
theorem Ledger.uAQF_1 (l:Ledger A v x)
 (sumE:(∑ a ∈ A,((v a).E))=x.x7)
 (sumD:(∑ a ∈ A,((v a).D))<=0)
 (sumcost:4*(∑ a ∈ A,((v a).G-(v a).G%16))<=2*(x.x18-x.x19)+x.x15-2*x.x19)
 (sumthin:(∑ a ∈ A,((if (v a).E=1/\((v a).a ≠ 1\/(v a).h ≠ 0) then 1 else 0:ℤ)))<=x.x20)
 : uAQF_1Totals A v x:=
 ⟨l.sumG,l.sumi,l.sumH,sumE,l.suma,l.sumd,l.sumK2,l.sumL,l.sumz,l.sumP,sumD,sumcost,sumthin,l.sumb,l.sumj,l.sumR⟩
theorem Ledger.u3lo63_0 (l:Ledger A v x)
 (sumE:(∑ a ∈ A,((v a).E))=x.x7)
 (sumcost:4*(∑ a ∈ A,((v a).G-(v a).G%16))<=2*(x.x18-x.x19)+x.x15-2*x.x19)
 (sumjoint:(∑ a ∈ A,((if (v a).G > 0 then (v a).f else 0:ℤ)))=x.j8)
 (sumht:32*(∑ a ∈ A,((v a).ht))<=2*(x.x18-x.x19)+x.x15-2*x.x19)
 (sumso:(∑ a ∈ A,((if (v a).e=0/\(v a).a=1/\(v a).h > 0 then 1 else 0:ℤ)))<=x.x25)
 (sumD:(∑ a ∈ A,((v a).D))<=0)
 (sumthin:(∑ a ∈ A,((if (v a).E=1/\((v a).a ≠ 1\/(v a).h ≠ 0) then 1 else 0:ℤ)))<=x.x20)
 : u3lo63_0Totals A v x:=
 ⟨l.sumG,l.sumi,l.sumH,sumE,l.suma,l.sumj,l.sumK2,l.sumL,l.sumz,l.sumP,sumcost,sumjoint,sumht,l.sumR,sumso,sumD,l.sumb,l.sumd,sumthin⟩
theorem Ledger.u3lo63_1 (l:Ledger A v x)
 (sumE:(∑ a ∈ A,((v a).E))=x.x7)
 (sumcost:4*(∑ a ∈ A,((v a).G-(v a).G%16))<=2*(x.x18-x.x19)+x.x15-2*x.x19)
 (sumjoint:(∑ a ∈ A,((if (v a).G > 0 then (v a).f else 0:ℤ)))=x.j8)
 (sumht:32*(∑ a ∈ A,((v a).ht))<=2*(x.x18-x.x19)+x.x15-2*x.x19)
 (sumso:(∑ a ∈ A,((if (v a).e=0/\(v a).a=1/\(v a).h > 0 then 1 else 0:ℤ)))<=x.x25)
 (sumD:(∑ a ∈ A,((v a).D))<=0)
 (sumthin:(∑ a ∈ A,((if (v a).E=1/\((v a).a ≠ 1\/(v a).h ≠ 0) then 1 else 0:ℤ)))<=x.x20)
 : u3lo63_1Totals A v x:=
 ⟨l.sumG,l.sumi,l.sumH,sumE,l.suma,l.sumj,l.sumK2,l.sumL,l.sumz,l.sumP,sumcost,sumjoint,sumht,l.sumR,sumso,sumD,l.sumb,l.sumd,sumthin⟩
end ProximityPrize.SubmissionBinaryLower.ucl.Bill77
namespace ProximityPrize.SubmissionBinaryLower.ucl.Bill77
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Polynomial ubl ubY ucB ubQ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
attribute [local irreducible] Ndom
variable {D : ubN} {s : ubh D} {p q : K[X]} {R T : E}
 (A:NativeAlphaData s p q R T)
 (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
 (r:K[X])
/-- The gate degree is independent of the number of exterior spots.
The last six entries belong to the particular charge under consideration. -/
def terminalPoint (degreeGate j8 pu ou cr mk j:ℤ):Scalar77.Point:=
 .init ((D.W_F:ℤ)-5242874) D.n0 D.n1 D.n3
  (uby.denominator (D.gj 2)).natDegree (ucu.nativeExceptional D)
  (urW D).card (u2S D).card (uo7 D).card degreeGate
  (D.gj 2).natDegree (((D.gj 1).natDegree:ℤ)-2097152)
  (spatialDegree (udG p q r)) (spatialDegree (planeMap q*ud5 s q r))
  (max 0 (spatialDegree (planeValue s)-wY)) (spatialDegree (rationalOdd (udN D)))
  (spatialDegree R) (spatialDegree A.layer.next) A.layer.den.natDegree
  (spatialDegree A.P) (spatialDegree (rationalOdd A.layer.next)) (spatialDegree B.next)
  (uiU.spots D).card j8 pu ou cr mk j
def Unpaid77:Prop:=
 ∃ g:ℕ,(uiU.spots D).card ≤ g/\∀ j8 pu ou cr mk j:ℤ,
  Unpaid (terminalPoint A B r g j8 pu ou cr mk j)
theorem terminalPoint_coordinates (degreeGate j8 pu ou cr mk j:ℤ) :
 Coordinates (terminalPoint A B r degreeGate j8 pu ou cr mk j)
  (terminalCoordinates A B r) (uby.denominator (D.gj 2)).natDegree:=by
 constructor <;> simp only [terminalPoint,terminalCoordinates,ucu.nativeExceptional,Int.cast_natCast]
theorem terminalPoint_counts (degreeGate j8 pu ou cr mk j:ℤ)
 (spots:((uiU.spots D).card:ℤ)<=degreeGate) :
 let x:=terminalPoint A B r degreeGate j8 pu ou cr mk j
 0<=x.x7/\0<=x.x20/\x.x20<=x.x7/\0<=x.x25/\x.x25<=x.degreeGate:=by
 refine ⟨Int.natCast_nonneg _,Int.natCast_nonneg _,?_,Int.natCast_nonneg _,spots⟩
 apply Int.ofNat_le.mpr
 apply Finset.card_le_card
 intro i hi
 simp only [urW,Finset.mem_filter] at hi
 exact Finset.mem_filter.mpr ⟨hi.1,hi.2.1,hi.2.2.1⟩
end ProximityPrize.SubmissionBinaryLower.ucl.Bill77
namespace ProximityPrize.SubmissionBinaryLower.ucl.Bill77
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Scalar77 BetaKernel.Table ube T60
variable {x : Point} {q : ℕ → ℚ} {z : ℚ}
theorem Common.close_uAE3_0 (g:Common x) (cor:Cor77 x) (u:Unpaid x)
 (r12:(-1)*x.x7<=0)
 (r35:(-1)*x.x15+2*x.x18<=-8)
 (r43:x.x15+((-2)*x.x19)<=120000)
 (r53:(((-1140)*x.x4+((-780)*x.x5+(1200*x.x6+(120*x.z+((-120)*x.x8+((-240)*x.x10+((-240)*x.x14+((-545)*x.x15+((-360)*x.x17+(198*x.x18+532*x.x19)))))))))<=-310378496)\/((-5280)*x.x4+((-4160)*x.x5+(4160*x.x6+(320*x.z+((-320)*x.x8+((-80)*x.x9+((-760)*x.x10+((-1360)*x.x14+((-1555)*x.x15+((-1680)*x.x17+(648*x.x18+782*x.x19))))))))))<=-1086324736)\/((-12000)*x.x4+((-12360)*x.x5+(12000*x.x6+((-2460)*x.x10+((-1320)*x.x14+((-1445)*x.x15+((-4920)*x.x17+((-2391)*x.x18+361*x.x19)))))))<=-3169845248))):False:=
 Scalar77.uAE3_0 x
  ⟨⟨⟨⟨g.r0,g.r1⟩,⟨g.r46,g.r17⟩⟩,⟨⟨g.r3,g.r4⟩,⟨g.r6,g.r18⟩⟩⟩,⟨⟨⟨g.r7,g.r19⟩,⟨cor,g.r10⟩⟩,⟨⟨r12,r53⟩,⟨r35,r43⟩⟩⟩⟩
  u.uAE3_0Unpaid
theorem Common.close_uAE3_1 (g:Common x) (cor:Cor77 x) (u:Unpaid x) (b:Second x)
 (r12:(-1)*x.x7<=0)
 (r35:(-1)*x.x15+2*x.x18<=-8)
 (r43:x.x15+((-2)*x.x19)<=120000)
 (r53:(((-1140)*x.x4+((-780)*x.x5+(1200*x.x6+(120*x.z+((-120)*x.x8+((-240)*x.x10+((-240)*x.x14+((-545)*x.x15+((-360)*x.x17+(198*x.x18+532*x.x19)))))))))<=-310378496)\/((-5280)*x.x4+((-4160)*x.x5+(4160*x.x6+(320*x.z+((-320)*x.x8+((-80)*x.x9+((-760)*x.x10+((-1360)*x.x14+((-1555)*x.x15+((-1680)*x.x17+(648*x.x18+782*x.x19))))))))))<=-1086324736)\/((-12000)*x.x4+((-12360)*x.x5+(12000*x.x6+((-2460)*x.x10+((-1320)*x.x14+((-1445)*x.x15+((-4920)*x.x17+((-2391)*x.x18+361*x.x19)))))))<=-3169845248))):False:=
 Scalar77.uAE3_1 x
  ⟨⟨⟨⟨g.r0,g.r1⟩,⟨g.r46,⟨g.r17,g.r3⟩⟩⟩,⟨⟨g.r4,g.r5⟩,⟨g.r18,⟨g.r7,g.r19⟩⟩⟩⟩,⟨⟨⟨cor,g.r10⟩,⟨g.r21,⟨r12,b.r41⟩⟩⟩,⟨⟨b.r42,b.r24⟩,⟨r53,⟨r35,r43⟩⟩⟩⟩⟩
  u.uAE3_1Unpaid
theorem Common.close_e8lo63_0_0 (g:Common x) (u:Unpaid x)
 (r68:(-1)*x.x7+(x.x20)<=0)
 (r69:(-1)*x.x5+(x.x22)<=0)
 (r70:(-104)*x.x4+((-64)*x.x5+(40*x.x6+(4*x.z+((-40)*x.x20+((-32)*x.x22+((-4)*x.x8+((-20)*x.x10+((-32)*x.x14+((-11)*x.x15+((-12)*x.x17+10*x.x18))))))))))<=-16777216)
 (r71:(-60)*x.x4+((-40)*x.x5+(46*x.x6+(2*x.z+((-2)*x.x8+((-14)*x.x10+((-20)*x.x14+((-6)*x.x15+((-8)*x.x17+(5*x.x18+((-1)*x.x19))))))))))<=-11534336):False:=
 Scalar77.e8lo63_0_0 x
  ⟨⟨⟨⟨g.r0,g.r1⟩,⟨g.r2,g.r17⟩⟩,⟨⟨g.r4,g.r5⟩,⟨g.r6,g.r7⟩⟩⟩,⟨⟨⟨g.r19,g.r8⟩,⟨r68,r69⟩⟩,⟨⟨g.r10,g.r11⟩,⟨r70,r71⟩⟩⟩⟩
  u.e8lo63_0_0Unpaid
theorem Common.close_e8lo63_0_1 (g:Common x) (cor:Cor77 x) (u:Unpaid x) (e:EighthRows x)
 (r13:1000*x.x1+(1317*x.x4+(1317*x.x5+((-1145)*x.x6)))<=323000000)
 (r33:((x.x8+(x.x9+((-3)*x.x15+((-4)*x.x16+2*x.x18)))<=0/\(-1)*x.x8+((-1)*x.x9+(3*x.x15+(4*x.x16+((-2)*x.x18))))<=0/\(-1)*x.x8+((-1)*x.x9+(2*x.x15+(2*x.x17+((-2)*x.x18))))<=0)\/(x.x15+(4*x.x16+((-2)*x.x17))<=0/\(-1)*x.x15+((-4)*x.x16+2*x.x17)<=0/\x.x8+(x.x9+((-3)*x.x15+((-4)*x.x16+2*x.x18)))<=0)\/(x.x8+(x.x9+((-2)*x.x15+((-2)*x.x17+2*x.x18)))<=0/\(-1)*x.x8+((-1)*x.x9+(2*x.x15+(2*x.x17+((-2)*x.x18))))<=0/\(-1)*x.x8+((-1)*x.x9+(3*x.x15+(4*x.x16+((-2)*x.x18))))<=0)))
 (r68:(-1)*x.x7+(x.x20)<=0)
 (r69:(-1)*x.x5+(x.x22)<=0)
 (r70:(-104)*x.x4+((-64)*x.x5+(40*x.x6+(4*x.z+((-40)*x.x20+((-32)*x.x22+((-4)*x.x8+((-20)*x.x10+((-32)*x.x14+((-11)*x.x15+((-12)*x.x17+10*x.x18))))))))))<=-16777216)
 (r72:x.z+((-1)*x.x8)<=0)
 (r73:(((-1)*x.x1+(2*x.x14+((-2)*x.x16+2*x.x17))<=-4)\/((-2)*x.x1+((-2)*x.x9+(x.x12+(2*x.x13+(4*x.x14+((-4)*x.x16+4*x.x17)))))<=-7)))
 (r74:(-1)*x.x24<=0)
 (r75:(-1)*x.x22<=0)
 (r76:(-1)*x.x25<=0)
 (r77:2*x.x6+((-1)*x.z+(2*x.x7+(2*x.x22+((-1)*x.x8+2*x.x25))))<=0)
 (r78:(-192)*x.x4+((-200)*x.x5+(212*x.x6+(16*x.z+((-16)*x.x8+((-58)*x.x10+((-76)*x.x14+((-49)*x.x15+((-60)*x.x17+(42*x.x18+((-4)*x.x19))))))))))<=-54525952)
 (r79:(-124)*x.x4+((-124)*x.x5+(136*x.x6+(4*x.z+((-8)*x.x22+((-24)*x.x24+((-4)*x.x8+((-34)*x.x10+((-48)*x.x14+((-31)*x.x15+((-40)*x.x17+(26*x.x18+((-4)*x.x19+((-4)*x.x25)))))))))))))<=-33554432)
 (r80:(-68)*x.x4+((-64)*x.x5+(8*x.x6+(20*x.z+((-36)*x.x20+((-8)*x.x22+((-20)*x.x8+((-18)*x.x10+((-32)*x.x14+((-11)*x.x15+((-16)*x.x17+(10*x.x18+((-4)*x.x19+((-4)*x.x25)))))))))))))<=-16777216)
 (r81:(-1)*x.x15+2*x.x19<=-59920)
 (r82:(-52)*x.x4+((-52)*x.x5+(52*x.x6+(2*x.z+((-8)*x.x20+((-2)*x.x8+((-15)*x.x10+((-14)*x.x14+(25*x.x15+((-12)*x.x17+(8*x.x18+((-70)*x.x19)))))))))))<=-11534336)
 (r83:(-1)*x.degreeGate+(x.x25)<=0):False:=
 Scalar77.e8lo63_0_1 x
  ⟨⟨⟨⟨⟨r72,g.r0⟩,⟨g.r1,g.r2⟩⟩,⟨⟨g.r46,g.r17⟩,⟨g.r3,g.r4⟩⟩⟩,⟨⟨⟨g.r6,g.r18⟩,⟨g.r7,g.r19⟩⟩,⟨⟨g.r8,g.r9⟩,⟨r73,r74⟩⟩⟩⟩,⟨⟨⟨⟨r68,r75⟩,⟨r69,r76⟩⟩,⟨⟨r77,r33⟩,⟨cor,g.r10⟩⟩⟩,⟨⟨⟨g.r54,r13⟩,⟨r78,r70⟩⟩,⟨⟨r79,r80⟩,⟨r81,⟨r82,r83⟩⟩⟩⟩⟩⟩
  (u.e8lo63_0_1Unpaid e)
theorem Common.close_e8lo63_0_2 (g:Common x) (u:Unpaid x) (e:EighthRows x)
 (r14:(-2)*x.x1+(2*x.x11+((-1)*x.x12+((-2)*x.x13)))<=-7)
 (r68:(-1)*x.x7+(x.x20)<=0)
 (r78:(-192)*x.x4+((-200)*x.x5+(212*x.x6+(16*x.z+((-16)*x.x8+((-58)*x.x10+((-76)*x.x14+((-49)*x.x15+((-60)*x.x17+(42*x.x18+((-4)*x.x19))))))))))<=-54525952)
 (r79:(-124)*x.x4+((-124)*x.x5+(136*x.x6+(4*x.z+((-8)*x.x22+((-24)*x.x24+((-4)*x.x8+((-34)*x.x10+((-48)*x.x14+((-31)*x.x15+((-40)*x.x17+(26*x.x18+((-4)*x.x19+((-4)*x.x25)))))))))))))<=-33554432)
 (r83:(-1)*x.degreeGate+(x.x25)<=0)
 (r94:(-1)*x.x20+(x.x24)<=0)
 (r95:x.x15+((-2)*x.x19)<=59920)
 (r96:(-24)*x.x4+((-24)*x.x5+(22*x.x6+(2*x.z+((-2)*x.x8+(6*x.x9+((-4)*x.x10+((-10)*x.x14+((-17)*x.x15+((-16)*x.x17+(4*x.x18+14*x.x19))))))))))<=-6291456)
 (r97:x.z+(2*x.x22+((-1)*x.x8))<=0):False:=
 Scalar77.e8lo63_0_2 x
  ⟨⟨⟨⟨g.r0,g.r17⟩,⟨g.r4,g.r5⟩⟩,⟨⟨g.r18,g.r7⟩,⟨g.r19,⟨g.r9,r94⟩⟩⟩⟩,⟨⟨⟨r68,g.r10⟩,⟨g.r11,⟨r14,r78⟩⟩⟩,⟨⟨r79,r95⟩,⟨r96,⟨r83,r97⟩⟩⟩⟩⟩
  (u.e8lo63_0_2Unpaid e)
theorem Common.close_e8lo63_1_0 (g:Common x) (u:Unpaid x) (b:Second x)
 (r68:(-1)*x.x7+(x.x20)<=0)
 (r69:(-1)*x.x5+(x.x22)<=0)
 (r70:(-104)*x.x4+((-64)*x.x5+(40*x.x6+(4*x.z+((-40)*x.x20+((-32)*x.x22+((-4)*x.x8+((-20)*x.x10+((-32)*x.x14+((-11)*x.x15+((-12)*x.x17+10*x.x18))))))))))<=-16777216)
 (r71:(-60)*x.x4+((-40)*x.x5+(46*x.x6+(2*x.z+((-2)*x.x8+((-14)*x.x10+((-20)*x.x14+((-6)*x.x15+((-8)*x.x17+(5*x.x18+((-1)*x.x19))))))))))<=-11534336):False:=
 Scalar77.e8lo63_1_0 x
  ⟨⟨⟨⟨g.r0,g.r1⟩,⟨g.r2,g.r3⟩⟩,⟨⟨g.r4,g.r6⟩,⟨g.r18,g.r7⟩⟩⟩,⟨⟨⟨g.r19,g.r8⟩,⟨r68,r69⟩⟩,⟨⟨g.r10,g.r21⟩,⟨b.r24,⟨r70,r71⟩⟩⟩⟩⟩
  u.e8lo63_1_0Unpaid
theorem Common.close_e8lo63_1_1 (g:Common x) (cor:Cor77 x) (u:Unpaid x) (b:Second x) (e:EighthRows x)
 (r13:1000*x.x1+(1317*x.x4+(1317*x.x5+((-1145)*x.x6)))<=323000000)
 (r68:(-1)*x.x7+(x.x20)<=0)
 (r69:(-1)*x.x5+(x.x22)<=0)
 (r70:(-104)*x.x4+((-64)*x.x5+(40*x.x6+(4*x.z+((-40)*x.x20+((-32)*x.x22+((-4)*x.x8+((-20)*x.x10+((-32)*x.x14+((-11)*x.x15+((-12)*x.x17+10*x.x18))))))))))<=-16777216)
 (r72:x.z+((-1)*x.x8)<=0)
 (r74:(-1)*x.x24<=0)
 (r75:(-1)*x.x22<=0)
 (r76:(-1)*x.x25<=0)
 (r80:(-68)*x.x4+((-64)*x.x5+(8*x.x6+(20*x.z+((-36)*x.x20+((-8)*x.x22+((-20)*x.x8+((-18)*x.x10+((-32)*x.x14+((-11)*x.x15+((-16)*x.x17+(10*x.x18+((-4)*x.x19+((-4)*x.x25)))))))))))))<=-16777216)
 (r81:(-1)*x.x15+2*x.x19<=-59920)
 (r82:(-52)*x.x4+((-52)*x.x5+(52*x.x6+(2*x.z+((-8)*x.x20+((-2)*x.x8+((-15)*x.x10+((-14)*x.x14+(25*x.x15+((-12)*x.x17+(8*x.x18+((-70)*x.x19)))))))))))<=-11534336)
 (r83:(-1)*x.degreeGate+(x.x25)<=0):False:=
 Scalar77.e8lo63_1_1 x
  ⟨⟨⟨⟨r72,⟨g.r0,g.r1⟩⟩,⟨⟨g.r2,g.r17⟩,⟨g.r3,g.r4⟩⟩⟩,⟨⟨⟨g.r5,g.r18⟩,⟨g.r7,g.r19⟩⟩,⟨⟨g.r8,g.r9⟩,⟨r74,r68⟩⟩⟩⟩,⟨⟨⟨⟨r75,r69⟩,⟨r76,cor⟩⟩,⟨⟨g.r10,g.r21⟩,⟨g.r54,r13⟩⟩⟩,⟨⟨⟨b.r41,b.r42⟩,⟨b.r24,r70⟩⟩,⟨⟨r80,r81⟩,⟨r82,r83⟩⟩⟩⟩⟩
  (u.e8lo63_1_1Unpaid e)
theorem Common.close_e8lo63_1_2 (g:Common x) (u:Unpaid x) (b:Second x) (e:EighthRows x)
 (r68:(-1)*x.x7+(x.x20)<=0)
 (r78:(-192)*x.x4+((-200)*x.x5+(212*x.x6+(16*x.z+((-16)*x.x8+((-58)*x.x10+((-76)*x.x14+((-49)*x.x15+((-60)*x.x17+(42*x.x18+((-4)*x.x19))))))))))<=-54525952)
 (r79:(-124)*x.x4+((-124)*x.x5+(136*x.x6+(4*x.z+((-8)*x.x22+((-24)*x.x24+((-4)*x.x8+((-34)*x.x10+((-48)*x.x14+((-31)*x.x15+((-40)*x.x17+(26*x.x18+((-4)*x.x19+((-4)*x.x25)))))))))))))<=-33554432)
 (r83:(-1)*x.degreeGate+(x.x25)<=0)
 (r94:(-1)*x.x20+(x.x24)<=0)
 (r95:x.x15+((-2)*x.x19)<=59920)
 (r96:(-24)*x.x4+((-24)*x.x5+(22*x.x6+(2*x.z+((-2)*x.x8+(6*x.x9+((-4)*x.x10+((-10)*x.x14+((-17)*x.x15+((-16)*x.x17+(4*x.x18+14*x.x19))))))))))<=-6291456)
 (r97:x.z+(2*x.x22+((-1)*x.x8))<=0):False:=
 Scalar77.e8lo63_1_2 x
  ⟨⟨⟨⟨g.r0,g.r17⟩,⟨g.r4,g.r6⟩⟩,⟨⟨g.r18,g.r7⟩,⟨g.r19,⟨r94,r68⟩⟩⟩⟩,⟨⟨⟨g.r10,g.r21⟩,⟨b.r24,r78⟩⟩,⟨⟨r79,r95⟩,⟨r96,⟨r83,r97⟩⟩⟩⟩⟩
  (u.e8lo63_1_2Unpaid e)
end ProximityPrize.SubmissionBinaryLower.ucl.Bill77
namespace ProximityPrize.SubmissionBinaryLower.ucl.Bill77
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Scalar77 BetaKernel.Table ube T60
variable {x : Point} {q : ℕ → ℚ} {z : ℚ}
theorem Coordinates.closeShort (c:Coordinates x q z) (p:Core48 q z)
 (u:Unpaid x) (nn:0<=x.x7)
 (cap74:(0<=19*(q 10/2)+21*uDegree q-7*yDegree q-17*(qDegree q-q 14)-9*qDegree q+66*(q 4+q 5)-14*q 5-52*q 6+4*q 8-4*z+0+8*(((q 18-q 19)/2)+yDegree q/4)+3*((8*((q 18-q 19)/2)+yDegree q)/16)+6*((2097152+130*yDegree q+12*((q 18-q 19)/2))/240)+6*0+q 9))
 (ht:4*((q 18-q 19)/2)+8<=yDegree q)
 (e0:yDegree q<=120000)
 : False:=by
 obtain ⟨r53,r35,r43⟩:=c.shortRows cap74 ht e0
 exact (c.degreeRows77 p.row p.hz).close_uAE3_0 (c.cor77 p.cor) u (by omega) r35 r43 r53
end ProximityPrize.SubmissionBinaryLower.ucl.Bill77
namespace ProximityPrize.SubmissionBinaryLower.ucl.Bill77
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Scalar77 BetaKernel.Table ube T60
variable {x : Point} {q : ℕ → ℚ} {z : ℚ}
variable {ι : Type*} {A : Finset ι} {v : ι → Site}
/-- The two F2 steps can be paid using the short surface and Q40 directly.
This variant does not require the separate high-order estimate. -/
theorem Common.closeFourth77 {x:Scalar77.Point} {ι : Type*} {A:Finset ι}
 {v : ι->Site} {q:ℕ->ℚ} {z:ℚ}
 (g:Common x) (c:Coordinates x q z) (u:Unpaid x) (t:uAE4_0Totals A v x)
 (p : ∀ a ∈ A,Q40.Facts (v a))
 (r12:(-1)*x.x7<=0) (r83:(-1)*x.degreeGate+x.x25<=0) (r105:(-1)*x.x20<=0)
 (r114:ThinBound77 x)
 (short76:239*yDegree q<=16777216+196*((q 18-q 19)/2))
 (ht:4*((q 18-q 19)/2)+8<=yDegree q)
 (j48:48*(x.j:ℚ)<=2097152+8*((q 18-q 19)/2)+17*yDegree q)
 (step:F2Step76 q x.j) (rows:F2ShortSurface76 q z x.j):False:=by
 have row117:(-1496)*x.x4+((-928)*x.x5+(2048*x.x6+(184*x.z+((-184)*x.x8+((-372)*x.x10+((-464)*x.x11+(464*x.x13+(744*x.x14+((-327)*x.x15+((-92)*x.x17+((-94)*x.x18+(644*x.x19+((-560)*x.j)))))))))))))<=-486539264:=uAE4_0Sites t p
 unfold ThinBound77 at r114
 unfold F2Step76 at step
 unfold F2ShortSurface76 at rows
 simp only [qDegree,uDegree,yDegree,<- c.c4,<- c.c5,<- c.c6,<- c.c8,
  <- c.c10,<- c.c14,<- c.c15,<- c.c17,<- c.c18,<- c.c19,<- c.den] at short76 ht j48 step rows
 obtain ⟨old,fresh⟩:=rows
 have q_r0:=Int.cast_le (R:=ℚ).mpr g.r0
 have q_r2:=Int.cast_le (R:=ℚ).mpr g.r2
 have q_r3:=Int.cast_le (R:=ℚ).mpr g.r3
 have q_r4:=Int.cast_le (R:=ℚ).mpr g.r4
 have q_r10:=Int.cast_le (R:=ℚ).mpr g.r10
 have q_r17:=Int.cast_le (R:=ℚ).mpr g.r17
 have q_r18:=Int.cast_le (R:=ℚ).mpr g.r18
 have q_r46:=Int.cast_le (R:=ℚ).mpr g.r46
 have q_r113:=Int.cast_le (R:=ℚ).mpr g.r113
 have q_r146:=Int.cast_le (R:=ℚ).mpr g.r146
 have q_r12:=Int.cast_le (R:=ℚ).mpr r12
 have q_r83:=Int.cast_le (R:=ℚ).mpr r83
 have q_r105:=Int.cast_le (R:=ℚ).mpr r105
 have q_r114:=Int.cast_le (R:=ℚ).mpr r114
 have q_pay_CrossEven73:=Int.cast_le (R:=ℚ).mpr u.pay_CrossEven73
 have q_pay_P6Cross74x2:=Int.cast_le (R:=ℚ).mpr u.pay_P6Cross74x2
 have q_pay_global_0_1:=Int.cast_le (R:=ℚ).mpr u.pay_global_0_1
 have q_row117:=Int.cast_le (R:=ℚ).mpr row117
 have q_pay_CrossPlus73:=Int.cast_le (R:=ℚ).mpr u.pay_CrossPlus73
 have q_r7:=Int.cast_le (R:=ℚ).mpr g.r7
 have q_r1:=Int.cast_le (R:=ℚ).mpr g.r1
 push_cast at q_r0 q_r2 q_r3 q_r4 q_r10 q_r17 q_r18 q_r46 q_r113 q_r146 q_r12 q_r83 q_r105 q_r114 q_pay_CrossEven73 q_pay_P6Cross74x2 q_pay_global_0_1 q_row117 q_pay_CrossPlus73 q_r7 q_r1
 rcases step with step | step
 ·have impossible:(26899162986594771051399462477327700552:ℚ)<=0:=by
   linear_combination 1371225022416936062710167676847939352*q_r0 +
    87865522017036267090785063357487336*q_r2 +
    123552837694642313335432441398724592*q_r3 +
    307040385478457668439542245845006608*q_r4 +
    8759844059231667323350987026818316*q_r10 +
    308315514283708625635349924255350820*q_r17 +
    122758553376791188107887297710551536*q_r18 +
    272001009241530999146138297737733344*q_r46 +
    52770555353787363273507660889552800*q_r113 +
    122849307827640701860315557104099328*q_r146 +
    14312943361400281017460917313072944*q_r12 +
    794284317851125227545143688173056*q_r83 +
    80861046766096602562041464686080*q_r105 +
    397142158925562613772571844086528*q_r114 +
    4518159673365516174477513384*q_pay_CrossEven73 +
    7372003983077111774549913672*q_pay_P6Cross74x2 +
    58501062979418254440909312*q_pay_global_0_1 +
    264761439283708409181714562724352*q_row117 +
    1765151470477304026852345573545615*step +
    2822878908580296982470903841510833*ht +
    8447494321358377084236943816349842*j48 +
    5713814041164596058414750368*fresh
  norm_num at impossible
 ·have impossible:(1519485942428005784:ℚ)<=0:=by
   linear_combination 92336428*q_pay_CrossPlus73 +
    3256568650000000*q_r46 +
    1276060986070*q_r12 +
    37926318*q_pay_CrossEven73 +
    3907882380000000*q_r4 +
    130799017585320*q_r2 +
    20653501175000*short76 +
    1017677703125*step +
    1302627460000000*q_r7 +
    48280772715625*ht +
    435724216382618*q_r1 +
    13901461095921212*q_r0 +
    2442426487500000*q_r17 +
    1302627460000000*old +
    162828432500000*q_r10
  norm_num at impossible
theorem Common.close_uAE4_0 (g:Common x) (cor:Cor77 x) (u:Unpaid x) (t:uAE4_0Totals A v x)
 (p40 : ∀ a ∈ A,Q40.Facts (v a))
 (r12:(-1)*x.x7<=0)
 (r47:239*x.x15+((-98)*x.x18+((-380)*x.x19))<=16777216)
 (r48:(-17)*x.x15+((-4)*x.x18+(38*x.x19+48*x.j))<=2097152)
 (r83:(-1)*x.degreeGate+(x.x25)<=0)
 (r105:(-1)*x.x20<=0)
 (r114:(-2)*x.x4+((-2)*x.x5+((-2)*x.x6+(3*x.z+((-2)*x.x20+((-3)*x.x8+((-2)*x.x9+(4*x.x15+((-2)*x.x25))))))))<=0):False:=
 uAE4_0 t p40
  ⟨⟨⟨⟨g.r0,g.r1⟩,⟨g.r46,g.r17⟩⟩,⟨⟨g.r3,g.r4⟩,⟨g.r6,⟨g.r18,g.r113⟩⟩⟩⟩,⟨⟨⟨cor,g.r10⟩,⟨r12,r47⟩⟩,⟨⟨r48,r83⟩,⟨r105,⟨r114,g.r115⟩⟩⟩⟩⟩
  u.uAE4_0Unpaid
namespace TJoinCutCl
open CutSumF ubP.Trace75
set_option maxHeartbeats 15000000
set_option maxRecDepth 32000
theorem tjcl0 {s:Site} (h:((190*s.G+204*s.i+((-82)*s.H)+((-28)*s.b)+10*s.E+28*s.a+((-115)*s.j)+151*s.d+((-204)*s.R)+(33*(2*s.K))+((-129)*s.L)+((-28)*(s.a%2))+((-79)*(s.d+2*s.C))+14*s.D+52*s.y0+13*s.zc) < 0)):0<=((-1)+(((-204)*s.i)+(28*s.b+(82*s.H+(((-10)*s.E)+(((-190)*s.G)+(115*s.j+(((-72)*s.d)+(((-66)*s.K)+(129*s.L+(204*s.R+(158*s.C+(((-14)*s.D)+(((-13)*s.zc)+(((-52)*s.y0)+((-56)*(s.a/2)))))))))))))))))\/False:=by omega
theorem tjcl1 {s:Site} (h:((s.m > 0)->(((((s.a+s.e)-s.i)>=s.m)\/(((((s.a+s.e)-s.i)-s.m)%2)=0))/\(((s.h+s.i)>=s.m)\/((((s.h+s.i)-s.m)%2)=0))/\(((3*(s.e-s.i))<=((s.h+s.e)+(2*((s.e-s.i)-s.m))))\/((s.a+(4*((s.e-s.i)-s.m)))<=((s.h+s.e)+(2*((s.e-s.i)-s.m))))\/((((s.a+3*s.e)+s.f)-(4*(s.G-s.R)))<=((s.h+s.e)+(2*((s.e-s.i)-s.m)))))))):0<=((-1)*s.m)\/0<=(((-1)*s.i)+(s.e+(s.a+((-1)*s.m))))\/0<=(s.i+(((-1)*s.e)+(((-1)*s.a)+(s.m+(2*((((s.a+s.e)-s.i)-s.m)/2))))))\/False:=by omega
theorem tjcl2 (s:Site):0<=(((-1)*s.i)+(s.e+(s.a+(((-1)*s.m)+((-2)*((((s.a+s.e)-s.i)-s.m)/2))))))\/False:=by omega
theorem tjcl3 {s:Site} (h:((141*s.G+268*s.i+((-268)*s.H)+((-134)*s.b)+((-92)*s.j)+134*s.d+((-268)*s.R)+(65*(2*s.K))+((-136)*s.L)+((-50)*(s.d+2*s.C))+44*s.D+86*s.tw) < 0)):0<=((-1)+(((-268)*s.i)+(134*s.b+(268*s.H+(((-141)*s.G)+(92*s.j+(((-84)*s.d)+(((-130)*s.K)+(136*s.L+(268*s.R+(100*s.C+(((-44)*s.D)+((-86)*s.tw)))))))))))))\/False:=by omega
theorem tjcl4 {s:Site} (h:((s.m > 0)->(((((s.a+s.e)-s.i)>=s.m)\/(((((s.a+s.e)-s.i)-s.m)%2)=0))/\(((s.h+s.i)>=s.m)\/((((s.h+s.i)-s.m)%2)=0))/\(((3*(s.e-s.i))<=((s.h+s.e)+(2*((s.e-s.i)-s.m))))\/((s.a+(4*((s.e-s.i)-s.m)))<=((s.h+s.e)+(2*((s.e-s.i)-s.m))))\/((((s.a+3*s.e)+s.f)-(4*(s.G-s.R)))<=((s.h+s.e)+(2*((s.e-s.i)-s.m)))))))):0<=((-1)*s.m)\/0<=(s.i+(s.h+((-2)*s.m)))\/0<=(2*s.i+(((-1)*s.e)+(((-1)*s.a)+(s.h+2*s.m))))\/0<=(((-2)*s.i)+(((-1)*s.a)+(s.h+(4*s.G+(((-1)*s.f)+(((-2)*s.m)+((-4)*s.R)))))))\/False:=by omega
theorem tjcl5 {s:Site} (h:((s.m > 0)->(((((s.a+s.e)-s.i)>=s.m)\/(((((s.a+s.e)-s.i)-s.m)%2)=0))/\(((s.h+s.i)>=s.m)\/((((s.h+s.i)-s.m)%2)=0))/\(((3*(s.e-s.i))<=((s.h+s.e)+(2*((s.e-s.i)-s.m))))\/((s.a+(4*((s.e-s.i)-s.m)))<=((s.h+s.e)+(2*((s.e-s.i)-s.m))))\/((((s.a+3*s.e)+s.f)-(4*(s.G-s.R)))<=((s.h+s.e)+(2*((s.e-s.i)-s.m)))))))):0<=((-1)*s.m)\/0<=(s.i+(s.h+((-1)*s.m)))\/0<=(((-1)*s.i)+(((-1)*s.h)+(s.m+(2*(((s.h+s.i)-s.m)/2)))))\/False:=by omega
theorem tjcl6 {s:Site} (h:((((s.D+s.u)=(s.chi+s.G))/\((s.D+s.u)<=(((((((s.bb+s.a)+2*s.G)-(s.G-s.R))-(s.j+2*s.C))+4*s.C)-s.f)-s.yVal)))\/(((s.chi+s.G)=(((((((s.bb+s.a)+2*s.G)-(s.G-s.R))-(s.j+2*s.C))+4*s.C)-s.f)-s.yVal))/\((s.chi+s.G)<=(s.D+s.u)))\/(((s.D+s.u)=(((((((s.bb+s.a)+2*s.G)-(s.G-s.R))-(s.j+2*s.C))+4*s.C)-s.f)-s.yVal))/\((s.D+s.u)<=(s.chi+s.G))))):0<=(((-1)*s.G)+(s.u+(s.D+((-1)*s.chi))))\/0<=(s.G+(((-1)*s.u)+(((-1)*s.D)+s.chi)))\/False:=by omega
theorem tjcl7 (s:Site):0<=(1+(((-1)*s.chi)+(2*(s.chi/2))))\/False:=by omega
theorem tjcl8 (s:Site):0<=(1+(((-1)*s.h)+(s.G+(((-1)*s.R)+(2*((s.h-(s.G-s.R))/2))))))\/False:=by omega
theorem tjcl9 {s:Site} (h:((s.bb%16)=0)):0<=(((-1)*s.bb)+(16*(s.bb/16)))\/False:=by omega
theorem tjcl10 (s:Site):0<=(s.bb+((-16)*(s.bb/16)))\/False:=by omega
theorem tjcl11 {s:Site} (h:((361*s.G+505*s.i+((-512)*s.H)+((-244)*s.b)+1*s.E+4*s.a+((-183)*s.j)+347*s.d+((-509)*s.R)+(74*(2*s.K))+((-311)*s.L)+((-4)*(s.a%2))+((-19)*(s.d+2*s.C))+128*s.D+20*s.y0+9*s.zc) < 0)):0<=((-1)+(((-505)*s.i)+(244*s.b+(512*s.H+(((-1)*s.E)+(((-361)*s.G)+(183*s.j+(((-328)*s.d)+(((-148)*s.K)+(311*s.L+(509*s.R+(38*s.C+(((-128)*s.D)+(((-9)*s.zc)+(((-20)*s.y0)+((-8)*(s.a/2)))))))))))))))))\/False:=by omega
theorem tjcl12 {s:Site} (h:(((s.G=0)/\((s.G-s.R)<=((s.j+2*s.C)+s.i))/\(((s.G-s.R) < 0)->((-(s.G-s.R))<=s.K))/\((s.H=1)->(((s.j+2*s.C)>=2)/\((s.G-s.R)<=0)/\(((s.G-s.R) < 0)->((1-(s.G-s.R))<=s.K))))/\(((-((s.K-(s.j+2*s.C))+(s.G-s.R)))<=1*s.D)\/(((s.K-(s.j+2*s.C))+(s.G-s.R))<=1*s.D)))\/((s.G>=4)/\(s.bb=0)/\((s.H=1)->(s.f=1))/\(((s.G<=(s.j+2*s.C))/\((2*s.G<=((s.G-s.R)+(s.j+2*s.C)))\/((2*s.G-s.i)<=(s.j+2*s.C)))/\((5*s.G<=(4*(s.j+2*s.C)))\/(2*s.G<=((s.G-s.R)+(s.j+2*s.C))))/\(((s.G-s.R)<=((s.j+2*s.C)+s.i))\/((s.G-s.R)=((2*s.G+s.a)-(s.j+2*s.C))))/\((s.G-s.R)<=((2*(s.j+2*s.C))+s.i)))\/((s.K=((s.j+2*s.C)-(s.G-s.R)))/\((s.G-(1*s.D))<=((s.j+2*s.C)+s.i))/\((s.H=1)->((s.j+2*s.C)>=2))/\(s.u=0)/\(s.n > 0)/\(((((s.a+2*s.G)-(s.G-s.R))-(s.j+2*s.C))<=1*s.n)\/(((2*s.G-(s.j+2*s.C))-s.i)<=2*s.n)))\/(((s.G-s.R)=((2*s.G+s.a)-(s.j+2*s.C)))/\((s.G-s.R)<=(((2*(s.j+2*s.C))+s.i)-(4*s.H)))/\((5*(s.G-s.R))<=((((4*s.G+(4*(s.j+2*s.C)))-(2*s.f))+5*s.i)+2))/\((s.H=1)->(s.a=1))))))):0<=((-1)*s.H)\/0<=((-2)+s.H)\/0<=(((-1)*s.G)+s.R)\/0<=((-1)*s.bb)\/False:=by rcases h with h | ⟨h0,h1,h2,h3|h3|h3⟩ <;> omega
theorem tjcl13 {s:Site} (h:(((s.G=0)/\((s.G-s.R)<=((s.j+2*s.C)+s.i))/\(((s.G-s.R) < 0)->((-(s.G-s.R))<=s.K))/\((s.H=1)->(((s.j+2*s.C)>=2)/\((s.G-s.R)<=0)/\(((s.G-s.R) < 0)->((1-(s.G-s.R))<=s.K))))/\(((-((s.K-(s.j+2*s.C))+(s.G-s.R)))<=1*s.D)\/(((s.K-(s.j+2*s.C))+(s.G-s.R))<=1*s.D)))\/((s.G>=4)/\(s.bb=0)/\((s.H=1)->(s.f=1))/\(((s.G<=(s.j+2*s.C))/\((2*s.G<=((s.G-s.R)+(s.j+2*s.C)))\/((2*s.G-s.i)<=(s.j+2*s.C)))/\((5*s.G<=(4*(s.j+2*s.C)))\/(2*s.G<=((s.G-s.R)+(s.j+2*s.C))))/\(((s.G-s.R)<=((s.j+2*s.C)+s.i))\/((s.G-s.R)=((2*s.G+s.a)-(s.j+2*s.C))))/\((s.G-s.R)<=((2*(s.j+2*s.C))+s.i)))\/((s.K=((s.j+2*s.C)-(s.G-s.R)))/\((s.G-(1*s.D))<=((s.j+2*s.C)+s.i))/\((s.H=1)->((s.j+2*s.C)>=2))/\(s.u=0)/\(s.n > 0)/\(((((s.a+2*s.G)-(s.G-s.R))-(s.j+2*s.C))<=1*s.n)\/(((2*s.G-(s.j+2*s.C))-s.i)<=2*s.n)))\/(((s.G-s.R)=((2*s.G+s.a)-(s.j+2*s.C)))/\((s.G-s.R)<=(((2*(s.j+2*s.C))+s.i)-(4*s.H)))/\((5*(s.G-s.R))<=((((4*s.G+(4*(s.j+2*s.C)))-(2*s.f))+5*s.i)+2))/\((s.H=1)->(s.a=1))))))):0<=(s.i+(((-1)*s.G)+(s.j+(s.R+2*s.C))))\/0<=(s.a+(s.G+(((-1)*s.j)+(s.R+((-2)*s.C)))))\/0<=s.u\/False:=by rcases h with h | ⟨h0,h1,h2,h3|h3|h3⟩ <;> omega
theorem tjcl14 {s:Site} (h:((1570*s.G+2048*s.i+((-1640)*s.H)+((-788)*s.b)+20*s.a+((-810)*s.j)+1355*s.d+((-2048)*s.R)+(239*(2*s.K))+((-1205)*s.L)+((-20)*(s.a%2))+((-265)*(s.d+2*s.C))+395*s.D+83*s.y0+23*s.zc) < 0)):0<=((-1)+(((-2048)*s.i)+(788*s.b+(1640*s.H+(((-1570)*s.G)+(810*s.j+(((-1090)*s.d)+(((-478)*s.K)+(1205*s.L+(2048*s.R+(530*s.C+(((-395)*s.D)+(((-23)*s.zc)+(((-83)*s.y0)+((-40)*(s.a/2))))))))))))))))\/False:=by omega
theorem tjcl15 {s:Site} (h:((((s.yVal-(4*s.aa))=(s.f-(4*s.bb)))/\((s.yVal-(4*s.aa))<=((4*s.C-(4*s.aa))-(4*s.bb))))\/(((s.f-(4*s.bb))=((4*s.C-(4*s.aa))-(4*s.bb)))/\((s.f-(4*s.bb))<=(s.yVal-(4*s.aa))))\/(((s.yVal-(4*s.aa))=((4*s.C-(4*s.aa))-(4*s.bb)))/\((s.yVal-(4*s.aa))<=(s.f-(4*s.bb)))))):0<=(4*s.aa+(((-4)*s.bb)+(((-1)*s.yVal)+s.f)))\/0<=(((-4)*s.aa)+(((-1)*s.f)+4*s.C))\/False:=by omega
theorem tjcl16 {s:Site} (h:((524*s.G+1024*s.i+((-932)*s.H)+((-494)*s.b)+((-7)*s.a)+((-17)*s.j)+((-213)*s.d)+((-1024)*s.R)+(250*(2*s.K))+((-517)*s.L)+(7*(s.a%2))+((-247)*(s.d+2*s.C))+500*s.D) < 0)):0<=((-1)+(((-1024)*s.i)+(494*s.b+(932*s.H+(((-524)*s.G)+(17*s.j+(460*s.d+(((-500)*s.K)+(517*s.L+(1024*s.R+(494*s.C+(((-500)*s.D)+(14*(s.a/2))))))))))))))\/False:=by omega
theorem tjcl17 {s:Site} (h:((((s.f+s.u)%2)=0)\/((s.f+s.u)<=(-127))\/((s.f+s.u)>=1))):0<=(((-1)*s.f)+(((-1)*s.u)+(2*((s.f+s.u)/2))))\/0<=((-127)+(((-1)*s.f)+((-1)*s.u)))\/0<=((-1)+(s.f+s.u))\/False:=by omega
theorem tjcl18 {s:Site} (h:((((s.f+s.u)%2)=0)\/((((s.f+s.u)-1)%128)=0))):0<=(((-1)*s.f)+(((-1)*s.u)+(2*((s.f+s.u)/2))))\/0<=(1+(((-1)*s.f)+(((-1)*s.u)+(128*(((s.f+s.u)-1)/128)))))\/False:=by omega
theorem tjcl19 (s:Site):0<=((-1)+(s.f+(s.u+((-128)*(((s.f+s.u)-1)/128)))))\/False:=by omega
theorem tjcl20 {s:Site} (h:((((-791)*s.G)+1024*s.i+((-1024)*s.H)+231*s.b+127*s.j+770*s.d+689*s.R+(51*(2*s.K))+127*s.L+(1024*(s.d+2*s.C))+102*s.y0+25*s.zc) < 0)):0<=((-1)+(((-1024)*s.i)+(((-231)*s.b)+(1024*s.H+(791*s.G+(((-127)*s.j)+(((-1794)*s.d)+(((-102)*s.K)+(((-127)*s.L)+(((-689)*s.R)+(((-2048)*s.C)+(((-25)*s.zc)+((-102)*s.y0)))))))))))))\/False:=by omega
theorem tjcl21 {s:Site} (h:(s.zc=(s.G-(s.G%1024)))):0<=(((-1)*s.zc)+(1024*(s.G/1024)))\/False:=by omega
theorem tjcl22 {s:Site} (h:(s.zc=(s.G-(s.G%1024)))):0<=(s.zc+((-1024)*(s.G/1024)))\/False:=by omega
theorem tjcl23 {s:Site} (h:(s.ht4=128)):0<=(128+((-1)*s.ht4))\/False:=by omega
theorem tjcl24 {s:Site} (h:(s.ht4=128)):0<=((-128)+s.ht4)\/False:=by omega
theorem tjcl25 {s:Site} (h:(s.ht=512)):0<=(512+((-1)*s.ht))\/False:=by omega
theorem tjcl26 {s:Site} (h:((((-821)*s.G)+1024*s.i+((-1024)*s.H)+((-303)*s.b)+148*s.j+728*s.d+721*s.R+(50*(2*s.K))+148*s.L+(1024*(s.d+2*s.C))+100*s.y0+25*s.zc) < 0)):0<=((-1)+(((-1024)*s.i)+(303*s.b+(1024*s.H+(821*s.G+(((-148)*s.j)+(((-1752)*s.d)+(((-100)*s.K)+(((-148)*s.L)+(((-721)*s.R)+(((-2048)*s.C)+(((-25)*s.zc)+((-100)*s.y0)))))))))))))\/False:=by omega
theorem tjcl27 {s:Site} (h:((s.G%1024)=0)):0<=(((-1)*s.G)+(1024*(s.G/1024)))\/False:=by omega
theorem tjcl28 (s:Site):0<=(s.G+((-1024)*(s.G/1024)))\/False:=by omega
theorem tjcl29 {s:Site} (h:(s.ht>=1024)):0<=((-1024)+s.ht)\/False:=by omega
theorem tjcl30 {s:Site} (h:((((s.f+s.u)+s.y0)<=(s.G+((-4)*s.ht4)))\/(((s.f+s.u)+s.y0)>=(s.G+((-2)*s.ht4))))):0<=(s.G+(((-1)*s.f)+(((-1)*s.u)+(((-4)*s.ht4)+((-1)*s.y0)))))\/0<=(((-1)*s.G)+(s.f+(s.u+(2*s.ht4+s.y0))))\/False:=by omega
theorem tjcl31 {s:Site} (h:((s.G<=5*s.ht)\/(s.G>=6*s.ht))):0<=(((-1)*s.G)+5*s.ht)\/0<=(s.G+((-6)*s.ht))\/False:=by omega
theorem tjcl32 {s:Site} (h:(((s.G=0)/\((s.G-s.R)<=((s.j+2*s.C)+s.i))/\(((s.G-s.R) < 0)->((-(s.G-s.R))<=s.K))/\((s.H=1)->(((s.j+2*s.C)>=2)/\((s.G-s.R)<=0)/\(((s.G-s.R) < 0)->((1-(s.G-s.R))<=s.K))))/\(((-((s.K-(s.j+2*s.C))+(s.G-s.R)))<=1*s.D)\/(((s.K-(s.j+2*s.C))+(s.G-s.R))<=1*s.D)))\/((s.G>=4)/\(s.bb=0)/\((s.H=1)->(s.f=1))/\(((s.G<=(s.j+2*s.C))/\((2*s.G<=((s.G-s.R)+(s.j+2*s.C)))\/((2*s.G-s.i)<=(s.j+2*s.C)))/\((5*s.G<=(4*(s.j+2*s.C)))\/(2*s.G<=((s.G-s.R)+(s.j+2*s.C))))/\(((s.G-s.R)<=((s.j+2*s.C)+s.i))\/((s.G-s.R)=((2*s.G+s.a)-(s.j+2*s.C))))/\((s.G-s.R)<=((2*(s.j+2*s.C))+s.i)))\/((s.K=((s.j+2*s.C)-(s.G-s.R)))/\((s.G-(1*s.D))<=((s.j+2*s.C)+s.i))/\((s.H=1)->((s.j+2*s.C)>=2))/\(s.u=0)/\(s.n > 0)/\(((((s.a+2*s.G)-(s.G-s.R))-(s.j+2*s.C))<=1*s.n)\/(((2*s.G-(s.j+2*s.C))-s.i)<=2*s.n)))\/(((s.G-s.R)=((2*s.G+s.a)-(s.j+2*s.C)))/\((s.G-s.R)<=(((2*(s.j+2*s.C))+s.i)-(4*s.H)))/\((5*(s.G-s.R))<=((((4*s.G+(4*(s.j+2*s.C)))-(2*s.f))+5*s.i)+2))/\((s.H=1)->(s.a=1))))))):0<=((-1)*s.G)\/0<=(s.i+(((-1)*s.G)+(2*s.j+(s.R+4*s.C))))\/((-1)*s.n) < 0\/0<=(s.i+(((-4)*s.H)+(((-1)*s.G)+(2*s.j+(s.R+4*s.C)))))\/False:=by rcases h with h | ⟨h0,h1,h2,h3|h3|h3⟩ <;> omega
end TJoinCutCl
end ProximityPrize.SubmissionBinaryLower.ucl.Bill77
theorem zpc {i k:ℤ} (h:-i<=k):0<=k+i:=by omega
theorem wqw {e r:ℤ} (h:(r-e)%2=0):r-e<=2*((r-e)/2)/\2*((r-e)/2)<=r-e:=by omega
theorem wrU {D u:ℤ} (h:-(u%2)<=D):-1<=D:=by omega
theorem zGs {g:ℤ} (h:g=0):0<=g/\g<=0:=by omega
theorem ziI {D u:ℤ} (h:-(u%2)<=D):2*(u/2)-u<=D:=by omega
theorem zpk {z:ℤ} (h:z=0):0<=z/\z<=0:=by omega
theorem woa {i:ℤ} (h:0<=i):(-1)*i<=0:=by omega
theorem woc {b:ℤ} (h:0<=b):(-1)*b<=0:=by omega
theorem wsX {b i:ℤ} (h:b<=i):b+(-1)*i<=0:=by omega
theorem wn9 {v:ℤ} (h:0<=v):(-1)*v<=0:=by omega
theorem wmw {i v:ℤ} (h:i+v<=1):(-1)+i+v<=0:=by omega
theorem wnu {e:ℤ} (h:e<=1):(-1)+e<=0:=by omega
theorem wxQ {r:ℤ} (h:0<=r):(-1)*r<=0:=by omega
theorem zyS {i k:ℤ} (h:-i<=k):(-1)*i+(-1)*k<=0:=by omega
theorem wly {b i k v w:ℤ} (h:4*v-3*i+b<=2*k-w):b+(-3)*i+(-2)*k+(4)*v+w<=0:=by omega
theorem wlr {a:ℤ} (h:0<=a):(-1)*a<=0:=by omega
theorem wpp {D u:ℤ} (h:-(u%2)<=D):(-1)+(-1)*D<=0:=by omega
theorem zxs {g:ℤ} (h:g=0):(-1)*g<=0:=by omega
theorem zvL {g:ℤ} (h:g=0):g<=0:=by omega
theorem zvX {i r w:ℤ} (h:w<=r+i):(-1)*i+(-1)*r+w<=0:=by omega
theorem wlx {cr:ℤ} (h:0<=cr):(-1)*cr<=0:=by omega
theorem wlE {mark:ℤ} (h:0<=mark):(-1)*mark<=0:=by omega
theorem wls {pure:ℤ} (h:0<=pure):(-1)*pure<=0:=by omega
theorem wpn {z:ℤ} (h:0<=z):(-1)*z<=0:=by omega
theorem wxx {z:ℤ} (h:z=0):z<=0:=by omega
theorem zg2 {fer i:ℤ} (h:-i<=fer):(-1)*fer+(-1)*i<=0:=by omega
theorem zgm {fer r:ℤ} (h:fer<=r):fer+(-1)*r<=0:=by omega
theorem znz {e:ℤ} (h:0<=e):(-1)*e<=0:=by omega
theorem wu6 {M a fer sy:ℤ} (h:a+M=2*fer+sy):(-1)*M+(-1)*a+(2)*fer+sy<=0:=by omega
theorem wvk {M a fer sy:ℤ} (h:a+M=2*fer+sy):M+a+(-2)*fer+(-1)*sy<=0:=by omega
theorem wu2 {sy:ℤ} (h:0<=sy):(-1)*sy<=0:=by omega
theorem wvf {sy:ℤ} (h:sy<=1):(-1)+sy<=0:=by omega
theorem wxX {out:ℤ} (h:0<=out):(-1)*out<=0:=by omega
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
open ugh
section
open ube ufC BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1600000
local notation "K" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure K
local notation "E" =>FractionRing K[X]
local notation "EL" =>FractionRing L[X]
local notation "ext" =>extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
theorem uDCN (input:NativeInputs A r)
 (J e:K[X]) (Jn:J≠0) (en:e≠0)
 (gPow:A.secondG B=J^(2^3)) (dPow:B.den=e^(2^3)) (S:Finset L):
 let y:=yDegree (terminalCoordinates A B r)
 let j8:ℚ:=ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S
 j8<=y/\(y<=28672\/38464<=y\/y<=4*((terminalCoordinates A B r 18-terminalCoordinates A B r 19)/2)+1728\/5*j8<=71546+2*y):=by
 dsimp only
 have num:2^3*J.natDegree=524288+B.den.natDegree:=by
  have d:=(A.uln B input.bn input.width).2
  rw[gPow,natDegree_pow] at d
  exact d
 rw[<-umx (A:=A) (B:=B) (r:=r)]
 obtain ⟨dir,cover⟩:=ucG.uCRW (ucG.A73.uCbS _) A B J e Jn en gPow dPow num S
 refine ⟨by exact_mod_cast dir,?_⟩
 rcases cover with lo|hi|bg|⟨_,_,_,cut⟩
 ·left;exact_mod_cast lo
 ·right;left;exact_mod_cast hi
 ·right;right;left
  rw[<-uqq (A:=A) (B:=B) (r:=r)]
  exact_mod_cast bg
 ·right;right;right;exact_mod_cast cut
theorem uCAS (input:NativeInputs A r)
 (J e:K[X]) (Jn:J≠0) (en:e≠0)
 (gPow:A.secondG B=J^(2^3)) (dPow:B.den=e^(2^3)) (S:Finset L):
 let y:=yDegree (terminalCoordinates A B r)
 59920<=y\/(96:ℚ)*ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S<=2097152+33*y+8*((terminalCoordinates A B r 18-terminalCoordinates A B r 19)/2):=by
 dsimp only
 have num:2^3*J.natDegree=524288+B.den.natDegree:=by
  have d:=(A.uln B input.bn input.width).2
  rw[gPow,natDegree_pow] at d
  exact d
 rw[<-umx (A:=A) (B:=B) (r:=r)]
 rcases ucG.uCRQ A B J e Jn en gPow dPow num S with high|low
 ·left;exact_mod_cast high.2
 ·right
  have qt:=Int.cast_le (R:=ℚ).mpr low.2
  push_cast at qt
  rw[uqq (A:=A) (B:=B) (r:=r)] at qt
  exact qt
theorem Fsz (input:NativeInputs A r)
 (J e:K[X]) (Jn:J≠0) (en:e≠0)
 (gPow:A.secondG B=J^(2^3)) (dPow:B.den=e^(2^3)) (S:Finset L):
 let y:=yDegree (terminalCoordinates A B r)
 (59920<=y/\2097152<=34*y+4*((terminalCoordinates A B r 18-terminalCoordinates A B r 19)/2))\/(96:ℚ)*ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S<=2097152+33*y+8*((terminalCoordinates A B r 18-terminalCoordinates A B r 19)/2):=by
 dsimp only
 have num:2^3*J.natDegree=524288+B.den.natDegree:=by
  have d:=(A.uln B input.bn input.width).2
  rw[gPow,natDegree_pow] at d
  exact d
 rw[<-umx (A:=A) (B:=B) (r:=r)]
 rcases ucG.uCRQ A B J e Jn en gPow dPow num S with high|low
 ·left
  constructor
  ·exact_mod_cast high.2
  have qt:=Int.cast_le (R:=ℚ).mpr high.1
  push_cast at qt
  rw[uqq (A:=A) (B:=B) (r:=r)] at qt
  exact qt
 ·right
  have qt:=Int.cast_le (R:=ℚ).mpr low.2
  push_cast at qt
  rw[uqq (A:=A) (B:=B) (r:=r)] at qt
  exact qt
theorem uBT4 (input:NativeInputs A r)
 (J e:K[X]) (Jn:J≠0) (en:e≠0)
 (gPow:A.secondG B=J^(2^3)) (dPow:B.den=e^(2^3)) (wn:(J*e).derivative≠0) (S:Finset L):
 let y:=yDegree (terminalCoordinates A B r)
 (8*65351<=8*y+(terminalCoordinates A B r 18-terminalCoordinates A B r 19)/2)\/(96:ℚ)*ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S<=2097152+33*y+12*((terminalCoordinates A B r 18-terminalCoordinates A B r 19)/2):=by
 dsimp only
 have num:2^3*J.natDegree=524288+B.den.natDegree:=by
  have d:=(A.uln B input.bn input.width).2
  rw[gPow,natDegree_pow] at d
  exact d
 rw[<-umx (A:=A) (B:=B) (r:=r)]
 rcases ucG.uCRR A B J e Jn en gPow dPow num wn S with high|low
 ·left
  rw[<-uqq (A:=A) (B:=B) (r:=r)]
  exact_mod_cast high
 ·right
  have qt:=Int.cast_le (R:=ℚ).mpr low
  push_cast at qt
  rw[uqq (A:=A) (B:=B) (r:=r)] at qt
  exact qt
open ucn in
theorem FFt (D:ubN) (x:K):
 (D.f0.map (evalRingHom x)).coeff 3=(D.gj 1).derivative.eval x/\
 (D.f0.map (evalRingHom x)).coeff 5=(D.gj 2).derivative.eval x:=by
 have a3:D.f0.coeff 3=(D.gj 1).derivative:=(D.uqE 1).trans (ucP.ulj D 1).symm
 have a5:D.f0.coeff 5=(D.gj 2).derivative:=(D.uqE 2).trans (ucP.ulj D 2).symm
 rw[coeff_map,coeff_map,a3,a5]
 exact ⟨rfl,rfl⟩
theorem uAt2 (v:K[X]) (x:K) (n:v≠0) (h:2<=v.rootMultiplicity x):
 v.eval x=0/\v.derivative.eval x=0:=by
 refine ⟨(rootMultiplicity_pos n).mp (by omega),?_⟩
 by_cases z:v.derivative=0
 ·rw[z,eval_zero]
 have r:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero v x z
 exact (rootMultiplicity_pos z).mp (by omega)
noncomputable def jZe (D:ubN):Finset L:=
 (urW D).map
  ⟨fun i =>(algebraMap K L) (BinaryIRSProfile.domain i),fun _ _ h =>
   BinaryIRSProfile.domain.injective ((algebraMap K L).injective h)⟩
noncomputable def u4H (D:ubN) (x:L):ℤ:=
 if x∈jZe D then 1 else 0
theorem qzd (S:Finset L):
 ((∑ x∈S,u4H D x:ℤ):ℚ)<=terminalCoordinates A B r 20:=by
 unfold u4H
 rw[<- Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 have sub:S.filter (·∈jZe D)⊆jZe D:=
  fun _ h =>(Finset.mem_filter.mp h).2
 have le:=Finset.card_le_card sub
 have eq:(jZe D).card=(urW D).card:=by
  rw[jZe,Finset.card_map]
 rw[eq] at le
 change _<=((urW D).card:ℚ)
 exact_mod_cast le
theorem qp9 (data:A.TerminalData B r) (input:NativeInputs A r) (x:L)
 (hg:0<ord x (ext (planeMap (A.secondG B)))) (he:ord x (ext (A.terminalY B))=1)
 (ha:0<ord x (ext (planeMap (D.gj 2)))) (hi:ucY D x=0) (hv:udQ D x=0):
 1<=u4H D x:=by
 obtain ⟨kind,atSite⟩:=ujT D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x atSite
 obtain ⟨me,ai,av⟩:=atSite.site_values
 rw[ai] at hi
 rw[av] at hv
 cases atSite with
 | exterior away =>
  have no:ord x (ext (A.terminalY B))=0:=pr.exteriorY1 rfl hg
  exact False.elim (zero_ne_one (no.symm.trans he))
 | high i atNode two reg =>
  have no:ord x (ext (planeMap (D.gj 2)))=0:=pr.high_leading rfl
  exact False.elim ((ne_of_gt ha) no)
 | exception i atNode ex =>
  let pnt:=data.pointNumbers x m
  change TerminalPointRows .exception pnt at pr
  change pnt.finalSource=1 at he
  change 0<pnt.leading at ha
  have step:2<=pnt.leading\/1<=pnt.middle:=by
   have c:0<=pnt.firstCoefficient:=by simpa [TerminalSiteKind.lowAllowance] using pr.uiX
   have odd:=pr.second_factor
   have split:=pr.first_factor
   have bit:=pr.first_source_simple
   clear*-ha c odd split he bit
   omega
  have native:i∈ujU D:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,ex⟩
  rw[urY] at native
  have cond:i∈urW D:=by
   obtain ⟨two,bad⟩:=(Finset.mem_filter.mp native).2
   refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,two,bad,?_⟩
   rcases step with high|high
   ·right
    have lead:2<=(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i):=by
     change 2<=ord x (ext (planeMap (D.gj 2))) at high
     rw[atNode,ucj,<-eq_rootMultiplicity_map (algebraMap K L).injective] at high
     exact_mod_cast high
    exact (FFt D _).2.trans (uAt2 _ _ D.ucc lead).2
   ·left
    have mid:2<=(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i):=by
     change 1<=ord x (ext (planeMap (D.gj 1)))-ord x (ext (planeMap Ndom)) at high
     change ord x (ext (planeMap Ndom))=1 at me
     rw[me,atNode,ucj,<-eq_rootMultiplicity_map (algebraMap K L).injective] at high
     omega
    exact (FFt D _).1.trans (uAt2 _ _ input.bn mid).2
  have mem:x∈jZe D:=Finset.mem_map.mpr ⟨i,cond,atNode.symm⟩
  simp only[u4H,if_pos mem,le_refl]
 | one i atNode one =>exact False.elim (one_ne_zero (show (1:ℤ)=0 from hi))
 | zero i atNode zero =>exact False.elim (one_ne_zero (show (1:ℤ)=0 from hi))
 | three i atNode three =>exact False.elim (one_ne_zero (show (1:ℤ)=0 from hv))
theorem xOC {strong:Bool} {j l:ℕ} {i b v k r e w g a z u n d:ℤ}
 (ft:EFrame strong j l i b v k r e w g a z u n d)
 (src:g=0->(i=1\/v=1)->e=0):
 g=0->e=1->i+v=0:=by
 obtain ⟨ii,_,_,vn,iv,_⟩:=ft.st
 intro g0 he
 have o:=src g0
 clear*-o ii vn iv he
 omega
theorem zAK (data:A.TerminalData B r) (x:L) {kind:TerminalSiteKind} {m:ℤ}
 (atx:TerminalSiteAt D x kind) (pr:TerminalPointRows kind (data.pointNumbers x m)):
 let n:=data.pointNumbers x m
 let t:=2*n.terminalDenominator+n.finalSource
 (n.firstCoefficient<t->0<n.secondNumerator->n.finalSource=0->t<2*n.secondNumerator->n.initialSource=0)/\
 (n.firstCoefficient<t->0<n.secondNumerator->n.finalSource=1->t<2*n.secondNumerator+kind.lowAllowance-1->n.initialSource=1):=by
 intro n t
 have p (hl:n.firstCoefficient<t) (hg:0<n.secondNumerator):0<n.firstNumerator:=by
  have ss:n.firstCoefficient=2*n.secondCoefficient+n.finalSource:=pr.second_factor
  have dd:n.terminalDenominator=n.secondCoefficient+n.crossPolynomial:=pr.D_eq
  have cd:n.secondNumerator=0\/n.secondDenominator=0:=pr.coprime_second
  have cc:min n.crossPolynomial (n.secondNumerator+n.firstDenominator)<=n.firstNumerator+n.secondDenominator:=pr.cross_upper_first
  have fd:0<=n.firstDenominator:=pr.first_denominator_nonneg
  unfold t at hl
  clear*-hl hg ss dd cd cc fd;omega
 constructor
 ·intro hl hg e0 _
  exact uCcH data x m atx pr hg e0 (p hl hg)
 intro hl hg e1 _
 have node:kind.isNode=1:=by
  have cases0:kind.isNode=0\/kind.isNode=1:=by cases kind<;>decide
  exact cases0.resolve_left (fun no=>one_ne_zero (e1.symm.trans (pr.exteriorY1 no hg)))
 exact (pr.originY node).trans (if_pos (p hl hg))
def wl4 (b k r w g a:ℤ):ℤ:=
 if b=1/\k=6/\r=7/\w=13/\g=8/\a=4 then 1 else 0
def wk2 (i v k r e w g a:ℤ):ℤ:=
 if i=0/\v=0/\k=7/\r=7/\e=1/\w=12/\g=8/\a=3 then 1 else 0
def wkj (k r e g a:ℤ):ℤ:=
 if k=7/\r=6/\e=0/\g=8/\a=1 then 1 else 0
theorem qia {i b v k r e w g a z u n d:ℤ}
 (ft:EFrame false 3 2 i b v k r e w g a z u n d):
 let M:=wl4 b k r w g a
 let P:=wk2 i v k r e w g a
 let O:=wkj k r e g a
 0<=M/\0<=P/\0<=O/\4*M+2*P<=a-a%2/\
  4*v-3*i+b+M+2*P+3*O<=2*k-w:=by
 intro M P O
 have outerBound (hk:k=7) (hr:r=6) (he:e=0) (hg:g=8) (ha:a=1):w<=11/\v=0:=by
  have vn:=ft.st.vn
  rcases ft.cases with ⟨h0,_⟩|⟨_,_,hv,far|near|large⟩
  ·omega
  ·obtain ⟨small,_⟩:=far
   have hvn:v≠1:=by intro h;have:=hv h;omega
   have hi:=ft.st.iv
   have ii:=ft.st.ii
   omega
  ·obtain ⟨eq,_⟩:=near
   have hvn:v≠1:=by intro h;have:=hv h;omega
   have hi:=ft.st.iv
   have ii:=ft.st.ii
   omega
  ·obtain ⟨eq,_⟩:=large
   have hvn:v≠1:=by intro h;have:=hv h;omega
   have hi:=ft.st.iv
   have ii:=ft.st.ii
   omega
 have ii:=ft.st.ii
 have bi:=ft.st.bi
 have vn:=ft.st.vn
 have iv:=ft.st.iv
 have ss:=ft.st.so
 have an:=ft.an
 dsimp only [M,P,O,wl4,wk2,wkj]
 split<;>split<;>split
 all_goals first | omega | (rename_i h;have ho:=outerBound h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2;omega)
section
set_option maxHeartbeats 7500000
set_option maxRecDepth 10000
variable {i b v k r e w g a z u n D M cr mark pure out fer sy ch:ℤ}
open Int.Internal.Linear.Expr renaming var-> qV
open Int.Internal.Linear.Expr renaming mulL-> qM
open Int.Internal.Linear.Expr renaming add-> qA
open Int.Internal.Linear.Expr renaming num-> qN
open ugQ.Formula renaming le-> qL
open ugQ.Formula renaming alt-> qD
open ugQ.Formula renaming both-> qB
open ugQ.Proof renaming step-> qS
open ugQ.Proof renaming sum-> qT
open Lean.RArray renaming branch-> qR
open Lean.RArray renaming leaf-> qF
private noncomputable def zU4:Lean.RArray ugQ.Formula:=(qR 22 (qR 11 (qR 5 (qR 2 (qR 1 (qF (qL (qM (-1) (qV 0)) (qN 0))) (qF (qL (qM (-1) (qV 1)) (qN 0)))) (qR 3 (qF (qL (qA (qV 1) (qM (-1) (qV 0))) (qN 0))) (qR 4 (qF (qL (qM (-1) (qV 2)) (qN 0))) (qF (qL (qA (qA (qN (-1)) (qV 0)) (qV 2)) (qN 0)))))) (qR 8 (qR 6 (qF (qL (qA (qN (-1)) (qV 5)) (qN 0))) (qR 7 (qF (qL (qA (qA (qM (2) (qV 21)) (qV 5)) (qM (-1) (qV 4))) (qN 0))) (qF (qL (qA (qA (qM (-2) (qV 21)) (qM (-1) (qV 5))) (qV 4)) (qN 0))))) (qR 9 (qF (qL (qM (-1) (qV 4)) (qN 0))) (qR 10 (qF (qL (qA (qM (-1) (qV 0)) (qM (-1) (qV 3))) (qN 0))) (qF (qL (qA (qA (qA (qA (qV 1) (qM (-3) (qV 0))) (qM (-2) (qV 3))) (qM (4) (qV 2))) (qV 6)) (qN 0))))))) (qR 16 (qR 13 (qR 12 (qF (qL (qM (-1) (qV 8)) (qN 0))) (qF (qL (qA (qM (8) (qV 22)) (qM (-1) (qV 9))) (qN 0)))) (qR 14 (qF (qL (qA (qM (-8) (qV 22)) (qV 9)) (qN 0))) (qR 15 (qF (qL (qA (qA (qA (qA (qV 3) (qM (-1) (qV 4))) (qM (-4) (qV 10))) (qV 6)) (qV 9)) (qN 0))) (qF (qL (qA (qA (qA (qA (qM (-1) (qV 3)) (qV 4)) (qM (4) (qV 10))) (qM (-1) (qV 6))) (qM (-1) (qV 9))) (qN 0)))))) (qR 19 (qR 17 (qF (qL (qA (qN (-1)) (qM (-1) (qV 12))) (qN 0))) (qR 18 (qF (qL (qA (qA (qM (-1) (qV 12)) (qM (2) (qV 23))) (qM (-1) (qV 10))) (qN 0))) (qF (qL (qA (qM (2) (qV 23)) (qM (-1) (qV 10))) (qN 0))))) (qR 20 (qF (qL (qA (qA (qN (-1)) (qM (-2) (qV 23))) (qV 10)) (qN 0))) (qR 21 (qF (qL (qA (qA (qN (-1)) (qV 8)) (qM (-2) (qV 24))) (qN 0))) (qF (qL (qA (qA (qN (-15)) (qM (-16) (qV 26))) (qV 7)) (qN 0)))))))) (qR 33 (qR 27 (qR 24 (qR 23 (qF (qL (qM (-1) (qV 7)) (qN 0))) (qF (qL (qV 7) (qN 0)))) (qR 25 (qF (qL (qA (qA (qM (-1) (qV 0)) (qM (-1) (qV 4))) (qV 6)) (qN 0))) (qR 26 (qF (qL (qM (-1) (qV 17)) (qN 0))) (qF (qL (qM (-1) (qV 18)) (qN 0)))))) (qR 30 (qR 28 (qF (qL (qM (-1) (qV 19)) (qN 0))) (qR 29 (qF (qL (qA (qA (qM (2) (qV 28)) (qV 5)) (qM (-1) (qV 13))) (qN 0))) (qF (qL (qA (qA (qM (-2) (qV 28)) (qM (-1) (qV 5))) (qV 13)) (qN 0))))) (qR 31 (qF (qD (qL (qA (qN (1)) (qV 21)) (qN 0)) (qL (qM (-1) (qV 21)) (qN 0)))) (qR 32 (qF (qD (qL (qA (qN (1)) (qV 24)) (qN 0)) (qL (qM (-1) (qV 24)) (qN 0)))) (qF (qD (qL (qA (qN (1)) (qV 26)) (qN 0)) (qL (qM (-1) (qV 26)) (qN 0)))))))) (qR 39 (qR 36 (qR 34 (qF (qD (qL (qV 2) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 2))) (qN 0)))) (qR 35 (qF (qD (qL (qV 0) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 0))) (qN 0)))) (qF (qD (qL (qV 3) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 3))) (qN 0)))))) (qR 37 (qF (qD (qL (qA (qA (qN (-2)) (qV 21)) (qV 5)) (qN 0)) (qL (qA (qA (qN (3)) (qM (-1) (qV 21))) (qM (-1) (qV 5))) (qN 0)))) (qR 38 (qF (qD (qL (qV 21) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 21))) (qN 0)))) (qF (qD (qL (qA (qV 22) (qM (-1) (qV 23))) (qN 0)) (qL (qA (qA (qN (1)) (qM (-1) (qV 22))) (qV 23)) (qN 0))))))) (qR 42 (qR 40 (qF (qL (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qN (1)) (qM (44) (qV 12))) (qM (-24) (qV 1))) (qM (22) (qV 17))) (qM (2) (qV 24))) (qM (208) (qV 26))) (qM (-29) (qV 5))) (qM (-11) (qV 7))) (qM (127) (qV 0))) (qM (61) (qV 3))) (qM (24) (qV 18))) (qM (8) (qV 19))) (qM (28) (qV 4))) (qM (-122) (qV 2))) (qM (-42) (qV 6))) (qN 0))) (qR 41 (qF (qD (qB (qL (qV 1) (qN 0)) (qL (qM (-1) (qV 1)) (qN 0))) (qB (qL (qA (qN (-1)) (qV 1)) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 1))) (qN 0))))) (qF (qD (qB (qL (qV 2) (qN 0)) (qL (qM (-1) (qV 2)) (qN 0))) (qL (qA (qN (2)) (qM (-1) (qV 4))) (qN 0)))))) (qR 43 (qF (qD (qB (qL (qA (qM (2) (qV 23)) (qM (-1) (qV 10))) (qN 0)) (qL (qA (qM (-2) (qV 23)) (qV 10)) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (2) (qV 23))) (qM (-1) (qV 10))) (qN 0)) (qL (qA (qA (qN (-1)) (qM (-2) (qV 23))) (qV 10)) (qN 0))))) (qR 44 (qF (qL (qA (qA (qN (-1)) (qM (-2) (qV 28))) (qV 13)) (qN 0))) (qF (qD (qB (qL (qA (qM (2) (qV 28)) (qM (-1) (qV 13))) (qN 0)) (qL (qA (qM (-2) (qV 28)) (qV 13)) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (2) (qV 28))) (qM (-1) (qV 13))) (qN 0)) (qL (qA (qA (qN (-1)) (qM (-2) (qV 28))) (qV 13)) (qN 0)))))))))))
private noncomputable def xcP:ugQ.Proof:=(qS 38 (qS 32 (qT 16 3 0x8040082c082a) (qS 31 (qT 13 3 0x40f9050816) (qS 30 (qT 13 4 0x81e204101c80a) (qS 35 (qS 34 (qT 19 19 0x1811090231d03c0207da010160260084e0806c300d05819050300b05c580882c0f0581a2b0283a030c80309802) (qT 19 19 0x5c110581e0103ed0080b0130042704036180682c0c870180582e2c044160782c0d0c8140b01824028580400802)) (qS 36 (qS 41 (qS 37 (qT 19 19 0x38129e829190460207da010160260084e0806c300d058191a8300b05c580882c0f0581a0e01c56028600219000) (qT 19 19 0x2c12858290103ed0080b0130042704036180682c0c870180582e2c044160782c0d0c8140b0182402804010c000)) (qS 42 (qT 20 15 0x2c055108520203ed00400104e0803618034160320b8300b02e2c0221e8141d00a0680218000) (qT 20 19 0x640540e0480103e68040f404c0084e040360c0340b032338300582e160221e81e1e81a0700e0780a3d0080c0043d000))) (qT 20 15 0x210480203ed00400104e0803618034160320b8300b02e2c0201e8141080c2d80a0680218000)))))) (qS 32 (qT 16 3 0x8040082c082a) (qS 31 (qT 13 3 0x40f9050816) (qS 41 (qT 19 18 0x108290103ed0081c0130042704036180682c0c82c17380262c04038070700c070143d0243a028280207000) (qT 20 18 0x108520203ed00405c04c0104e0803618034160320b02e2e0262c0200b81c0b8181e8140b8121d00a0680218000)))))
theorem qMi {i b v k r e w g a z u n D fer M sy ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 dq8 dq9 dq10 dq11:ℤ} (f0L:(-1)*i<=0) (f1L:(-1)*b<=0) (f2L:b+(-1)*i<=0) (f3L:(-1)*v<=0) (f4L:(-1)+i+v<=0) (f6L:(-1)+e<=0) (f7L:(2)*dq0+e+(-1)*r<=0) (f8L:(-2)*dq0+(-1)*e+r<=0) (f9L:(-1)*r<=0) (f10L:(-1)*i+(-1)*k<=0) (f11L:b+(-3)*i+(-2)*k+(4)*v+w<=0) (f12L:(-1)*a<=0) (f14L:(8)*dq1+(-1)*z<=0) (f15L:(-8)*dq1+z<=0) (f16L:k+(-1)*r+(-4)*u+w+z<=0) (f17L:(-1)*k+r+(4)*u+(-1)*w+(-1)*z<=0) (f18L:(-1)+(-1)*D<=0) (f19L:(-1)*D+(2)*dq2+(-1)*u<=0) (f20L:(2)*dq2+(-1)*u<=0) (f21L:(-1)+(-2)*dq2+u<=0) (f23L:(-1)+a+(-2)*dq3<=0) (f26L:(-15)+(-16)*dq5+g<=0) (f27L:(-1)*g<=0) (f28L:g<=0) (f29L:(-1)*i+(-1)*r+w<=0) (f33L:(-1)*cr<=0) (f34L:(-1)*mark<=0) (f35L:(-1)*pure<=0) (f39L:(2)*dq7+e+(-1)*fer<=0) (f40L:(-2)*dq7+(-1)*e+fer<=0) (f52L:(1)+dq0<=0\/(-1)*dq0<=0) (f54L:(1)+dq3<=0\/(-1)*dq3<=0) (f57L:(1)+dq5<=0\/(-1)*dq5<=0) (f72L:v<=0\/(1)+(-1)*v<=0) (f73L:i<=0\/(1)+(-1)*i<=0) (f77L:k<=0\/(1)+(-1)*k<=0) (f84L:(-2)+dq0+e<=0\/(3)+(-1)*dq0+(-1)*e<=0) (f86L:dq0<=0\/(1)+(-1)*dq0<=0) (f92L:dq1+(-1)*dq2<=0\/(1)+(-1)*dq1+dq2<=0) (badL:(1)+(44)*D+(-24)*b+(22)*cr+(2)*dq3+(208)*dq5+(-29)*e+(-11)*g+(127)*i+(61)*k+(24)*mark+(8)*pure+(28)*r+(-122)*v+(-42)*w<=0) (bBitsL:b<=0/\(-1)*b<=0\/(-1)+b<=0/\(1)+(-1)*b<=0) (rBitsL:v<=0/\(-1)*v<=0\/(2)+(-1)*r<=0) (dq2RemL:(2)*dq2+(-1)*u<=0/\(-2)*dq2+u<=0\/(1)+(2)*dq2+(-1)*u<=0/\(-1)+(-2)*dq2+u<=0) (dq7HiL:(-1)+(-2)*dq7+fer<=0) (dq7RemL:(2)*dq7+(-1)*fer<=0/\(-2)*dq7+fer<=0\/(1)+(2)*dq7+(-1)*fer<=0/\(-1)+(-2)*dq7+fer<=0):False:=by
 apply ugQ.sumFalse (qR 16 (qR 8 (qR 4 (qR 2 (qR 1 (qF i) (qF b)) (qR 3 (qF v) (qF k))) (qR 6 (qR 5 (qF r) (qF e)) (qR 7 (qF w) (qF g)))) (qR 12 (qR 10 (qR 9 (qF a) (qF z)) (qR 11 (qF u) (qF n))) (qR 14 (qR 13 (qF D) (qF fer)) (qR 15 (qF M) (qF sy))))) (qR 24 (qR 20 (qR 18 (qR 17 (qF ch) (qF cr)) (qR 19 (qF mark) (qF pure))) (qR 22 (qR 21 (qF out) (qF dq0)) (qR 23 (qF dq1) (qF dq2)))) (qR 28 (qR 26 (qR 25 (qF dq3) (qF dq4)) (qR 27 (qF dq5) (qF dq6))) (qR 30 (qR 29 (qF dq7) (qF dq8)) (qR 31 (qF dq9) (qR 32 (qF dq10) (qF dq11))))))) zU4 xcP
 ·simp only [zU4,ugQ.present,ugQ.seen,Int.Internal.Linear.Expr.denote,Int.Internal.Linear.Var.denote]
  exact ⟨⟨⟨⟨⟨f0L,f1L⟩,⟨f2L,⟨f3L,f4L⟩⟩⟩,⟨⟨f6L,⟨f7L,f8L⟩⟩,⟨f9L,⟨f10L,f11L⟩⟩⟩⟩,⟨⟨⟨f12L,f14L⟩,⟨f15L,⟨f16L,f17L⟩⟩⟩,⟨⟨f18L,⟨f19L,f20L⟩⟩,⟨f21L,⟨f23L,f26L⟩⟩⟩⟩⟩,⟨⟨⟨⟨f27L,f28L⟩,⟨f29L,⟨f33L,f34L⟩⟩⟩,⟨⟨f35L,⟨f39L,f40L⟩⟩,⟨f52L,⟨f54L,f57L⟩⟩⟩⟩,⟨⟨⟨f72L,⟨f73L,f77L⟩⟩,⟨f84L,⟨f86L,f92L⟩⟩⟩,⟨⟨badL,⟨bBitsL,rBitsL⟩⟩,⟨dq2RemL,⟨dq7HiL,dq7RemL⟩⟩⟩⟩⟩⟩
 ·decide +kernel
private noncomputable def zUZ:Lean.RArray ugQ.Formula:=(qR 22 (qR 11 (qR 5 (qR 2 (qR 1 (qF (qL (qM (-1) (qV 0)) (qN 0))) (qF (qL (qM (-1) (qV 1)) (qN 0)))) (qR 3 (qF (qL (qA (qV 1) (qM (-1) (qV 0))) (qN 0))) (qR 4 (qF (qL (qM (-1) (qV 2)) (qN 0))) (qF (qL (qA (qA (qN (-1)) (qV 0)) (qV 2)) (qN 0)))))) (qR 8 (qR 6 (qF (qL (qA (qN (-1)) (qV 5)) (qN 0))) (qR 7 (qF (qL (qA (qA (qM (2) (qV 21)) (qV 5)) (qM (-1) (qV 4))) (qN 0))) (qF (qL (qA (qA (qM (-2) (qV 21)) (qM (-1) (qV 5))) (qV 4)) (qN 0))))) (qR 9 (qF (qL (qA (qA (qA (qA (qV 1) (qM (-3) (qV 0))) (qM (-2) (qV 3))) (qM (4) (qV 2))) (qV 6)) (qN 0))) (qR 10 (qF (qL (qM (-1) (qV 8)) (qN 0))) (qF (qL (qM (-1) (qV 9)) (qN 0))))))) (qR 16 (qR 13 (qR 12 (qF (qL (qA (qM (-8) (qV 22)) (qV 7)) (qN 0))) (qF (qL (qA (qA (qA (qA (qV 3) (qM (-1) (qV 4))) (qM (-4) (qV 10))) (qV 6)) (qV 9)) (qN 0)))) (qR 14 (qF (qL (qA (qA (qA (qA (qM (-1) (qV 3)) (qV 4)) (qM (4) (qV 10))) (qM (-1) (qV 6))) (qM (-1) (qV 9))) (qN 0))) (qR 15 (qF (qL (qA (qN (-1)) (qM (-1) (qV 12))) (qN 0))) (qF (qL (qA (qA (qM (-1) (qV 12)) (qM (2) (qV 23))) (qM (-1) (qV 10))) (qN 0)))))) (qR 19 (qR 17 (qF (qL (qA (qA (qN (-1)) (qM (-2) (qV 23))) (qV 10)) (qN 0))) (qR 18 (qF (qL (qA (qA (qN (-1)) (qV 8)) (qM (-2) (qV 24))) (qN 0))) (qF (qL (qA (qM (4) (qV 25)) (qM (-1) (qV 10))) (qN 0))))) (qR 20 (qF (qL (qA (qA (qN (-3)) (qM (-4) (qV 25))) (qV 10)) (qN 0))) (qR 21 (qF (qL (qA (qA (qN (-1)) (qV 22)) (qM (-2) (qV 26))) (qN 0))) (qF (qL (qA (qN (8)) (qM (-1) (qV 7))) (qN 0)))))))) (qR 33 (qR 27 (qR 24 (qR 23 (qF (qL (qV 9) (qN 0))) (qF (qL (qA (qM (-1) (qV 5)) (qV 2)) (qN 0)))) (qR 25 (qF (qL (qA (qV 7) (qM (-1) (qV 4))) (qN 0))) (qR 26 (qF (qL (qA (qA (qM (-1) (qV 0)) (qM (-2) (qV 4))) (qV 6)) (qN 0))) (qF (qD (qL (qA (qN (-7)) (qV 7)) (qN 0)) (qD (qL (qA (qN (9)) (qM (-1) (qV 7))) (qN 0)) (qD (qL (qA (qN (-7)) (qV 4)) (qN 0)) (qL (qA (qA (qA (qN (-4)) (qM (-1) (qV 0))) (qM (-1) (qV 4))) (qV 6)) (qN 0))))))))) (qR 30 (qR 28 (qF (qL (qM (-1) (qV 17)) (qN 0))) (qR 29 (qF (qL (qM (-1) (qV 18)) (qN 0))) (qF (qL (qM (-1) (qV 19)) (qN 0))))) (qR 31 (qF (qD (qL (qA (qN (-3)) (qV 21)) (qN 0)) (qL (qA (qN (4)) (qM (-1) (qV 21))) (qN 0)))) (qR 32 (qF (qD (qL (qA (qN (-2)) (qV 10)) (qN 0)) (qL (qA (qN (3)) (qM (-1) (qV 10))) (qN 0)))) (qF (qD (qL (qA (qN (1)) (qV 24)) (qN 0)) (qL (qM (-1) (qV 24)) (qN 0)))))))) (qR 38 (qR 35 (qR 34 (qF (qD (qL (qA (qN (-1)) (qV 10)) (qN 0)) (qL (qA (qN (2)) (qM (-1) (qV 10))) (qN 0)))) (qF (qD (qL (qV 23) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 23))) (qN 0))))) (qR 36 (qF (qD (qL (qA (qN (-4)) (qV 21)) (qN 0)) (qL (qA (qN (5)) (qM (-1) (qV 21))) (qN 0)))) (qR 37 (qF (qD (qL (qV 2) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 2))) (qN 0)))) (qF (qD (qL (qA (qN (-12)) (qV 6)) (qN 0)) (qL (qA (qN (13)) (qM (-1) (qV 6))) (qN 0))))))) (qR 41 (qR 39 (qF (qD (qL (qV 25) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 25))) (qN 0)))) (qR 40 (qF (qD (qL (qV 26) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 26))) (qN 0)))) (qF (qD (qL (qV 5) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 5))) (qN 0)))))) (qR 42 (qF (qL (qM (-1) (qV 5)) (qN 0))) (qR 43 (qF (qL (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qN (1)) (qM (44) (qV 12))) (qM (-24) (qV 1))) (qM (22) (qV 17))) (qM (2) (qV 24))) (qM (208) (qV 26))) (qM (-15) (qV 5))) (qM (-11) (qV 7))) (qM (127) (qV 0))) (qM (61) (qV 3))) (qM (24) (qV 18))) (qM (8) (qV 19))) (qM (28) (qV 4))) (qM (-122) (qV 2))) (qM (-42) (qV 6))) (qN 0))) (qF (qD (qB (qL (qV 0) (qN 0)) (qL (qM (-1) (qV 0)) (qN 0))) (qB (qL (qA (qN (-1)) (qV 0)) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 0))) (qN 0)))))))))))
private noncomputable def xlX:ugQ.Proof:=(qS 30 (qT 13 5 0x103c41820a901c80a) (qS 32 (qT 13 3 0x4101044812) (qS 33 (qT 20 19 0x2e042030402d03c018540c03a2403821036080300b02a9c0284201c0b818138160b814338101680c170060f80224000) (qS 34 (qT 13 3 0x4111084820) (qS 31 (qT 20 20 0x7003e84044030402d03c018540c03a2403821036080300b02a9c0284201e0b818138160b814338101680c170060f80224000) (qS 26 (qT 12 2 0x83482a) (qS 26 (qS 39 (qT 16 4 0x804e083440280816) (qT 19 15 0x1c013810200105410074600e0b01b0b8320a060c00a1600e060163d0203c028340118000)) (qS 26 (qT 12 3 0x83483082a) (qS 36 (qT 19 18 0x108241e8348407c04100042a0403a180702c0d884160102a6805058070840d068160e0201e028280207000) (qS 37 (qT 19 19 0xce12bd01f01040b207802150201d0c0381606c940b8f4160102a6805058070f40d06816590186002060024b800) (qS 38 (qS 35 (qT 17 12 0x102340130309438482013040602028081008070402830100802) (qT 20 20 0x3d046b804c1f04803040018540c03a24038210360802e0302a9c0282e0264201c0b818138160b814338101e80c0f80224000)) (qT 21 19 0x4201303d068010400042a0100e8180700b036084160040a868050420240b00e0420680d02c0701003c050840200a00828000))))))))))))
theorem qPC {i b v k r e w g a z u n D fer M sy ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 dq8 dq9 dq10:ℤ} (f0L:(-1)*i<=0) (f1L:(-1)*b<=0) (f2L:b+(-1)*i<=0) (f3L:(-1)*v<=0) (f4L:(-1)+i+v<=0) (f5L:(-1)+e<=0) (f6L:(2)*dq0+e+(-1)*r<=0) (f7L:(-2)*dq0+(-1)*e+r<=0) (f8L:b+(-3)*i+(-2)*k+(4)*v+w<=0) (f9L:(-1)*a<=0) (f10L:(-1)*z<=0) (f11L:(-8)*dq1+g<=0) (f12L:k+(-1)*r+(-4)*u+w+z<=0) (f13L:(-1)*k+r+(4)*u+(-1)*w+(-1)*z<=0) (f14L:(-1)+(-1)*D<=0) (f15L:(-1)*D+(2)*dq2+(-1)*u<=0) (f16L:(-1)+(-2)*dq2+u<=0) (f17L:(-1)+a+(-2)*dq3<=0) (f18L:(4)*dq4+(-1)*u<=0) (f19L:(-3)+(-4)*dq4+u<=0) (f20L:(-1)+dq1+(-2)*dq5<=0) (f21L:(8)+(-1)*g<=0) (f22L:z<=0) (f23L:(-1)*e+v<=0) (f24L:g+(-1)*r<=0) (f25L:(-1)*i+(-2)*r+w<=0) (f26L:(-7)+g<=0\/(9)+(-1)*g<=0\/(-7)+r<=0\/(-4)+(-1)*i+(-1)*r+w<=0) (f28L:(-1)*cr<=0) (f29L:(-1)*mark<=0) (f30L:(-1)*pure<=0) (f49L:(-3)+dq0<=0\/(4)+(-1)*dq0<=0) (f50L:(-2)+u<=0\/(3)+(-1)*u<=0) (f51L:(1)+dq3<=0\/(-1)*dq3<=0) (f53L:(-1)+u<=0\/(2)+(-1)*u<=0) (f54L:dq2<=0\/(1)+(-1)*dq2<=0) (f57L:(-4)+dq0<=0\/(5)+(-1)*dq0<=0) (f58L:v<=0\/(1)+(-1)*v<=0) (f63L:(-12)+w<=0\/(13)+(-1)*w<=0) (f64L:dq4<=0\/(1)+(-1)*dq4<=0) (f65L:dq5<=0\/(1)+(-1)*dq5<=0) (f67L:e<=0\/(1)+(-1)*e<=0) (enonL:(-1)*e<=0) (badL:(1)+(44)*D+(-24)*b+(22)*cr+(2)*dq3+(208)*dq5+(-15)*e+(-11)*g+(127)*i+(61)*k+(24)*mark+(8)*pure+(28)*r+(-122)*v+(-42)*w<=0) (iBitsL:i<=0/\(-1)*i<=0\/(-1)+i<=0/\(1)+(-1)*i<=0):False:=by
 apply ugQ.sumFalse (qR 16 (qR 8 (qR 4 (qR 2 (qR 1 (qF i) (qF b)) (qR 3 (qF v) (qF k))) (qR 6 (qR 5 (qF r) (qF e)) (qR 7 (qF w) (qF g)))) (qR 12 (qR 10 (qR 9 (qF a) (qF z)) (qR 11 (qF u) (qF n))) (qR 14 (qR 13 (qF D) (qF fer)) (qR 15 (qF M) (qF sy))))) (qR 24 (qR 20 (qR 18 (qR 17 (qF ch) (qF cr)) (qR 19 (qF mark) (qF pure))) (qR 22 (qR 21 (qF out) (qF dq0)) (qR 23 (qF dq1) (qF dq2)))) (qR 28 (qR 26 (qR 25 (qF dq3) (qF dq4)) (qR 27 (qF dq5) (qF dq6))) (qR 30 (qR 29 (qF dq7) (qF dq8)) (qR 31 (qF dq9) (qF dq10)))))) zUZ xlX
 ·simp only [zUZ,ugQ.present,ugQ.seen,Int.Internal.Linear.Expr.denote,Int.Internal.Linear.Var.denote]
  exact ⟨⟨⟨⟨⟨f0L,f1L⟩,⟨f2L,⟨f3L,f4L⟩⟩⟩,⟨⟨f5L,⟨f6L,f7L⟩⟩,⟨f8L,⟨f9L,f10L⟩⟩⟩⟩,⟨⟨⟨f11L,f12L⟩,⟨f13L,⟨f14L,f15L⟩⟩⟩,⟨⟨f16L,⟨f17L,f18L⟩⟩,⟨f19L,⟨f20L,f21L⟩⟩⟩⟩⟩,⟨⟨⟨⟨f22L,f23L⟩,⟨f24L,⟨f25L,f26L⟩⟩⟩,⟨⟨f28L,⟨f29L,f30L⟩⟩,⟨f49L,⟨f50L,f51L⟩⟩⟩⟩,⟨⟨⟨f53L,f54L⟩,⟨f57L,⟨f58L,f63L⟩⟩⟩,⟨⟨f64L,⟨f65L,f67L⟩⟩,⟨enonL,⟨badL,iBitsL⟩⟩⟩⟩⟩⟩
 ·decide +kernel
private noncomputable def zTb:Lean.RArray ugQ.Formula:=(qR 15 (qR 7 (qR 3 (qR 1 (qF (qL (qM (-1) (qV 0)) (qN 0))) (qR 2 (qF (qL (qM (-1) (qV 1)) (qN 0))) (qF (qL (qM (-1) (qV 2)) (qN 0))))) (qR 5 (qR 4 (qF (qL (qM (-1) (qV 4)) (qN 0))) (qF (qL (qA (qA (qA (qA (qV 1) (qM (-3) (qV 0))) (qM (-2) (qV 3))) (qM (4) (qV 2))) (qV 6)) (qN 0)))) (qR 6 (qF (qL (qM (-1) (qV 8)) (qN 0))) (qF (qL (qM (-1) (qV 9)) (qN 0)))))) (qR 11 (qR 9 (qR 8 (qF (qL (qA (qM (8) (qV 21)) (qM (-1) (qV 7))) (qN 0))) (qF (qL (qA (qM (-8) (qV 21)) (qV 7)) (qN 0)))) (qR 10 (qF (qL (qA (qA (qA (qA (qV 3) (qM (-1) (qV 4))) (qM (-4) (qV 10))) (qV 6)) (qV 9)) (qN 0))) (qF (qL (qA (qA (qN (-1)) (qV 8)) (qM (-2) (qV 22))) (qN 0))))) (qR 13 (qR 12 (qF (qL (qA (qA (qN (-1)) (qM (-2) (qV 23))) (qV 11)) (qN 0))) (qF (qL (qA (qA (qN (-1)) (qV 21)) (qM (-2) (qV 24))) (qN 0)))) (qR 14 (qF (qL (qA (qN (1)) (qM (-1) (qV 21))) (qN 0))) (qF (qL (qV 10) (qN 0))))))) (qR 23 (qR 19 (qR 17 (qR 16 (qF (qD (qL (qA (qA (qA (qA (qV 8) (qM (2) (qV 7))) (qM (-4) (qV 11))) (qM (-1) (qV 4))) (qM (-1) (qV 6))) (qN 0)) (qL (qA (qA (qA (qM (2) (qV 7)) (qM (-1) (qV 0))) (qM (-8) (qV 11))) (qM (-1) (qV 4))) (qN 0)))) (qF (qL (qA (qM (-1) (qV 12)) (qM (2) (qV 23))) (qN 0)))) (qR 18 (qF (qL (qM (-1) (qV 17)) (qN 0))) (qF (qL (qM (-1) (qV 18)) (qN 0))))) (qR 21 (qR 20 (qF (qL (qM (-1) (qV 19)) (qN 0))) (qF (qL (qA (qM (-1) (qV 13)) (qM (-1) (qV 0))) (qN 0)))) (qR 22 (qF (qL (qA (qA (qM (2) (qV 25)) (qV 5)) (qM (-1) (qV 13))) (qN 0))) (qF (qL (qA (qV 13) (qM (-1) (qV 4))) (qN 0)))))) (qR 27 (qR 25 (qR 24 (qF (qD (qL (qA (qN (1)) (qV 22)) (qN 0)) (qL (qM (-1) (qV 22)) (qN 0)))) (qF (qD (qL (qA (qN (1)) (qV 25)) (qN 0)) (qL (qM (-1) (qV 25)) (qN 0))))) (qR 26 (qF (qD (qL (qV 23) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 23))) (qN 0)))) (qF (qL (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qN (1)) (qM (44) (qV 12))) (qM (-24) (qV 1))) (qM (22) (qV 17))) (qM (2) (qV 22))) (qM (208) (qV 24))) (qM (-15) (qV 5))) (qM (-11) (qV 7))) (qM (127) (qV 0))) (qM (61) (qV 3))) (qM (24) (qV 18))) (qM (8) (qV 19))) (qM (28) (qV 4))) (qM (-122) (qV 2))) (qM (-42) (qV 6))) (qN 0))))) (qR 29 (qR 28 (qF (qD (qB (qL (qV 0) (qN 0)) (qL (qM (-1) (qV 0)) (qN 0))) (qB (qL (qA (qN (-1)) (qV 0)) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 0))) (qN 0))))) (qF (qL (qA (qM (-1) (qV 8)) (qM (2) (qV 22))) (qN 0)))) (qR 30 (qF (qL (qA (qA (qN (-1)) (qM (-2) (qV 25))) (qV 13)) (qN 0))) (qF (qD (qB (qL (qA (qM (2) (qV 25)) (qM (-1) (qV 13))) (qN 0)) (qL (qA (qM (-2) (qV 25)) (qV 13)) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (2) (qV 25))) (qM (-1) (qV 13))) (qN 0)) (qL (qA (qA (qN (-1)) (qM (-2) (qV 25))) (qV 13)) (qN 0))))))))))
private noncomputable def qWp:ugQ.Proof:=(qS 15 (qT 19 22 0x2c0f0783a010681e0a820130c0241604458080f00e6001a6803058058040a078120b01c1e0303005130080200c3c010380106800) (qS 25 (qT 22 22 0x5900c81e81e05a0e80183405a0a80c026090090210221080802e01c8000689c0183d00580181402e0482c80e02e0300180a0ce0201700403e00805800) (qS 24 (qT 20 22 0x48030840323a83a018341682a240280c0262402421022420202e01c1801a9c018018140b812108100b80c0180a338081e806170040f802) (qS 23 (qT 13 3 0x40b902880a) (qT 20 21 0x302e2d03084032018341e82c1682a080280c0262402421022420202e01c1801a9c0180b812108100b80c33808170040f8021c000)))))
theorem qRy {i b v k r e w g a z u n D fer M sy ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7:ℤ} (f0L:(-1)*i<=0) (f1L:(-1)*b<=0) (f2L:(-1)*v<=0) (f5L:(-1)*r<=0) (f6L:b+(-3)*i+(-2)*k+(4)*v+w<=0) (f7L:(-1)*a<=0) (f8L:(-1)*z<=0) (f9L:(8)*dq0+(-1)*g<=0) (f10L:(-8)*dq0+g<=0) (f11L:k+(-1)*r+(-4)*u+w+z<=0) (f12L:(-1)+a+(-2)*dq1<=0) (f13L:(-1)+(-2)*dq2+n<=0) (f14L:(-1)+dq0+(-2)*dq3<=0) (f15L:(1)+(-1)*dq0<=0) (f16L:u<=0) (f17L:a+(2)*g+(-4)*n+(-1)*r+(-1)*w<=0\/(2)*g+(-1)*i+(-8)*n+(-1)*r<=0) (f18L:(-1)*D+(2)*dq2<=0) (f20L:(-1)*cr<=0) (f21L:(-1)*mark<=0) (f22L:(-1)*pure<=0) (f24L:(-1)*fer+(-1)*i<=0) (f25L:(2)*dq4+e+(-1)*fer<=0) (f27L:fer+(-1)*r<=0) (f31L:(1)+dq1<=0\/(-1)*dq1<=0) (f32L:(1)+dq4<=0\/(-1)*dq4<=0) (f33L:dq2<=0\/(1)+(-1)*dq2<=0) (badL:(1)+(44)*D+(-24)*b+(22)*cr+(2)*dq1+(208)*dq3+(-15)*e+(-11)*g+(127)*i+(61)*k+(24)*mark+(8)*pure+(28)*r+(-122)*v+(-42)*w<=0) (iBitsL:i<=0/\(-1)*i<=0\/(-1)+i<=0/\(1)+(-1)*i<=0) (dq1LoL:(-1)*a+(2)*dq1<=0) (dq4HiL:(-1)+(-2)*dq4+fer<=0) (dq4RemL:(2)*dq4+(-1)*fer<=0/\(-2)*dq4+fer<=0\/(1)+(2)*dq4+(-1)*fer<=0/\(-1)+(-2)*dq4+fer<=0):False:=by
 apply ugQ.sumFalse (qR 14 (qR 7 (qR 3 (qR 1 (qF i) (qR 2 (qF b) (qF v))) (qR 5 (qR 4 (qF k) (qF r)) (qR 6 (qF e) (qF w)))) (qR 10 (qR 8 (qF g) (qR 9 (qF a) (qF z))) (qR 12 (qR 11 (qF u) (qF n)) (qR 13 (qF D) (qF fer))))) (qR 21 (qR 17 (qR 15 (qF M) (qR 16 (qF sy) (qF ch))) (qR 19 (qR 18 (qF cr) (qF mark)) (qR 20 (qF pure) (qF out)))) (qR 25 (qR 23 (qR 22 (qF dq0) (qF dq1)) (qR 24 (qF dq2) (qF dq3))) (qR 27 (qR 26 (qF dq4) (qF dq5)) (qR 28 (qF dq6) (qF dq7)))))) zTb qWp
 ·simp only [zTb,ugQ.present,ugQ.seen,Int.Internal.Linear.Expr.denote,Int.Internal.Linear.Var.denote]
  exact ⟨⟨⟨⟨f0L,⟨f1L,f2L⟩⟩,⟨⟨f5L,f6L⟩,⟨f7L,f8L⟩⟩⟩,⟨⟨⟨f9L,f10L⟩,⟨f11L,f12L⟩⟩,⟨⟨f13L,f14L⟩,⟨f15L,f16L⟩⟩⟩⟩,⟨⟨⟨⟨f17L,f18L⟩,⟨f20L,f21L⟩⟩,⟨⟨f22L,f24L⟩,⟨f25L,f27L⟩⟩⟩,⟨⟨⟨f31L,f32L⟩,⟨f33L,badL⟩⟩,⟨⟨iBitsL,dq1LoL⟩,⟨dq4HiL,dq4RemL⟩⟩⟩⟩⟩
 ·decide +kernel
private noncomputable def zU7:Lean.RArray ugQ.Formula:=(qR 33 (qR 16 (qR 8 (qR 4 (qR 2 (qR 1 (qF (qL (qM (-1) (qV 0)) (qN 0))) (qF (qL (qM (-1) (qV 1)) (qN 0)))) (qR 3 (qF (qL (qA (qV 1) (qM (-1) (qV 0))) (qN 0))) (qF (qL (qM (-1) (qV 2)) (qN 0))))) (qR 6 (qR 5 (qF (qL (qA (qA (qN (-1)) (qV 0)) (qV 2)) (qN 0))) (qF (qL (qA (qN (-1)) (qV 5)) (qN 0)))) (qR 7 (qF (qL (qA (qA (qM (2) (qV 21)) (qV 5)) (qM (-1) (qV 4))) (qN 0))) (qF (qL (qA (qA (qM (-2) (qV 21)) (qM (-1) (qV 5))) (qV 4)) (qN 0)))))) (qR 12 (qR 10 (qR 9 (qF (qL (qA (qA (qA (qA (qV 1) (qM (-3) (qV 0))) (qM (-2) (qV 3))) (qM (4) (qV 2))) (qV 6)) (qN 0))) (qF (qL (qM (-1) (qV 8)) (qN 0)))) (qR 11 (qF (qL (qM (-1) (qV 9)) (qN 0))) (qF (qL (qA (qM (8) (qV 22)) (qM (-1) (qV 7))) (qN 0))))) (qR 14 (qR 13 (qF (qL (qA (qM (-8) (qV 22)) (qV 7)) (qN 0))) (qF (qL (qA (qA (qA (qA (qV 3) (qM (-1) (qV 4))) (qM (-4) (qV 10))) (qV 6)) (qV 9)) (qN 0)))) (qR 15 (qF (qL (qA (qA (qA (qA (qM (-1) (qV 3)) (qV 4)) (qM (4) (qV 10))) (qM (-1) (qV 6))) (qM (-1) (qV 9))) (qN 0))) (qF (qL (qA (qN (-1)) (qM (-1) (qV 12))) (qN 0))))))) (qR 24 (qR 20 (qR 18 (qR 17 (qF (qL (qA (qA (qM (-1) (qV 12)) (qM (2) (qV 23))) (qM (-1) (qV 10))) (qN 0))) (qF (qL (qA (qM (2) (qV 23)) (qM (-1) (qV 10))) (qN 0)))) (qR 19 (qF (qL (qA (qA (qN (-1)) (qM (-2) (qV 23))) (qV 10)) (qN 0))) (qF (qL (qA (qA (qN (-1)) (qV 8)) (qM (-2) (qV 24))) (qN 0))))) (qR 22 (qR 21 (qF (qL (qA (qA (qN (-1)) (qV 22)) (qM (-2) (qV 25))) (qN 0))) (qF (qL (qA (qN (8)) (qM (-1) (qV 7))) (qN 0)))) (qR 23 (qF (qL (qV 9) (qN 0))) (qF (qL (qA (qM (-1) (qV 5)) (qV 2)) (qN 0)))))) (qR 28 (qR 26 (qR 25 (qF (qL (qA (qA (qA (qV 8) (qM (2) (qV 7))) (qM (-1) (qV 4))) (qM (-1) (qV 6))) (qN 0))) (qF (qL (qA (qA (qA (qM (-1) (qV 8)) (qM (-2) (qV 7))) (qV 4)) (qV 6)) (qN 0)))) (qR 27 (qF (qL (qA (qA (qA (qM (-1) (qV 0)) (qM (-2) (qV 4))) (qM (4) (qV 2))) (qV 6)) (qN 0))) (qF (qL (qA (qA (qA (qA (qA (qN (-2)) (qM (2) (qV 5))) (qM (-4) (qV 7))) (qM (-5) (qV 0))) (qM (-4) (qV 4))) (qM (5) (qV 6))) (qN 0))))) (qR 30 (qR 29 (qF (qD (qL (qV 2) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 8))) (qN 0)))) (qF (qD (qL (qV 2) (qN 0)) (qL (qA (qN (-1)) (qV 8)) (qN 0))))) (qR 31 (qF (qD (qL (qA (qN (-7)) (qV 7)) (qN 0)) (qD (qL (qA (qN (9)) (qM (-1) (qV 7))) (qN 0)) (qD (qL (qA (qN (-7)) (qV 4)) (qN 0)) (qL (qA (qA (qA (qN (-4)) (qM (-1) (qV 0))) (qM (-1) (qV 4))) (qV 6)) (qN 0)))))) (qR 32 (qF (qL (qM (-1) (qV 17)) (qN 0))) (qF (qD (qL (qV 7) (qN 0)) (qD (qL (qV 5) (qN 0)) (qD (qL (qA (qN (2)) (qM (-1) (qV 5))) (qN 0)) (qD (qL (qV 8) (qN 0)) (qD (qL (qA (qN (1)) (qV 0)) (qN 0)) (qD (qL (qA (qN (1)) (qM (-1) (qV 0))) (qN 0)) (qD (qL (qA (qN (1)) (qV 2)) (qN 0)) (qD (qL (qA (qN (1)) (qM (-1) (qV 2))) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 17))) (qN 0))))))))))))))))) (qR 50 (qR 41 (qR 37 (qR 35 (qR 34 (qF (qL (qM (-1) (qV 18)) (qN 0))) (qF (qL (qM (-1) (qV 19)) (qN 0)))) (qR 36 (qF (qD (qL (qV 1) (qN 0)) (qD (qL (qA (qN (2)) (qM (-1) (qV 1))) (qN 0)) (qD (qL (qA (qN (-5)) (qV 3)) (qN 0)) (qD (qL (qA (qN (7)) (qM (-1) (qV 3))) (qN 0)) (qD (qL (qA (qN (-6)) (qV 4)) (qN 0)) (qD (qL (qA (qN (8)) (qM (-1) (qV 4))) (qN 0)) (qD (qL (qA (qN (-12)) (qV 6)) (qN 0)) (qD (qL (qA (qN (14)) (qM (-1) (qV 6))) (qN 0)) (qD (qL (qA (qN (-7)) (qV 7)) (qN 0)) (qD (qL (qA (qN (9)) (qM (-1) (qV 7))) (qN 0)) (qD (qL (qA (qN (-3)) (qV 8)) (qN 0)) (qD (qL (qA (qN (5)) (qM (-1) (qV 8))) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 18))) (qN 0))))))))))))))) (qF (qD (qL (qA (qN (1)) (qV 0)) (qN 0)) (qD (qL (qA (qN (1)) (qM (-1) (qV 0))) (qN 0)) (qD (qL (qA (qN (1)) (qV 2)) (qN 0)) (qD (qL (qA (qN (1)) (qM (-1) (qV 2))) (qN 0)) (qD (qL (qA (qN (-6)) (qV 3)) (qN 0)) (qD (qL (qA (qN (8)) (qM (-1) (qV 3))) (qN 0)) (qD (qL (qA (qN (-6)) (qV 4)) (qN 0)) (qD (qL (qA (qN (8)) (qM (-1) (qV 4))) (qN 0)) (qD (qL (qV 5) (qN 0)) (qD (qL (qA (qN (2)) (qM (-1) (qV 5))) (qN 0)) (qD (qL (qA (qN (-11)) (qV 6)) (qN 0)) (qD (qL (qA (qN (13)) (qM (-1) (qV 6))) (qN 0)) (qD (qL (qA (qN (-7)) (qV 7)) (qN 0)) (qD (qL (qA (qN (9)) (qM (-1) (qV 7))) (qN 0)) (qD (qL (qA (qN (-2)) (qV 8)) (qN 0)) (qD (qL (qA (qN (4)) (qM (-1) (qV 8))) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 19))) (qN 0))))))))))))))))))))) (qR 39 (qR 38 (qF (qL (qA (qA (qM (2) (qV 27)) (qV 5)) (qM (-1) (qV 13))) (qN 0))) (qF (qL (qA (qA (qM (-2) (qV 27)) (qM (-1) (qV 5))) (qV 13)) (qN 0)))) (qR 40 (qF (qD (qL (qA (qN (1)) (qV 24)) (qN 0)) (qL (qM (-1) (qV 24)) (qN 0)))) (qF (qD (qL (qV 23) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 23))) (qN 0))))))) (qR 45 (qR 43 (qR 42 (qF (qD (qL (qA (qN (-2)) (qV 10)) (qN 0)) (qL (qA (qN (3)) (qM (-1) (qV 10))) (qN 0)))) (qF (qD (qL (qA (qN (-11)) (qV 6)) (qN 0)) (qL (qA (qN (12)) (qM (-1) (qV 6))) (qN 0))))) (qR 44 (qF (qD (qL (qA (qN (-2)) (qV 8)) (qN 0)) (qL (qA (qN (3)) (qM (-1) (qV 8))) (qN 0)))) (qF (qD (qL (qV 0) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 0))) (qN 0)))))) (qR 47 (qR 46 (qF (qD (qL (qV 25) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 25))) (qN 0)))) (qF (qD (qL (qA (qN (-5)) (qV 3)) (qN 0)) (qL (qA (qN (6)) (qM (-1) (qV 3))) (qN 0))))) (qR 48 (qF (qD (qL (qA (qN (-6)) (qV 4)) (qN 0)) (qL (qA (qN (7)) (qM (-1) (qV 4))) (qN 0)))) (qR 49 (qF (qD (qL (qA (qN (-3)) (qV 21)) (qN 0)) (qL (qA (qN (4)) (qM (-1) (qV 21))) (qN 0)))) (qF (qD (qL (qV 8) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 8))) (qN 0))))))))) (qR 58 (qR 54 (qR 52 (qR 51 (qF (qD (qL (qA (qN (-5)) (qV 4)) (qN 0)) (qL (qA (qN (6)) (qM (-1) (qV 4))) (qN 0)))) (qF (qD (qL (qV 1) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 1))) (qN 0))))) (qR 53 (qF (qD (qL (qA (qN (-2)) (qV 21)) (qN 0)) (qL (qA (qN (3)) (qM (-1) (qV 21))) (qN 0)))) (qF (qD (qL (qA (qN (-1)) (qV 24)) (qN 0)) (qL (qA (qN (2)) (qM (-1) (qV 24))) (qN 0)))))) (qR 56 (qR 55 (qF (qD (qL (qA (qN (-2)) (qV 22)) (qN 0)) (qL (qA (qN (3)) (qM (-1) (qV 22))) (qN 0)))) (qF (qD (qL (qA (qN (-3)) (qV 23)) (qN 0)) (qL (qA (qN (4)) (qM (-1) (qV 23))) (qN 0))))) (qR 57 (qF (qD (qL (qA (qN (-16)) (qV 4)) (qN 0)) (qL (qA (qN (17)) (qM (-1) (qV 4))) (qN 0)))) (qF (qD (qL (qA (qN (-1)) (qV 25)) (qN 0)) (qL (qA (qN (2)) (qM (-1) (qV 25))) (qN 0))))))) (qR 62 (qR 60 (qR 59 (qF (qD (qL (qA (qN (-7)) (qV 21)) (qN 0)) (qL (qA (qN (8)) (qM (-1) (qV 21))) (qN 0)))) (qF (qL (qA (qN (1)) (qM (-1) (qV 7))) (qN 0)))) (qR 61 (qF (qL (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qA (qN (1)) (qM (44) (qV 12))) (qM (-24) (qV 1))) (qM (22) (qV 17))) (qM (2) (qV 24))) (qM (208) (qV 25))) (qM (-15) (qV 5))) (qM (-11) (qV 7))) (qM (127) (qV 0))) (qM (61) (qV 3))) (qM (24) (qV 18))) (qM (8) (qV 19))) (qM (28) (qV 4))) (qM (-122) (qV 2))) (qM (-42) (qV 6))) (qN 0))) (qF (qD (qB (qL (qV 2) (qN 0)) (qL (qM (-1) (qV 2)) (qN 0))) (qB (qL (qA (qN (-1)) (qV 2)) (qN 0)) (qL (qA (qN (1)) (qM (-1) (qV 2))) (qN 0))))))) (qR 64 (qR 63 (qF (qD (qB (qL (qA (qM (2) (qV 23)) (qM (-1) (qV 10))) (qN 0)) (qL (qA (qM (-2) (qV 23)) (qV 10)) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (2) (qV 23))) (qM (-1) (qV 10))) (qN 0)) (qL (qA (qA (qN (-1)) (qM (-2) (qV 23))) (qV 10)) (qN 0))))) (qF (qD (qB (qL (qA (qM (-1) (qV 8)) (qM (2) (qV 24))) (qN 0)) (qL (qA (qV 8) (qM (-2) (qV 24))) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (-1) (qV 8))) (qM (2) (qV 24))) (qN 0)) (qL (qA (qA (qN (-1)) (qV 8)) (qM (-2) (qV 24))) (qN 0)))))) (qR 65 (qF (qL (qA (qM (2) (qV 27)) (qM (-1) (qV 13))) (qN 0))) (qR 66 (qF (qL (qA (qA (qN (-1)) (qM (-2) (qV 27))) (qV 13)) (qN 0))) (qF (qD (qB (qL (qA (qM (2) (qV 27)) (qM (-1) (qV 13))) (qN 0)) (qL (qA (qM (-2) (qV 27)) (qV 13)) (qN 0))) (qB (qL (qA (qA (qN (1)) (qM (2) (qV 27))) (qM (-1) (qV 13))) (qN 0)) (qL (qA (qA (qN (-1)) (qM (-2) (qV 27))) (qV 13)) (qN 0))))))))))))
private noncomputable def xm9:ugQ.Proof:=(qS 39 (qT 13 3 0x413904c812) (qS 48 (qS 40 (qT 16 14 0x805050601830302a4024101a101418120810280e280a180838060802) (qS 41 (qS 47 (qS 44 (qT 15 11 0x616142f40523060c0a880d1014302420410030802) (qS 50 (qT 15 11 0xa19202918306054406880a181210206021c030802) (qS 49 (qS 51 (qS 45 (qT 23 20 0xcc00b403019819c310600640f90b03d0140008270008780080880301080581f03383203d058d900a03201101602003d0381b206003c0503d008) (qT 22 19 0x27005a086190378584301490805001813803078060110480421080f8108302100802201a088050108121b20402d00a11001824802)) (qS 52 (qT 13 4 0x834219101c80a) (qT 18 21 0xf0681419808620e190c8589014ac05004138087810110c0422c0f80832d00a160200e06868180e05110101e0307006))) (qT 15 11 0x618942f40523060c0a880d101410206021c030802)))) (qS 46 (qS 32 (qT 12 2 0x84082a) (qS 32 (qT 13 4 0x420217a0c080e) (qS 32 (qT 12 2 0x84080a) (qS 32 (qS 45 (qT 17 11 0x401681080085c082f101401064082c40140808810381018) (qT 22 19 0x27005a0861790c0524201400604e00c1e0180441201084203e0420c084020088068220140420486c8100b40284400609200837800)) (qS 32 (qT 12 2 0x840800) (qS 32 (qT 18 19 0xc8402c17a4052b0140087810110c0422c0f80832d00a0082658080381a1a060381444040780a1c0185002) (qS 32 (qT 12 2 0x840806) (qS 32 (qT 15 12 0xe080a1720280830105840a9011081c102440418041002) (qT 18 19 0xb0402c17a4052b0140087810110c042020cb40280209960200e06868180e05110101e028700614008c800))))))))) (qS 28 (qT 19 20 0x7a070cc17340292c050180c0021e020220c0421607c020c9a014008262c04052068340c148140c01c36028600233800) (qT 14 10 0x20e085c814a06020c102a2068814403900a)))) (qS 52 (qT 20 18 0x750687a0520104e00878040440c0420b03e338341e82c0102a340281601e1e81c068183a80e4200a910060c004) (qS 45 (qS 42 (qS 47 (qT 20 19 0x1785e33054890687a05200878040440c0420b03e008323d02e1e82c34028008261601e1e81c068184480c0c00433800) (qS 29 (qT 19 18 0x1e81d2d05e660a9e8148043c04044180842c0f804191e82c6805002098b00f1e81c0d0301e028600233800) (qT 24 19 0x4783a06485e8f005a0f405200107800804401804201603e01e83404883203d02c4e002800102602c01e03d01c09c01800f00a018004048800))) (qS 44 (qS 32 (qT 12 2 0x84082a) (qS 32 (qT 18 9 0x10400a1602854801684060020d9002808060200e) (qS 32 (qT 12 2 0x84080a) (qS 32 (qT 18 9 0x1040021601854801680834040c90028080602006) (qS 32 (qT 12 2 0x840800) (qS 32 (qT 12 2 0x840858) (qS 32 (qT 12 2 0x840806) (qS 32 (qT 14 7 0x204021608548180834403900a) (qS 36 (qT 12 2 0x848800) (qS 36 (qT 12 2 0x848858) (qS 36 (qT 12 2 0x848806) (qS 36 (qT 14 7 0x204821608548180834403900a) (qS 36 (qT 18 12 0x4120285806152005a101482060020d8102c400a0101c08060100e) (qS 36 (qS 29 (qT 23 18 0x9881d09884806e081480168098300028780280880f01080a41b00283272805000a0983700f07281801301c0180281e00209b000) (qT 23 18 0x1781d03d04802c080092152f002d01e0680020f00201100c02101e834060064d600a00081302c01e0d603003c0300c002048800)) (qS 36 (qT 18 9 0x20480a1602854801680836040b90028080601006) (qS 36 (qT 13 4 0x424418101c80a) (qS 36 (qT 18 9 0x10480a1602854801684060020d9002808060200e) (qS 36 (qT 12 2 0x84880a) (qS 36 (qT 12 2 0x848854) (qS 36 (qT 18 9 0x28480a162005a101800836400a0201808038100a) (qS 36 (qT 12 2 0x84882a) (qS 36 (qT 16 4 0x848805a40280818) (qS 36 (qT 19 10 0x82402858070a90016810300083602064800a0200c0100e) (qS 36 (qT 16 8 0x28482858906008362830302a480e380a) (qS 29 (qT 24 20 0x7a03a00804801604005485805585496005a0f405207806000107801804202583600103203d02c51802800102602c01e03d01c0a301803c00e018004) (qT 19 10 0x101d02858090a980168041b020320205cc00a0300c01006)))))))))))))))))))))))))) (qS 43 (qT 23 20 0x660ac0ce1633002d0c00680f40a40021e00202200c04201607c0ce0c82c41701e82c6c80500020980b00f01e81c0d90301800300dc0300c004) (qS 46 (qT 16 13 0x305c10568052206008361030202c201c0810100e400860060802) (qS 47 (qT 15 8 0x90bca15841b2830205cc0a94043806) (qS 35 (qS 53 (qT 23 19 0x1981a80602306005e0f90b19801683d0290008780080880301080581f03383203d058d900a019c1301601e03d0381b206003c0503d008) (qT 23 17 0x506a07808c26217102c2c4f005a0380c000a1e00a02203c04206e07c0540d9be01406e01e0df03003803804c05131008)) (qS 35 (qT 12 4 0x846808806804) (qS 35 (qT 12 2 0x84685c) (qS 35 (qT 23 18 0x4c4231cc058a400b404c1800143c0140440780840dc0f80a41b00283272805000a0983700f07281801301c0180289880403c004) (qS 35 (qT 12 2 0x84685e) (qS 35 (qT 13 4 0x423418101c80a) (qS 35 (qT 19 18 0x198232d05ee10b1e8148043c04044180842c0f804191e82c6805002098b00f1e81c0d0301e029e8040c004) (qS 35 (qT 18 10 0xa11a005a101800836400a0201808038100a0a0202806) (qS 35 (qT 12 2 0x84682a) (qS 35 (qT 16 4 0x846805a40280818) (qS 35 (qT 23 19 0xcc1183002f070858cc00b41e81480043c00404401808402c0f819c1901e82c6c80500020980b00f01e81c0d903001e0281e80400c004) (qS 35 (qT 16 9 0x2846906008362830302a480e380a28082806) (qS 53 (qT 23 19 0x1981a80602306005e0e10b19801683d02900087800808802c0f819c1901e82c6c80500ce0980b00f01e81c0d903001e0281e80400c004) (qT 23 17 0x506a07808c262170e4c2c4f005a0380c000a1e00a02203703e02a06cdf00a03700f06f81801c01c0260289880403c004))))))))))))))))))) (qT 22 16 0x9c01684506001813803078060110480421080f8110360ca0c08401e0ca0485b81008a0382d80a04e00815800))))) (qS 40 (qT 20 20 0x5c0503d0600304e018780c044240422103e0802e0302a9c0282e0244201e0b81a138180b814338101e80c1f0060f80224000) (qS 41 (qT 18 20 0x9014ac05058180087810110c0422c0f808320e0bb40280209960200e06868180e05110102c030a80614008c800) (qS 45 (qS 30 (qT 12 2 0x83c82a) (qS 30 (qT 16 4 0x83c805a40280818) (qS 30 (qT 13 5 0x83c83020b9018806) (qS 32 (qT 12 2 0x84082a) (qS 32 (qT 19 18 0x164202103c940a4021e020220c0421607c020c928171282c6805002098b00f1281c0d03018040300206800) (qS 32 (qT 12 2 0x84080a) (qS 32 (qT 24 20 0x4b84001b83c95005a0f405211206000204e00107800804401804201603e04b83207a02e03d02c51002802c01e03d01c0a201808900c01800404b800) (qS 32 (qT 12 2 0x840800) (qS 32 (qT 19 18 0x15c202103c940a4021e020220c0421607c020c89416340280104c58078940e068180c0201e029280406004) (qS 32 (qT 12 2 0x840806) (qS 32 (qS 29 (qT 12 2 0x83a840) (qT 23 20 0x6607406e1033002d07a0521800c00021e00202200c04201607c0ce0c82c41701e82c6c80500020980b00f01e81c0d903018003006002033800)) (qS 29 (qT 19 18 0x1281d0b0404207928148043c0404418084020c89416340280104c58078940e068180c0201e028300206800) (qT 24 20 0x4a83a01604001b83c95005a0f405211206000107800804401804204b83207a02e03d02c51002800102602c01e03d01c0a201808900c01800404b800))))))))))))) (qS 54 (qT 23 16 0x4500d9d40168090270090780900883601086301f0278360bc0606300782280c05e0122250200e00281d40107a000) (qS 55 (qT 22 20 0x4f01b90c06c8201680504e00a1e0140440f01083703e07a0c09e0241b80782781a0860582781407a048600100960284f0060900081d800) (qS 56 (qT 20 19 0x218705806ed005a0204e0107808044180421603e078360b034148300b02c2c0200b01c1481219010160060100203800) (qS 32 (qT 12 2 0x84082a) (qS 32 (qS 57 (qT 22 20 0xd801c8418400b81c0dc06e00a1e0140440f01083703e0360d8028320dc0b81b82cad00a0028261b80801b81c15a0603e81000a0083e800) (qT 21 17 0x10007216820018138060f018044240211080f84f068050305c0142100782e030050122dc082780182700443000)) (qS 32 (qT 12 2 0x84080a) (qS 32 (qS 62 (qT 19 17 0x2c07d100e008138083c0804430084580f81c1b06030d0050b0080680c060123d02020028340112000) (qS 44 (qS 28 (qS 57 (qT 23 20 0x9800e43201f00c0201e806e00409c0041e00402201804202c07c01e0d814c1a01803207a058b200a01601003d01c0b20300b00180c002018000) (qT 22 16 0xc001c81204e0241e048044360108c603e09e0d85e0308a00a18c01e1140605e01244a0403800a0ea0087a000)) (qT 12 2 0x838840)) (qT 19 20 0x320b00410100370204e020f020110c0211603e21068040c82016680282004070078200e0d018390203c029d00304802))) (qS 32 (qT 12 2 0x840800) (qS 32 (qT 19 19 0x6010100370204e020f020110c0211603e0106c3c0d02016680282004070078200e0d0183902038029a00304802) (qS 32 (qT 12 2 0x840806) (qS 32 (qT 19 19 0xe81010037010781008860108b01f1083402064100b34014010262004070078200e0d018390203c028240119000) (qT 21 20 0x210201801b80c09c030780c0221201081d06c060340d0180300b270050300202a00f0300704e0301a0122ac080400281b0042e000)))))))))))))))))
theorem qHJ {i b v k r e w g a z u n D fer M sy ch cr mark pure out dq0 dq1 dq2 dq3 dq4 dq5 dq6 dq7 dq8 dq9 dq10:ℤ} (f0L:(-1)*i<=0) (f1L:(-1)*b<=0) (f2L:b+(-1)*i<=0) (f3L:(-1)*v<=0) (f4L:(-1)+i+v<=0) (f6L:(-1)+e<=0) (f7L:(2)*dq0+e+(-1)*r<=0) (f8L:(-2)*dq0+(-1)*e+r<=0) (f9L:b+(-3)*i+(-2)*k+(4)*v+w<=0) (f10L:(-1)*a<=0) (f11L:(-1)*z<=0) (f12L:(8)*dq1+(-1)*g<=0) (f13L:(-8)*dq1+g<=0) (f14L:k+(-1)*r+(-4)*u+w+z<=0) (f15L:(-1)*k+r+(4)*u+(-1)*w+(-1)*z<=0) (f16L:(-1)+(-1)*D<=0) (f17L:(-1)*D+(2)*dq2+(-1)*u<=0) (f18L:(2)*dq2+(-1)*u<=0) (f19L:(-1)+(-2)*dq2+u<=0) (f21L:(-1)+a+(-2)*dq3<=0) (f23L:(-1)+dq1+(-2)*dq4<=0) (f24L:(8)+(-1)*g<=0) (f25L:z<=0) (f26L:(-1)*e+v<=0) (f27L:a+(2)*g+(-1)*r+(-1)*w<=0) (f28L:(-1)*a+(-2)*g+r+w<=0) (f29L:(-1)*i+(-2)*r+(4)*v+w<=0) (f30L:(-2)+(2)*e+(-4)*g+(-5)*i+(-4)*r+(5)*w<=0) (f31L:v<=0\/(1)+(-1)*a<=0) (f32L:v<=0\/(-1)+a<=0) (f35L:(-7)+g<=0\/(9)+(-1)*g<=0\/(-7)+r<=0\/(-4)+(-1)*i+(-1)*r+w<=0) (f37L:(-1)*cr<=0) (f38L:g<=0\/e<=0\/(2)+(-1)*e<=0\/a<=0\/(1)+i<=0\/(1)+(-1)*i<=0\/(1)+v<=0\/(1)+(-1)*v<=0\/(1)+(-1)*cr<=0) (f39L:(-1)*mark<=0) (f40L:(-1)*pure<=0) (f42L:b<=0\/(2)+(-1)*b<=0\/(-5)+k<=0\/(7)+(-1)*k<=0\/(-6)+r<=0\/(8)+(-1)*r<=0\/(-12)+w<=0\/(14)+(-1)*w<=0\/(-7)+g<=0\/(9)+(-1)*g<=0\/(-3)+a<=0\/(5)+(-1)*a<=0\/(1)+(-1)*mark<=0) (f43L:(1)+i<=0\/(1)+(-1)*i<=0\/(1)+v<=0\/(1)+(-1)*v<=0\/(-6)+k<=0\/(8)+(-1)*k<=0\/(-6)+r<=0\/(8)+(-1)*r<=0\/e<=0\/(2)+(-1)*e<=0\/(-11)+w<=0\/(13)+(-1)*w<=0\/(-7)+g<=0\/(9)+(-1)*g<=0\/(-2)+a<=0\/(4)+(-1)*a<=0\/(1)+(-1)*pure<=0) (f47L:(2)*dq6+e+(-1)*fer<=0) (f48L:(-2)*dq6+(-1)*e+fer<=0) (f65L:(1)+dq3<=0\/(-1)*dq3<=0) (f66L:dq2<=0\/(1)+(-1)*dq2<=0) (f67L:(-2)+u<=0\/(3)+(-1)*u<=0) (f68L:(-11)+w<=0\/(12)+(-1)*w<=0) (f74L:(-2)+a<=0\/(3)+(-1)*a<=0) (f75L:i<=0\/(1)+(-1)*i<=0) (f76L:dq4<=0\/(1)+(-1)*dq4<=0) (f79L:(-5)+k<=0\/(6)+(-1)*k<=0) (f83L:(-6)+r<=0\/(7)+(-1)*r<=0) (f84L:(-3)+dq0<=0\/(4)+(-1)*dq0<=0) (f89L:a<=0\/(1)+(-1)*a<=0) (f90L:(-5)+r<=0\/(6)+(-1)*r<=0) (f91L:b<=0\/(1)+(-1)*b<=0) (f92L:(-2)+dq0<=0\/(3)+(-1)*dq0<=0) (f94L:(-1)+dq3<=0\/(2)+(-1)*dq3<=0) (f95L:(-2)+dq1<=0\/(3)+(-1)*dq1<=0) (f96L:(-3)+dq2<=0\/(4)+(-1)*dq2<=0) (f97L:(-16)+r<=0\/(17)+(-1)*r<=0) (f102L:(-1)+dq4<=0\/(2)+(-1)*dq4<=0) (f103L:(-7)+dq0<=0\/(8)+(-1)*dq0<=0) (gecaseL:(1)+(-1)*g<=0) (badL:(1)+(44)*D+(-24)*b+(22)*cr+(2)*dq3+(208)*dq4+(-15)*e+(-11)*g+(127)*i+(61)*k+(24)*mark+(8)*pure+(28)*r+(-122)*v+(-42)*w<=0) (vBitsL:v<=0/\(-1)*v<=0\/(-1)+v<=0/\(1)+(-1)*v<=0) (dq2RemL:(2)*dq2+(-1)*u<=0/\(-2)*dq2+u<=0\/(1)+(2)*dq2+(-1)*u<=0/\(-1)+(-2)*dq2+u<=0) (dq3RemL:(-1)*a+(2)*dq3<=0/\a+(-2)*dq3<=0\/(1)+(-1)*a+(2)*dq3<=0/\(-1)+a+(-2)*dq3<=0) (dq6LoL:(2)*dq6+(-1)*fer<=0) (dq6HiL:(-1)+(-2)*dq6+fer<=0) (dq6RemL:(2)*dq6+(-1)*fer<=0/\(-2)*dq6+fer<=0\/(1)+(2)*dq6+(-1)*fer<=0/\(-1)+(-2)*dq6+fer<=0):False:=by
 apply ugQ.sumFalse (qR 16 (qR 8 (qR 4 (qR 2 (qR 1 (qF i) (qF b)) (qR 3 (qF v) (qF k))) (qR 6 (qR 5 (qF r) (qF e)) (qR 7 (qF w) (qF g)))) (qR 12 (qR 10 (qR 9 (qF a) (qF z)) (qR 11 (qF u) (qF n))) (qR 14 (qR 13 (qF D) (qF fer)) (qR 15 (qF M) (qF sy))))) (qR 24 (qR 20 (qR 18 (qR 17 (qF ch) (qF cr)) (qR 19 (qF mark) (qF pure))) (qR 22 (qR 21 (qF out) (qF dq0)) (qR 23 (qF dq1) (qF dq2)))) (qR 28 (qR 26 (qR 25 (qF dq3) (qF dq4)) (qR 27 (qF dq5) (qF dq6))) (qR 30 (qR 29 (qF dq7) (qF dq8)) (qR 31 (qF dq9) (qF dq10)))))) zU7 xm9
 ·simp only [zU7,ugQ.present,ugQ.seen,Int.Internal.Linear.Expr.denote,Int.Internal.Linear.Var.denote]
  exact ⟨⟨⟨⟨⟨⟨f0L,f1L⟩,⟨f2L,f3L⟩⟩,⟨⟨f4L,f6L⟩,⟨f7L,f8L⟩⟩⟩,⟨⟨⟨f9L,f10L⟩,⟨f11L,f12L⟩⟩,⟨⟨f13L,f14L⟩,⟨f15L,f16L⟩⟩⟩⟩,⟨⟨⟨⟨f17L,f18L⟩,⟨f19L,f21L⟩⟩,⟨⟨f23L,f24L⟩,⟨f25L,f26L⟩⟩⟩,⟨⟨⟨f27L,f28L⟩,⟨f29L,f30L⟩⟩,⟨⟨f31L,f32L⟩,⟨f35L,⟨f37L,f38L⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f39L,f40L⟩,⟨f42L,f43L⟩⟩,⟨⟨f47L,f48L⟩,⟨f65L,f66L⟩⟩⟩,⟨⟨⟨f67L,f68L⟩,⟨f74L,f75L⟩⟩,⟨⟨f76L,f79L⟩,⟨f83L,⟨f84L,f89L⟩⟩⟩⟩⟩,⟨⟨⟨⟨f90L,f91L⟩,⟨f92L,f94L⟩⟩,⟨⟨f95L,f96L⟩,⟨f97L,f102L⟩⟩⟩,⟨⟨⟨f103L,gecaseL⟩,⟨badL,vBitsL⟩⟩,⟨⟨dq2RemL,dq3RemL⟩,⟨dq6LoL,⟨dq6HiL,dq6RemL⟩⟩⟩⟩⟩⟩⟩
 ·decide +kernel
end
end
end
end ProximityPrize.SubmissionBinaryLower.T60
