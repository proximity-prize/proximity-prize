import ProximityPrize.SubmissionBinaryLower.Bill77Core
import ProximityPrize.SubmissionBinaryLower.Bill77Q1
import ProximityPrize.SubmissionBinaryLower.Bill77Q2
import ProximityPrize.SubmissionBinaryLower.Bill77Q3
import ProximityPrize.SubmissionBinaryLower.Bill77Q4
import ProximityPrize.SubmissionBinaryLower.AuxCaps70
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucl.Bill77
set_option maxHeartbeats 2600000
set_option autoImplicit false
open scoped BigOperators
variable {ι : Type*} {A : Finset ι} {v : ι → Site} {x : Scalar77.Point}
private theorem lift04 (p : ∀ a ∈ A,Q04.Facts (v a))
 (hi:(∑ a ∈ A,((v a).i))<=x.x4+x.x5)
 (hH:(∑ a ∈ A,((v a).H))=x.x6)
 (hj:(∑ a ∈ A,((v a).j))=x.x15)
 (hd:(∑ a ∈ A,((v a).d))=x.x19)
 (hR:(∑ a ∈ A,((v a).R))=x.x14)
 (hK2:(∑ a ∈ A,(2*(v a).K))=x.x10)
 (hL:(∑ a ∈ A,((v a).L))=1048576+x.x13-x.x11)
 (hP:(∑ a ∈ A,((v a).d+2*(v a).C))=x.x17)
 (hD:(∑ a ∈ A,((v a).D))<=0)
 (hcost:4*(∑ a ∈ A,((v a).zc))<=2*(x.x18-x.x19)+x.x15-2*x.x19)
 (htw:(∑ a ∈ A,((v a).y0))<=0)
 : (-284)*x.x4+((-284)*x.x5+(512*x.x6+((-88)*x.x10+((-90)*x.x11+(90*x.x13+(128*x.x14+((-41)*x.x15+((-18)*x.x17+((-6)*x.x18+70*x.x19)))))))))<=-94371840:=by
 have l:=Finset.sum_nonneg (s:=A) (fun a ha => Q04.cut (p a ha))
 simp only [Finset.sum_add_distrib,Finset.sum_const_zero,<- Finset.mul_sum] at l hK2 hP
 omega
private theorem lift05 (p : ∀ a ∈ A,Q05.Facts (v a))
 (hG:2*(∑ a ∈ A,((v a).G))=1048576+x.x18-x.x19)
 (hi:(∑ a ∈ A,((v a).i))<=x.x4+x.x5)
 (hH:(∑ a ∈ A,((v a).H))=x.x6)
 (hj:(∑ a ∈ A,((v a).j))=x.x15)
 (hd:(∑ a ∈ A,((v a).d))=x.x19)
 (hK2:(∑ a ∈ A,(2*(v a).K))=x.x10)
 (hL:(∑ a ∈ A,((v a).L))=1048576+x.x13-x.x11)
 (hP:(∑ a ∈ A,((v a).d+2*(v a).C))=x.x17)
 (hD:(∑ a ∈ A,((v a).D))<=0)
 (hcost:4*(∑ a ∈ A,((v a).zc))<=2*(x.x18-x.x19)+x.x15-2*x.x19)
 (htw:(∑ a ∈ A,((v a).y0))<=0)
 : (-1648)*x.x4+((-1648)*x.x5+(2048*x.x6+((-240)*x.x10+((-180)*x.x11+(180*x.x13+((-225)*x.x15+((-764)*x.x17+(230*x.x18+((-544)*x.x19)))))))))<=-440401920:=by
 have l:=Finset.sum_nonneg (s:=A) (fun a ha => Q05.cut (p a ha))
 simp only [Finset.sum_add_distrib,Finset.sum_const_zero,<- Finset.mul_sum] at l hK2 hP
 omega
private theorem lift06 (p : ∀ a ∈ A,Q06.Facts (v a))
 (hi:(∑ a ∈ A,((v a).i))<=x.x4+x.x5)
 (hH:(∑ a ∈ A,((v a).H))=x.x6)
 (hj:(∑ a ∈ A,((v a).j))=x.x15)
 (hd:(∑ a ∈ A,((v a).d))=x.x19)
 (hR:(∑ a ∈ A,((v a).R))=x.x14)
 (hK2:(∑ a ∈ A,(2*(v a).K))=x.x10)
 (hL:(∑ a ∈ A,((v a).L))=1048576+x.x13-x.x11)
 (hP:(∑ a ∈ A,((v a).d+2*(v a).C))=x.x17)
 (hD:(∑ a ∈ A,((v a).D))<=0)
 (hcost:4*(∑ a ∈ A,((v a).zc))<=2*(x.x18-x.x19)+x.x15-2*x.x19)
 (htw:(∑ a ∈ A,((v a).y0))<=0)
 : (-626)*x.x4+((-626)*x.x5+(1024*x.x6+((-168)*x.x10+((-199)*x.x11+(199*x.x13+(336*x.x14+((-122)*x.x15+((-91)*x.x17+((-2)*x.x18+155*x.x19)))))))))<=-208666624:=by
 have l:=Finset.sum_nonneg (s:=A) (fun a ha => Q06.cut (p a ha))
 simp only [Finset.sum_add_distrib,Finset.sum_const_zero,<- Finset.mul_sum] at l hK2 hP
 omega
private theorem lift07 (p : ∀ a ∈ A,Q07.Facts (v a))
 (hG:2*(∑ a ∈ A,((v a).G))=1048576+x.x18-x.x19)
 (hi:(∑ a ∈ A,((v a).i))<=x.x4+x.x5)
 (hb:(∑ a ∈ A,((v a).b))=x.x5)
 (hH:(∑ a ∈ A,((v a).H))=x.x6)
 (hj:(∑ a ∈ A,((v a).j))=x.x15)
 (hbb:2*(∑ a ∈ A,((v a).bb))=x.x18-x.x19)
 (hd:(∑ a ∈ A,((v a).d))=x.x19)
 (hR:(∑ a ∈ A,((v a).R))=x.x14)
 (hK2:(∑ a ∈ A,(2*(v a).K))=x.x10)
 (hL:(∑ a ∈ A,((v a).L))=1048576+x.x13-x.x11)
 (hP:(∑ a ∈ A,((v a).d+2*(v a).C))=x.x17)
 (hD:(∑ a ∈ A,((v a).D))<=0)
 (hcost:4*(∑ a ∈ A,((v a).zc))<=2*(x.x18-x.x19)+x.x15-2*x.x19)
 (htw:(∑ a ∈ A,((v a).y0))<=0)
 : (-384)*x.x4+((-484)*x.x5+(384*x.x6+((-68)*x.x10+((-212)*x.x11+(212*x.x13+(380*x.x14+(85*x.x15+(60*x.x17+((-263)*x.x18+153*x.x19)))))))))<=-94371840:=by
 have l:=Finset.sum_nonneg (s:=A) (fun a ha => Q07.cut (p a ha))
 simp only [Finset.sum_add_distrib,Finset.sum_const_zero,<- Finset.mul_sum] at l hK2 hP
 omega
private theorem lift08 (p : ∀ a ∈ A,Q08.Facts (v a))
 (hG:2*(∑ a ∈ A,((v a).G))=1048576+x.x18-x.x19)
 (hi:(∑ a ∈ A,((v a).i))<=x.x4+x.x5)
 (hb:(∑ a ∈ A,((v a).b))=x.x5)
 (hH:(∑ a ∈ A,((v a).H))=x.x6)
 (hj:(∑ a ∈ A,((v a).j))=x.x15)
 (hbb:2*(∑ a ∈ A,((v a).bb))=x.x18-x.x19)
 (hd:(∑ a ∈ A,((v a).d))=x.x19)
 (hR:(∑ a ∈ A,((v a).R))=x.x14)
 (hK2:(∑ a ∈ A,(2*(v a).K))=x.x10)
 (hL:(∑ a ∈ A,((v a).L))=1048576+x.x13-x.x11)
 (hso:(∑ a ∈ A,((if (v a).e=0/\(v a).a=1/\(v a).h > 0 then 1 else 0:ℤ)))<=x.x25)
 (hP:(∑ a ∈ A,((v a).d+2*(v a).C))=x.x17)
 (hD:(∑ a ∈ A,((v a).D))<=0)
 (hcost:4*(∑ a ∈ A,((v a).zc))<=2*(x.x18-x.x19)+x.x15-2*x.x19)
 (htw:(∑ a ∈ A,((v a).y0))<=0)
 (hthin:(∑ a ∈ A,((if (v a).E=1/\((v a).a ≠ 1\/(v a).h ≠ 0) then 1 else 0:ℤ)))<=x.x20)
 : (-382)*x.x4+((-372)*x.x5+(342*x.x6+((-2)*x.x20+((-56)*x.x10+(104*x.x11+((-104)*x.x13+((-270)*x.x14+((-203)*x.x15+((-280)*x.x17+(131*x.x18+((-5)*x.x19+((-2)*x.x25))))))))))))<=-91226112:=by
 have l:=Finset.sum_nonneg (s:=A) (fun a ha => Q08.cut (p a ha))
 simp only [Finset.sum_add_distrib,Finset.sum_const_zero,<- Finset.mul_sum] at l hK2 hP
 omega
private theorem lift09 (p : ∀ a ∈ A,Q09.Facts (v a))
 (hG:2*(∑ a ∈ A,((v a).G))=1048576+x.x18-x.x19)
 (hi:(∑ a ∈ A,((v a).i))<=x.x4+x.x5)
 (hH:(∑ a ∈ A,((v a).H))=x.x6)
 (hj:(∑ a ∈ A,((v a).j))=x.x15)
 (hR:(∑ a ∈ A,((v a).R))=x.x14)
 (hK2:(∑ a ∈ A,(2*(v a).K))=x.x10)
 (hL:(∑ a ∈ A,((v a).L))=1048576+x.x13-x.x11)
 (hP:(∑ a ∈ A,((v a).d+2*(v a).C))=x.x17)
 (hD:(∑ a ∈ A,((v a).D))<=0)
 (hcost:4*(∑ a ∈ A,((v a).zc))<=2*(x.x18-x.x19)+x.x15-2*x.x19)
 (htw:(∑ a ∈ A,((v a).y0))<=0)
 : (-20288)*x.x4+((-20288)*x.x5+(32768*x.x6+((-4480)*x.x10+((-5056)*x.x11+(5056*x.x13+(6592*x.x14+((-3187)*x.x15+((-6272)*x.x17+(1082*x.x18+((-980)*x.x19))))))))))<=-6543114240:=by
 have l:=Finset.sum_nonneg (s:=A) (fun a ha => Q09.cut (p a ha))
 simp only [Finset.sum_add_distrib,Finset.sum_const_zero,<- Finset.mul_sum] at l hK2 hP
 omega
private theorem lift10 (p : ∀ a ∈ A,Q10.Facts (v a))
 (hG:2*(∑ a ∈ A,((v a).G))=1048576+x.x18-x.x19)
 (hi:(∑ a ∈ A,((v a).i))<=x.x4+x.x5)
 (hb:(∑ a ∈ A,((v a).b))=x.x5)
 (hH:(∑ a ∈ A,((v a).H))=x.x6)
 (hE:(∑ a ∈ A,((v a).E))=x.x7)
 (ha:(∑ a ∈ A,((v a).a))=x.x8)
 (hj:(∑ a ∈ A,((v a).j))=x.x15)
 (hd:(∑ a ∈ A,((v a).d))=x.x19)
 (hR:(∑ a ∈ A,((v a).R))=x.x14)
 (hK2:(∑ a ∈ A,(2*(v a).K))=x.x10)
 (hL:(∑ a ∈ A,((v a).L))=1048576+x.x13-x.x11)
 (hz:(∑ a ∈ A,((v a).a%2))=x.z)
 (hP:(∑ a ∈ A,((v a).d+2*(v a).C))=x.x17)
 (hD:(∑ a ∈ A,((v a).D))<=0)
 (hcost:4*(∑ a ∈ A,((v a).zc))<=2*(x.x18-x.x19)+x.x15-2*x.x19)
 (htw:(∑ a ∈ A,((v a).y0))<=0)
 : (-768)*x.x4+((-1152)*x.x5+(240*x.x6+(120*x.z+((-24)*x.x7+((-120)*x.x8+((-96)*x.x10+(264*x.x11+((-264)*x.x13+((-576)*x.x14+((-445)*x.x15+((-452)*x.x17+(382*x.x18+56*x.x19))))))))))))<=-125829120:=by
 have l:=Finset.sum_nonneg (s:=A) (fun a ha => Q10.cut (p a ha))
 simp only [Finset.sum_add_distrib,Finset.sum_const_zero,<- Finset.mul_sum] at l hK2 hP
 omega
private theorem lift11 (p : ∀ a ∈ A,Q11.Facts (v a))
 (hG:2*(∑ a ∈ A,((v a).G))=1048576+x.x18-x.x19)
 (hi:(∑ a ∈ A,((v a).i))<=x.x4+x.x5)
 (hb:(∑ a ∈ A,((v a).b))=x.x5)
 (hH:(∑ a ∈ A,((v a).H))=x.x6)
 (hj:(∑ a ∈ A,((v a).j))=x.x15)
 (hd:(∑ a ∈ A,((v a).d))=x.x19)
 (hR:(∑ a ∈ A,((v a).R))=x.x14)
 (hK2:(∑ a ∈ A,(2*(v a).K))=x.x10)
 (hL:(∑ a ∈ A,((v a).L))=1048576+x.x13-x.x11)
 (hP:(∑ a ∈ A,((v a).d+2*(v a).C))=x.x17)
 (hD:(∑ a ∈ A,((v a).D))<=0)
 (hcost:4*(∑ a ∈ A,((v a).zc))<=2*(x.x18-x.x19)+x.x15-2*x.x19)
 (htw:(∑ a ∈ A,((v a).y0))<=0)
 : (-4096)*x.x4+((-2860)*x.x5+(4096*x.x6+((-576)*x.x10+(1380*x.x11+((-1380)*x.x13+((-2944)*x.x14+((-2495)*x.x15+((-2316)*x.x17+(2042*x.x18+632*x.x19)))))))))<=-700448768:=by
 have l:=Finset.sum_nonneg (s:=A) (fun a ha => Q11.cut (p a ha))
 simp only [Finset.sum_add_distrib,Finset.sum_const_zero,<- Finset.mul_sum] at l hK2 hP
 omega
private theorem lift12 (p : ∀ a ∈ A,Q12.Facts (v a))
 (hG:2*(∑ a ∈ A,((v a).G))=1048576+x.x18-x.x19)
 (hi:(∑ a ∈ A,((v a).i))<=x.x4+x.x5)
 (hb:(∑ a ∈ A,((v a).b))=x.x5)
 (hH:(∑ a ∈ A,((v a).H))=x.x6)
 (hh:(∑ a ∈ A,((v a).h))=x.x9)
 (hj:(∑ a ∈ A,((v a).j))=x.x15)
 (hd:(∑ a ∈ A,((v a).d))=x.x19)
 (hR:(∑ a ∈ A,((v a).R))=x.x14)
 (hK2:(∑ a ∈ A,(2*(v a).K))=x.x10)
 (hL:(∑ a ∈ A,((v a).L))=1048576+x.x13-x.x11)
 (hP:(∑ a ∈ A,((v a).d+2*(v a).C))=x.x17)
 (hD:(∑ a ∈ A,((v a).D))<=0)
 (htw:(∑ a ∈ A,((v a).tw))<=0)
 : (-12)*x.x4+((-19)*x.x5+(16*x.x6+(2*x.x9+((-3)*x.x10+(4*x.x11+((-4)*x.x13+((-10)*x.x14+((-10)*x.x15+((-13)*x.x17+(8*x.x18+((-1)*x.x19)))))))))))<=-4194304:=by
 have l:=Finset.sum_nonneg (s:=A) (fun a ha => Q12.cut (p a ha))
 simp only [Finset.sum_add_distrib,Finset.sum_const_zero,<- Finset.mul_sum] at l hK2 hP
 omega
private theorem lift13 (p : ∀ a ∈ A,Q13.Facts (v a))
 (hG:2*(∑ a ∈ A,((v a).G))=1048576+x.x18-x.x19)
 (hi:(∑ a ∈ A,((v a).i))<=x.x4+x.x5)
 (hH:(∑ a ∈ A,((v a).H))=x.x6)
 (hE:(∑ a ∈ A,((v a).E))=x.x7)
 (ha:(∑ a ∈ A,((v a).a))=x.x8)
 (hd:(∑ a ∈ A,((v a).d))=x.x19)
 (hK2:(∑ a ∈ A,(2*(v a).K))=x.x10)
 (hL:(∑ a ∈ A,((v a).L))=1048576+x.x13-x.x11)
 (hz:(∑ a ∈ A,((v a).a%2))=x.z)
 (hP:(∑ a ∈ A,((v a).d+2*(v a).C))=x.x17)
 (hD:(∑ a ∈ A,((v a).D))<=0)
 (hcost:4*(∑ a ∈ A,((v a).G-(v a).G%16))<=2*(x.x18-x.x19)+x.x15-2*x.x19)
 (hthin:(∑ a ∈ A,((if (v a).E=1/\((v a).a ≠ 1\/(v a).h ≠ 0) then 1 else 0:ℤ)))<=x.x20)
 : (-448)*x.x4+((-448)*x.x5+(240*x.x6+(96*x.z+(256*x.x7+((-80)*x.x20+((-96)*x.x8+((-88)*x.x10+((-32)*x.x11+(32*x.x13+((-9)*x.x15+((-16)*x.x17+(18*x.x18+((-16)*x.x19)))))))))))))<=-71303168:=by
 have l:=Finset.sum_nonneg (s:=A) (fun a ha => Q13.cut (p a ha))
 simp only [Finset.sum_add_distrib,Finset.sum_const_zero,<- Finset.mul_sum] at l hK2 hP
 omega
private theorem lift14 (p : ∀ a ∈ A,Q14.Facts (v a))
 (hG:2*(∑ a ∈ A,((v a).G))=1048576+x.x18-x.x19)
 (hi:(∑ a ∈ A,((v a).i))<=x.x4+x.x5)
 (hb:(∑ a ∈ A,((v a).b))=x.x5)
 (hH:(∑ a ∈ A,((v a).H))=x.x6)
 (hE:(∑ a ∈ A,((v a).E))=x.x7)
 (ha:(∑ a ∈ A,((v a).a))=x.x8)
 (hj:(∑ a ∈ A,((v a).j))=x.x15)
 (hd:(∑ a ∈ A,((v a).d))=x.x19)
 (hR:(∑ a ∈ A,((v a).R))=x.x14)
 (hK2:(∑ a ∈ A,(2*(v a).K))=x.x10)
 (hL:(∑ a ∈ A,((v a).L))=1048576+x.x13-x.x11)
 (hz:(∑ a ∈ A,((v a).a%2))=x.z)
 (hP:(∑ a ∈ A,((v a).d+2*(v a).C))=x.x17)
 (hthin:(∑ a ∈ A,((if (v a).E=1/\((v a).a ≠ 1\/(v a).h ≠ 0) then 1 else 0:ℤ)))<=x.x20)
 : (-16)*x.x4+((-12)*x.x5+(12*x.x6+(x.z+((-1)*x.x7+((-3)*x.x20+((-1)*x.x8+((-4)*x.x10+(6*x.x11+((-6)*x.x13+((-16)*x.x14+((-2)*x.x15+((-6)*x.x17+(8*x.x18+((-10)*x.x19))))))))))))))<=-2097152:=by
 have l:=Finset.sum_nonneg (s:=A) (fun a ha => Q14.cut (p a ha))
 simp only [Finset.sum_add_distrib,Finset.sum_const_zero,<- Finset.mul_sum] at l hK2 hP
 omega
private theorem lift15 (p : ∀ a ∈ A,Q15.Facts (v a))
 (hG:2*(∑ a ∈ A,((v a).G))=1048576+x.x18-x.x19)
 (hi:(∑ a ∈ A,((v a).i))<=x.x4+x.x5)
 (hb:(∑ a ∈ A,((v a).b))=x.x5)
 (hH:(∑ a ∈ A,((v a).H))=x.x6)
 (hE:(∑ a ∈ A,((v a).E))=x.x7)
 (hj:(∑ a ∈ A,((v a).j))=x.x15)
 (hd:(∑ a ∈ A,((v a).d))=x.x19)
 (hR:(∑ a ∈ A,((v a).R))=x.x14)
 (hK2:(∑ a ∈ A,(2*(v a).K))=x.x10)
 (hL:(∑ a ∈ A,((v a).L))=1048576+x.x13-x.x11)
 (hP:(∑ a ∈ A,((v a).d+2*(v a).C))=x.x17)
 (hD:(∑ a ∈ A,((v a).D))<=0)
 (hcost:4*(∑ a ∈ A,((v a).G-(v a).G%16))<=2*(x.x18-x.x19)+x.x15-2*x.x19)
 (hthin:(∑ a ∈ A,((if (v a).E=1/\((v a).a ≠ 1\/(v a).h ≠ 0) then 1 else 0:ℤ)))<=x.x20)
 : (-384)*x.x4+((-198)*x.x5+(198*x.x6+((-4)*x.x7+((-30)*x.x20+((-66)*x.x10+(146*x.x11+((-146)*x.x13+((-358)*x.x14+((-19)*x.x15+((-194)*x.x17+(185*x.x18+((-341)*x.x19))))))))))))<=-47185920:=by
 have l:=Finset.sum_nonneg (s:=A) (fun a ha => Q15.cut (p a ha))
 simp only [Finset.sum_add_distrib,Finset.sum_const_zero,<- Finset.mul_sum] at l hK2 hP
 omega
private theorem lift16 (p : ∀ a ∈ A,Q16.Facts (v a))
 (hG:2*(∑ a ∈ A,((v a).G))=1048576+x.x18-x.x19)
 (hi:(∑ a ∈ A,((v a).i))<=x.x4+x.x5)
 (hH:(∑ a ∈ A,((v a).H))=x.x6)
 (hE:(∑ a ∈ A,((v a).E))=x.x7)
 (ha:(∑ a ∈ A,((v a).a))=x.x8)
 (hj:(∑ a ∈ A,((v a).j))=x.x15)
 (hK2:(∑ a ∈ A,(2*(v a).K))=x.x10)
 (hL:(∑ a ∈ A,((v a).L))=1048576+x.x13-x.x11)
 (hz:(∑ a ∈ A,((v a).a%2))=x.z)
 (hP:(∑ a ∈ A,((v a).d+2*(v a).C))=x.x17)
 (hcost:4*(∑ a ∈ A,((v a).G-(v a).G%16))<=2*(x.x18-x.x19)+x.x15-2*x.x19)
 (hjoint:(∑ a ∈ A,((if (v a).G > 0 then (v a).f else 0:ℤ)))=x.j8)
 (hht:32*(∑ a ∈ A,((v a).ht))<=2*(x.x18-x.x19)+x.x15-2*x.x19)
 : (-3264)*x.x4+((-3264)*x.x5+(8192*x.x6+(800*x.z+(3264*x.x7+((-800)*x.x8+((-928)*x.x10+((-704)*x.x11+(704*x.x13+((-103)*x.x15+(64*x.x17+((-238)*x.x18+(508*x.x19+((-5696)*x.j8)))))))))))))<=-771751936:=by
 have l:=Finset.sum_nonneg (s:=A) (fun a ha => Q16.cut (p a ha))
 simp only [Finset.sum_add_distrib,Finset.sum_const_zero,<- Finset.mul_sum] at l hK2 hP
 omega
private theorem lift17 (p : ∀ a ∈ A,Q17.Facts (v a))
 (hi:(∑ a ∈ A,((v a).i))<=x.x4+x.x5)
 (hH:(∑ a ∈ A,((v a).H))=x.x6)
 (hj:(∑ a ∈ A,((v a).j))=x.x15)
 (hR:(∑ a ∈ A,((v a).R))=x.x14)
 (hK2:(∑ a ∈ A,(2*(v a).K))=x.x10)
 (hL:(∑ a ∈ A,((v a).L))=1048576+x.x13-x.x11)
 (hso:(∑ a ∈ A,((if (v a).e=0/\(v a).a=1/\(v a).h > 0 then 1 else 0:ℤ)))<=x.x25)
 (hP:(∑ a ∈ A,((v a).d+2*(v a).C))=x.x17)
 (hD:(∑ a ∈ A,((v a).D))<=0)
 (hcost:4*(∑ a ∈ A,((v a).G-(v a).G%16))<=2*(x.x18-x.x19)+x.x15-2*x.x19)
 (hjoint:(∑ a ∈ A,((if (v a).G > 0 then (v a).f else 0:ℤ)))=x.j8)
 (hht:32*(∑ a ∈ A,((v a).ht))<=2*(x.x18-x.x19)+x.x15-2*x.x19)
 : (-2464)*x.x4+((-2464)*x.x5+(8192*x.x6+((-800)*x.x10+((-896)*x.x11+(896*x.x13+(928*x.x14+((-309)*x.x15+((-368)*x.x17+((-234)*x.x18+(468*x.x19+((-336)*x.x25+((-5504)*x.j8))))))))))))<=-939524096:=by
 have l:=Finset.sum_nonneg (s:=A) (fun a ha => Q17.cut (p a ha))
 simp only [Finset.sum_add_distrib,Finset.sum_const_zero,<- Finset.mul_sum] at l hK2 hP
 omega
private theorem lift18 (p : ∀ a ∈ A,Q18.Facts (v a))
 (hG:2*(∑ a ∈ A,((v a).G))=1048576+x.x18-x.x19)
 (hi:(∑ a ∈ A,((v a).i))<=x.x4+x.x5)
 (hb:(∑ a ∈ A,((v a).b))=x.x5)
 (hH:(∑ a ∈ A,((v a).H))=x.x6)
 (hE:(∑ a ∈ A,((v a).E))=x.x7)
 (ha:(∑ a ∈ A,((v a).a))=x.x8)
 (hj:(∑ a ∈ A,((v a).j))=x.x15)
 (hd:(∑ a ∈ A,((v a).d))=x.x19)
 (hR:(∑ a ∈ A,((v a).R))=x.x14)
 (hK2:(∑ a ∈ A,(2*(v a).K))=x.x10)
 (hL:(∑ a ∈ A,((v a).L))=1048576+x.x13-x.x11)
 (hz:(∑ a ∈ A,((v a).a%2))=x.z)
 (hso:(∑ a ∈ A,((if (v a).e=0/\(v a).a=1/\(v a).h > 0 then 1 else 0:ℤ)))<=x.x25)
 (hP:(∑ a ∈ A,((v a).d+2*(v a).C))=x.x17)
 (hD:(∑ a ∈ A,((v a).D))<=0)
 (hcost:4*(∑ a ∈ A,((v a).G-(v a).G%16))<=2*(x.x18-x.x19)+x.x15-2*x.x19)
 (hjoint:(∑ a ∈ A,((if (v a).G > 0 then (v a).f else 0:ℤ)))=x.j8)
 (hht:32*(∑ a ∈ A,((v a).ht))<=2*(x.x18-x.x19)+x.x15-2*x.x19)
 (hthin:(∑ a ∈ A,((if (v a).E=1/\((v a).a ≠ 1\/(v a).h ≠ 0) then 1 else 0:ℤ)))<=x.x20)
 : (-192)*x.x4+((-76)*x.x5+(160*x.x6+(55*x.z+(48*x.x7+((-32)*x.x20+((-55)*x.x8+((-36)*x.x10+(60*x.x11+((-60)*x.x13+((-164)*x.x14+(39*x.x15+((-104)*x.x17+(86*x.x18+((-268)*x.x19+((-32)*x.x25+((-192)*x.j8))))))))))))))))<=-37748736:=by
 have l:=Finset.sum_nonneg (s:=A) (fun a ha => Q18.cut (p a ha))
 simp only [Finset.sum_add_distrib,Finset.sum_const_zero,<- Finset.mul_sum] at l hK2 hP
 omega
private theorem lift19 (p : ∀ a ∈ A,Q19.Facts (v a))
 (hG:2*(∑ a ∈ A,((v a).G))=1048576+x.x18-x.x19)
 (hi:(∑ a ∈ A,((v a).i))<=x.x4+x.x5)
 (hb:(∑ a ∈ A,((v a).b))=x.x5)
 (hH:(∑ a ∈ A,((v a).H))=x.x6)
 (ha:(∑ a ∈ A,((v a).a))=x.x8)
 (hj:(∑ a ∈ A,((v a).j))=x.x15)
 (hd:(∑ a ∈ A,((v a).d))=x.x19)
 (hK2:(∑ a ∈ A,(2*(v a).K))=x.x10)
 (hL:(∑ a ∈ A,((v a).L))=1048576+x.x13-x.x11)
 (hz:(∑ a ∈ A,((v a).a%2))=x.z)
 (hso:(∑ a ∈ A,((if (v a).e=0/\(v a).a=1/\(v a).h > 0 then 1 else 0:ℤ)))<=x.x25)
 (hP:(∑ a ∈ A,((v a).d+2*(v a).C))=x.x17)
 (hD:(∑ a ∈ A,((v a).D))<=0)
 (hcost:4*(∑ a ∈ A,((v a).G-(v a).G%16))<=2*(x.x18-x.x19)+x.x15-2*x.x19)
 (hjoint:(∑ a ∈ A,((if (v a).G > 0 then (v a).f else 0:ℤ)))=x.j8)
 (hht:32*(∑ a ∈ A,((v a).ht))<=2*(x.x18-x.x19)+x.x15-2*x.x19)
 (hthin:(∑ a ∈ A,((if (v a).E=1/\((v a).a ≠ 1\/(v a).h ≠ 0) then 1 else 0:ℤ)))<=x.x20)
 : (-958084)*x.x4+((-574850)*x.x5+(514970*x.x6+(29940*x.z+((-59880)*x.x20+((-29940)*x.x8+((-143713)*x.x10+((-77845)*x.x11+(77845*x.x13+(404191*x.x15+((-149701)*x.x17+(41916*x.x18+((-1000000)*x.x19+((-59880)*x.x25+((-574851)*x.j8))))))))))))))<=-169530621952:=by
 have l:=Finset.sum_nonneg (s:=A) (fun a ha => Q19.cut (p a ha))
 simp only [Finset.sum_add_distrib,Finset.sum_const_zero,<- Finset.mul_sum] at l hK2 hP
 omega
private theorem lift20 (p : ∀ a ∈ A,Q20.Facts (v a))
 (hG:2*(∑ a ∈ A,((v a).G))=1048576+x.x18-x.x19)
 (hi:(∑ a ∈ A,((v a).i))<=x.x4+x.x5)
 (hb:(∑ a ∈ A,((v a).b))=x.x5)
 (hH:(∑ a ∈ A,((v a).H))=x.x6)
 (ha:(∑ a ∈ A,((v a).a))=x.x8)
 (hj:(∑ a ∈ A,((v a).j))=x.x15)
 (hd:(∑ a ∈ A,((v a).d))=x.x19)
 (hR:(∑ a ∈ A,((v a).R))=x.x14)
 (hK2:(∑ a ∈ A,(2*(v a).K))=x.x10)
 (hL:(∑ a ∈ A,((v a).L))=1048576+x.x13-x.x11)
 (hz:(∑ a ∈ A,((v a).a%2))=x.z)
 (hso:(∑ a ∈ A,((if (v a).e=0/\(v a).a=1/\(v a).h > 0 then 1 else 0:ℤ)))<=x.x25)
 (hP:(∑ a ∈ A,((v a).d+2*(v a).C))=x.x17)
 (hD:(∑ a ∈ A,((v a).D))<=0)
 (hcost:4*(∑ a ∈ A,((v a).G-(v a).G%16))<=2*(x.x18-x.x19)+x.x15-2*x.x19)
 (hjoint:(∑ a ∈ A,((if (v a).G > 0 then (v a).f else 0:ℤ)))=x.j8)
 (hht:32*(∑ a ∈ A,((v a).ht))<=2*(x.x18-x.x19)+x.x15-2*x.x19)
 : (-192)*x.x4+((-112)*x.x5+(164*x.x6+(5*x.z+((-5)*x.x8+((-34)*x.x10+((-116)*x.x11+(116*x.x13+(192*x.x14+((-54)*x.x15+(60*x.x17+((-85)*x.x18+(253*x.x19+((-28)*x.x25+70*x.j8)))))))))))))<=-40894464:=by
 have l:=Finset.sum_nonneg (s:=A) (fun a ha => Q20.cut (p a ha))
 simp only [Finset.sum_add_distrib,Finset.sum_const_zero,<- Finset.mul_sum] at l hK2 hP
 omega
private theorem lift40 (p : ∀ a ∈ A,Q40.Facts (v a))
 (hi:(∑ a ∈ A,((v a).i))<=x.x4+x.x5)
 (hb:(∑ a ∈ A,((v a).b))=x.x5)
 (hH:(∑ a ∈ A,((v a).H))=x.x6)
 (ha:(∑ a ∈ A,((v a).a))=x.x8)
 (hj:(∑ a ∈ A,((v a).j))=x.x15)
 (hd:(∑ a ∈ A,((v a).d))=x.x19)
 (hR:(∑ a ∈ A,((v a).R))=x.x14)
 (hK2:(∑ a ∈ A,(2*(v a).K))=x.x10)
 (hL:(∑ a ∈ A,((v a).L))=1048576+x.x13-x.x11)
 (hz:(∑ a ∈ A,((v a).a%2))=x.z)
 (hP:(∑ a ∈ A,((v a).d+2*(v a).C))=x.x17)
 (hD:(∑ a ∈ A,((v a).D))<=0)
 (hcost:4*(∑ a ∈ A,((v a).G-(v a).G%8))<=2*(x.x18-x.x19)+x.x15-2*x.x19)
 (hjoint:(∑ a ∈ A,((if (v a).G > 0 then (v a).f else 0:ℤ)))=x.j)
 : (-1496)*x.x4+((-928)*x.x5+(2048*x.x6+(184*x.z+((-184)*x.x8+((-372)*x.x10+((-464)*x.x11+(464*x.x13+(744*x.x14+((-327)*x.x15+((-92)*x.x17+((-94)*x.x18+(644*x.x19+((-560)*x.j)))))))))))))<=-486539264:=by
 have l:=Finset.sum_nonneg (s:=A) (fun a ha => Q40.cut (p a ha))
 simp only [Finset.sum_add_distrib,Finset.sum_const_zero,<- Finset.mul_sum] at l hK2 hP
 omega
private theorem lift41 (p : ∀ a ∈ A,Q41.Facts (v a))
 (hG:2*(∑ a ∈ A,((v a).G))=1048576+x.x18-x.x19)
 (hi:(∑ a ∈ A,((v a).i))<=x.x4+x.x5)
 (hH:(∑ a ∈ A,((v a).H))=x.x6)
 (ha:(∑ a ∈ A,((v a).a))=x.x8)
 (hj:(∑ a ∈ A,((v a).j))=x.x15)
 (hd:(∑ a ∈ A,((v a).d))=x.x19)
 (hK2:(∑ a ∈ A,(2*(v a).K))=x.x10)
 (hL:(∑ a ∈ A,((v a).L))=1048576+x.x13-x.x11)
 (hz:(∑ a ∈ A,((v a).a%2))=x.z)
 (hP:(∑ a ∈ A,((v a).d+2*(v a).C))=x.x17)
 (hD:(∑ a ∈ A,((v a).D))<=0)
 (hcost:4*(∑ a ∈ A,((v a).zc))<=2*(x.x18-x.x19)+x.x15-2*x.x19)
 (htw:(∑ a ∈ A,((v a).y0))<=0)
 : (-72)*x.x4+((-72)*x.x5+(96*x.x6+(8*x.z+((-8)*x.x8+((-24)*x.x10+((-12)*x.x11+(12*x.x13+((-11)*x.x15+((-20)*x.x17+(9*x.x18+((-9)*x.x19)))))))))))<=-24117248:=by
 have l:=Finset.sum_nonneg (s:=A) (fun a ha => Q41.cut (p a ha))
 simp only [Finset.sum_add_distrib,Finset.sum_const_zero,<- Finset.mul_sum] at l hK2 hP
 omega
private theorem lift42 (p : ∀ a ∈ A,Q42.Facts (v a))
 (hi:(∑ a ∈ A,((v a).i))<=x.x4+x.x5)
 (hh:(∑ a ∈ A,((v a).h))=x.x9)
 (hj:(∑ a ∈ A,((v a).j))=x.x15)
 (hd:(∑ a ∈ A,((v a).d))=x.x19)
 (hR:(∑ a ∈ A,((v a).R))=x.x14)
 (hK2:(∑ a ∈ A,(2*(v a).K))=x.x10)
 (hL:(∑ a ∈ A,((v a).L))=1048576+x.x13-x.x11)
 (hP:(∑ a ∈ A,((v a).d+2*(v a).C))=x.x17)
 (hD:(∑ a ∈ A,((v a).D))<=0)
 : (-390)*x.x4+((-390)*x.x5+((-4)*x.x9+((-192)*x.x10+((-189)*x.x11+(189*x.x13+(384*x.x14+((-187)*x.x15+((-9)*x.x17+381*x.x19))))))))<=-198180864:=by
 have l:=Finset.sum_nonneg (s:=A) (fun a ha => Q42.cut (p a ha))
 simp only [Finset.sum_add_distrib,Finset.sum_const_zero,<- Finset.mul_sum] at l hK2 hP
 omega
private theorem lift43 (p : ∀ a ∈ A,Q43.Facts (v a))
 (hG:2*(∑ a ∈ A,((v a).G))=1048576+x.x18-x.x19)
 (hi:(∑ a ∈ A,((v a).i))<=x.x4+x.x5)
 (hH:(∑ a ∈ A,((v a).H))=x.x6)
 (ha:(∑ a ∈ A,((v a).a))=x.x8)
 (hd:(∑ a ∈ A,((v a).d))=x.x19)
 (hR:(∑ a ∈ A,((v a).R))=x.x14)
 (hK2:(∑ a ∈ A,(2*(v a).K))=x.x10)
 (hL:(∑ a ∈ A,((v a).L))=1048576+x.x13-x.x11)
 (hz:(∑ a ∈ A,((v a).a%2))=x.z)
 (hP:(∑ a ∈ A,((v a).d+2*(v a).C))=x.x17)
 (hD:(∑ a ∈ A,((v a).D))<=0)
 (hcost:4*(∑ a ∈ A,((v a).zc))<=2*(x.x18-x.x19)+x.x15-2*x.x19)
 (htw:(∑ a ∈ A,((v a).y0))<=0)
 : (-756)*x.x4+((-756)*x.x5+(768*x.x6+(64*x.z+((-64)*x.x8+((-152)*x.x10+((-132)*x.x11+(132*x.x13+(84*x.x14+((-11)*x.x15+((-80)*x.x17+(2*x.x18+((-60)*x.x19))))))))))))<=-163577856:=by
 have l:=Finset.sum_nonneg (s:=A) (fun a ha => Q43.cut (p a ha))
 simp only [Finset.sum_add_distrib,Finset.sum_const_zero,<- Finset.mul_sum] at l hK2 hP
 omega
private theorem lift44 (p : ∀ a ∈ A,Q44.Facts (v a))
 (hi:(∑ a ∈ A,((v a).i))<=x.x4+x.x5)
 (hH:(∑ a ∈ A,((v a).H))=x.x6)
 (hj:(∑ a ∈ A,((v a).j))=x.x15)
 (hd:(∑ a ∈ A,((v a).d))=x.x19)
 (hR:(∑ a ∈ A,((v a).R))=x.x14)
 (hK2:(∑ a ∈ A,(2*(v a).K))=x.x10)
 (hL:(∑ a ∈ A,((v a).L))=1048576+x.x13-x.x11)
 (hP:(∑ a ∈ A,((v a).d+2*(v a).C))=x.x17)
 (hD:(∑ a ∈ A,((v a).D))<=0)
 (htw:(∑ a ∈ A,((v a).y0))<=0)
 : (-53)*x.x4+((-53)*x.x5+(96*x.x6+((-26)*x.x10+((-26)*x.x11+(26*x.x13+(51*x.x14+((-24)*x.x15+((-2)*x.x17+46*x.x19))))))))<=-27262976:=by
 have l:=Finset.sum_nonneg (s:=A) (fun a ha => Q44.cut (p a ha))
 simp only [Finset.sum_add_distrib,Finset.sum_const_zero,<- Finset.mul_sum] at l hK2 hP
 omega
private theorem lift45 (p : ∀ a ∈ A,Q45.Facts (v a))
 (hi:(∑ a ∈ A,((v a).i))<=x.x4+x.x5)
 (hj:(∑ a ∈ A,((v a).j))=x.x15)
 (hd:(∑ a ∈ A,((v a).d))=x.x19)
 (hR:(∑ a ∈ A,((v a).R))=x.x14)
 (hK2:(∑ a ∈ A,(2*(v a).K))=x.x10)
 (hL:(∑ a ∈ A,((v a).L))=1048576+x.x13-x.x11)
 (hP:(∑ a ∈ A,((v a).d+2*(v a).C))=x.x17)
 (hD:(∑ a ∈ A,((v a).D))<=0)
 (htw:(∑ a ∈ A,((v a).tw))<=0)
 : (-32)*x.x4+((-32)*x.x5+((-10)*x.x10+((-10)*x.x11+(10*x.x13+(20*x.x14+((-3)*x.x15+((-2)*x.x17+4*x.x19)))))))<=-10485760:=by
 have l:=Finset.sum_nonneg (s:=A) (fun a ha => Q45.cut (p a ha))
 simp only [Finset.sum_add_distrib,Finset.sum_const_zero,<- Finset.mul_sum] at l hK2 hP
 omega
private theorem lift46 (p : ∀ a ∈ A,Q46.Facts (v a))
 (hi:(∑ a ∈ A,((v a).i))<=x.x4+x.x5)
 (hb:(∑ a ∈ A,((v a).b))=x.x5)
 (hH:(∑ a ∈ A,((v a).H))=x.x6)
 (hj:(∑ a ∈ A,((v a).j))=x.x15)
 (hd:(∑ a ∈ A,((v a).d))=x.x19)
 (hR:(∑ a ∈ A,((v a).R))=x.x14)
 (hK2:(∑ a ∈ A,(2*(v a).K))=x.x10)
 (hL:(∑ a ∈ A,((v a).L))=1048576+x.x13-x.x11)
 (hD:(∑ a ∈ A,((v a).D))<=0)
 (hcost:4*(∑ a ∈ A,((v a).G-(v a).G%16))<=2*(x.x18-x.x19)+x.x15-2*x.x19)
 : (-2048)*x.x4+((-984)*x.x5+(1368*x.x6+((-404)*x.x10+((-368)*x.x11+(368*x.x13+(484*x.x14+((-253)*x.x15+((-122)*x.x18+628*x.x19))))))))<=-385875968:=by
 have l:=Finset.sum_nonneg (s:=A) (fun a ha => Q46.cut (p a ha))
 simp only [Finset.sum_add_distrib,Finset.sum_const_zero,<- Finset.mul_sum] at l hK2
 omega
structure uAE4_0Totals (A : Finset ι) (v : ι → Site) (x : Scalar77.Point) : Prop where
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
 sumD:(∑ a ∈ A,((v a).D))<=0
 sumcost:4*(∑ a ∈ A,((v a).G-(v a).G%8))<=2*(x.x18-x.x19)+x.x15-2*x.x19
 sumjoint:(∑ a ∈ A,((if (v a).G > 0 then (v a).f else 0:ℤ)))=x.j
theorem uAE4_0Sites (t:uAE4_0Totals A v x)
 (p40 : ∀ a ∈ A,Q40.Facts (v a)):Scalar77.uAE4_0Sites x:=
 lift40 p40 t.sumi t.sumb t.sumH t.suma t.sumj t.sumd t.sumR t.sumK2 t.sumL t.sumz t.sumP t.sumD t.sumcost t.sumjoint
theorem uAE4_0 (t:uAE4_0Totals A v x)
 (p40 : ∀ a ∈ A,Q40.Facts (v a))
 (h:Scalar77.uAE4_0Native x) (u:Scalar77.uAE4_0Unpaid x):False:=
 Scalar77.uAE4_0 x h (uAE4_0Sites t p40) u
structure uACp_1Totals (A : Finset ι) (v : ι → Site) (x : Scalar77.Point) : Prop where
 sumG:2*(∑ a ∈ A,((v a).G))=1048576+x.x18-x.x19
 sumi:(∑ a ∈ A,((v a).i))<=x.x4+x.x5
 sumH:(∑ a ∈ A,((v a).H))=x.x6
 suma:(∑ a ∈ A,((v a).a))=x.x8
 sumj:(∑ a ∈ A,((v a).j))=x.x15
 sumd:(∑ a ∈ A,((v a).d))=x.x19
 sumK2:(∑ a ∈ A,(2*(v a).K))=x.x10
 sumL:(∑ a ∈ A,((v a).L))=1048576+x.x13-x.x11
 sumz:(∑ a ∈ A,((v a).a%2))=x.z
 sumP:(∑ a ∈ A,((v a).d+2*(v a).C))=x.x17
 sumD:(∑ a ∈ A,((v a).D))<=0
 sumcost:4*(∑ a ∈ A,((v a).zc))<=2*(x.x18-x.x19)+x.x15-2*x.x19
 sumtw:(∑ a ∈ A,((v a).y0))<=0
 sumh:(∑ a ∈ A,((v a).h))=x.x9
 sumR:(∑ a ∈ A,((v a).R))=x.x14
theorem uACp_1Sites (t:uACp_1Totals A v x)
 (p41 : ∀ a ∈ A,Q41.Facts (v a))
 (p42 : ∀ a ∈ A,Q42.Facts (v a))
 (p43 : ∀ a ∈ A,Q43.Facts (v a)):Scalar77.uACp_1Sites x:=
 ⟨lift41 p41 t.sumG t.sumi t.sumH t.suma t.sumj t.sumd t.sumK2 t.sumL t.sumz t.sumP t.sumD t.sumcost t.sumtw,⟨lift42 p42 t.sumi t.sumh t.sumj t.sumd t.sumR t.sumK2 t.sumL t.sumP t.sumD,lift43 p43 t.sumG t.sumi t.sumH t.suma t.sumd t.sumR t.sumK2 t.sumL t.sumz t.sumP t.sumD t.sumcost t.sumtw⟩⟩
theorem uACp_1 (t:uACp_1Totals A v x)
 (p41 : ∀ a ∈ A,Q41.Facts (v a))
 (p42 : ∀ a ∈ A,Q42.Facts (v a))
 (p43 : ∀ a ∈ A,Q43.Facts (v a))
 (h:Scalar77.uACp_1Native x) (u:Scalar77.uACp_1Unpaid x):False:=
 Scalar77.uACp_1 x h (uACp_1Sites t p41 p42 p43) u
structure uAQK_1Totals (A : Finset ι) (v : ι → Site) (x : Scalar77.Point) : Prop where
 sumi:(∑ a ∈ A,((v a).i))<=x.x4+x.x5
 sumH:(∑ a ∈ A,((v a).H))=x.x6
 sumj:(∑ a ∈ A,((v a).j))=x.x15
 sumd:(∑ a ∈ A,((v a).d))=x.x19
 sumR:(∑ a ∈ A,((v a).R))=x.x14
 sumK2:(∑ a ∈ A,(2*(v a).K))=x.x10
 sumL:(∑ a ∈ A,((v a).L))=1048576+x.x13-x.x11
 sumP:(∑ a ∈ A,((v a).d+2*(v a).C))=x.x17
 sumD:(∑ a ∈ A,((v a).D))<=0
 sumtw:(∑ a ∈ A,((v a).y0))<=0
theorem uAQK_1Sites (t:uAQK_1Totals A v x)
 (p44 : ∀ a ∈ A,Q44.Facts (v a)):Scalar77.uAQK_1Sites x:=
 lift44 p44 t.sumi t.sumH t.sumj t.sumd t.sumR t.sumK2 t.sumL t.sumP t.sumD t.sumtw
theorem uAQK_1 (t:uAQK_1Totals A v x)
 (p44 : ∀ a ∈ A,Q44.Facts (v a))
 (h:Scalar77.uAQK_1Native x) (u:Scalar77.uAQK_1Unpaid x):False:=
 Scalar77.uAQK_1 x h (uAQK_1Sites t p44) u
structure hPayYes73_1Totals (A : Finset ι) (v : ι → Site) (x : Scalar77.Point) : Prop where
 sumi:(∑ a ∈ A,((v a).i))<=x.x4+x.x5
 sumj:(∑ a ∈ A,((v a).j))=x.x15
 sumd:(∑ a ∈ A,((v a).d))=x.x19
 sumR:(∑ a ∈ A,((v a).R))=x.x14
 sumK2:(∑ a ∈ A,(2*(v a).K))=x.x10
 sumL:(∑ a ∈ A,((v a).L))=1048576+x.x13-x.x11
 sumP:(∑ a ∈ A,((v a).d+2*(v a).C))=x.x17
 sumD:(∑ a ∈ A,((v a).D))<=0
 sumtw:(∑ a ∈ A,((v a).tw))<=0
theorem hPayYes73_1Sites (t:hPayYes73_1Totals A v x)
 (p45 : ∀ a ∈ A,Q45.Facts (v a)):Scalar77.hPayYes73_1Sites x:=
 lift45 p45 t.sumi t.sumj t.sumd t.sumR t.sumK2 t.sumL t.sumP t.sumD t.sumtw
theorem hPayYes73_1 (t:hPayYes73_1Totals A v x)
 (p45 : ∀ a ∈ A,Q45.Facts (v a))
 (h:Scalar77.hPayYes73_1Native x) (u:Scalar77.hPayYes73_1Unpaid x):False:=
 Scalar77.hPayYes73_1 x h (hPayYes73_1Sites t p45) u
structure uAQG_0Totals (A : Finset ι) (v : ι → Site) (x : Scalar77.Point) : Prop where
 sumi:(∑ a ∈ A,((v a).i))<=x.x4+x.x5
 sumb:(∑ a ∈ A,((v a).b))=x.x5
 sumH:(∑ a ∈ A,((v a).H))=x.x6
 sumj:(∑ a ∈ A,((v a).j))=x.x15
 sumd:(∑ a ∈ A,((v a).d))=x.x19
 sumR:(∑ a ∈ A,((v a).R))=x.x14
 sumK2:(∑ a ∈ A,(2*(v a).K))=x.x10
 sumL:(∑ a ∈ A,((v a).L))=1048576+x.x13-x.x11
 sumD:(∑ a ∈ A,((v a).D))<=0
 sumcost:4*(∑ a ∈ A,((v a).G-(v a).G%16))<=2*(x.x18-x.x19)+x.x15-2*x.x19
theorem uAQG_0Sites (t:uAQG_0Totals A v x)
 (p46 : ∀ a ∈ A,Q46.Facts (v a)):Scalar77.uAQG_0Sites x:=
 lift46 p46 t.sumi t.sumb t.sumH t.sumj t.sumd t.sumR t.sumK2 t.sumL t.sumD t.sumcost
theorem uAQG_0 (t:uAQG_0Totals A v x)
 (p46 : ∀ a ∈ A,Q46.Facts (v a))
 (h:Scalar77.uAQG_0Native x) (u:Scalar77.uAQG_0Unpaid x):False:=
 Scalar77.uAQG_0 x h (uAQG_0Sites t p46) u
structure uAQG_1Totals (A : Finset ι) (v : ι → Site) (x : Scalar77.Point) : Prop where
 sumi:(∑ a ∈ A,((v a).i))<=x.x4+x.x5
 sumb:(∑ a ∈ A,((v a).b))=x.x5
 sumH:(∑ a ∈ A,((v a).H))=x.x6
 sumj:(∑ a ∈ A,((v a).j))=x.x15
 sumd:(∑ a ∈ A,((v a).d))=x.x19
 sumR:(∑ a ∈ A,((v a).R))=x.x14
 sumK2:(∑ a ∈ A,(2*(v a).K))=x.x10
 sumL:(∑ a ∈ A,((v a).L))=1048576+x.x13-x.x11
 sumD:(∑ a ∈ A,((v a).D))<=0
 sumcost:4*(∑ a ∈ A,((v a).G-(v a).G%16))<=2*(x.x18-x.x19)+x.x15-2*x.x19
theorem uAQG_1Sites (t:uAQG_1Totals A v x)
 (p46 : ∀ a ∈ A,Q46.Facts (v a)):Scalar77.uAQG_1Sites x:=
 lift46 p46 t.sumi t.sumb t.sumH t.sumj t.sumd t.sumR t.sumK2 t.sumL t.sumD t.sumcost
theorem uAQG_1 (t:uAQG_1Totals A v x)
 (p46 : ∀ a ∈ A,Q46.Facts (v a))
 (h:Scalar77.uAQG_1Native x) (u:Scalar77.uAQG_1Unpaid x):False:=
 Scalar77.uAQG_1 x h (uAQG_1Sites t p46) u
structure uACp_0Totals (A : Finset ι) (v : ι → Site) (x : Scalar77.Point) : Prop where
 sumi:(∑ a ∈ A,((v a).i))<=x.x4+x.x5
 sumH:(∑ a ∈ A,((v a).H))=x.x6
 sumj:(∑ a ∈ A,((v a).j))=x.x15
 sumd:(∑ a ∈ A,((v a).d))=x.x19
 sumR:(∑ a ∈ A,((v a).R))=x.x14
 sumK2:(∑ a ∈ A,(2*(v a).K))=x.x10
 sumL:(∑ a ∈ A,((v a).L))=1048576+x.x13-x.x11
 sumP:(∑ a ∈ A,((v a).d+2*(v a).C))=x.x17
 sumD:(∑ a ∈ A,((v a).D))<=0
 sumcost:4*(∑ a ∈ A,((v a).zc))<=2*(x.x18-x.x19)+x.x15-2*x.x19
 sumtw:(∑ a ∈ A,((v a).y0))<=0
theorem uACp_0Sites (t:uACp_0Totals A v x)
 (p4 : ∀ a ∈ A,Q04.Facts (v a)):Scalar77.uACp_0Sites x:=
 lift04 p4 t.sumi t.sumH t.sumj t.sumd t.sumR t.sumK2 t.sumL t.sumP t.sumD t.sumcost t.sumtw
theorem uACp_0 (t:uACp_0Totals A v x)
 (p4 : ∀ a ∈ A,Q04.Facts (v a))
 (h:Scalar77.uACp_0Native x) (u:Scalar77.uACp_0Unpaid x):False:=
 Scalar77.uACp_0 x h (uACp_0Sites t p4) u
structure uAQK_0_h64Totals (A : Finset ι) (v : ι → Site) (x : Scalar77.Point) : Prop where
 sumG:2*(∑ a ∈ A,((v a).G))=1048576+x.x18-x.x19
 sumi:(∑ a ∈ A,((v a).i))<=x.x4+x.x5
 sumH:(∑ a ∈ A,((v a).H))=x.x6
 sumj:(∑ a ∈ A,((v a).j))=x.x15
 sumd:(∑ a ∈ A,((v a).d))=x.x19
 sumK2:(∑ a ∈ A,(2*(v a).K))=x.x10
 sumL:(∑ a ∈ A,((v a).L))=1048576+x.x13-x.x11
 sumP:(∑ a ∈ A,((v a).d+2*(v a).C))=x.x17
 sumD:(∑ a ∈ A,((v a).D))<=0
 sumcost:4*(∑ a ∈ A,((v a).zc))<=2*(x.x18-x.x19)+x.x15-2*x.x19
 sumtw:(∑ a ∈ A,((v a).y0))<=0
 sumR:(∑ a ∈ A,((v a).R))=x.x14
 sumb:(∑ a ∈ A,((v a).b))=x.x5
 sumbb:2*(∑ a ∈ A,((v a).bb))=x.x18-x.x19
theorem uAQK_0_h64Sites (t:uAQK_0_h64Totals A v x)
 (p5 : ∀ a ∈ A,Q05.Facts (v a))
 (p6 : ∀ a ∈ A,Q06.Facts (v a))
 (p7 : ∀ a ∈ A,Q07.Facts (v a)):Scalar77.uAQK_0_h64Sites x:=
 ⟨lift05 p5 t.sumG t.sumi t.sumH t.sumj t.sumd t.sumK2 t.sumL t.sumP t.sumD t.sumcost t.sumtw,⟨lift06 p6 t.sumi t.sumH t.sumj t.sumd t.sumR t.sumK2 t.sumL t.sumP t.sumD t.sumcost t.sumtw,lift07 p7 t.sumG t.sumi t.sumb t.sumH t.sumj t.sumbb t.sumd t.sumR t.sumK2 t.sumL t.sumP t.sumD t.sumcost t.sumtw⟩⟩
theorem uAQK_0_h64 (t:uAQK_0_h64Totals A v x)
 (p5 : ∀ a ∈ A,Q05.Facts (v a))
 (p6 : ∀ a ∈ A,Q06.Facts (v a))
 (p7 : ∀ a ∈ A,Q07.Facts (v a))
 (h:Scalar77.uAQK_0_h64Native x) (u:Scalar77.uAQK_0_h64Unpaid x):False:=
 Scalar77.uAQK_0_h64 x h (uAQK_0_h64Sites t p5 p6 p7) u
structure uAQK_0_h128Totals (A : Finset ι) (v : ι → Site) (x : Scalar77.Point) : Prop where
 sumi:(∑ a ∈ A,((v a).i))<=x.x4+x.x5
 sumH:(∑ a ∈ A,((v a).H))=x.x6
 sumj:(∑ a ∈ A,((v a).j))=x.x15
 sumd:(∑ a ∈ A,((v a).d))=x.x19
 sumR:(∑ a ∈ A,((v a).R))=x.x14
 sumK2:(∑ a ∈ A,(2*(v a).K))=x.x10
 sumL:(∑ a ∈ A,((v a).L))=1048576+x.x13-x.x11
 sumP:(∑ a ∈ A,((v a).d+2*(v a).C))=x.x17
 sumD:(∑ a ∈ A,((v a).D))<=0
 sumcost:4*(∑ a ∈ A,((v a).zc))<=2*(x.x18-x.x19)+x.x15-2*x.x19
 sumtw:(∑ a ∈ A,((v a).y0))<=0
 sumG:2*(∑ a ∈ A,((v a).G))=1048576+x.x18-x.x19
 sumb:(∑ a ∈ A,((v a).b))=x.x5
 sumbb:2*(∑ a ∈ A,((v a).bb))=x.x18-x.x19
 sumso:(∑ a ∈ A,((if (v a).e=0/\(v a).a=1/\(v a).h > 0 then 1 else 0:ℤ)))<=x.x25
 sumthin:(∑ a ∈ A,((if (v a).E=1/\((v a).a ≠ 1\/(v a).h ≠ 0) then 1 else 0:ℤ)))<=x.x20
theorem uAQK_0_h128Sites (t:uAQK_0_h128Totals A v x)
 (p6 : ∀ a ∈ A,Q06.Facts (v a))
 (p8 : ∀ a ∈ A,Q08.Facts (v a)):Scalar77.uAQK_0_h128Sites x:=
 ⟨lift06 p6 t.sumi t.sumH t.sumj t.sumd t.sumR t.sumK2 t.sumL t.sumP t.sumD t.sumcost t.sumtw,lift08 p8 t.sumG t.sumi t.sumb t.sumH t.sumj t.sumbb t.sumd t.sumR t.sumK2 t.sumL t.sumso t.sumP t.sumD t.sumcost t.sumtw t.sumthin⟩
theorem uAQK_0_h128 (t:uAQK_0_h128Totals A v x)
 (p6 : ∀ a ∈ A,Q06.Facts (v a))
 (p8 : ∀ a ∈ A,Q08.Facts (v a))
 (h:Scalar77.uAQK_0_h128Native x) (u:Scalar77.uAQK_0_h128Unpaid x):False:=
 Scalar77.uAQK_0_h128 x h (uAQK_0_h128Sites t p6 p8) u
structure uAQK_0_h256Totals (A : Finset ι) (v : ι → Site) (x : Scalar77.Point) : Prop where
 sumG:2*(∑ a ∈ A,((v a).G))=1048576+x.x18-x.x19
 sumi:(∑ a ∈ A,((v a).i))<=x.x4+x.x5
 sumH:(∑ a ∈ A,((v a).H))=x.x6
 sumj:(∑ a ∈ A,((v a).j))=x.x15
 sumR:(∑ a ∈ A,((v a).R))=x.x14
 sumK2:(∑ a ∈ A,(2*(v a).K))=x.x10
 sumL:(∑ a ∈ A,((v a).L))=1048576+x.x13-x.x11
 sumP:(∑ a ∈ A,((v a).d+2*(v a).C))=x.x17
 sumD:(∑ a ∈ A,((v a).D))<=0
 sumcost:4*(∑ a ∈ A,((v a).zc))<=2*(x.x18-x.x19)+x.x15-2*x.x19
 sumtw:(∑ a ∈ A,((v a).y0))<=0
 sumb:(∑ a ∈ A,((v a).b))=x.x5
 sumE:(∑ a ∈ A,((v a).E))=x.x7
 suma:(∑ a ∈ A,((v a).a))=x.x8
 sumd:(∑ a ∈ A,((v a).d))=x.x19
 sumz:(∑ a ∈ A,((v a).a%2))=x.z
theorem uAQK_0_h256Sites (t:uAQK_0_h256Totals A v x)
 (p9 : ∀ a ∈ A,Q09.Facts (v a))
 (p10 : ∀ a ∈ A,Q10.Facts (v a)):Scalar77.uAQK_0_h256Sites x:=
 ⟨lift09 p9 t.sumG t.sumi t.sumH t.sumj t.sumR t.sumK2 t.sumL t.sumP t.sumD t.sumcost t.sumtw,lift10 p10 t.sumG t.sumi t.sumb t.sumH t.sumE t.suma t.sumj t.sumd t.sumR t.sumK2 t.sumL t.sumz t.sumP t.sumD t.sumcost t.sumtw⟩
theorem uAQK_0_h256 (t:uAQK_0_h256Totals A v x)
 (p9 : ∀ a ∈ A,Q09.Facts (v a))
 (p10 : ∀ a ∈ A,Q10.Facts (v a))
 (h:Scalar77.uAQK_0_h256Native x) (u:Scalar77.uAQK_0_h256Unpaid x):False:=
 Scalar77.uAQK_0_h256 x h (uAQK_0_h256Sites t p9 p10) u
structure uAQK_0_h512Totals (A : Finset ι) (v : ι → Site) (x : Scalar77.Point) : Prop where
 sumG:2*(∑ a ∈ A,((v a).G))=1048576+x.x18-x.x19
 sumi:(∑ a ∈ A,((v a).i))<=x.x4+x.x5
 sumb:(∑ a ∈ A,((v a).b))=x.x5
 sumH:(∑ a ∈ A,((v a).H))=x.x6
 sumj:(∑ a ∈ A,((v a).j))=x.x15
 sumd:(∑ a ∈ A,((v a).d))=x.x19
 sumR:(∑ a ∈ A,((v a).R))=x.x14
 sumK2:(∑ a ∈ A,(2*(v a).K))=x.x10
 sumL:(∑ a ∈ A,((v a).L))=1048576+x.x13-x.x11
 sumP:(∑ a ∈ A,((v a).d+2*(v a).C))=x.x17
 sumD:(∑ a ∈ A,((v a).D))<=0
 sumcost:4*(∑ a ∈ A,((v a).zc))<=2*(x.x18-x.x19)+x.x15-2*x.x19
 sumtw:(∑ a ∈ A,((v a).y0))<=0
theorem uAQK_0_h512Sites (t:uAQK_0_h512Totals A v x)
 (p11 : ∀ a ∈ A,Q11.Facts (v a)):Scalar77.uAQK_0_h512Sites x:=
 lift11 p11 t.sumG t.sumi t.sumb t.sumH t.sumj t.sumd t.sumR t.sumK2 t.sumL t.sumP t.sumD t.sumcost t.sumtw
theorem uAQK_0_h512 (t:uAQK_0_h512Totals A v x)
 (p11 : ∀ a ∈ A,Q11.Facts (v a))
 (h:Scalar77.uAQK_0_h512Native x) (u:Scalar77.uAQK_0_h512Unpaid x):False:=
 Scalar77.uAQK_0_h512 x h (uAQK_0_h512Sites t p11) u
structure hPayYes73_0Totals (A : Finset ι) (v : ι → Site) (x : Scalar77.Point) : Prop where
 sumG:2*(∑ a ∈ A,((v a).G))=1048576+x.x18-x.x19
 sumi:(∑ a ∈ A,((v a).i))<=x.x4+x.x5
 sumb:(∑ a ∈ A,((v a).b))=x.x5
 sumH:(∑ a ∈ A,((v a).H))=x.x6
 sumh:(∑ a ∈ A,((v a).h))=x.x9
 sumj:(∑ a ∈ A,((v a).j))=x.x15
 sumd:(∑ a ∈ A,((v a).d))=x.x19
 sumR:(∑ a ∈ A,((v a).R))=x.x14
 sumK2:(∑ a ∈ A,(2*(v a).K))=x.x10
 sumL:(∑ a ∈ A,((v a).L))=1048576+x.x13-x.x11
 sumP:(∑ a ∈ A,((v a).d+2*(v a).C))=x.x17
 sumD:(∑ a ∈ A,((v a).D))<=0
 sumtw:(∑ a ∈ A,((v a).tw))<=0
theorem hPayYes73_0Sites (t:hPayYes73_0Totals A v x)
 (p12 : ∀ a ∈ A,Q12.Facts (v a)):Scalar77.hPayYes73_0Sites x:=
 lift12 p12 t.sumG t.sumi t.sumb t.sumH t.sumh t.sumj t.sumd t.sumR t.sumK2 t.sumL t.sumP t.sumD t.sumtw
theorem hPayYes73_0 (t:hPayYes73_0Totals A v x)
 (p12 : ∀ a ∈ A,Q12.Facts (v a))
 (h:Scalar77.hPayYes73_0Native x) (u:Scalar77.hPayYes73_0Unpaid x):False:=
 Scalar77.hPayYes73_0 x h (hPayYes73_0Sites t p12) u
structure uAQF_0Totals (A : Finset ι) (v : ι → Site) (x : Scalar77.Point) : Prop where
 sumG:2*(∑ a ∈ A,((v a).G))=1048576+x.x18-x.x19
 sumi:(∑ a ∈ A,((v a).i))<=x.x4+x.x5
 sumH:(∑ a ∈ A,((v a).H))=x.x6
 sumE:(∑ a ∈ A,((v a).E))=x.x7
 suma:(∑ a ∈ A,((v a).a))=x.x8
 sumd:(∑ a ∈ A,((v a).d))=x.x19
 sumK2:(∑ a ∈ A,(2*(v a).K))=x.x10
 sumL:(∑ a ∈ A,((v a).L))=1048576+x.x13-x.x11
 sumz:(∑ a ∈ A,((v a).a%2))=x.z
 sumP:(∑ a ∈ A,((v a).d+2*(v a).C))=x.x17
 sumD:(∑ a ∈ A,((v a).D))<=0
 sumcost:4*(∑ a ∈ A,((v a).G-(v a).G%16))<=2*(x.x18-x.x19)+x.x15-2*x.x19
 sumthin:(∑ a ∈ A,((if (v a).E=1/\((v a).a ≠ 1\/(v a).h ≠ 0) then 1 else 0:ℤ)))<=x.x20
 sumb:(∑ a ∈ A,((v a).b))=x.x5
 sumj:(∑ a ∈ A,((v a).j))=x.x15
 sumR:(∑ a ∈ A,((v a).R))=x.x14
theorem uAQF_0Sites (t:uAQF_0Totals A v x)
 (p13 : ∀ a ∈ A,Q13.Facts (v a))
 (p14 : ∀ a ∈ A,Q14.Facts (v a))
 (p15 : ∀ a ∈ A,Q15.Facts (v a)):Scalar77.uAQF_0Sites x:=
 ⟨lift13 p13 t.sumG t.sumi t.sumH t.sumE t.suma t.sumd t.sumK2 t.sumL t.sumz t.sumP t.sumD t.sumcost t.sumthin,⟨lift14 p14 t.sumG t.sumi t.sumb t.sumH t.sumE t.suma t.sumj t.sumd t.sumR t.sumK2 t.sumL t.sumz t.sumP t.sumthin,lift15 p15 t.sumG t.sumi t.sumb t.sumH t.sumE t.sumj t.sumd t.sumR t.sumK2 t.sumL t.sumP t.sumD t.sumcost t.sumthin⟩⟩
theorem uAQF_0 (t:uAQF_0Totals A v x)
 (p13 : ∀ a ∈ A,Q13.Facts (v a))
 (p14 : ∀ a ∈ A,Q14.Facts (v a))
 (p15 : ∀ a ∈ A,Q15.Facts (v a))
 (h:Scalar77.uAQF_0Native x) (u:Scalar77.uAQF_0Unpaid x):False:=
 Scalar77.uAQF_0 x h (uAQF_0Sites t p13 p14 p15) u
structure uAQF_1Totals (A : Finset ι) (v : ι → Site) (x : Scalar77.Point) : Prop where
 sumG:2*(∑ a ∈ A,((v a).G))=1048576+x.x18-x.x19
 sumi:(∑ a ∈ A,((v a).i))<=x.x4+x.x5
 sumH:(∑ a ∈ A,((v a).H))=x.x6
 sumE:(∑ a ∈ A,((v a).E))=x.x7
 suma:(∑ a ∈ A,((v a).a))=x.x8
 sumd:(∑ a ∈ A,((v a).d))=x.x19
 sumK2:(∑ a ∈ A,(2*(v a).K))=x.x10
 sumL:(∑ a ∈ A,((v a).L))=1048576+x.x13-x.x11
 sumz:(∑ a ∈ A,((v a).a%2))=x.z
 sumP:(∑ a ∈ A,((v a).d+2*(v a).C))=x.x17
 sumD:(∑ a ∈ A,((v a).D))<=0
 sumcost:4*(∑ a ∈ A,((v a).G-(v a).G%16))<=2*(x.x18-x.x19)+x.x15-2*x.x19
 sumthin:(∑ a ∈ A,((if (v a).E=1/\((v a).a ≠ 1\/(v a).h ≠ 0) then 1 else 0:ℤ)))<=x.x20
 sumb:(∑ a ∈ A,((v a).b))=x.x5
 sumj:(∑ a ∈ A,((v a).j))=x.x15
 sumR:(∑ a ∈ A,((v a).R))=x.x14
theorem uAQF_1Sites (t:uAQF_1Totals A v x)
 (p13 : ∀ a ∈ A,Q13.Facts (v a))
 (p14 : ∀ a ∈ A,Q14.Facts (v a))
 (p15 : ∀ a ∈ A,Q15.Facts (v a)):Scalar77.uAQF_1Sites x:=
 ⟨lift13 p13 t.sumG t.sumi t.sumH t.sumE t.suma t.sumd t.sumK2 t.sumL t.sumz t.sumP t.sumD t.sumcost t.sumthin,⟨lift14 p14 t.sumG t.sumi t.sumb t.sumH t.sumE t.suma t.sumj t.sumd t.sumR t.sumK2 t.sumL t.sumz t.sumP t.sumthin,lift15 p15 t.sumG t.sumi t.sumb t.sumH t.sumE t.sumj t.sumd t.sumR t.sumK2 t.sumL t.sumP t.sumD t.sumcost t.sumthin⟩⟩
theorem uAQF_1 (t:uAQF_1Totals A v x)
 (p13 : ∀ a ∈ A,Q13.Facts (v a))
 (p14 : ∀ a ∈ A,Q14.Facts (v a))
 (p15 : ∀ a ∈ A,Q15.Facts (v a))
 (h:Scalar77.uAQF_1Native x) (u:Scalar77.uAQF_1Unpaid x):False:=
 Scalar77.uAQF_1 x h (uAQF_1Sites t p13 p14 p15) u
structure u3lo63_0Totals (A : Finset ι) (v : ι → Site) (x : Scalar77.Point) : Prop where
 sumG:2*(∑ a ∈ A,((v a).G))=1048576+x.x18-x.x19
 sumi:(∑ a ∈ A,((v a).i))<=x.x4+x.x5
 sumH:(∑ a ∈ A,((v a).H))=x.x6
 sumE:(∑ a ∈ A,((v a).E))=x.x7
 suma:(∑ a ∈ A,((v a).a))=x.x8
 sumj:(∑ a ∈ A,((v a).j))=x.x15
 sumK2:(∑ a ∈ A,(2*(v a).K))=x.x10
 sumL:(∑ a ∈ A,((v a).L))=1048576+x.x13-x.x11
 sumz:(∑ a ∈ A,((v a).a%2))=x.z
 sumP:(∑ a ∈ A,((v a).d+2*(v a).C))=x.x17
 sumcost:4*(∑ a ∈ A,((v a).G-(v a).G%16))<=2*(x.x18-x.x19)+x.x15-2*x.x19
 sumjoint:(∑ a ∈ A,((if (v a).G > 0 then (v a).f else 0:ℤ)))=x.j8
 sumht:32*(∑ a ∈ A,((v a).ht))<=2*(x.x18-x.x19)+x.x15-2*x.x19
 sumR:(∑ a ∈ A,((v a).R))=x.x14
 sumso:(∑ a ∈ A,((if (v a).e=0/\(v a).a=1/\(v a).h > 0 then 1 else 0:ℤ)))<=x.x25
 sumD:(∑ a ∈ A,((v a).D))<=0
 sumb:(∑ a ∈ A,((v a).b))=x.x5
 sumd:(∑ a ∈ A,((v a).d))=x.x19
 sumthin:(∑ a ∈ A,((if (v a).E=1/\((v a).a ≠ 1\/(v a).h ≠ 0) then 1 else 0:ℤ)))<=x.x20
theorem u3lo63_0Sites (t:u3lo63_0Totals A v x)
 (p16 : ∀ a ∈ A,Q16.Facts (v a))
 (p17 : ∀ a ∈ A,Q17.Facts (v a))
 (p18 : ∀ a ∈ A,Q18.Facts (v a))
 (p19 : ∀ a ∈ A,Q19.Facts (v a))
 (p20 : ∀ a ∈ A,Q20.Facts (v a)):Scalar77.u3lo63_0Sites x:=
 ⟨⟨lift16 p16 t.sumG t.sumi t.sumH t.sumE t.suma t.sumj t.sumK2 t.sumL t.sumz t.sumP t.sumcost t.sumjoint t.sumht,lift17 p17 t.sumi t.sumH t.sumj t.sumR t.sumK2 t.sumL t.sumso t.sumP t.sumD t.sumcost t.sumjoint t.sumht⟩,⟨lift18 p18 t.sumG t.sumi t.sumb t.sumH t.sumE t.suma t.sumj t.sumd t.sumR t.sumK2 t.sumL t.sumz t.sumso t.sumP t.sumD t.sumcost t.sumjoint t.sumht t.sumthin,⟨lift19 p19 t.sumG t.sumi t.sumb t.sumH t.suma t.sumj t.sumd t.sumK2 t.sumL t.sumz t.sumso t.sumP t.sumD t.sumcost t.sumjoint t.sumht t.sumthin,lift20 p20 t.sumG t.sumi t.sumb t.sumH t.suma t.sumj t.sumd t.sumR t.sumK2 t.sumL t.sumz t.sumso t.sumP t.sumD t.sumcost t.sumjoint t.sumht⟩⟩⟩
theorem u3lo63_0 (t:u3lo63_0Totals A v x)
 (p16 : ∀ a ∈ A,Q16.Facts (v a))
 (p17 : ∀ a ∈ A,Q17.Facts (v a))
 (p18 : ∀ a ∈ A,Q18.Facts (v a))
 (p19 : ∀ a ∈ A,Q19.Facts (v a))
 (p20 : ∀ a ∈ A,Q20.Facts (v a))
 (h:Scalar77.u3lo63_0Native x) (u:Scalar77.u3lo63_0Unpaid x):False:=
 Scalar77.u3lo63_0 x h (u3lo63_0Sites t p16 p17 p18 p19 p20) u
structure u3lo63_1Totals (A : Finset ι) (v : ι → Site) (x : Scalar77.Point) : Prop where
 sumG:2*(∑ a ∈ A,((v a).G))=1048576+x.x18-x.x19
 sumi:(∑ a ∈ A,((v a).i))<=x.x4+x.x5
 sumH:(∑ a ∈ A,((v a).H))=x.x6
 sumE:(∑ a ∈ A,((v a).E))=x.x7
 suma:(∑ a ∈ A,((v a).a))=x.x8
 sumj:(∑ a ∈ A,((v a).j))=x.x15
 sumK2:(∑ a ∈ A,(2*(v a).K))=x.x10
 sumL:(∑ a ∈ A,((v a).L))=1048576+x.x13-x.x11
 sumz:(∑ a ∈ A,((v a).a%2))=x.z
 sumP:(∑ a ∈ A,((v a).d+2*(v a).C))=x.x17
 sumcost:4*(∑ a ∈ A,((v a).G-(v a).G%16))<=2*(x.x18-x.x19)+x.x15-2*x.x19
 sumjoint:(∑ a ∈ A,((if (v a).G > 0 then (v a).f else 0:ℤ)))=x.j8
 sumht:32*(∑ a ∈ A,((v a).ht))<=2*(x.x18-x.x19)+x.x15-2*x.x19
 sumR:(∑ a ∈ A,((v a).R))=x.x14
 sumso:(∑ a ∈ A,((if (v a).e=0/\(v a).a=1/\(v a).h > 0 then 1 else 0:ℤ)))<=x.x25
 sumD:(∑ a ∈ A,((v a).D))<=0
 sumb:(∑ a ∈ A,((v a).b))=x.x5
 sumd:(∑ a ∈ A,((v a).d))=x.x19
 sumthin:(∑ a ∈ A,((if (v a).E=1/\((v a).a ≠ 1\/(v a).h ≠ 0) then 1 else 0:ℤ)))<=x.x20
theorem u3lo63_1Sites (t:u3lo63_1Totals A v x)
 (p16 : ∀ a ∈ A,Q16.Facts (v a))
 (p17 : ∀ a ∈ A,Q17.Facts (v a))
 (p18 : ∀ a ∈ A,Q18.Facts (v a))
 (p19 : ∀ a ∈ A,Q19.Facts (v a))
 (p20 : ∀ a ∈ A,Q20.Facts (v a)):Scalar77.u3lo63_1Sites x:=
 ⟨⟨lift16 p16 t.sumG t.sumi t.sumH t.sumE t.suma t.sumj t.sumK2 t.sumL t.sumz t.sumP t.sumcost t.sumjoint t.sumht,lift17 p17 t.sumi t.sumH t.sumj t.sumR t.sumK2 t.sumL t.sumso t.sumP t.sumD t.sumcost t.sumjoint t.sumht⟩,⟨lift18 p18 t.sumG t.sumi t.sumb t.sumH t.sumE t.suma t.sumj t.sumd t.sumR t.sumK2 t.sumL t.sumz t.sumso t.sumP t.sumD t.sumcost t.sumjoint t.sumht t.sumthin,⟨lift19 p19 t.sumG t.sumi t.sumb t.sumH t.suma t.sumj t.sumd t.sumK2 t.sumL t.sumz t.sumso t.sumP t.sumD t.sumcost t.sumjoint t.sumht t.sumthin,lift20 p20 t.sumG t.sumi t.sumb t.sumH t.suma t.sumj t.sumd t.sumR t.sumK2 t.sumL t.sumz t.sumso t.sumP t.sumD t.sumcost t.sumjoint t.sumht⟩⟩⟩
theorem u3lo63_1 (t:u3lo63_1Totals A v x)
 (p16 : ∀ a ∈ A,Q16.Facts (v a))
 (p17 : ∀ a ∈ A,Q17.Facts (v a))
 (p18 : ∀ a ∈ A,Q18.Facts (v a))
 (p19 : ∀ a ∈ A,Q19.Facts (v a))
 (p20 : ∀ a ∈ A,Q20.Facts (v a))
 (h:Scalar77.u3lo63_1Native x) (u:Scalar77.u3lo63_1Unpaid x):False:=
 Scalar77.u3lo63_1 x h (u3lo63_1Sites t p16 p17 p18 p19 p20) u
end ProximityPrize.SubmissionBinaryLower.ucl.Bill77
