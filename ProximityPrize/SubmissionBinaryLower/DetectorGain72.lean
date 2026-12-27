import ProximityPrize.SubmissionBinaryLower.PriceFacts50

set_option linter.all false
set_option maxHeartbeats 4800000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
variable {F:Type*} [Field F] [CharP F 2]

/-- With vanishing detector and nonvanishing determinant, the two halves
of the eighth-power expansion are proportional. -/
theorem detectorMinor72 (s:Coeff F) (u:F) (hu:∀ z:F,z^2≠u)
 (hd:detector s u=0) (hn:determinant s u≠0):s.a*s.i+s.c*s.e=0:=by
 rw[detector_expansion] at hd
 have h:=middle_zero_of_three_terms hu hd
 rw[h,zero_pow (by decide:8≠0),mul_zero,add_zero] at hd
 have h1:s.c*s.j+s.d*s.i=0:=by
  by_contra x
  apply hu ((s.a*s.h+s.b*s.e)/(s.c*s.j+s.d*s.i))
  have f:(s.a*s.h+s.b*s.e)^8=u^4*(s.c*s.j+s.d*s.i)^8:=by
   linear_combination hd-CharTwo.two_eq_zero (R:=F)*(u^4*(s.c*s.j+s.d*s.i)^8)
  have g:((s.a*s.h+s.b*s.e)/(s.c*s.j+s.d*s.i))^8=u^4:=by
   rw[div_pow,f,mul_div_cancel_right₀ _ (pow_ne_zero _ x)]
  let z:=(s.a*s.h+s.b*s.e)/(s.c*s.j+s.d*s.i)
  have fz:z^8=u^4:=g
  have ez:(z^2+u)^4=0:=by
   rw[show (z^2+u)^4=((z^2+u)^2)^2 by ring,add_pow_char _ _ 2,add_pow_char _ _ 2]
   rw[show ((z^2)^2)^2=z^8 by ring,show (u^2)^2=u^4 by ring,fz]
   exact CharTwo.add_self_eq_zero _
  have f0:z^2+u=0:=by by_contra ht;exact pow_ne_zero 4 ht ez
  change z^2=u
  linear_combination f0-CharTwo.two_eq_zero (R:=F)*u
 have h0:s.a*s.h+s.b*s.e=0:=by
  rw[h1,zero_pow (by decide:8≠0),mul_zero,add_zero] at hd
  by_contra ht
  exact pow_ne_zero 8 ht hd
 have eq:(s.a*s.i+s.c*s.e)*(s.a*s.d+s.b*s.c+u*(s.e*s.j+s.h*s.i))=0:=by
  unfold middle at h
  linear_combination
   (s.c^2+u*s.i^2)*h0+(s.a*s.c+u*s.i*s.e)*h+(s.a^2+u*s.e^2)*h1-
    CharTwo.two_eq_zero (R:=F)*(s.a*s.c^2*s.h+s.a^2*s.c*s.j+
      u*s.b*s.e*s.i^2+u*s.d*s.i*s.e^2)
 refine (mul_eq_zero.mp eq).resolve_right (fun v=>hn ?_)
 rw[determinant_expansion,h,v,zero_pow (by decide:8≠0),mul_zero,add_zero]

namespace Trial
private theorem normalizedGain72 (P Q R S f u:F) (hu:u≠0) :
 R^2+Q^3+P^2*S+Q*S+(P^2+Q)*(1+f)/u^4 =
 (R+P/u^2)^2 + Q*(Q+1/u^2)^2 + (P^2+Q)*(S+f/u^4):=by
 rw[add_pow_char _ _ 2,add_pow_char _ _ 2]
 field_simp
 ring

theorem psiThree72 (p:Place F) (s y:Coeff F) (u:F) (d:Hasse F)
 (du:d.d1 u≠0) (un:u≠0) (ns:∀ z:F,z^2≠u) (us:p.ord u=1)
 (inv:g s u*g y u=1) (hs:g s u≠0) (hy:g y u≠0)
 (det:detector y u=0) (nz:determinant y u≠0)
 (h3:p.ord (u/g s u)=3) {A:F} (hA:p.lb A 0):
 p.lb (psiV s u A) (-3):=by
 have fo:u/g s u=u*g y u:=by
  apply (div_eq_iff hs).mpr
  rw[mul_assoc,mul_comm (g y u),inv,mul_one]
 have yy:p.ord (g y u)=2:=by
  rw[fo,p.mul un hy] at h3
  omega
 obtain ⟨a,b,c,yd,ye,t,i,j⟩:=p.weight_lower y u un (Or.inl us) 2 (Or.inr yy.ge)
 have a8:=improve p (b:=8) a (by omega)
 have b8:=improve p (b:=8) b (by omega)
 have d0:=improve p (b:=0) yd (by omega)
 have e0:=improve p (b:=0) ye (by omega)
 have t0:=improve p (b:=0) t (by omega)
 have i0:=improve p (b:=0) i (by omega)
 have j0:=improve p (b:=0) j (by omega)
 have u1:p.lb u 1:=Or.inr us.ge
 have u2:=p.power_lb un 2
 have u3:=p.power_lb un 3
 have u4:=p.power_lb un 4
 have c10:p.lb (c1 y u) 4:=(b8.weaken (by decide)).add ((u4.mul t0).weaken (by omega))
 have c30:p.lb (c3 y u) 0:=d0.add ((u4.mul j0).weaken (by omega))
 have hc:¬p.lb (y.c^8) 1:=by
  intro hi
  have b2:p.lb (c2 y u) 1:=hi.add ((u4.mul i0).weaken (by omega))
  have b0:p.lb (c0 y u) 3:=(a8.weaken (by decide)).add ((u4.mul e0).weaken (by omega))
  have hg:p.lb (g y u) 3:=((b0.add ((u1.mul c10).weaken (by decide))).add
   ((u2.mul b2).weaken (by omega))).add ((u3.mul c30).weaken (by omega))
  have:=hg.resolve_left hy
  omega
 have cn:y.c^8≠0:=fun v=>hc (.inl v)
 have co:p.ord (y.c^8)<1:=lt_of_not_ge (fun v=>hc (.inr v))
 have e8:p.lb (y.e^8) 8:=by
  have id:y.c*y.e=y.a*y.i:=by
   linear_combination detectorMinor72 y u ns det nz-CharTwo.two_eq_zero (R:=F)*(y.a*y.i)
  have id8:y.e^8=y.a^8*y.i^8/y.c^8:=(eq_div_iff cn).mpr (by
   rw[mul_comm,←mul_pow,id,mul_pow])
  rw[id8]
  exact ((a8.mul i0).div cn).weaken (by omega)
 have c00:p.lb (c0 y u) 8:=a8.add ((u4.mul e8).weaken (by omega))
 have c20:p.lb (c2 y u) 0:=(c.weaken (by omega)).add ((u4.mul i0).weaken (by omega))
 have B:p.lb (g1 y u) 2:=(c10.weaken (by decide)).add ((u2.mul c30).weaken (by omega))
 have C:p.lb (g2 y u) 0:=c20.add ((u1.mul c30).weaken (by decide))
 have D:p.lb (g4 y u) 1:=(((e8.weaken (by decide)).add ((u1.mul t0).weaken (by decide))).add
  ((u2.mul i0).weaken (by omega))).add ((u3.mul j0).weaken (by omega))
 have P:=(B.div hy).weaken (m:=0) (by omega)
 have Q:=(C.div hy).weaken (m:= -2) (by omega)
 have S:=(D.div hy).weaken (m:= -1) (by omega)
 have R0:p.lb (g3 y u/g y u+(g1 y u/g y u)/u^2) 0:=by
  rw[show g3 y u/g y u+(g1 y u/g y u)/u^2=c1 y u/u^2/g y u by
   unfold g3 g1
   field_simp
   linear_combination CharTwo.two_eq_zero (R:=F)*(u^2*c3 y u)]
  have:=p.pow un 2
  exact ((c10.div (pow_ne_zero 2 un)).div hy).weaken (by omega)
 have Q0:p.lb (g2 y u/g y u+1/u^2) 1:=by
  rw[show g2 y u/g y u+1/u^2=(c0 y u+u*c1 y u)/u^2/g y u by
   field_simp
   unfold g g2
   linear_combination CharTwo.two_eq_zero (R:=F)*(u^2*c2 y u+u^3*c3 y u)]
  have:=p.pow un 2
  exact ((((c00.weaken (m:=5) (by decide)).add (u1.mul c10)).div (pow_ne_zero 2 un)).div hy).weaken (by omega)
 have K:p.lb ((u/g s u)/u^4) (-1):=by
  have:=p.pow un 4
  exact ((show p.lb (u/g s u) 3 from .inr h3.ge).div (pow_ne_zero 4 un)).weaken (by omega)
 rw[(inv_algebra s y u d du inv hs hy un A).1,normalizedGain72 _ _ _ _ _ _ un]
 have K0:=((P.power 2 (by decide)).weaken (m:= -2) (by decide)).add Q
 have U:=(K0.mul (S.add K)).weaken (m:= -3) (by decide)
 have U0:=(R0.power 2 (by decide)).weaken (m:= -3) (by decide)
 have U1:=(Q.mul (Q0.power 2 (by decide))).weaken (m:= -3) (by decide)
 exact ((hA.power 10 (by decide)).mul ((U0.add U1).add U)).weaken (by decide)

end Trial
end ProximityPrize.SubmissionBinaryLower.FifthJet
