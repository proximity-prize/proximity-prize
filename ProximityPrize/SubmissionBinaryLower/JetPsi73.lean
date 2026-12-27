import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaWallRows6436
set_option Elab.async false

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
set_option maxHeartbeats 3000000
set_option maxRecDepth 7200
noncomputable section
variable {F:Type*} [Field F] [CharP F 2]
theorem crossPsi73 (s:Coeff F) (u:F) (ns:∀ z:F,z^2≠u)
 (he:detector s u=0) (hd:determinant s u≠0) :
 s.c*s.e=s.a*s.i:=by
 have hm:middle s=0:=middle_zero_of_three_terms ns ((detector_expansion s u).symm.trans he)
 rw[detector_expansion,hm,zero_pow (by decide:8≠0),mul_zero,add_zero] at he
 have pr {x y:F} (h:x^8+u^4*y^8=0) : x=0 ∧ y=0:=by
  have id:(x^2+u*y^2)^4=0:=by
   rw[show (x^2+u*y^2)^4=(x^2)^4+(u*y^2)^4 from add_pow_char_pow _ _ 2 2]
   convert h using 1;ring
  have k:x^2+u*y^2=0:=by by_contra hn;exact pow_ne_zero 4 hn id
  have yy:y=0:=by
   by_contra hy
   apply ns (x/y)
   rw[div_pow,div_eq_iff (pow_ne_zero 2 hy)]
   linear_combination k-CharTwo.two_eq_zero (R:=F)*(u*y^2)
  rw[yy,zero_pow (by decide:2≠0),mul_zero,add_zero] at k
  exact ⟨by by_contra hn; exact pow_ne_zero 2 hn k,yy⟩
 obtain ⟨h1,h2⟩:=pr he
 rw[determinant_expansion,hm,zero_pow (by decide:8≠0),mul_zero,add_zero] at hd
 have nz:s.a*s.d+s.b*s.c+u*(s.e*s.j+s.h*s.i)≠0:=by
  intro eq
  rw[eq,zero_pow (by decide:8≠0)] at hd
  exact hd rfl
 unfold middle at hm
 have p:(s.a*s.d+s.b*s.c)*(s.c*s.e+s.a*s.i)=0:=by
  linear_combination s.a*s.c*hm+s.a^2*h2+s.c^2*h1-
    CharTwo.two_eq_zero (R:=F)*(s.a^2*s.c*s.j+s.a*s.c^2*s.h)
 have q:(s.e*s.j+s.h*s.i)*(s.c*s.e+s.a*s.i)=0:=by
  linear_combination s.e*s.i*hm+s.e^2*h2+s.i^2*h1-
    CharTwo.two_eq_zero (R:=F)*(s.d*s.e^2*s.i+s.b*s.e*s.i^2)
 apply mul_left_cancel₀ nz
 linear_combination p+u*q-CharTwo.two_eq_zero (R:=F)*
   ((s.a*s.d+s.b*s.c+u*(s.e*s.j+s.h*s.i))*s.a*s.i)

variable (p:Place F) (s y:Coeff F) (u:F)
theorem costsPsi73 (hu:u≠0) (us:p.ord u=1) (hy:g y u≠0) (go:p.ord (g y u)=2)
 (cross:y.c*y.e=y.a*y.i):
 p.lb (g1 y u/g y u) 0 ∧ p.lb (g2 y u/g y u) (-2) ∧
 p.lb (g3 y u/g y u+g1 y u/g y u/u^2) 0 ∧
 p.lb (g2 y u/g y u+1/u^2) 1 ∧ p.lb (g4 y u/g y u) (-1):=by
 obtain ⟨a,b,c,d,e,h,i,j⟩:=p.weight_lower y u hu (.inl us) 2 (.inr go.ge)
 have aa:=improve p (b:=8) a (by omega)
 have bb:=improve p (b:=8) b (by omega)
 have cc:=improve p (b:=0) c (by omega)
 have dd:=improve p (b:=0) d (by omega)
 have ee:=improve p (b:=0) e (by omega)
 have hh:=improve p (b:=0) h (by omega)
 have ii:=improve p (b:=0) i (by omega)
 have jj:=improve p (b:=0) j (by omega)
 have h1:p.lb u 1:=Or.inr us.ge
 have h2:p.lb (u^2) 2:=by simpa using h1.power 2 (by decide)
 have h3:p.lb (u^3) 3:=by simpa using h1.power 3 (by decide)
 have h4:p.lb (u^4) 4:=by simpa using h1.power 4 (by decide)
 have b0:p.lb (c0 y u) 4:=(aa.weaken (by decide)).add (h4.mul ee)
 have b1:p.lb (c1 y u) 4:=(bb.weaken (by decide)).add (h4.mul hh)
 have b2:p.lb (c2 y u) 0:=cc.add ((h4.mul ii).weaken (by decide))
 have b3:p.lb (c3 y u) 0:=dd.add ((h4.mul jj).weaken (by decide))
 have ec:p.lb (y.e^8) 8:=by
  have ca:¬p.lb (y.c^8) 1:=by
   intro lb
   have more:p.lb (c2 y u) 1:=lb.add ((h4.mul ii).weaken (by decide))
   have z:p.lb (g y u) 3:=(((b0.weaken (by decide)).add ((h1.mul b1).weaken (by decide))).add
      ((h2.mul more).weaken (by decide))).add ((h3.mul b3).weaken (by decide))
   have:=z.resolve_left hy
   omega
  have cn:y.c^8≠0:=fun h=>ca (.inl h)
  have co:p.ord (y.c^8)=0:=by
   have lo:=cc.resolve_left cn
   have hi:¬ 1≤p.ord (y.c^8):=fun h=>ca (.inr h)
   omega
  have eq:y.e^8=y.a^8*y.i^8/y.c^8:=by
   rw[eq_div_iff cn,mul_comm,←mul_pow,cross,mul_pow]
  rw[eq]
  exact ((aa.mul ii).div cn).weaken (by omega)
 have g1lb:p.lb (g1 y u) 2:=(b1.weaken (by decide)).add ((h2.mul b3).weaken (by decide))
 have g2lb:p.lb (g2 y u) 0:=b2.add ((h1.mul b3).weaken (by decide))
 have g4lb:p.lb (g4 y u) 1:=(((ec.weaken (by decide)).add ((h1.mul hh).weaken (by decide))).add
    ((h2.mul ii).weaken (by decide))).add ((h3.mul jj).weaken (by decide))
 refine ⟨(g1lb.div hy).weaken (by omega),(g2lb.div hy).weaken (by omega),?_,?_,(g4lb.div hy).weaken (by omega)⟩
 ·have id:g3 y u/g y u+g1 y u/g y u/u^2=c1 y u/g y u/u^2:=by
   unfold g3 g1
   field_simp
   linear_combination CharTwo.two_eq_zero (R:=F)*(u^2*c3 y u)
  rw[id]
  have h:=p.pow hu 2
  norm_num at h
  exact ((b1.div hy).div (pow_ne_zero 2 hu)).weaken (by omega)
 ·have id:g2 y u/g y u+1/u^2=(c0 y u+u*c1 y u)/g y u/u^2:=by
   field_simp
   unfold g g2
   linear_combination CharTwo.two_eq_zero (R:=F)*(u^2*(c2 y u+u*c3 y u))
  rw[id]
  have b0':p.lb (c0 y u) 8:=aa.add ((h4.mul ec).weaken (by decide))
  have h:=p.pow hu 2
  norm_num at h
  exact ((((b0'.weaken (show 5≤(8:ℤ) by decide)).add (h1.mul b1)).div hy).div (pow_ne_zero 2 hu)).weaken (by omega)

theorem simplePsi73 (d:Hasse F) (du:d.d1 u≠0)
 (hu:u≠0) (us:p.ord u=1) (hs:g s u≠0) (hy:g y u≠0) (inv:g s u*g y u=1)
 (go:p.ord (g y u)=2) (ns:∀ z:F,z^2≠u) (he:detector y u=0) (hd:determinant y u≠0)
 (A:F) (ha:p.lb A 0):
 p.lb (psiV s u A) (-3):=by
 obtain ⟨bp,bq,br,bt,bm⟩:=costsPsi73 p y u hu us hy go (crossPsi73 y u ns he hd)
 let B:=g1 y u/g y u
 let C:=g2 y u/g y u
 let D:=g3 y u/g y u
 let M:=g4 y u/g y u
 have eq:u/g s u=u*g y u:=by rw[div_eq_iff hs,mul_assoc,mul_comm (g y u),inv,mul_one]
 have id:psiV s u A=A^10*((D+B/u^2)^2+C*(C+1/u^2)^2+(B^2+C)*(M+u*g y u/u^4)):=by
  rw[(inv_algebra s y u d du inv hs hy hu A).1,eq]
  dsimp only[B,C,D,M]
  rw[add_pow_char _ _ 2,add_pow_char _ _ 2]
  field_simp
  <;> ring
 rw[id]
 have hv:p.lb (u*g y u/u^4) (-1):=by
  have hf:p.lb (u*g y u) 3:=Or.inr (by rw[p.mul hu hy,us,go];decide)
  have:=p.pow hu 4
  norm_num at this
  exact (hf.div (pow_ne_zero 4 hu)).weaken (by omega)
 have hx:p.lb (B^2+C) (-2):=((bp.power 2 (by decide)).weaken (by decide)).add bq
 have v:p.lb ((D+B/u^2)^2+C*(C+1/u^2)^2+(B^2+C)*(M+u*g y u/u^4)) (-3):=
  (((br.power 2 (by decide)).weaken (by decide)).add
    ((bq.mul (bt.power 2 (by decide))).weaken (by decide))).add (hx.mul (bm.add hv))
 exact ((ha.power 10 (by decide)).mul v).weaken (by decide)
end
end ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
