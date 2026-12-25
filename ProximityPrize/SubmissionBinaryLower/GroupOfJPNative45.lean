import ProximityPrize.SubmissionBinaryLower.PDCGlobal47
set_option linter.all false
set_option Elab.async false
section
namespace ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
noncomputable section
variable {F:Type*} [Field F] [CharP F 2]
section
def pT45 (x0 x1 x2 x3 x4 _x5 x6 x7:F):F:=
 x0*x0*x0+x0*x0*x4+x0*x1*x1+x0*x2*x4+x0*x2*x6+x0*x3*x3+x0*x4*x6+x1*x1*x2+x1*x1*x4+x1*x1*x6+x2*x2*x2+x2*x2*x6+x2*x4*x6+x2*x7*x7+x3*x3*x6+x4*x7*x7
def pW45 (x0 x1 x2 x3 x4 x5 x6 x7:F):F:=
 x0*x0*x0+x0*x0*x2+x0*x0*x4+x0*x0*x6+x0*x1*x1+x0*x3*x5+x0*x3*x7+x0*x5*x7+x0*x6*x6+x1*x1*x4+x1*x2*x5+x1*x2*x7+x1*x3*x4+x1*x3*x6+x1*x4*x7+x1*x5*x6+x2*x2*x4+x2*x2*x6+x2*x5*x7+x2*x6*x6+x2*x7*x7+x3*x4*x7+x3*x5*x6+x6*x7*x7
def pK45 (x0 x1 x2 x3 _x4 _x5 x6 x7:F):F:=
 x0*x3+x0*x7+x1*x2+x1*x6+x2*x7+x3*x6
theorem VP45_split (x0 x1 x2 x3 x4 x5 x6 x7 u:F):
  VP45 x0 x1 x2 x3 x4 x5 x6 x7 u =
   (x1+x3+x5+x7+u)^2*pT45 x0 x1 x2 x3 x4 x5 x6 x7 +
   (x0+x2+x4+x6)^2*(pW45 x0 x1 x2 x3 x4 x5 x6 x7+u*pK45 x0 x1 x2 x3 x4 x5 x6 x7):=by
 let a:=x0+x1+x2+x3+x4+x5+x6+x7+u
 let a1:=x1+x3+x5+x7+u
 let a2:=x2+x3+x6+x7
 let a3:=x3+x7
 let m:=a2*(x0+x1+x2+x3)+a3^2
 let k:=a2*(x1+x3)+a3*(x0+x1+x2+x3)
 let l:=a3*(x1+x3)+(x0+x1+x2+x3)^2
 let R:=x0+x2+x4+x6
 let I:=x0+x4
 have t:m*I+k*(I+a3)+l*R=pT45 x0 x1 x2 x3 x4 x5 x6 x7:=by
  unfold m k l R I a2 a3 pT45
  linear_combination CharTwo.two_eq_zero (R:=F)*(x0^2*x1+2*x0^2*x2+2*x0^2*x3+x0^2*x6+x0^2*x7+3*x0*x1*x2+3*x0*x1*x3+x0*x1*x4+2*x0*x1*x6+2*x0*x1*x7+2*x0*x2^2+4*x0*x2*x3+x0*x2*x4+x0*x2*x6+x0*x2*x7+3*x0*x3^2+2*x0*x3*x4+2*x0*x3*x6+4*x0*x3*x7+x0*x4*x7+x0*x7^2+x1*x2^2+2*x1*x2*x3+2*x1*x2*x4+x1*x2*x6+x1*x2*x7+x1*x3^2+3*x1*x3*x4+2*x1*x3*x6+2*x1*x3*x7+x1*x4*x6+2*x1*x4*x7+x1*x6*x7+x1*x7^2+x2^2*x3+x2^2*x4+2*x2*x3^2+3*x2*x3*x4+x2*x3*x6+2*x2*x3*x7+x2*x4*x7+x3^3+3*x3^2*x4+x3^2*x6+2*x3^2*x7+x3*x4*x6+3*x3*x4*x7+x3*x6*x7+x3*x7^2)
 have w:pT45 x0 x1 x2 x3 x4 x5 x6 x7+m*R+k*a=pW45 x0 x1 x2 x3 x4 x5 x6 x7+u*pK45 x0 x1 x2 x3 x4 x5 x6 x7:=by
  unfold m R a k a2 a3 pT45 pW45 pK45
  linear_combination CharTwo.two_eq_zero (R:=F)*(x0^2*x3+x0^2*x7+x0*x1*x2+2*x0*x1*x3+x0*x1*x6+2*x0*x1*x7+x0*x2^2+3*x0*x2*x3+x0*x2*x4+2*x0*x2*x6+2*x0*x2*x7+3*x0*x3^2+x0*x3*x4+2*x0*x3*x6+3*x0*x3*x7+x0*x4*x6+x0*x4*x7+x0*x6*x7+x0*x7^2+x1^2*x2+x1^2*x3+x1^2*x6+x1^2*x7+x1*x2^2+3*x1*x2*x3+x1*x2*x4+2*x1*x2*x6+2*x1*x2*x7+2*x1*x3^2+x1*x3*x4+x1*x3*x5+2*x1*x3*x6+3*x1*x3*x7+x1*x3*u+x1*x4*x6+x1*x4*x7+x1*x5*x7+x1*x6^2+2*x1*x6*x7+x1*x7^2+x1*x7*u+x2^3+2*x2^2*x3+x2^2*x6+x2^2*x7+3*x2*x3^2+2*x2*x3*x4+x2*x3*x5+3*x2*x3*x6+4*x2*x3*x7+x2*x3*u+x2*x4*x6+x2*x4*x7+x2*x6*x7+x2*x7^2+x3^3+2*x3^2*x4+x3^2*x5+3*x3^2*x6+2*x3^2*x7+x3^2*u+x3*x4*x6+2*x3*x4*x7+x3*x5*x7+x3*x6^2+3*x3*x6*x7+x3*x7^2+x3*x7*u+x4*x7^2)
 have ra:a=R+a1:=by unfold a R a1;ring
 have h1:a+a1=R:=by rw[ra,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have h2:R+a2=I+a3:=by
  unfold R a2 I a3
  linear_combination CharTwo.two_eq_zero (R:=F)*(x2+x6)
 have h3:I+a3+a3=I:=by rw[add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have sq:a^2=R^2+a1^2:=by rw[ra,add_pow_char _ _ 2]
 change m*(a^2*(a+a1+a2+a3)+(a+a1)^3)+k*(a^2*(a+a1+a2)+a*(a+a1)^2)+l*a^2*(a+a1) =
  a1^2*pT45 x0 x1 x2 x3 x4 x5 x6 x7+R^2*(pW45 x0 x1 x2 x3 x4 x5 x6 x7+u*pK45 x0 x1 x2 x3 x4 x5 x6 x7)
 rw[h1,h2,h3,← w,← t,sq]
 ring
end
section
end
section
variable (p:Place F)
omit [CharP F 2] in
theorem lowerCoordP45 (s:Coeff F) (u:F) (hu:u≠0) (us:p.ord u=1)
  {n:ℤ} (gp:p.lb (g s u) n):
  p.lb (s.a^8) (n+(0-n)%8) ∧
  p.lb (u*s.b^8) (n+(1-n)%8) ∧
  p.lb (u^2*s.c^8) (n+(2-n)%8) ∧
  p.lb (u^3*s.d^8) (n+(3-n)%8) ∧
  p.lb (u^4*s.e^8) (n+(4-n)%8) ∧
  p.lb (u^5*s.h^8) (n+(5-n)%8) ∧
  p.lb (u^6*s.i^8) (n+(6-n)%8) ∧
  p.lb (u^7*s.j^8) (n+(7-n)%8):=by
 obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7⟩:=p.weight_lower s u hu (Or.inl us) n gp
 simp only[us,mul_one] at k0 k1 k2 k3 k4 k5 k6 k7
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·apply improve p k0
  omega
 ·have q0:=improve p (b:=n-1+(1-n)%8) k1 (by omega)
  have pw:=p.power_lb hu 1
  rw[us,pow_one] at pw
  exact (pw.mul q0).weaken (by omega)
 ·have q0:=improve p (b:=n-2+(2-n)%8) k2 (by omega)
  have pw:=p.power_lb hu 2
  rw[us] at pw
  exact (pw.mul q0).weaken (by omega)
 ·have q0:=improve p (b:=n-3+(3-n)%8) k3 (by omega)
  have pw:=p.power_lb hu 3
  rw[us] at pw
  exact (pw.mul q0).weaken (by omega)
 ·have q0:=improve p (b:=n-4+(4-n)%8) k4 (by omega)
  have pw:=p.power_lb hu 4
  rw[us] at pw
  exact (pw.mul q0).weaken (by omega)
 ·have q0:=improve p (b:=n-5+(5-n)%8) k5 (by omega)
  have pw:=p.power_lb hu 5
  rw[us] at pw
  exact (pw.mul q0).weaken (by omega)
 ·have q0:=improve p (b:=n-6+(6-n)%8) k6 (by omega)
  have pw:=p.power_lb hu 6
  rw[us] at pw
  exact (pw.mul q0).weaken (by omega)
 ·have q0:=improve p (b:=n-7+(7-n)%8) k7 (by omega)
  have pw:=p.power_lb hu 7
  rw[us] at pw
  exact (pw.mul q0).weaken (by omega)
end
end
end
section
set_option maxHeartbeats 1500000
noncomputable section
variable {F:Type*} [Field F] [CharP F 2]
variable (p:Place F) (s:Coeff F) (u:F)
theorem improved_near45 (hu:u≠0) (us:p.ord u=1) (ν:ℤ)
  (h:p.lb (g s u+u) (1+ν)) (v:1≤ν):
  (2≤ν→p.lb (raw s u) 7)∧(3≤ν→p.lb (raw s u) 12∧p.lb (alt s u) 8):=by
 rw[← shift_g] at h
 obtain ⟨a,b,c,d,e,_,i,j⟩:=p.weight_lower (plusOne s) u hu (Or.inl us) (1+ν) h
 simp only[plusOne] at a b c d e i j
 have u1:p.lb u 1:=Or.inr us.ge
 have u2:=p.power_lb hu 2
 have u3:=p.power_lb hu 3
 have u4:=p.power_lb hu 4
 have a8:=improve p (b:=8) a (by omega)
 have b8:=improve p (b:=8) b (by omega)
 have c0':=improve p (b:=0) c (by omega)
 have d0:=improve p (b:=0) d (by omega)
 have i0:=improve p (b:=0) i (by omega)
 have j0:=improve p (b:=0) j (by omega)
 have C:p.lb (c2 s u) 0:=c0'.add ((u4.mul i0).weaken (by omega))
 have D:p.lb (c3 s u) 0:=d0.add ((u4.mul j0).weaken (by omega))
 have lp:lowPart s u+u=s.a^8+u*(s.b+1)^8 +u^2*s.c^8+u^3*s.d^8:=by
  unfold lowPart
  rw[show (s.b+1)^8=s.b^8+1 by simpa using add_pow_char_pow s.b (1:F) 2 3]
  ring
 have base:p.lb (s.a^8+u*(s.b+1)^8) 8:=a8.add ((u1.mul b8).weaken (by omega))
 constructor
 ·intro hn
  have c8:=improve p (b:=8) c (by omega)
  have C4:p.lb (c2 s u) 4:=(c8.weaken (by omega)).add ((u4.mul i0).weaken (by omega))
  have L:=((base.weaken (m:=3) (by omega)).add ((u2.mul c8).weaken (by omega))).add
   ((u3.mul d0).weaken (by omega))
  have M:p.lb (s.a^8+u*s.b^8+u^2*s.c^8+u) 8:=by
   rw[add_right_comm _ (u^2*s.c^8) u,add_assoc _ (u*s.b^8) u,
    show u*s.b^8+u=u*(s.b+1)^8 by
     rw[show (s.b+1)^8=s.b^8+1 by simpa using add_pow_char_pow s.b (1:F) 2 3]
     ring]
   exact base.add ((u2.mul c8).weaken (by omega))
  have L3:p.lb (lowPart s u+u) 3:=by rw[lp];exact L
  have id:raw s u=c2 s u*(lowPart s u+u) +
    u*c3 s u*(s.a^8+u*s.b^8+u^2*s.c^8+u)+u^8*c3 s u*s.j^8:=by
   unfold raw g3 g2 lowPart c3
   linear_combination CharTwo.two_eq_zero (R:=F)*(u^4*s.d^8*(s.d^8+u^4*s.j^8))
  rw[id]
  exact (((C4.mul L3).weaken (by omega)).add (((u1.mul D).mul M).weaken (by omega))).add
   ((((p.power_lb hu 8).mul D).mul j0).weaken (by omega))
 ·intro hn
  have c8:=improve p (b:=8) c (by omega)
  have d8:=improve p (b:=8) d (by omega)
  have e0:=improve p (b:=0) e (by omega)
  have C4:p.lb (c2 s u) 4:=(c8.weaken (by omega)).add ((u4.mul i0).weaken (by omega))
  have D4:p.lb (c3 s u) 4:=(d8.weaken (by omega)).add ((u4.mul j0).weaken (by omega))
  have L:=(base.add ((u2.mul c8).weaken (by omega))).add ((u3.mul d8).weaken (by omega))
  refine ⟨?_,?_⟩
  ·unfold raw g2 g3
   rw[lp]
   exact ((u4.mul (D4.power 2 (by decide))).weaken (by omega)).add
    (((C4.add ((u1.mul D4).weaken (by omega))).mul L).weaken (by omega))
  have C0:p.lb (c0 s u) 4:=(a8.weaken (by omega)).add ((u4.mul e0).weaken (by omega))
  exact (C0.mul C4).add ((u4.mul (D4.power 2 (by decide))).weaken (by omega))
theorem improved_simple45 {A f:F} (hu:u≠0) (us:p.ord u=1) (hg:g s u≠0)
  (hn:A≠0) (az:p.ord A=0) (fn:f≠0) (fp:f+1≠0)
  (hf:g s u=u/f) (unit:p.ord f=0):
  (psiV s u A≠0 →
    (2≤ p.ord (f+1)→1≤ p.ord (psiV s u A))∧(3≤ p.ord (f+1)→6≤ p.ord (psiV s u A))) ∧
  (auxV s u A≠0→3≤ p.ord (f+1)→4≤ p.ord (auxV s u A)):=by
 have gp:p.ord (g s u)=1:=by rw[hf,p.div hu fn,us,unit];omega
 have lb:p.lb (g s u+u) (1+p.ord (f+1)):=by
  right
  rw[show g s u +u=u*(f+1)/f by rw[hf];field_simp;ring,
   p.div (mul_ne_zero hu fp) fn,p.mul hu fp,us,unit]
  omega
 have bound:=improved_near45 p s u hu us (p.ord (f+1)) lb
 have pay {n:ℤ} (h:p.lb (raw s u) n) (nz:psiV s u A≠0):n-6≤ p.ord (psiV s u A):=by
  have d:=(((p.power_lb hn 10).mul h).div (mul_ne_zero (pow_ne_zero 4 hu) (pow_ne_zero 2 hg))).resolve_left nz
  rw[p.mul (pow_ne_zero 4 hu) (pow_ne_zero 2 hg),p.pow hu,p.pow hg,us,gp,az] at d
  unfold psiV
  omega
 refine ⟨fun nz=> ⟨?_,?_⟩,?_⟩
 ·intro h
  exact pay ((bound (by omega)).1 h) nz
 ·intro h
  exact pay ((bound (by omega)).2 h).1 nz
 ·intro nz h
  have v:=((bound (by omega)).2 h).2
  have d:=(((p.power_lb hn 6).mul v).div (mul_ne_zero (pow_ne_zero 2 hu) (pow_ne_zero 2 hg))).resolve_left nz
  rw[p.mul (pow_ne_zero 2 hu) (pow_ne_zero 2 hg),p.pow hu,p.pow hg,us,gp,az] at d
  unfold auxV
  omega
end
end
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
noncomputable section
variable {F:Type*} [Field F] [CharP F 2]
variable (p:Place F)
private theorem remove45 {x y:F} {n:ℤ} (a:p.lb (x+y) n) (b:p.lb y n):p.lb x n:=by
 simpa only [add_assoc,CharTwo.add_self_eq_zero,add_zero] using a.add b
omit [CharP F 2] in
private theorem peel45 {x y:F} {n:ℤ} (a:p.lb (x^2*y) n)
  (b: ¬ p.lb x (-4)):p.lb y (n+10):=by
 have xn:x≠0:=fun h=> b (Or.inl h)
 have xc:p.ord x < -4:=lt_of_not_ge (fun h=> b (Or.inr h))
 by_cases z:y=0
 ·exact Or.inl z
 have hh:=a.resolve_left (mul_ne_zero (pow_ne_zero 2 xn) z)
 rw[p.mul (pow_ne_zero 2 xn) z,p.pow xn] at hh
 right
 omega
def pH45 (x0 x1 x2 x3 x6 x7:F):F:=
 x0*x0*x0+x0*x0*x1+x0*x0*x2+x0*x0*x3+x0*x1*x1+x0*x2*x6+x0*x2*x7+x0*x3*x6+x0*x3*x7+x1*x1*x1+x1*x1*x6+x1*x1*x7+x1*x2*x6+x1*x2*x7+x1*x3*x6+x1*x3*x7+x2*x2*x6+x2*x2*x7+x2*x7*x7+x3*x7*x7
def pM45 (x0 x1 x2 x3 x6 x7:F):F:=
 x0*x2+x0*x3+x0*x6+x0*x7+x1*x2+x1*x3+x1*x6+x1*x7+x2*x2+x2*x6+x2*x7+x3*x6+x3*x7+x7*x7
private theorem raise45 (x0 x1 x2 x3 x4 x5 x6 x7 u:F) (hu:p.lb u 1)
  (h0:p.lb x0 0) (h1:p.lb x1 1) (h2:p.lb x2 2) (h3:p.lb x3 (-5))
  (h4:p.lb x4 (-4)) (h5:p.lb x5 (-3)) (h6:p.lb x6 (-2)) (h7:p.lb x7 (-1))
  (six:p.lb x6 0→p.lb x6 2) (sev:p.lb x7 0→p.lb x7 1)
  (tot: ¬ p.lb ((x1+x3+x5+x7+u)+(x0+x2+x4+x6)) (-4))
  (vp:VP45 x0 x1 x2 x3 x4 x5 x6 x7 u=0)
  (gz:pH45 x0 x1 x2 x3 x6 x7=0):
  p.lb (pM45 x0 x1 x2 x3 x6 x7) (-4):=by
 have U:p.lb (x0+x2+x4+x6) (-4):=
  (((h0.add (h2.weaken (by decide))).weaken (by decide)).add h4).add (h6.weaken (by decide))
 have N: ¬ p.lb (x1+x3+x5+x7+u) (-4):=fun h=> tot (h.add U)
 have no3: ¬ p.lb x3 (-4):=fun h=> N (((((h1.weaken (by decide)).add h).add
  (h5.weaken (by decide))).add (h7.weaken (by decide))).add (hu.weaken (by decide)))
 have hp:p.lb (pW45 x0 x1 x2 x3 x4 x5 x6 x7) (-10):=by
  exact ((((((((((((((((((((((((((h0.mul h0).mul h0).weaken (m:=(-10)) (by decide)).add
   (((h0.mul h0).mul h2).weaken (m:=(-10)) (by decide))).add
   (((h0.mul h0).mul h4).weaken (m:=(-10)) (by decide))).add
   (((h0.mul h0).mul h6).weaken (m:=(-10)) (by decide))).add
   (((h0.mul h1).mul h1).weaken (m:=(-10)) (by decide))).add
   (((h0.mul h3).mul h5).weaken (m:=(-10)) (by decide))).add
   (((h0.mul h3).mul h7).weaken (m:=(-10)) (by decide))).add
   (((h0.mul h5).mul h7).weaken (m:=(-10)) (by decide))).add
   (((h0.mul h6).mul h6).weaken (m:=(-10)) (by decide))).add
   (((h1.mul h1).mul h4).weaken (m:=(-10)) (by decide))).add
   (((h1.mul h2).mul h5).weaken (m:=(-10)) (by decide))).add
   (((h1.mul h2).mul h7).weaken (m:=(-10)) (by decide))).add
   (((h1.mul h3).mul h4).weaken (m:=(-10)) (by decide))).add
   (((h1.mul h3).mul h6).weaken (m:=(-10)) (by decide))).add
   (((h1.mul h4).mul h7).weaken (m:=(-10)) (by decide))).add
   (((h1.mul h5).mul h6).weaken (m:=(-10)) (by decide))).add
   (((h2.mul h2).mul h4).weaken (m:=(-10)) (by decide))).add
   (((h2.mul h2).mul h6).weaken (m:=(-10)) (by decide))).add
   (((h2.mul h5).mul h7).weaken (m:=(-10)) (by decide))).add
   (((h2.mul h6).mul h6).weaken (m:=(-10)) (by decide))).add
   (((h2.mul h7).mul h7).weaken (m:=(-10)) (by decide))).add
   (((h3.mul h4).mul h7).weaken (m:=(-10)) (by decide))).add
   (((h3.mul h5).mul h6).weaken (m:=(-10)) (by decide))).add
   (((h6.mul h7).mul h7).weaken (m:=(-10)) (by decide)))
 have hk:p.lb (pK45 x0 x1 x2 x3 x4 x5 x6 x7) (-7):=by
  exact (((((((h0.mul h3).weaken (m:=(-7)) (by decide)).add
   ((h0.mul h7).weaken (m:=(-7)) (by decide))).add
   ((h1.mul h2).weaken (m:=(-7)) (by decide))).add
   ((h1.mul h6).weaken (m:=(-7)) (by decide))).add
   ((h2.mul h7).weaken (m:=(-7)) (by decide))).add
   ((h3.mul h6).weaken (m:=(-7)) (by decide)))
 rw[VP45_split] at vp
 have ht:p.lb (pT45 x0 x1 x2 x3 x4 x5 x6 x7) (-8):=by
  have d:=remove45 p (n:=-18) (Or.inl vp)
   (((U.power 2 (by decide)).mul (hp.add ((hu.mul hk).weaken (by decide)))).weaken (by decide))
  exact (peel45 p d N).weaken (by decide)
 have hs:p.lb (x0+x6) 2:=by
  rw[show pT45 x0 x1 x2 x3 x4 x5 x6 x7=x3^2*(x0+x6)+(x0*x0*x0+x0*x0*x4+x0*x1*x1+x0*x2*x4+x0*x2*x6+x0*x4*x6+x1*x1*x2+x1*x1*x4+x1*x1*x6+x2*x2*x2+x2*x2*x6+x2*x4*x6+x2*x7*x7+x4*x7*x7) by unfold pT45;ring] at ht
  have r:=remove45 p ht ((((((((((((((((h0.mul h0).mul h0).weaken (m:=(-8)) (by decide)).add
   (((h0.mul h0).mul h4).weaken (m:=(-8)) (by decide))).add
   (((h0.mul h1).mul h1).weaken (m:=(-8)) (by decide))).add
   (((h0.mul h2).mul h4).weaken (m:=(-8)) (by decide))).add
   (((h0.mul h2).mul h6).weaken (m:=(-8)) (by decide))).add
   (((h0.mul h4).mul h6).weaken (m:=(-8)) (by decide))).add
   (((h1.mul h1).mul h2).weaken (m:=(-8)) (by decide))).add
   (((h1.mul h1).mul h4).weaken (m:=(-8)) (by decide))).add
   (((h1.mul h1).mul h6).weaken (m:=(-8)) (by decide))).add
   (((h2.mul h2).mul h2).weaken (m:=(-8)) (by decide))).add
   (((h2.mul h2).mul h6).weaken (m:=(-8)) (by decide))).add
   (((h2.mul h4).mul h6).weaken (m:=(-8)) (by decide))).add
   (((h2.mul h7).mul h7).weaken (m:=(-8)) (by decide))).add
   (((h4.mul h7).mul h7).weaken (m:=(-8)) (by decide)))
  exact (peel45 p r no3).weaken (by decide)
 have h6:p.lb x6 2:=by
  rw[add_comm] at hs
  exact six (remove45 p (hs.weaken (by decide)) h0)
 have h0:=remove45 p hs h6
 have h7:p.lb x7 1:=by
  rw[show pH45 x0 x1 x2 x3 x6 x7=x3*x7^2+(x0*x0*x0+x0*x0*x1+x0*x0*x2+x0*x0*x3+x0*x1*x1+x0*x2*x6+x0*x2*x7+x0*x3*x6+x0*x3*x7+x1*x1*x1+x1*x1*x6+x1*x1*x7+x1*x2*x6+x1*x2*x7+x1*x3*x6+x1*x3*x7+x2*x2*x6+x2*x2*x7+x2*x7*x7) by unfold pH45;ring] at gz
  have d:=remove45 p (n:=-5) (Or.inl gz) (((((((((((((((((((((h0.mul h0).mul h0).weaken (m:=(-5)) (by decide)).add
   (((h0.mul h0).mul h1).weaken (m:=(-5)) (by decide))).add
   (((h0.mul h0).mul h2).weaken (m:=(-5)) (by decide))).add
   (((h0.mul h0).mul h3).weaken (m:=(-5)) (by decide))).add
   (((h0.mul h1).mul h1).weaken (m:=(-5)) (by decide))).add
   (((h0.mul h2).mul h6).weaken (m:=(-5)) (by decide))).add
   (((h0.mul h2).mul h7).weaken (m:=(-5)) (by decide))).add
   (((h0.mul h3).mul h6).weaken (m:=(-5)) (by decide))).add
   (((h0.mul h3).mul h7).weaken (m:=(-5)) (by decide))).add
   (((h1.mul h1).mul h1).weaken (m:=(-5)) (by decide))).add
   (((h1.mul h1).mul h6).weaken (m:=(-5)) (by decide))).add
   (((h1.mul h1).mul h7).weaken (m:=(-5)) (by decide))).add
   (((h1.mul h2).mul h6).weaken (m:=(-5)) (by decide))).add
   (((h1.mul h2).mul h7).weaken (m:=(-5)) (by decide))).add
   (((h1.mul h3).mul h6).weaken (m:=(-5)) (by decide))).add
   (((h1.mul h3).mul h7).weaken (m:=(-5)) (by decide))).add
   (((h2.mul h2).mul h6).weaken (m:=(-5)) (by decide))).add
   (((h2.mul h2).mul h7).weaken (m:=(-5)) (by decide))).add
   (((h2.mul h7).mul h7).weaken (m:=(-5)) (by decide)))
  apply sev
  by_cases hn:x7=0
  ·exact Or.inl hn
  have hn3:x3≠0:=fun h=> no3 (Or.inl h)
  have h3':p.ord x3 < -4:=lt_of_not_ge (fun h=> no3 (Or.inr h))
  have hh:=d.resolve_left (mul_ne_zero hn3 (pow_ne_zero 2 hn))
  rw[p.mul hn3 (pow_ne_zero 2 hn),p.pow hn] at hh
  right
  omega
 exact (((((((((((((((h0.mul h2).weaken (m:=(-4)) (by decide)).add
   ((h0.mul h3).weaken (m:=(-4)) (by decide))).add
   ((h0.mul h6).weaken (m:=(-4)) (by decide))).add
   ((h0.mul h7).weaken (m:=(-4)) (by decide))).add
   ((h1.mul h2).weaken (m:=(-4)) (by decide))).add
   ((h1.mul h3).weaken (m:=(-4)) (by decide))).add
   ((h1.mul h6).weaken (m:=(-4)) (by decide))).add
   ((h1.mul h7).weaken (m:=(-4)) (by decide))).add
   ((h2.mul h2).weaken (m:=(-4)) (by decide))).add
   ((h2.mul h6).weaken (m:=(-4)) (by decide))).add
   ((h2.mul h7).weaken (m:=(-4)) (by decide))).add
   ((h3.mul h6).weaken (m:=(-4)) (by decide))).add
   ((h3.mul h7).weaken (m:=(-4)) (by decide))).add
   ((h7.mul h7).weaken (m:=(-4)) (by decide)))
private theorem Hexp45 (x0 x1 x2 x3 x6 x7:F):
  (x2+x3+x6+x7)*(x0+x1+x2+x3)*(x2+x3)+(x2+x3+x6+x7)*(x1+x3)^2+
   (x3+x7)^2*(x2+x3)+(x0+x1+x2+x3)^3=pH45 x0 x1 x2 x3 x6 x7:=by
 unfold pH45
 linear_combination CharTwo.two_eq_zero (R:=F)*(2*x1*x1*x2+2*x1*x1*x3+2*x1*x2*x2+5*x1*x2*x3+3*x1*x3*x3+x1*x3*x6+x1*x3*x7+x2*x2*x2+3*x2*x2*x3+4*x2*x3*x3+x2*x3*x6+2*x2*x3*x7+2*x3*x3*x3+x3*x3*x6+2*x3*x3*x7+2*x0*x2*x2+4*x0*x2*x3+2*x0*x3*x3+x0*x0*x1+x0*x0*x2+x0*x0*x3+x0*x1*x1+3*x0*x1*x2+3*x0*x1*x3)
private theorem Mexp45 (x0 x1 x2 x3 x6 x7:F):
  (x2+x3+x6+x7)*(x0+x1+x2+x3)+(x3+x7)^2=pM45 x0 x1 x2 x3 x6 x7:=by
 unfold pM45
 linear_combination CharTwo.two_eq_zero (R:=F)*(x2*x3+x3*x3+x3*x7)
variable (s:Coeff F) (u:F)
private theorem components45 (hu:u≠0):
  pH45 (s.a^8) (u*(s.b+1)^8) (u^2*s.c^8) (u^3*s.d^8) (u^6*s.i^8) (u^7*s.j^8) =
   u^12*tri45 s u ∧
  pM45 (s.a^8) (u*(s.b+1)^8) (u^2*s.c^8) (u^3*s.d^8) (u^6*s.i^8) (u^7*s.j^8) =
   u^2*raw s u:=by
 constructor
 ·rw[← Hexp45]
  unfold tri45 y4 y5 y6 lower45 g g1 g2 g3 c0 c1 c2 c3
  simp only[zero_pow (by decide:8≠0),mul_zero,add_zero]
  field_simp
  ring
 ·rw[← Mexp45]
  unfold raw g2 g3 c2 c3 lowPart
  rw[show (s.b+1)^8=s.b^8+1 by simpa using add_pow_char_pow s.b (1:F) 2 3]
  ring
theorem six45 {A f:F} (hu:u≠0) (us:p.ord u=1) (hg:g s u≠0)
  (hn:A≠0) (az:p.ord A=0) (fn:f≠0)
  (hf:g s u=u/f) (unit:p.ord f=6)
  (hz:tri45 s u=0) (hp:rawP45 s u=0)
  (nz:psiV s u A≠0):0≤p.ord (psiV s u A):=by
 have gp:p.ord (g s u)= -5:=by rw[hf,p.div hu fn,us,unit];omega
 have u1:p.lb u 1:=Or.inr us.ge
 have xx:p.lb (g (plusOne s) u) (-5):=by
  rw[shift_g]
  have gg:p.lb (g s u) (-5):=Or.inr gp.ge
  exact gg.add (u1.weaken (by decide))
 obtain ⟨a,b,c,d,e,t,i,j⟩:=p.weight_lower (plusOne s) u hu (Or.inl us) (-5) xx
 simp only[plusOne] at a b c d e t i j
 have six:p.lb (u^6*s.i^8) 0→p.lb (u^6*s.i^8) 2:=by
  intro bound
  by_cases sn:s.i=0
  ·left;simp[sn]
  right
  have d:=bound.resolve_left (mul_ne_zero (pow_ne_zero 6 hu) (pow_ne_zero 8 sn))
  rw[p.mul (pow_ne_zero 6 hu) (pow_ne_zero 8 sn),p.pow hu,p.pow sn] at d ⊢
  omega
 have sev:p.lb (u^7*s.j^8) 0→p.lb (u^7*s.j^8) 1:=by
  intro bound
  by_cases sn:s.j=0
  ·left;simp[sn]
  right
  have d:=bound.resolve_left (mul_ne_zero (pow_ne_zero 7 hu) (pow_ne_zero 8 sn))
  rw[p.mul (pow_ne_zero 7 hu) (pow_ne_zero 8 sn),p.pow hu,p.pow sn] at d ⊢
  omega
 have tot: ¬ p.lb ((u*(s.b+1)^8+u^3*s.d^8+u^5*s.h^8+u^7*s.j^8+u)+
   (s.a^8+u^2*s.c^8+u^4*s.e^8+u^6*s.i^8)) (-4):=by
  have id:(u*(s.b+1)^8+u^3*s.d^8+u^5*s.h^8+u^7*s.j^8+u)+
    (s.a^8+u^2*s.c^8+u^4*s.e^8+u^6*s.i^8)=g s u:=by
   unfold g c0 c1 c2 c3
   rw[show (s.b+1)^8=s.b^8+1 by simpa using add_pow_char_pow s.b (1:F) 2 3]
   linear_combination u*CharTwo.two_eq_zero (R:=F)
  rw[id];intro h;have:=h.resolve_left hg;omega
 obtain ⟨H,M⟩:=components45 s u hu
 rw[hz,mul_zero] at H
 have mm:=raise45 p _ _ _ _ _ _ _ _ u u1 (improve p (b:=0) a (by omega))
  ((u1.mul (improve p (b:=0) b (by omega))).weaken (by decide))
  (((p.power_lb hu 2).mul (improve p (b:=0) c (by omega))).weaken (by omega))
  (((p.power_lb hu 3).mul d).weaken (by omega))
  (((p.power_lb hu 4).mul (improve p (b:=-8) e (by omega))).weaken (by omega))
  (((p.power_lb hu 5).mul (improve p (b:=-8) t (by omega))).weaken (by omega))
  (((p.power_lb hu 6).mul (improve p (b:=-8) i (by omega))).weaken (by omega))
  (((p.power_lb hu 7).mul (improve p (b:=-8) j (by omega))).weaken (by omega))
  six sev tot hp H
 rw[M] at mm
 have lr:=mm.div (pow_ne_zero 2 hu)
 rw[mul_comm,mul_div_cancel_right₀ _ (pow_ne_zero 2 hu),p.pow hu,us] at lr
 have d0:=(((p.power_lb hn 10).mul lr).div (mul_ne_zero (pow_ne_zero 4 hu) (pow_ne_zero 2 hg))).resolve_left nz
 rw[p.mul (pow_ne_zero 4 hu) (pow_ne_zero 2 hg),p.pow hu,p.pow hg,us,gp,az] at d0
 unfold psiV
 omega
end
end
section
set_option maxHeartbeats 2800000
set_option maxRecDepth 8000
noncomputable section
variable {F:Type*} [Field F] [CharP F 2]
variable (p:Place F)
private theorem remove46 {x y:F} {n:ℤ} (a:p.lb (x+y) n) (b:p.lb y n):p.lb x n:=by
 simpa only [add_assoc,CharTwo.add_self_eq_zero,add_zero] using a.add b
omit [CharP F 2] in
private theorem peel46 {x y:F} {n:ℤ} (a:p.lb (x*y) n)
  (b: ¬ p.lb x (-1)):p.lb y (n+2):=by
 have xn:x≠0:=fun h=> b (Or.inl h)
 have xc:p.ord x < -1:=lt_of_not_ge (fun h=> b (Or.inr h))
 by_cases z:y=0
 ·exact Or.inl z
 have hh:=a.resolve_left (mul_ne_zero xn z)
 rw[p.mul xn z] at hh
 right
 omega
private theorem raise46 (x0 x1 x2 x3 x4 x5 x6 x7 u:F) (hu:p.lb u 1)
  (h0:p.lb x0 0) (h1:p.lb x1 1) (h2:p.lb x2 2) (h3:p.lb x3 3)
  (h4:p.lb x4 4) (h5:p.lb x5 5) (h6:p.lb x6 (-2)) (h7:p.lb x7 (-1))
  (tot: ¬ p.lb ((x1+x3+x5+x7+u)+(x0+x2+x4+x6)) (-1))
  (vp:VP45 x0 x1 x2 x3 x4 x5 x6 x7 u=0):
  p.lb (pM45 x0 x1 x2 x3 x6 x7) (-1):=by
 have odd:p.lb (x1+x3+x5+x7+u) (-1):=
  ((((h1.weaken (by decide)).add (h3.weaken (by decide))).add
   (h5.weaken (by decide))).add h7).add (hu.weaken (by decide))
 have noR: ¬ p.lb (x0+x2+x4+x6) (-1):=fun h=> tot (odd.add h)
 have no6: ¬ p.lb x6 (-1):=fun h=> noR ((((h0.weaken (by decide)).add
  (h2.weaken (by decide))).add (h4.weaken (by decide))).add h)
 have ht:p.lb (pT45 x0 x1 x2 x3 x4 x5 x6 x7) 0:=
  ((((((((((((((((((h0.mul h0).mul h0).weaken (m:=(0)) (by decide)).add
   (((h0.mul h0).mul h4).weaken (m:=(0)) (by decide))).add
   (((h0.mul h1).mul h1).weaken (m:=(0)) (by decide))).add
   (((h0.mul h2).mul h4).weaken (m:=(0)) (by decide))).add
   (((h0.mul h2).mul h6).weaken (m:=(0)) (by decide))).add
   (((h0.mul h3).mul h3).weaken (m:=(0)) (by decide))).add
   (((h0.mul h4).mul h6).weaken (m:=(0)) (by decide))).add
   (((h1.mul h1).mul h2).weaken (m:=(0)) (by decide))).add
   (((h1.mul h1).mul h4).weaken (m:=(0)) (by decide))).add
   (((h1.mul h1).mul h6).weaken (m:=(0)) (by decide))).add
   (((h2.mul h2).mul h2).weaken (m:=(0)) (by decide))).add
   (((h2.mul h2).mul h6).weaken (m:=(0)) (by decide))).add
   (((h2.mul h4).mul h6).weaken (m:=(0)) (by decide))).add
   (((h2.mul h7).mul h7).weaken (m:=(0)) (by decide))).add
   (((h3.mul h3).mul h6).weaken (m:=(0)) (by decide))).add
   (((h4.mul h7).mul h7).weaken (m:=(0)) (by decide)))
 have hk:p.lb (pK45 x0 x1 x2 x3 x4 x5 x6 x7) (-1):=
  (((((((h0.mul h3).weaken (m:=(-1)) (by decide)).add
   ((h0.mul h7).weaken (m:=(-1)) (by decide))).add
   ((h1.mul h2).weaken (m:=(-1)) (by decide))).add
   ((h1.mul h6).weaken (m:=(-1)) (by decide))).add
   ((h2.mul h7).weaken (m:=(-1)) (by decide))).add
   ((h3.mul h6).weaken (m:=(-1)) (by decide)))
 rw[VP45_split,add_comm,pow_two (x0+x2+x4+x6),mul_assoc (x0+x2+x4+x6)] at vp
 have prod:=remove46 p (n:=-2) (Or.inl vp)
  (((odd.power 2 (by decide)).mul ht).weaken (by decide))
 have pr:=peel46 p (peel46 p prod noR) noR
 have hw:p.lb (pW45 x0 x1 x2 x3 x4 x5 x6 x7) 0:=
  remove46 p (pr.weaken (by decide)) ((hu.mul hk).weaken (by decide))
 rw[show pW45 x0 x1 x2 x3 x4 x5 x6 x7 =
   x6*(x0*x6+x7*x7)+(x0*x0*x0+x0*x0*x2+x0*x0*x4+x0*x0*x6+x0*x1*x1+x0*x3*x5+x0*x3*x7+x0*x5*x7+x1*x1*x4+x1*x2*x5+x1*x2*x7+x1*x3*x4+x1*x3*x6+x1*x4*x7+x1*x5*x6+x2*x2*x4+x2*x2*x6+x2*x5*x7+x2*x6*x6+x2*x7*x7+x3*x4*x7+x3*x5*x6) by unfold pW45;ring] at hw
 have sub:=remove46 p (n:=-2) (hw.weaken (by decide)) ((((((((((((((((((((((((h0.mul h0).mul h0).weaken (m:=(-2)) (by decide)).add
   (((h0.mul h0).mul h2).weaken (m:=(-2)) (by decide))).add
   (((h0.mul h0).mul h4).weaken (m:=(-2)) (by decide))).add
   (((h0.mul h0).mul h6).weaken (m:=(-2)) (by decide))).add
   (((h0.mul h1).mul h1).weaken (m:=(-2)) (by decide))).add
   (((h0.mul h3).mul h5).weaken (m:=(-2)) (by decide))).add
   (((h0.mul h3).mul h7).weaken (m:=(-2)) (by decide))).add
   (((h0.mul h5).mul h7).weaken (m:=(-2)) (by decide))).add
   (((h1.mul h1).mul h4).weaken (m:=(-2)) (by decide))).add
   (((h1.mul h2).mul h5).weaken (m:=(-2)) (by decide))).add
   (((h1.mul h2).mul h7).weaken (m:=(-2)) (by decide))).add
   (((h1.mul h3).mul h4).weaken (m:=(-2)) (by decide))).add
   (((h1.mul h3).mul h6).weaken (m:=(-2)) (by decide))).add
   (((h1.mul h4).mul h7).weaken (m:=(-2)) (by decide))).add
   (((h1.mul h5).mul h6).weaken (m:=(-2)) (by decide))).add
   (((h2.mul h2).mul h4).weaken (m:=(-2)) (by decide))).add
   (((h2.mul h2).mul h6).weaken (m:=(-2)) (by decide))).add
   (((h2.mul h5).mul h7).weaken (m:=(-2)) (by decide))).add
   (((h2.mul h6).mul h6).weaken (m:=(-2)) (by decide))).add
   (((h2.mul h7).mul h7).weaken (m:=(-2)) (by decide))).add
   (((h3.mul h4).mul h7).weaken (m:=(-2)) (by decide))).add
   (((h3.mul h5).mul h6).weaken (m:=(-2)) (by decide)))
 have lead:p.lb (x0*x6+x7*x7) 0:=peel46 p sub no6
 rw[show pM45 x0 x1 x2 x3 x6 x7 =
   (x0*x6+x7*x7)+(x0*x2+x0*x3+x0*x7+x1*x2+x1*x3+x1*x6+x1*x7+x2*x2+x2*x6+x2*x7+x3*x6+x3*x7) by unfold pM45;ring]
 exact (lead.weaken (by decide)).add (((((((((((((h0.mul h2).weaken (m:=(-1)) (by decide)).add
   ((h0.mul h3).weaken (m:=(-1)) (by decide))).add
   ((h0.mul h7).weaken (m:=(-1)) (by decide))).add
   ((h1.mul h2).weaken (m:=(-1)) (by decide))).add
   ((h1.mul h3).weaken (m:=(-1)) (by decide))).add
   ((h1.mul h6).weaken (m:=(-1)) (by decide))).add
   ((h1.mul h7).weaken (m:=(-1)) (by decide))).add
   ((h2.mul h2).weaken (m:=(-1)) (by decide))).add
   ((h2.mul h6).weaken (m:=(-1)) (by decide))).add
   ((h2.mul h7).weaken (m:=(-1)) (by decide))).add
   ((h3.mul h6).weaken (m:=(-1)) (by decide))).add
   ((h3.mul h7).weaken (m:=(-1)) (by decide)))
private theorem Mexp46 (x0 x1 x2 x3 x6 x7:F):
  (x2+x3+x6+x7)*(x0+x1+x2+x3)+(x3+x7)^2=pM45 x0 x1 x2 x3 x6 x7:=by
 unfold pM45
 linear_combination CharTwo.two_eq_zero (R:=F)*(x2*x3+x3*x3+x3*x7)
variable (s:Coeff F) (u:F)
private theorem components46:
  pM45 (s.a^8) (u*(s.b+1)^8) (u^2*s.c^8) (u^3*s.d^8) (u^6*s.i^8) (u^7*s.j^8) =
   u^2*raw s u:=by
 rw[← Mexp46]
 unfold raw g2 g3 c2 c3 lowPart
 rw[show (s.b+1)^8=s.b^8+1 by simpa using add_pow_char_pow s.b (1:F) 2 3]
 ring
theorem three46 {A f:F} (hu:u≠0) (us:p.ord u=1) (hg:g s u≠0)
  (hn:A≠0) (az:p.ord A=0) (fn:f≠0)
  (hf:g s u=u/f) (unit:p.ord f=3)
  (hp:rawP45 s u=0)
  (nz:psiV s u A≠0): -3≤p.ord (psiV s u A):=by
 have gp:p.ord (g s u)= -2:=by rw[hf,p.div hu fn,us,unit];omega
 have u1:p.lb u 1:=Or.inr us.ge
 have xx:p.lb (g (plusOne s) u) (-2):=by
  rw[shift_g]
  have gg:p.lb (g s u) (-2):=Or.inr gp.ge
  exact gg.add (u1.weaken (by decide))
 obtain ⟨a,b,c,d,e,t,i,j⟩:=p.weight_lower (plusOne s) u hu (Or.inl us) (-2) xx
 simp only[plusOne] at a b c d e t i j
 have tot: ¬ p.lb ((u*(s.b+1)^8+u^3*s.d^8+u^5*s.h^8+u^7*s.j^8+u)+
   (s.a^8+u^2*s.c^8+u^4*s.e^8+u^6*s.i^8)) (-1):=by
  have id:(u*(s.b+1)^8+u^3*s.d^8+u^5*s.h^8+u^7*s.j^8+u)+
    (s.a^8+u^2*s.c^8+u^4*s.e^8+u^6*s.i^8)=g s u:=by
   unfold g c0 c1 c2 c3
   rw[show (s.b+1)^8=s.b^8+1 by simpa using add_pow_char_pow s.b (1:F) 2 3]
   linear_combination u*CharTwo.two_eq_zero (R:=F)
  rw[id];intro h;have:=h.resolve_left hg;omega
 have mm:=raise46 p _ _ _ _ _ _ _ _ u u1 (improve p (b:=0) a (by omega))
  ((u1.mul (improve p (b:=0) b (by omega))).weaken (by decide))
  (((p.power_lb hu 2).mul (improve p (b:=0) c (by omega))).weaken (by omega))
  (((p.power_lb hu 3).mul (improve p (b:=0) d (by omega))).weaken (by omega))
  (((p.power_lb hu 4).mul (improve p (b:=0) e (by omega))).weaken (by omega))
  (((p.power_lb hu 5).mul (improve p (b:=0) t (by omega))).weaken (by omega))
  (((p.power_lb hu 6).mul (improve p (b:=-8) i (by omega))).weaken (by omega))
  (((p.power_lb hu 7).mul (improve p (b:=-8) j (by omega))).weaken (by omega))
  tot hp
 rw[components46] at mm
 have lr:=mm.div (pow_ne_zero 2 hu)
 rw[mul_comm,mul_div_cancel_right₀ _ (pow_ne_zero 2 hu),p.pow hu,us] at lr
 have d0:=(((p.power_lb hn 10).mul lr).div (mul_ne_zero (pow_ne_zero 4 hu) (pow_ne_zero 2 hg))).resolve_left nz
 rw[p.mul (pow_ne_zero 4 hu) (pow_ne_zero 2 hg),p.pow hu,p.pow hg,us,gp,az] at d0
 unfold psiV
 omega
end
end
end ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
end
section
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
open Polynomial B6407NativePlace Trial
set_option maxHeartbeats 1500000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
def Trial.ZeroE45 (J e:F[X]) (f:E):Prop:=
 ∃ s:Coeff E,g s (φ J/φ e)=(φ J/φ e)/f ∧
  jet45 s (φ J/φ e) (φ ((J*e).derivative))=0 ∧
  jetP45 s (φ J/φ e) (φ ((J*e).derivative))=0
def Trial.HigherE45 (k:Trial) (m b ν T:ℤ):Prop:=
 Higher42 k m b ν T ∧
 (k=.psi→m=1→(b=6→0≤ T)∧(b=3 → -3≤ T)) ∧
 (k=.psi→m=1→b=0→(2≤ν→1≤ T)∧(3≤ν→6≤ T)) ∧
 (k=.aux→m=1→b=0→3≤ν→7≤ T)
theorem Trial.HigherE45.forget {k:Trial} {m b ν T:ℤ}
  (h:HigherE45 k m b ν T):HigherE45 k m b 0 T:=
 ⟨Higher42.forget h.1,h.2.1,fun _ _ _=> by omega,fun _ _ _=> by omega⟩
