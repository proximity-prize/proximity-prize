import ProximityPrize.SubmissionBinaryLower.JVP45

-- Source unit JVPSplit45.lean
section UnitOfJVPSplit45
namespace ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
noncomputable section
variable {F : Type*} [Field F] [CharP F 2]

def pT45 (x0 x1 x2 x3 x4 _x5 x6 x7 : F) : F :=
  x0*x0*x0+x0*x0*x4+x0*x1*x1+x0*x2*x4+x0*x2*x6+x0*x3*x3+x0*x4*x6+x1*x1*x2+x1*x1*x4+x1*x1*x6+x2*x2*x2+x2*x2*x6+x2*x4*x6+x2*x7*x7+x3*x3*x6+x4*x7*x7

def pW45 (x0 x1 x2 x3 x4 x5 x6 x7 : F) : F :=
  x0*x0*x0+x0*x0*x2+x0*x0*x4+x0*x0*x6+x0*x1*x1+x0*x3*x5+x0*x3*x7+x0*x5*x7+x0*x6*x6+x1*x1*x4+x1*x2*x5+x1*x2*x7+x1*x3*x4+x1*x3*x6+x1*x4*x7+x1*x5*x6+x2*x2*x4+x2*x2*x6+x2*x5*x7+x2*x6*x6+x2*x7*x7+x3*x4*x7+x3*x5*x6+x6*x7*x7

def pK45 (x0 x1 x2 x3 _x4 _x5 x6 x7 : F) : F :=
  x0*x3+x0*x7+x1*x2+x1*x6+x2*x7+x3*x6

theorem VP45_split (x0 x1 x2 x3 x4 x5 x6 x7 u : F) :
    VP45 x0 x1 x2 x3 x4 x5 x6 x7 u =
      (x1+x3+x5+x7+u)^2*pT45 x0 x1 x2 x3 x4 x5 x6 x7 +
      (x0+x2+x4+x6)^2*(pW45 x0 x1 x2 x3 x4 x5 x6 x7+u*pK45 x0 x1 x2 x3 x4 x5 x6 x7) := by
  let a := x0+x1+x2+x3+x4+x5+x6+x7+u
  let a1 := x1+x3+x5+x7+u
  let a2 := x2+x3+x6+x7
  let a3 := x3+x7
  let m := a2*(x0+x1+x2+x3)+a3^2
  let k := a2*(x1+x3)+a3*(x0+x1+x2+x3)
  let l := a3*(x1+x3)+(x0+x1+x2+x3)^2
  let R := x0+x2+x4+x6
  let I := x0+x4
  have t : m*I+k*(I+a3)+l*R = pT45 x0 x1 x2 x3 x4 x5 x6 x7 := by
    unfold m k l R I a2 a3 pT45
    linear_combination CharTwo.two_eq_zero (R:=F)*(x0^2*x1+2*x0^2*x2+2*x0^2*x3+x0^2*x6+x0^2*x7+3*x0*x1*x2+3*x0*x1*x3+x0*x1*x4+2*x0*x1*x6+2*x0*x1*x7+2*x0*x2^2+4*x0*x2*x3+x0*x2*x4+x0*x2*x6+x0*x2*x7+3*x0*x3^2+2*x0*x3*x4+2*x0*x3*x6+4*x0*x3*x7+x0*x4*x7+x0*x7^2+x1*x2^2+2*x1*x2*x3+2*x1*x2*x4+x1*x2*x6+x1*x2*x7+x1*x3^2+3*x1*x3*x4+2*x1*x3*x6+2*x1*x3*x7+x1*x4*x6+2*x1*x4*x7+x1*x6*x7+x1*x7^2+x2^2*x3+x2^2*x4+2*x2*x3^2+3*x2*x3*x4+x2*x3*x6+2*x2*x3*x7+x2*x4*x7+x3^3+3*x3^2*x4+x3^2*x6+2*x3^2*x7+x3*x4*x6+3*x3*x4*x7+x3*x6*x7+x3*x7^2)
  have w : pT45 x0 x1 x2 x3 x4 x5 x6 x7+m*R+k*a = pW45 x0 x1 x2 x3 x4 x5 x6 x7+u*pK45 x0 x1 x2 x3 x4 x5 x6 x7 := by
    unfold m R a k a2 a3 pT45 pW45 pK45
    linear_combination CharTwo.two_eq_zero (R:=F)*(x0^2*x3+x0^2*x7+x0*x1*x2+2*x0*x1*x3+x0*x1*x6+2*x0*x1*x7+x0*x2^2+3*x0*x2*x3+x0*x2*x4+2*x0*x2*x6+2*x0*x2*x7+3*x0*x3^2+x0*x3*x4+2*x0*x3*x6+3*x0*x3*x7+x0*x4*x6+x0*x4*x7+x0*x6*x7+x0*x7^2+x1^2*x2+x1^2*x3+x1^2*x6+x1^2*x7+x1*x2^2+3*x1*x2*x3+x1*x2*x4+2*x1*x2*x6+2*x1*x2*x7+2*x1*x3^2+x1*x3*x4+x1*x3*x5+2*x1*x3*x6+3*x1*x3*x7+x1*x3*u+x1*x4*x6+x1*x4*x7+x1*x5*x7+x1*x6^2+2*x1*x6*x7+x1*x7^2+x1*x7*u+x2^3+2*x2^2*x3+x2^2*x6+x2^2*x7+3*x2*x3^2+2*x2*x3*x4+x2*x3*x5+3*x2*x3*x6+4*x2*x3*x7+x2*x3*u+x2*x4*x6+x2*x4*x7+x2*x6*x7+x2*x7^2+x3^3+2*x3^2*x4+x3^2*x5+3*x3^2*x6+2*x3^2*x7+x3^2*u+x3*x4*x6+2*x3*x4*x7+x3*x5*x7+x3*x6^2+3*x3*x6*x7+x3*x7^2+x3*x7*u+x4*x7^2)
  have ra : a=R+a1 := by unfold a R a1; ring
  have h1 : a+a1=R := by rw [ra,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have h2 : R+a2=I+a3 := by
    unfold R a2 I a3
    linear_combination CharTwo.two_eq_zero (R:=F)*(x2+x6)
  have h3 : I+a3+a3=I := by rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have sq : a^2=R^2+a1^2 := by rw [ra,add_pow_char _ _ 2]
  change m*(a^2*(a+a1+a2+a3)+(a+a1)^3) + k*(a^2*(a+a1+a2)+a*(a+a1)^2) + l*a^2*(a+a1) =
    a1^2*pT45 x0 x1 x2 x3 x4 x5 x6 x7 + R^2*(pW45 x0 x1 x2 x3 x4 x5 x6 x7+u*pK45 x0 x1 x2 x3 x4 x5 x6 x7)
  rw [h1,h2,h3,← w,← t,sq]
  ring

end
end ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
end UnitOfJVPSplit45

-- Source unit JVPG45.lean
section UnitOfJVPG45
namespace ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
noncomputable section
variable {F : Type*} [Field F] [CharP F 2]

private theorem splitP45 {u a b : F} (ns : ∀ z : F, z^2≠u) (h : a^2+u*b^2=0) :
    a = 0 := by
  by_cases z : b = 0
  · rw [z,zero_pow (by decide : 2≠0),mul_zero,add_zero] at h
    exact (sq_eq_zero_iff).mp h
  exfalso
  apply ns (a/b)
  rw [div_pow]
  apply (div_eq_iff (pow_ne_zero 2 z)).mpr
  linear_combination h-CharTwo.two_eq_zero (R:=F)*(u*b^2)

private theorem fourthP45 {u a b c d : F} (ns : ∀ z : F, z^2≠u)
    (h : a^4+u*b^4+u^2*c^4+u^3*d^4=0) : a=0 := by
  apply splitP45 (b:=c) ns
  apply splitP45 (b:=b^2+u*d^2) ns
  rw [add_pow_char _ _ 2, add_pow_char _ _ 2]
  convert h using 1
  ring

private theorem fourthP45_add (x y : F) : (x+y)^4=x^4+y^4 := by
  simpa using add_pow_char_pow x y 2 2

def pTX45 (x0 x1 x2 x3 x4 _x5 x6 x7 : F) : F :=
  x0*x0*x4+x0*x1*x1+x0*x2*x4+x0*x3*x3+x0*x4*x6+x1*x1*x2+x1*x1*x4+x2*x2*x2+x2*x2*x6+x2*x4*x6+x3*x3*x6+x4*x7*x7

theorem pT45_reduce (s : Coeff F) (u : F) (hu : u ≠ 0)
    (ns : ∀ z : F, z^2≠u) (zero : tri45 s u = 0) :
    pT45 (s.a^8) (u*(s.b+1)^8) (u^2*s.c^8) (u^3*s.d^8) (u^4*s.e^8) (u^5*s.h^8) (u^6*s.i^8) (u^7*s.j^8) =
      pTX45 (s.a^8) (u*(s.b+1)^8) (u^2*s.c^8) (u^3*s.d^8) (u^4*s.e^8) (u^5*s.h^8) (u^6*s.i^8) (u^7*s.j^8) := by
  have zh := gpoly_expansion s u hu
  rw [zero,mul_zero] at zh
  unfold Gpoly at zh
  generalize s.b+1 = b at zh ⊢
  let p0 := (s.a)^2*(s.a)^2*(s.a)^2+u^2*(s.a)^2*(s.c)^2*(s.i)^2+u^2*(b)^2*(b)^2*(s.i)^2+u^4*(s.c)^2*(s.j)^2*(s.j)^2
  let p1 := u^4*(s.d)^2*(s.j)^2*(s.j)^2+u^2*(b)^2*(s.c)^2*(s.i)^2+u^2*(b)^2*(b)^2*(s.j)^2+u^2*(s.a)^2*(s.d)^2*(s.i)^2+u^2*(s.a)^2*(s.c)^2*(s.j)^2+(s.a)^2*(s.a)^2*(b)^2
  let p2 := u^2*(b)^2*(s.d)^2*(s.i)^2+u^2*(s.c)^2*(s.c)^2*(s.i)^2+u^2*(b)^2*(s.c)^2*(s.j)^2+u^2*(s.a)^2*(s.d)^2*(s.j)^2+(s.a)^2*(b)^2*(b)^2+(s.a)^2*(s.a)^2*(s.c)^2
  let p3 := u^2*(b)^2*(s.d)^2*(s.j)^2+u^2*(s.c)^2*(s.c)^2*(s.j)^2+(b)^2*(b)^2*(b)^2+(s.a)^2*(s.a)^2*(s.d)^2

  have r : p0 = 0 := by
    refine fourthP45 (b:=p1) (c:=p2) (d:=p3) ns ?_
    unfold p0 p1 p2 p3
    simp only [fourthP45_add,mul_pow]
    convert zh.symm using 1
    ring
  have t := congrArg (fun x : F => x^4) r
  unfold p0 at t
  simp only [fourthP45_add,mul_pow,zero_pow (by decide : 4 ≠ 0)] at t
  unfold pT45 pTX45
  linear_combination t

end
end ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
end UnitOfJVPG45

-- Source unit JVPFloor45.lean
section UnitOfJVPFloor45
namespace ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
noncomputable section
variable {F : Type*} [Field F] [CharP F 2]

def PayP45 (t0 t1 t2 t3 t4 t5 t6 t7 r t w : ℤ) : Prop :=
  r≤t0 ∧ r≤t2 ∧ r≤t4 ∧ r≤t6 ∧
  t≤t0+t0+t4 ∧ t≤t0+t1+t1 ∧ t≤t0+t2+t4 ∧ t≤t0+t3+t3 ∧
  t≤t0+t4+t6 ∧ t≤t1+t1+t2 ∧ t≤t1+t1+t4 ∧ t≤t2+t2+t2 ∧
  t≤t2+t2+t6 ∧ t≤t2+t4+t6 ∧ t≤t3+t3+t6 ∧ t≤t4+t7+t7 ∧
  w≤t0+t0+t0 ∧ w≤t0+t0+t2 ∧ w≤t0+t0+t4 ∧ w≤t0+t0+t6 ∧
  w≤t0+t1+t1 ∧ w≤t0+t3+t5 ∧ w≤t0+t3+t7 ∧ w≤t0+t5+t7 ∧
  w≤t0+t6+t6 ∧ w≤t1+t1+t4 ∧ w≤t1+t2+t5 ∧ w≤t1+t2+t7 ∧
  w≤t1+t3+t4 ∧ w≤t1+t3+t6 ∧ w≤t1+t4+t7 ∧ w≤t1+t5+t6 ∧
  w≤t2+t2+t4 ∧ w≤t2+t2+t6 ∧ w≤t2+t5+t7 ∧ w≤t2+t6+t6 ∧
  w≤t2+t7+t7 ∧ w≤t3+t4+t7 ∧ w≤t3+t5+t6 ∧ w≤t6+t7+t7 ∧
  w-1≤t0+t3 ∧ w-1≤t0+t7 ∧ w-1≤t1+t2 ∧ w-1≤t1+t6 ∧
  w-1≤t2+t7 ∧ w-1≤t3+t6

variable (p : Place F)
omit [CharP F 2] in
private theorem lowerPiecesP45 {x0 x1 x2 x3 x4 x5 x6 x7 u : F} {t0 t1 t2 t3 t4 t5 t6 t7 r t w : ℤ}
    (h0 : p.lb x0 t0)
    (h1 : p.lb x1 t1)
    (h2 : p.lb x2 t2)
    (h3 : p.lb x3 t3)
    (h4 : p.lb x4 t4)
    (h5 : p.lb x5 t5)
    (h6 : p.lb x6 t6)
    (h7 : p.lb x7 t7)
    (hu : p.lb u 1) (pay : PayP45 t0 t1 t2 t3 t4 t5 t6 t7 r t w) :
    p.lb (x0+x2+x4+x6) r ∧ p.lb (pTX45 x0 x1 x2 x3 x4 x5 x6 x7) t ∧
    p.lb (pW45 x0 x1 x2 x3 x4 x5 x6 x7+u*pK45 x0 x1 x2 x3 x4 x5 x6 x7) w := by
  obtain ⟨h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40,h41,h42,h43,h44,h45,h46,h47,h48,h49,h50,h51,h52,h53,h54,h55⟩ := pay
  have hR : p.lb (x0+x2+x4+x6) r :=
    ((((h0.weaken h10).add (h2.weaken h11)).add (h4.weaken h12)).add (h6.weaken h13))
  have hT : p.lb (pTX45 x0 x1 x2 x3 x4 x5 x6 x7) t :=
    ((((((((((((((h0.mul h0).mul h4).weaken h14).add (((h0.mul h1).mul h1).weaken h15)).add (((h0.mul h2).mul h4).weaken h16)).add (((h0.mul h3).mul h3).weaken h17)).add (((h0.mul h4).mul h6).weaken h18)).add (((h1.mul h1).mul h2).weaken h19)).add (((h1.mul h1).mul h4).weaken h20)).add (((h2.mul h2).mul h2).weaken h21)).add (((h2.mul h2).mul h6).weaken h22)).add (((h2.mul h4).mul h6).weaken h23)).add (((h3.mul h3).mul h6).weaken h24)).add (((h4.mul h7).mul h7).weaken h25))
  have hW : p.lb (pW45 x0 x1 x2 x3 x4 x5 x6 x7) w :=
    ((((((((((((((((((((((((((h0.mul h0).mul h0).weaken h26).add (((h0.mul h0).mul h2).weaken h27)).add (((h0.mul h0).mul h4).weaken h28)).add (((h0.mul h0).mul h6).weaken h29)).add (((h0.mul h1).mul h1).weaken h30)).add (((h0.mul h3).mul h5).weaken h31)).add (((h0.mul h3).mul h7).weaken h32)).add (((h0.mul h5).mul h7).weaken h33)).add (((h0.mul h6).mul h6).weaken h34)).add (((h1.mul h1).mul h4).weaken h35)).add (((h1.mul h2).mul h5).weaken h36)).add (((h1.mul h2).mul h7).weaken h37)).add (((h1.mul h3).mul h4).weaken h38)).add (((h1.mul h3).mul h6).weaken h39)).add (((h1.mul h4).mul h7).weaken h40)).add (((h1.mul h5).mul h6).weaken h41)).add (((h2.mul h2).mul h4).weaken h42)).add (((h2.mul h2).mul h6).weaken h43)).add (((h2.mul h5).mul h7).weaken h44)).add (((h2.mul h6).mul h6).weaken h45)).add (((h2.mul h7).mul h7).weaken h46)).add (((h3.mul h4).mul h7).weaken h47)).add (((h3.mul h5).mul h6).weaken h48)).add (((h6.mul h7).mul h7).weaken h49))
  have hK : p.lb (pK45 x0 x1 x2 x3 x4 x5 x6 x7) (w-1) :=
    (((((((h0.mul h3).weaken h50).add ((h0.mul h7).weaken h51)).add ((h1.mul h2).weaken h52)).add ((h1.mul h6).weaken h53)).add ((h2.mul h7).weaken h54)).add ((h3.mul h6).weaken h55))
  exact ⟨hR,hT,hW.add ((hu.mul hK).weaken (by omega))⟩

theorem lowerP45 (s : Coeff F) (u A : F)
    (hu : u ≠ 0) (us : p.ord u=1) (hg : g s u ≠ 0)
    (an : A≠0) (ao : p.ord A=0) (nn : jetP45 s u A ≠ 0)
    (ns : ∀ z : F, z^2≠u) (zero : tri45 s u = 0)
    {t0 t1 t2 t3 t4 t5 t6 t7 r t w n q : ℤ}
    (h0 : p.lb (s.a^8) t0)
    (h1 : p.lb (u*(s.b+1)^8) t1)
    (h2 : p.lb (u^2*s.c^8) t2)
    (h3 : p.lb (u^3*s.d^8) t3)
    (h4 : p.lb (u^4*s.e^8) t4)
    (h5 : p.lb (u^5*s.h^8) t5)
    (h6 : p.lb (u^6*s.i^8) t6)
    (h7 : p.lb (u^7*s.j^8) t7)
    (hN : p.lb ((u*(s.b+1)^8)+(u^3*s.d^8)+(u^5*s.h^8)+(u^7*s.j^8)+u) n)
    (pay : PayP45 t0 t1 t2 t3 t4 t5 t6 t7 r t w) (cap : q≤2*n+t ∧ q≤2*r+w) :
    q-9-5*p.ord (g s u) ≤ p.ord (jetP45 s u A) := by
  obtain ⟨hR,hT,hW⟩ := lowerPiecesP45 p h0 h1 h2 h3 h4 h5 h6 h7 (Or.inr us.ge) pay
  have h : p.lb (rawP45 s u) q := by
    rw [rawP45,VP45_split,pT45_reduce s u hu ns zero]
    exact (((hN.power 2 (by decide)).mul hT).weaken (by omega)).add
      (((hR.power 2 (by decide)).mul hW).weaken (by omega))
  have an' := p.power_lb an 15
  have y := ((an'.mul h).div (mul_ne_zero (pow_ne_zero 9 hu) (pow_ne_zero 5 hg))).resolve_left nn
  rw [p.mul (pow_ne_zero 9 hu) (pow_ne_zero 5 hg),p.pow hu,p.pow hg,us,ao] at y
  unfold jetP45
  omega

omit [CharP F 2] in
theorem lowerCoordP45 (s : Coeff F) (u : F) (hu : u ≠ 0) (us : p.ord u=1)
    {n : ℤ} (gp : p.lb (g s u) n) :
    p.lb (s.a^8) (n+(0-n)%8) ∧
    p.lb (u*s.b^8) (n+(1-n)%8) ∧
    p.lb (u^2*s.c^8) (n+(2-n)%8) ∧
    p.lb (u^3*s.d^8) (n+(3-n)%8) ∧
    p.lb (u^4*s.e^8) (n+(4-n)%8) ∧
    p.lb (u^5*s.h^8) (n+(5-n)%8) ∧
    p.lb (u^6*s.i^8) (n+(6-n)%8) ∧
    p.lb (u^7*s.j^8) (n+(7-n)%8) := by
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7⟩ := p.weight_lower s u hu (Or.inl us) n gp
  simp only [us,mul_one] at k0 k1 k2 k3 k4 k5 k6 k7
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · apply improve p k0
    omega
  · have q0 := improve p (b:=n-1+(1-n)%8) k1 (by omega)
    have pw := p.power_lb hu 1
    rw [us,pow_one] at pw
    exact (pw.mul q0).weaken (by omega)
  · have q0 := improve p (b:=n-2+(2-n)%8) k2 (by omega)
    have pw := p.power_lb hu 2
    rw [us] at pw
    exact (pw.mul q0).weaken (by omega)
  · have q0 := improve p (b:=n-3+(3-n)%8) k3 (by omega)
    have pw := p.power_lb hu 3
    rw [us] at pw
    exact (pw.mul q0).weaken (by omega)
  · have q0 := improve p (b:=n-4+(4-n)%8) k4 (by omega)
    have pw := p.power_lb hu 4
    rw [us] at pw
    exact (pw.mul q0).weaken (by omega)
  · have q0 := improve p (b:=n-5+(5-n)%8) k5 (by omega)
    have pw := p.power_lb hu 5
    rw [us] at pw
    exact (pw.mul q0).weaken (by omega)
  · have q0 := improve p (b:=n-6+(6-n)%8) k6 (by omega)
    have pw := p.power_lb hu 6
    rw [us] at pw
    exact (pw.mul q0).weaken (by omega)
  · have q0 := improve p (b:=n-7+(7-n)%8) k7 (by omega)
    have pw := p.power_lb hu 7
    rw [us] at pw
    exact (pw.mul q0).weaken (by omega)

end
end ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
end UnitOfJVPFloor45

-- Source unit JVPSimple45.lean
section UnitOfJVPSimple45
namespace ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
noncomputable section
variable {F : Type*} [Field F] [CharP F 2]

private def SimplePayP45 (n o r t w q : ℤ) : Prop :=
  o≤1 ∧ o≤n+(1-n)%8 ∧ o≤n+(3-n)%8 ∧ o≤n+(5-n)%8 ∧ o≤n+(7-n)%8 ∧
  PayP45 (n+(0-n)%8) (n+(1-n)%8) (n+(2-n)%8) (n+(3-n)%8) (n+(4-n)%8) (n+(5-n)%8) (n+(6-n)%8) (n+(7-n)%8) r t w ∧
  q≤2*o+t ∧ q≤2*r+w

variable (s : Coeff F) (u A : F) (p : Place F)
theorem simpleP45 (hu : u ≠ 0) (us : p.ord u=1) (hg : g s u ≠ 0)
    (an : A≠0) (ao : p.ord A=0) (nn : jetP45 s u A ≠ 0)
    (ns : ∀ z : F, z^2≠u) (zero : tri45 s u = 0) {f : F}
    (fn : f≠0) (fp : f+1≠0) (hf : g s u=u/f) :
    SimpleP45 (p.ord f) (p.ord (f+1)) (p.ord (jetP45 s u A)) := by
  have gp : p.ord (g s u)=1-p.ord f := by rw [hf,p.div hu fn,us]
  have pay {n o r t w q : ℤ} (lb : p.lb (g s u+u) n) (price : SimplePayP45 n o r t w q) :
      q-9-5*p.ord (g s u) ≤ p.ord (jetP45 s u A) := by
    rw [← shift_g] at lb
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := lowerCoordP45 p (plusOne s) u hu us lb
    simp only [plusOne] at h0 h1 h2 h3 h4 h5 h6 h7
    obtain ⟨hi,q1,q3,q5,q7,a,b⟩ := price
    exact lowerP45 p s u A hu us hg an ao nn ns zero h0 h1 h2 h3 h4 h5 h6 h7
      (((((h1.weaken q1).add (h3.weaken q3)).add (h5.weaken q5)).add (h7.weaken q7)).add
        (Or.inr (by omega))) a b
  have near {n : ℤ} (b : p.ord f=0) (v : n≤1+p.ord (f+1)) : p.lb (g s u+u) n := by
    right
    rw [show g s u +u=u*(f+1)/f by rw [hf]; field_simp; ring,
      p.div (mul_ne_zero hu fp) fn,p.mul hu fp,us,b]
    omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,fun b => ⟨?_,?_,?_,?_⟩⟩
  · let d := p.ord (g s u)
    let e := min d 1
    have le : e≤d := min_le_left _ _
    have one : e≤1 := min_le_right _ _
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ :=
      lowerCoordP45 p s u hu us (n:=d) (Or.inr (le_refl _))
    have a0 := h0.weaken (m:=d) (by omega)
    have a1 := h1.weaken (m:=d) (by omega)
    have a2 := h2.weaken (m:=d) (by omega)
    have a3 := h3.weaken (m:=d) (by omega)
    have a4 := h4.weaken (m:=d) (by omega)
    have a5 := h5.weaken (m:=d) (by omega)
    have a6 := h6.weaken (m:=d) (by omega)
    have a7 := h7.weaken (m:=d) (by omega)
    have a1' : p.lb (u*(s.b+1)^8) e := by
      rw [show u*(s.b+1)^8=u*s.b^8+u by
        rw [show (s.b+1)^8=s.b^8+1 by simpa using add_pow_char_pow s.b (1:F) 2 3]
        ring]
      exact (a1.weaken le).add (Or.inr (by omega))
    have no : p.lb (u*(s.b+1)^8+(u^3*s.d^8)+(u^5*s.h^8)+(u^7*s.j^8)+u) d := by
      rw [show u*(s.b+1)^8=u*s.b^8+u by
        rw [show (s.b+1)^8=s.b^8+1 by simpa using add_pow_char_pow s.b (1:F) 2 3]
        ring]
      rw [show u*s.b^8+u+(u^3*s.d^8)+(u^5*s.h^8)+(u^7*s.j^8)+u =
          u*s.b^8+(u^3*s.d^8)+(u^5*s.h^8)+(u^7*s.j^8) by
        linear_combination CharTwo.two_eq_zero (R:=F)*u]
      exact ((a1.add a3).add a5).add a7
    have price : PayP45 d e d d d d d d d (d+2*e) (d+2*e) := by
      unfold PayP45
      refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega
    have h := lowerP45 p s u A hu us hg an ao nn ns zero a0 a1' a2 a3 a4 a5 a6 a7 no price
      (q:=3*d+2*e) (by omega)
    unfold e d at h
    omega
  · intro hb
    have pr : SimplePayP45 (1) (1) (2) (4) (4) (6) := by unfold SimplePayP45 PayP45; decide
    have h := pay (Place.lb.add (Or.inr (by omega)) (Or.inr (by omega))) pr
    omega
  · intro hb
    have pr : SimplePayP45 (-1) (-1) (0) (2) (0) (0) := by unfold SimplePayP45 PayP45; decide
    have h := pay (Place.lb.add (Or.inr (by omega)) (Or.inr (by omega))) pr
    omega
  · intro hb
    have pr : SimplePayP45 (-2) (-1) (-2) (2) (-4) (-8) := by unfold SimplePayP45 PayP45; decide
    have h := pay (Place.lb.add (Or.inr (by omega)) (Or.inr (by omega))) pr
    omega
  · intro hb
    have pr : SimplePayP45 (-3) (-3) (-2) (2) (-4) (-8) := by unfold SimplePayP45 PayP45; decide
    have h := pay (Place.lb.add (Or.inr (by omega)) (Or.inr (by omega))) pr
    omega
  · intro hb
    have pr : SimplePayP45 (-4) (-3) (-4) (-6) (-4) (-12) := by unfold SimplePayP45 PayP45; decide
    have h := pay (Place.lb.add (Or.inr (by omega)) (Or.inr (by omega))) pr
    omega
  · intro hb
    have pr : SimplePayP45 (-5) (-5) (-4) (-12) (-10) (-22) := by unfold SimplePayP45 PayP45; decide
    have h := pay (Place.lb.add (Or.inr (by omega)) (Or.inr (by omega))) pr
    omega
  · intro hb
    have pr : SimplePayP45 (-6) (-5) (-6) (-18) (-16) (-28) := by unfold SimplePayP45 PayP45; decide
    have h := pay (Place.lb.add (Or.inr (by omega)) (Or.inr (by omega))) pr
    omega
  · intro hb
    have pr : SimplePayP45 (2) (1) (2) (6) (8) (8) := by unfold SimplePayP45 PayP45; decide
    have h := pay (near b (by omega)) pr
    omega
  · intro hb
    have pr : SimplePayP45 (3) (1) (4) (12) (10) (14) := by unfold SimplePayP45 PayP45; decide
    have h := pay (near b (by omega)) pr
    omega
  · intro hb
    have pr : SimplePayP45 (4) (1) (4) (18) (16) (20) := by unfold SimplePayP45 PayP45; decide
    have h := pay (near b (by omega)) pr
    omega
  · intro hb
    have pr : SimplePayP45 (5) (1) (6) (26) (16) (28) := by unfold SimplePayP45 PayP45; decide
    have h := pay (near b (by omega)) pr
    omega

end
end ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
end UnitOfJVPSimple45

-- Source unit JVPDirect45.lean
section UnitOfJVPDirect45
namespace ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
noncomputable section
variable {F : Type*} [Field F] [CharP F 2]

def dirP45 (v P Q R S T : F) : F :=
  v*v+v*v*P+v*P*P*P*Q+v*P*P*R+v*P*Q+v*R+P*P*P*Q*S+P*P*P*R*R+P*P*Q*S+P*P*Q*T+P*P*R*R+P*P*R*S+P*Q*T+P*R*S+P*R*T+P*S*S+Q*Q*S+Q*Q*T+Q*R*R+R*R*R+R*T+S*S

private theorem middleP45 (v P Q R S T : F) :
    (Q*(S+v)+R^2)*(1+P+Q+R+(1+P)^3) +
    (Q*(T+v)+R*(S+v))*(1+P+Q+(1+P)^2) +
    (R*(T+v)+(S+v)^2)*(1+P) = dirP45 v P Q R S T := by
  unfold dirP45
  linear_combination CharTwo.two_eq_zero (R:=F)*(2*v*P^2*Q+3*v*P*Q+2*v*P*R+v*P*S+2*v*Q+v*Q^2+v*Q*R+v*R+v*S+P^2*Q*S+P^2*R^2+2*P*Q*S+P*Q*T+2*P*R^2+P*R*S+Q*R*S+Q*S+Q*T+R^2+R*S)

omit [CharP F 2] in
private theorem VP45_sub (x0 x1 x2 x3 x4 x5 x6 x7 u a a1 a2 a3 S T : F)
    (h0 : x0+x1+x2+x3+x4+x5+x6+x7+u=a) (h1 : x1+x3+x5+x7+u=a1)
    (h2 : x2+x3+x6+x7=a2) (h3 : x3+x7=a3)
    (h4 : x0+x1+x2+x3=S+u) (h5 : x1+x3=T+u) :
    VP45 x0 x1 x2 x3 x4 x5 x6 x7 u =
    (a2*(S+u)+a3^2)*(a^2*(a+a1+a2+a3)+(a+a1)^3) +
    (a2*(T+u)+a3*(S+u))*(a^2*(a+a1+a2)+a*(a+a1)^2) +
    (a3*(T+u)+(S+u)^2)*a^2*(a+a1) := by
  unfold VP45
  rw [h0,h1,h2,h3,h4,h5]

private theorem rawP45_sub (s : Coeff F) (u : F) (hu : u≠0) :
    let a := g s u
    let a1 := u*g1 s u
    let a2 := u^2*g2 s u
    let a3 := u^3*g3 s u
    let S := u^4*q4 s u
    let T := u^5*q5 s u
    rawP45 s u = (a2*(S+u)+a3^2)*(a^2*(a+a1+a2+a3)+(a+a1)^3) +
    (a2*(T+u)+a3*(S+u))*(a^2*(a+a1+a2)+a*(a+a1)^2) +
    (a3*(T+u)+(S+u)^2)*a^2*(a+a1) := by
  have B : (s.b+1)^8=s.b^8+1 := by simpa using add_pow_char_pow s.b (1:F) 2 3
  have C : u^4*q4 s u = s.a^8+u*s.b^8+u^2*s.c^8+u^3*s.d^8 := by
    rw [q4,y4,mul_div_cancel₀ _ (pow_ne_zero 4 hu)]
    unfold g lower45 plusOne c0 c1 c2 c3
    simp only [add_assoc _ (1:F) 1,CharTwo.add_self_eq_zero,add_zero,zero_pow (by decide : 8≠0),mul_zero]
  have D : u^5*q5 s u = u*s.b^8+u^3*s.d^8 := by
    rw [show u^5=u*u^4 by ring,mul_assoc,q5,y5,mul_div_cancel₀ _ (pow_ne_zero 4 hu)]
    unfold g1 lower45 plusOne c1 c3
    simp only [add_assoc _ (1:F) 1,CharTwo.add_self_eq_zero,add_zero,zero_pow (by decide : 8≠0),mul_zero]
    ring
  dsimp only [rawP45]
  apply VP45_sub
  · rw [B]
    unfold g c0 c1 c2 c3
    linear_combination CharTwo.two_eq_zero (R:=F)*u
  · rw [B]
    unfold g1 c1 c3
    linear_combination CharTwo.two_eq_zero (R:=F)*u
  · unfold g2 c2 c3
    ring
  · unfold g3 c3
    ring
  · rw [B,C]
    ring
  · rw [B,D]
    ring

private theorem scaleP45 (a u a1 a2 a3 S T : F) (ha : a≠0) :
    (a2*(S+u)+a3^2)*(a^2*(a+a1+a2+a3)+(a+a1)^3) +
    (a2*(T+u)+a3*(S+u))*(a^2*(a+a1+a2)+a*(a+a1)^2) +
    (a3*(T+u)+(S+u)^2)*a^2*(a+a1)
       = a^5 * dirP45 (u/a) (a1/a) (a2/a) (a3/a) (S/a) (T/a) := by
  rw [← middleP45]
  field_simp

theorem directP45 (s : Coeff F) (u A : F) (hu : u≠0) (hg : g s u≠0) :
    jetP45 s u A =
      A^15/u^9 * dirP45 (u/g s u) (u*g1 s u/g s u) (u^2*g2 s u/g s u)
        (u^3*g3 s u/g s u) (u^4*q4 s u/g s u) (u^5*q5 s u/g s u) := by
  unfold jetP45
  rw [rawP45_sub s u hu]
  rw [scaleP45 _ _ _ _ _ _ _ hg]
  field_simp


end
end ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
end UnitOfJVPDirect45

-- Source unit JVPFeeDir45.lean
section UnitOfJVPFeeDir45
namespace ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
noncomputable section
variable {F : Type*} [Field F] [CharP F 2]

variable (p : Place F)
omit [CharP F 2] in

theorem isolateP45 {A u y z : F} (ha : A ≠ 0) (hu : u ≠ 0)
    (i j : ℕ) {b : ℤ} (h : p.lb (A^j*y/z) b) :
    p.lb (u^i*y/z) (i*p.ord u+b-j*p.ord A) := by
  have t := ((p.power_lb hu i).mul h).div (pow_ne_zero j ha)
  rw [p.pow ha] at t
  rw [show u^i*(A^j*y/z)/A^j=u^i*y/z by field_simp] at t
  exact t

def FeeDirP45 (a z v c1 c2 c3 c4 c5 k : ℤ) : Prop :=
  k-(15*a-9*z) ≤ v + v ∧
  k-(15*a-9*z) ≤ v + v + (1*z+c1-1*a) ∧
  k-(15*a-9*z) ≤ v + (1*z+c1-1*a) + (1*z+c1-1*a) + (1*z+c1-1*a) + (2*z+c2-3*a) ∧
  k-(15*a-9*z) ≤ v + (1*z+c1-1*a) + (1*z+c1-1*a) + (3*z+c3-4*a) ∧
  k-(15*a-9*z) ≤ v + (1*z+c1-1*a) + (2*z+c2-3*a) ∧
  k-(15*a-9*z) ≤ v + (3*z+c3-4*a) ∧
  k-(15*a-9*z) ≤ (1*z+c1-1*a) + (1*z+c1-1*a) + (1*z+c1-1*a) + (2*z+c2-3*a) + (4*z+c4-7*a) ∧
  k-(15*a-9*z) ≤ (1*z+c1-1*a) + (1*z+c1-1*a) + (1*z+c1-1*a) + (3*z+c3-4*a) + (3*z+c3-4*a) ∧
  k-(15*a-9*z) ≤ (1*z+c1-1*a) + (1*z+c1-1*a) + (2*z+c2-3*a) + (4*z+c4-7*a) ∧
  k-(15*a-9*z) ≤ (1*z+c1-1*a) + (1*z+c1-1*a) + (2*z+c2-3*a) + (5*z+c5-8*a) ∧
  k-(15*a-9*z) ≤ (1*z+c1-1*a) + (1*z+c1-1*a) + (3*z+c3-4*a) + (3*z+c3-4*a) ∧
  k-(15*a-9*z) ≤ (1*z+c1-1*a) + (1*z+c1-1*a) + (3*z+c3-4*a) + (4*z+c4-7*a) ∧
  k-(15*a-9*z) ≤ (1*z+c1-1*a) + (2*z+c2-3*a) + (5*z+c5-8*a) ∧
  k-(15*a-9*z) ≤ (1*z+c1-1*a) + (3*z+c3-4*a) + (4*z+c4-7*a) ∧
  k-(15*a-9*z) ≤ (1*z+c1-1*a) + (3*z+c3-4*a) + (5*z+c5-8*a) ∧
  k-(15*a-9*z) ≤ (1*z+c1-1*a) + (4*z+c4-7*a) + (4*z+c4-7*a) ∧
  k-(15*a-9*z) ≤ (2*z+c2-3*a) + (2*z+c2-3*a) + (4*z+c4-7*a) ∧
  k-(15*a-9*z) ≤ (2*z+c2-3*a) + (2*z+c2-3*a) + (5*z+c5-8*a) ∧
  k-(15*a-9*z) ≤ (2*z+c2-3*a) + (3*z+c3-4*a) + (3*z+c3-4*a) ∧
  k-(15*a-9*z) ≤ (3*z+c3-4*a) + (3*z+c3-4*a) + (3*z+c3-4*a) ∧
  k-(15*a-9*z) ≤ (3*z+c3-4*a) + (5*z+c5-8*a) ∧
  k-(15*a-9*z) ≤ (4*z+c4-7*a) + (4*z+c4-7*a)

omit [CharP F 2] in
theorem lowerDirP45 {A u y y1 y2 y3 y4 y5 f : F} (ha : A≠0) (hu : u≠0)
    {v c1 c2 c3 c4 c5 k : ℤ} (l0 : p.lb f v)
    (h1 : p.lb (A*y1/y) c1) (h2 : p.lb (A^3*y2/y) c2) (h3 : p.lb (A^4*y3/y) c3)
    (h4 : p.lb (A^7*y4/y) c4) (h5 : p.lb (A^8*y5/y) c5)
    (pay : FeeDirP45 (p.ord A) (p.ord u) v c1 c2 c3 c4 c5 k) :
    p.lb (A^15/u^9 * dirP45 f (u*y1/y) (u^2*y2/y)
      (u^3*y3/y) (u^4*y4/y) (u^5*y5/y)) k := by
  have l1 := isolateP45 p ha hu 1 1 (y:=y1) (z:=y) (b:=c1) (by rw [pow_one]; exact h1)
  rw [pow_one] at l1
  have l2 := isolateP45 p ha hu 2 3 h2
  have l3 := isolateP45 p ha hu 3 4 h3
  have l4 := isolateP45 p ha hu 4 7 h4
  have l5 := isolateP45 p ha hu 5 8 h5
  obtain ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,f13,f14,f15,f16,f17,f18,f19,f20,f21⟩ := pay
  have b : p.lb (dirP45 f (u*y1/y) (u^2*y2/y)
      (u^3*y3/y) (u^4*y4/y) (u^5*y5/y)) (k-(15*p.ord A-9*p.ord u)) := by
    exact (((((((((((((((((((((((l0.mul l0).weaken f0).add (((l0.mul l0).mul l1).weaken f1)).add (((((l0.mul l1).mul l1).mul l1).mul l2).weaken f2)).add ((((l0.mul l1).mul l1).mul l3).weaken f3)).add (((l0.mul l1).mul l2).weaken f4)).add ((l0.mul l3).weaken f5)).add (((((l1.mul l1).mul l1).mul l2).mul l4).weaken f6)).add (((((l1.mul l1).mul l1).mul l3).mul l3).weaken f7)).add ((((l1.mul l1).mul l2).mul l4).weaken f8)).add ((((l1.mul l1).mul l2).mul l5).weaken f9)).add ((((l1.mul l1).mul l3).mul l3).weaken f10)).add ((((l1.mul l1).mul l3).mul l4).weaken f11)).add (((l1.mul l2).mul l5).weaken f12)).add (((l1.mul l3).mul l4).weaken f13)).add (((l1.mul l3).mul l5).weaken f14)).add (((l1.mul l4).mul l4).weaken f15)).add (((l2.mul l2).mul l4).weaken f16)).add (((l2.mul l2).mul l5).weaken f17)).add (((l2.mul l3).mul l3).weaken f18)).add (((l3.mul l3).mul l3).weaken f19)).add ((l3.mul l5).weaken f20)).add ((l4.mul l4).weaken f21))
  have a := (p.power_lb ha 15).div (pow_ne_zero 9 hu)
  rw [p.pow hu] at a
  exact (a.mul b).weaken (by omega)

end
end ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
end UnitOfJVPFeeDir45

-- Source unit JVPInverse45.lean
section UnitOfJVPInverse45
namespace ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
noncomputable section
variable {F : Type*} [Field F] [CharP F 2]

def invP45 (v P Q R S T : F) : F :=
  v*v+v*v*P+v*P*P*P*Q+v*P*P*R+v*P*Q+v*R+P*P*P*P*S+P*P*P*P*T+P*P*P*Q*S+P*P*P*R*R+P*P*Q*Q*Q+P*P*Q*Q*R+P*P*Q*S+P*P*Q*T+P*P*R*R+P*P*R*S+P*Q*T+P*R*S+P*R*T+P*S*S+Q*Q*S+Q*Q*T+Q*R*R+R*R*R+R*T+S*S

private theorem inverse_lowP45 (v a b c d e P Q R S T : F)
    (a1 : a=P) (a2 : b=P^2+Q) (a3 : c=P^3+R)
    (a4 : d=P^4+P^2*Q+Q^2+S)
    (a5 : e+d*P+c*Q+b*R+a*S+T=0) :
    dirP45 v a b c d e=invP45 v P Q R S T := by
  subst a b c d
  have a5' : e=P^5+P*Q^2+P^2*R+T := by
    linear_combination a5-CharTwo.two_eq_zero (R:=F)*(P^5+P*Q^2+P^2*R+T+P^3*Q+P*S+Q*R)
  subst e
  unfold dirP45 invP45
  linear_combination CharTwo.two_eq_zero (R:=F)*(v*P^3+v*P^5+4*P^8+4*P^9+4*P^7*Q+5*P^6*Q+5*P^6*R+5*P^5*Q^2+4*P^5*R+2*P^5*S+6*P^4*Q^2+2*P^4*Q*R+2*P^4*S+P^4*T+3*P^3*Q^3+2*P^3*Q*R+P^3*Q*S+2*P^3*R^2+P^3*T+3*P^2*Q^3+P^2*Q^2*R+2*P^2*Q*S+P^2*Q*T+P^2*R^2+P*Q^4+P*Q^2*R+P*Q^2*S+Q^4+Q^2*S)

theorem inverseP45 (s y : Coeff F) (u A : F) (d : Hasse F)
    (du : d.d1 u≠0) (inv : g s u*g y u=1) (hu : u≠0) (hs : g s u≠0) (hy : g y u≠0) :
    jetP45 s u A =
      A^15/u^9 * invP45 (u/g s u) (u*g1 y u/g y u) (u^2*g2 y u/g y u)
        (u^3*g3 y u/g y u) (u^4*q4 y u/g y u) (u^5*q5 y u/g y u) := by
  obtain ⟨a,b,c,e⟩ := inv_normal s y u d du inv hs hy
  obtain ⟨p,_⟩ := inverse_high45 s y u d du inv hu
  rw [directP45 _ _ _ hu hs]
  congr 1
  apply inverse_lowP45
  · rw [mul_div_assoc,a,mul_div_assoc]
  · rw [mul_div_assoc,b]
    ring
  · rw [mul_div_assoc,c]
    ring
  · rw [q4_eq _ _ hu,q4_eq _ _ hu, mul_div_assoc,add_div,div_right_comm (g s u),div_self hs,e]
    field_simp
    ring
  · field_simp
    linear_combination u^5*p

end
end ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
end UnitOfJVPInverse45

-- Source unit JVPFeeInv45.lean
section UnitOfJVPFeeInv45
namespace ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
noncomputable section
variable {F : Type*} [Field F] [CharP F 2]

variable (p : Place F)
def FeeInvP45 (a z v c1 c2 c3 c4 c5 k : ℤ) : Prop :=
  k-(15*a-9*z) ≤ v + v ∧
  k-(15*a-9*z) ≤ v + v + (1*z+c1-1*a) ∧
  k-(15*a-9*z) ≤ v + (1*z+c1-1*a) + (1*z+c1-1*a) + (1*z+c1-1*a) + (2*z+c2-3*a) ∧
  k-(15*a-9*z) ≤ v + (1*z+c1-1*a) + (1*z+c1-1*a) + (3*z+c3-4*a) ∧
  k-(15*a-9*z) ≤ v + (1*z+c1-1*a) + (2*z+c2-3*a) ∧
  k-(15*a-9*z) ≤ v + (3*z+c3-4*a) ∧
  k-(15*a-9*z) ≤ (1*z+c1-1*a) + (1*z+c1-1*a) + (1*z+c1-1*a) + (1*z+c1-1*a) + (4*z+c4-7*a) ∧
  k-(15*a-9*z) ≤ (1*z+c1-1*a) + (1*z+c1-1*a) + (1*z+c1-1*a) + (1*z+c1-1*a) + (5*z+c5-8*a) ∧
  k-(15*a-9*z) ≤ (1*z+c1-1*a) + (1*z+c1-1*a) + (1*z+c1-1*a) + (2*z+c2-3*a) + (4*z+c4-7*a) ∧
  k-(15*a-9*z) ≤ (1*z+c1-1*a) + (1*z+c1-1*a) + (1*z+c1-1*a) + (3*z+c3-4*a) + (3*z+c3-4*a) ∧
  k-(15*a-9*z) ≤ (1*z+c1-1*a) + (1*z+c1-1*a) + (2*z+c2-3*a) + (2*z+c2-3*a) + (2*z+c2-3*a) ∧
  k-(15*a-9*z) ≤ (1*z+c1-1*a) + (1*z+c1-1*a) + (2*z+c2-3*a) + (2*z+c2-3*a) + (3*z+c3-4*a) ∧
  k-(15*a-9*z) ≤ (1*z+c1-1*a) + (1*z+c1-1*a) + (2*z+c2-3*a) + (4*z+c4-7*a) ∧
  k-(15*a-9*z) ≤ (1*z+c1-1*a) + (1*z+c1-1*a) + (2*z+c2-3*a) + (5*z+c5-8*a) ∧
  k-(15*a-9*z) ≤ (1*z+c1-1*a) + (1*z+c1-1*a) + (3*z+c3-4*a) + (3*z+c3-4*a) ∧
  k-(15*a-9*z) ≤ (1*z+c1-1*a) + (1*z+c1-1*a) + (3*z+c3-4*a) + (4*z+c4-7*a) ∧
  k-(15*a-9*z) ≤ (1*z+c1-1*a) + (2*z+c2-3*a) + (5*z+c5-8*a) ∧
  k-(15*a-9*z) ≤ (1*z+c1-1*a) + (3*z+c3-4*a) + (4*z+c4-7*a) ∧
  k-(15*a-9*z) ≤ (1*z+c1-1*a) + (3*z+c3-4*a) + (5*z+c5-8*a) ∧
  k-(15*a-9*z) ≤ (1*z+c1-1*a) + (4*z+c4-7*a) + (4*z+c4-7*a) ∧
  k-(15*a-9*z) ≤ (2*z+c2-3*a) + (2*z+c2-3*a) + (4*z+c4-7*a) ∧
  k-(15*a-9*z) ≤ (2*z+c2-3*a) + (2*z+c2-3*a) + (5*z+c5-8*a) ∧
  k-(15*a-9*z) ≤ (2*z+c2-3*a) + (3*z+c3-4*a) + (3*z+c3-4*a) ∧
  k-(15*a-9*z) ≤ (3*z+c3-4*a) + (3*z+c3-4*a) + (3*z+c3-4*a) ∧
  k-(15*a-9*z) ≤ (3*z+c3-4*a) + (5*z+c5-8*a) ∧
  k-(15*a-9*z) ≤ (4*z+c4-7*a) + (4*z+c4-7*a)

omit [CharP F 2] in
theorem lowerInvP45 {A u y y1 y2 y3 y4 y5 f : F} (ha : A≠0) (hu : u≠0)
    {v c1 c2 c3 c4 c5 k : ℤ} (l0 : p.lb f v)
    (h1 : p.lb (A*y1/y) c1) (h2 : p.lb (A^3*y2/y) c2) (h3 : p.lb (A^4*y3/y) c3)
    (h4 : p.lb (A^7*y4/y) c4) (h5 : p.lb (A^8*y5/y) c5)
    (pay : FeeInvP45 (p.ord A) (p.ord u) v c1 c2 c3 c4 c5 k) :
    p.lb (A^15/u^9 * invP45 f (u*y1/y) (u^2*y2/y)
      (u^3*y3/y) (u^4*y4/y) (u^5*y5/y)) k := by
  have l1 := isolateP45 p ha hu 1 1 (y:=y1) (z:=y) (b:=c1) (by rw [pow_one]; exact h1)
  rw [pow_one] at l1
  have l2 := isolateP45 p ha hu 2 3 h2
  have l3 := isolateP45 p ha hu 3 4 h3
  have l4 := isolateP45 p ha hu 4 7 h4
  have l5 := isolateP45 p ha hu 5 8 h5
  obtain ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,f13,f14,f15,f16,f17,f18,f19,f20,f21,f22,f23,f24,f25⟩ := pay
  have b : p.lb (invP45 f (u*y1/y) (u^2*y2/y)
      (u^3*y3/y) (u^4*y4/y) (u^5*y5/y)) (k-(15*p.ord A-9*p.ord u)) := by
    exact (((((((((((((((((((((((((((l0.mul l0).weaken f0).add (((l0.mul l0).mul l1).weaken f1)).add (((((l0.mul l1).mul l1).mul l1).mul l2).weaken f2)).add ((((l0.mul l1).mul l1).mul l3).weaken f3)).add (((l0.mul l1).mul l2).weaken f4)).add ((l0.mul l3).weaken f5)).add (((((l1.mul l1).mul l1).mul l1).mul l4).weaken f6)).add (((((l1.mul l1).mul l1).mul l1).mul l5).weaken f7)).add (((((l1.mul l1).mul l1).mul l2).mul l4).weaken f8)).add (((((l1.mul l1).mul l1).mul l3).mul l3).weaken f9)).add (((((l1.mul l1).mul l2).mul l2).mul l2).weaken f10)).add (((((l1.mul l1).mul l2).mul l2).mul l3).weaken f11)).add ((((l1.mul l1).mul l2).mul l4).weaken f12)).add ((((l1.mul l1).mul l2).mul l5).weaken f13)).add ((((l1.mul l1).mul l3).mul l3).weaken f14)).add ((((l1.mul l1).mul l3).mul l4).weaken f15)).add (((l1.mul l2).mul l5).weaken f16)).add (((l1.mul l3).mul l4).weaken f17)).add (((l1.mul l3).mul l5).weaken f18)).add (((l1.mul l4).mul l4).weaken f19)).add (((l2.mul l2).mul l4).weaken f20)).add (((l2.mul l2).mul l5).weaken f21)).add (((l2.mul l3).mul l3).weaken f22)).add (((l3.mul l3).mul l3).weaken f23)).add ((l3.mul l5).weaken f24)).add ((l4.mul l4).weaken f25))
  have a := (p.power_lb ha 15).div (pow_ne_zero 9 hu)
  rw [p.pow hu] at a
  exact (a.mul b).weaken (by omega)

end
end ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
end UnitOfJVPFeeInv45

-- Source unit JVPShift45.lean
section UnitOfJVPShift45
namespace ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
noncomputable section
variable {F : Type*} [Field F] [CharP F 2]

def shiftP45 (v P Q R S T : F) : F :=
  v*v*v*Q*S+v*v*v*R*R+v*v*P*Q*S+v*v*P*R*R+v*v*Q*T+v*v*R*S+v*P*P*Q*S+v*P*P*R*R+v*Q*S+v*Q*T+v*R*R+v*R*S+v*R*T+v*S*S+P*P*P*Q*S+P*P*P*R*R+P*P*Q*T+P*P*R*S+P*Q*S+P*Q*T+P*R*R+P*R*S+P*R*T+P*S*S+Q*Q*S+Q*Q*T+Q*R*R+R*R*R

private theorem shift_lowP45 (v P Q R S T : F) :
    dirP45 (v+1) (P+v+1) Q R (S+v+1) (T+v+1) = shiftP45 v P Q R S T := by
  unfold dirP45 shiftP45
  linear_combination CharTwo.two_eq_zero (R:=F)*(2+5*v+4*v^2+v^3+v^4*Q+3*v^3*P*Q+5*v^3*Q+v^3*R+v^2*P+3*v^2*P^2*Q+11*v^2*P*Q+v^2*P*Q*S+2*v^2*P*R+v^2*P*R^2+10*v^2*Q+2*v^2*Q*S+4*v^2*R+2*v^2*R^2+v^2*S+2*v*P+v*P^3*Q+7*v*P^2*Q+v*P^2*Q*S+v*P^2*R+v*P^2*R^2+14*v*P*Q+4*v*P*Q*S+v*P*Q*T+5*v*P*R+4*v*P*R^2+v*P*R*S+v*P*S+9*v*Q+v*Q^2+2*v*Q*S+v*Q*T+6*v*R+2*v*R^2+v*R*S+3*v*S+P+P^3*Q+4*P^2*Q+2*P^2*Q*S+P^2*R+2*P^2*R^2+6*P*Q+2*P*Q*S+P*Q*T+3*P*R+2*P*R^2+P*R*S+P*S+3*Q+Q^2+Q*S+Q*T+3*R+R^2+R*S+R*T+2*S+S^2)

theorem shiftedP45 (s : Coeff F) (u A : F) (hu : u≠0) (hg : g s u≠0) :
    jetP45 s u A =
      A^15/u^9 * shiftP45 (u/g s u+1) (u*g1 (plusOne s) u/g s u) (u^2*g2 s u/g s u)
        (u^3*g3 s u/g s u) (u^4*y4 s u/g s u) (u^5*y5 s u/g s u) := by
  have B : (s.b+1)^8=s.b^8+1 := by simpa using add_pow_char_pow s.b (1:F) 2 3
  have h1 : g1 (plusOne s) u = g1 s u+1 := by
    unfold g1 c1 c3
    simp only [plusOne,B]
    ring
  have h4 : u^4*y4 s u = u^4*q4 s u+u := by
    rw [y4_eq _ _ hu,q4_eq _ _ hu,mul_add,mul_add,mul_div_cancel₀ _ (pow_ne_zero 4 hu),
      mul_div_cancel₀ _ (pow_ne_zero 4 hu)]
    ring
  have h5 : u^5*y5 s u = u^5*q5 s u+u := by
    rw [show u^5=u*u^4 by ring,mul_assoc,mul_assoc u (u^4),y5,q5,y5,
      mul_div_cancel₀ _ (pow_ne_zero 4 hu),mul_div_cancel₀ _ (pow_ne_zero 4 hu)]
    unfold g1 lower45 plusOne c1 c3
    simp only [add_assoc _ (1:F) 1,CharTwo.add_self_eq_zero,add_zero,B]
    ring
  rw [directP45 _ _ _ hu hg,← shift_lowP45,h1,h4,h5,mul_add,mul_one,add_div,add_div,add_div]
  simp only [add_assoc,CharTwo.add_self_eq_zero,add_zero]

end
end ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
end UnitOfJVPShift45

-- Source unit JVPFeeShift45.lean
section UnitOfJVPFeeShift45
namespace ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
noncomputable section
variable {F : Type*} [Field F] [CharP F 2]

variable (p : Place F)
def FeeShiftP45 (a z v c1 c2 c3 c4 c5 k : ℤ) : Prop :=
  k-(15*a-9*z) ≤ v + v + v + (2*z+c2-3*a) + (4*z+c4-7*a) ∧
  k-(15*a-9*z) ≤ v + v + v + (3*z+c3-4*a) + (3*z+c3-4*a) ∧
  k-(15*a-9*z) ≤ v + v + (1*z+c1-1*a) + (2*z+c2-3*a) + (4*z+c4-7*a) ∧
  k-(15*a-9*z) ≤ v + v + (1*z+c1-1*a) + (3*z+c3-4*a) + (3*z+c3-4*a) ∧
  k-(15*a-9*z) ≤ v + v + (2*z+c2-3*a) + (5*z+c5-8*a) ∧
  k-(15*a-9*z) ≤ v + v + (3*z+c3-4*a) + (4*z+c4-7*a) ∧
  k-(15*a-9*z) ≤ v + (1*z+c1-1*a) + (1*z+c1-1*a) + (2*z+c2-3*a) + (4*z+c4-7*a) ∧
  k-(15*a-9*z) ≤ v + (1*z+c1-1*a) + (1*z+c1-1*a) + (3*z+c3-4*a) + (3*z+c3-4*a) ∧
  k-(15*a-9*z) ≤ v + (2*z+c2-3*a) + (4*z+c4-7*a) ∧
  k-(15*a-9*z) ≤ v + (2*z+c2-3*a) + (5*z+c5-8*a) ∧
  k-(15*a-9*z) ≤ v + (3*z+c3-4*a) + (3*z+c3-4*a) ∧
  k-(15*a-9*z) ≤ v + (3*z+c3-4*a) + (4*z+c4-7*a) ∧
  k-(15*a-9*z) ≤ v + (3*z+c3-4*a) + (5*z+c5-8*a) ∧
  k-(15*a-9*z) ≤ v + (4*z+c4-7*a) + (4*z+c4-7*a) ∧
  k-(15*a-9*z) ≤ (1*z+c1-1*a) + (1*z+c1-1*a) + (1*z+c1-1*a) + (2*z+c2-3*a) + (4*z+c4-7*a) ∧
  k-(15*a-9*z) ≤ (1*z+c1-1*a) + (1*z+c1-1*a) + (1*z+c1-1*a) + (3*z+c3-4*a) + (3*z+c3-4*a) ∧
  k-(15*a-9*z) ≤ (1*z+c1-1*a) + (1*z+c1-1*a) + (2*z+c2-3*a) + (5*z+c5-8*a) ∧
  k-(15*a-9*z) ≤ (1*z+c1-1*a) + (1*z+c1-1*a) + (3*z+c3-4*a) + (4*z+c4-7*a) ∧
  k-(15*a-9*z) ≤ (1*z+c1-1*a) + (2*z+c2-3*a) + (4*z+c4-7*a) ∧
  k-(15*a-9*z) ≤ (1*z+c1-1*a) + (2*z+c2-3*a) + (5*z+c5-8*a) ∧
  k-(15*a-9*z) ≤ (1*z+c1-1*a) + (3*z+c3-4*a) + (3*z+c3-4*a) ∧
  k-(15*a-9*z) ≤ (1*z+c1-1*a) + (3*z+c3-4*a) + (4*z+c4-7*a) ∧
  k-(15*a-9*z) ≤ (1*z+c1-1*a) + (3*z+c3-4*a) + (5*z+c5-8*a) ∧
  k-(15*a-9*z) ≤ (1*z+c1-1*a) + (4*z+c4-7*a) + (4*z+c4-7*a) ∧
  k-(15*a-9*z) ≤ (2*z+c2-3*a) + (2*z+c2-3*a) + (4*z+c4-7*a) ∧
  k-(15*a-9*z) ≤ (2*z+c2-3*a) + (2*z+c2-3*a) + (5*z+c5-8*a) ∧
  k-(15*a-9*z) ≤ (2*z+c2-3*a) + (3*z+c3-4*a) + (3*z+c3-4*a) ∧
  k-(15*a-9*z) ≤ (3*z+c3-4*a) + (3*z+c3-4*a) + (3*z+c3-4*a)

omit [CharP F 2] in
theorem lowerShiftP45 {A u y y1 y2 y3 y4 y5 f : F} (ha : A≠0) (hu : u≠0)
    {v c1 c2 c3 c4 c5 k : ℤ} (l0 : p.lb f v)
    (h1 : p.lb (A*y1/y) c1) (h2 : p.lb (A^3*y2/y) c2) (h3 : p.lb (A^4*y3/y) c3)
    (h4 : p.lb (A^7*y4/y) c4) (h5 : p.lb (A^8*y5/y) c5)
    (pay : FeeShiftP45 (p.ord A) (p.ord u) v c1 c2 c3 c4 c5 k) :
    p.lb (A^15/u^9 * shiftP45 f (u*y1/y) (u^2*y2/y)
      (u^3*y3/y) (u^4*y4/y) (u^5*y5/y)) k := by
  have l1 := isolateP45 p ha hu 1 1 (y:=y1) (z:=y) (b:=c1) (by rw [pow_one]; exact h1)
  rw [pow_one] at l1
  have l2 := isolateP45 p ha hu 2 3 h2
  have l3 := isolateP45 p ha hu 3 4 h3
  have l4 := isolateP45 p ha hu 4 7 h4
  have l5 := isolateP45 p ha hu 5 8 h5
  obtain ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,f13,f14,f15,f16,f17,f18,f19,f20,f21,f22,f23,f24,f25,f26,f27⟩ := pay
  have b : p.lb (shiftP45 f (u*y1/y) (u^2*y2/y)
      (u^3*y3/y) (u^4*y4/y) (u^5*y5/y)) (k-(15*p.ord A-9*p.ord u)) := by
    exact ((((((((((((((((((((((((((((((((l0.mul l0).mul l0).mul l2).mul l4).weaken f0).add (((((l0.mul l0).mul l0).mul l3).mul l3).weaken f1)).add (((((l0.mul l0).mul l1).mul l2).mul l4).weaken f2)).add (((((l0.mul l0).mul l1).mul l3).mul l3).weaken f3)).add ((((l0.mul l0).mul l2).mul l5).weaken f4)).add ((((l0.mul l0).mul l3).mul l4).weaken f5)).add (((((l0.mul l1).mul l1).mul l2).mul l4).weaken f6)).add (((((l0.mul l1).mul l1).mul l3).mul l3).weaken f7)).add (((l0.mul l2).mul l4).weaken f8)).add (((l0.mul l2).mul l5).weaken f9)).add (((l0.mul l3).mul l3).weaken f10)).add (((l0.mul l3).mul l4).weaken f11)).add (((l0.mul l3).mul l5).weaken f12)).add (((l0.mul l4).mul l4).weaken f13)).add (((((l1.mul l1).mul l1).mul l2).mul l4).weaken f14)).add (((((l1.mul l1).mul l1).mul l3).mul l3).weaken f15)).add ((((l1.mul l1).mul l2).mul l5).weaken f16)).add ((((l1.mul l1).mul l3).mul l4).weaken f17)).add (((l1.mul l2).mul l4).weaken f18)).add (((l1.mul l2).mul l5).weaken f19)).add (((l1.mul l3).mul l3).weaken f20)).add (((l1.mul l3).mul l4).weaken f21)).add (((l1.mul l3).mul l5).weaken f22)).add (((l1.mul l4).mul l4).weaken f23)).add (((l2.mul l2).mul l4).weaken f24)).add (((l2.mul l2).mul l5).weaken f25)).add (((l2.mul l3).mul l3).weaken f26)).add (((l3.mul l3).mul l3).weaken f27))
  have a := (p.power_lb ha 15).div (pow_ne_zero 9 hu)
  rw [p.pow hu] at a
  exact (a.mul b).weaken (by omega)

end
end ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
end UnitOfJVPFeeShift45

-- Source unit JVPOrd45.lean
section UnitOfJVPOrd45
namespace ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
noncomputable section
variable {F : Type*} [Field F] [CharP F 2]

section Fees
variable {a z l P b ν m : ℤ}

private theorem regFeeP45 (ha : 0≤a) (hb : b≤0) :
    FeeDirP45 a 0 b b b b b b (5*b) := by
  unfold FeeDirP45
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩ <;> omega
private theorem invFeeP45 (ha : 0≤a) (hb : 0≤b) :
    FeeInvP45 a 0 b (-b) (-b) (-b) (-b) (-b) (-5*b) := by
  unfold FeeInvP45
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩ <;> omega
theorem poleFeeP45 (ha : 0≤a) (hz : z≤0) :
    FeeDirP45 a z b 0 0 0 0 0 (2*min 0 b) := by
  unfold FeeDirP45
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩ <;> omega
theorem globalFeeP45 (ha : -P≤a) (hz : z≤0) :
    FeeDirP45 a z b (-P) (-3*P) (-4*P) (-7*P) (-8*P) (-15*P+2*min 0 (b-4*z)) := by
  unfold FeeDirP45
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩ <;> omega
theorem multiFeeP45 (hm : 2≤m) (ha : m-1≤a) (hz : z≤m) :
    FeeDirP45 a z b (-1) (-1) (-2) (-1) (-2) (2*min 0 b-3) := by
  unfold FeeDirP45
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩ <;> omega
theorem nearFeeP45 (hm : 2≤m) (ha : m-1≤a) (hz : z≤m) (hn : 0≤ν) :
    FeeShiftP45 a z ν (ν-1) (ν-1) (ν-2) (ν-1) (ν-2) (3*ν-3) := by
  unfold FeeShiftP45
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩ <;> omega
end Fees

variable (s : Coeff F) (u : F) (d : Hasse F) (J e : F) (p : Place F)

private theorem regP45 {t : F} (hc : Coordinate d t) (ht : t≠0) (htv : p.ord t=1)
    (hu : e*u=J) (un : u≠0) (hg : g s u≠0) (us : p.ord u=0)
    (a : p.lb (e*d.d1 J+J*d.d1 e) 0) (b : p.lb (num2 d J e) 0)
    (c : p.lb (num3 d J e) 0) (r : p.lb (num4 d J e) 0) (den : p.lb e 0)
    {k : ℤ} (go : p.ord (g s u)= -k) (nonpos : k≤0) :
    let A := e*d.d1 J+J*d.d1 e
    p.lb (t1 s u A) k ∧ p.lb (t2 s u A) k ∧ p.lb (t3 s u A) k ∧
    p.lb (A^7*q4 s u/g s u) k ∧ p.lb (A^8*q5 s u/g s u) k := by
  let A := e*d.d1 J+J*d.d1 e
  have v4 := p.pow un 4
  have a7 := (a.power 7 (by decide)).weaken (m:=0) (by decide)
  have gv : p.lb (g s u) 0 := Or.inr (by omega)
  obtain ⟨r1,r2,r3,r4⟩ := p.regular_jets d hc ht htv _ gv
  obtain ⟨l1,l2,l3,l4⟩ := jet_lowers s u d J e p hu hg a b c r den r1 r2 r3 r4
    (j₁:=k) (j₂:=k) (j₃:=k) (j₄:=k) (by omega)
  have t4v : p.lb (A^7*g4 s u) 0 :=
    undo45 p hg go (l4.weaken (by omega))
  have Z : p.lb (A^7*q4 s u) 0 := by
    rw [q4_eq _ _ un,mul_add]
    exact t4v.add ((a7.mul (gv.div (pow_ne_zero 4 un))).weaken (by omega))
  obtain ⟨Y5,_⟩ := tail45_regular p (plusOne s) u d J e hc ht htv hu un a b den Z
  exact ⟨l1,l2,l3,(Z.div hg).weaken (by omega),(Y5.div hg).weaken (by omega)⟩

theorem ordinaryP45 {t : F} (hc : Coordinate d t) (ht : t≠0) (htv : p.ord t=1)
    (hu : e*u=J) (un : u≠0) (du : d.d1 u≠0) (hg : g s u≠0)
    (ns : ∀ z : F, z^2≠u) (us : p.ord u=0)
    (a : p.lb (e*d.d1 J+J*d.d1 e) 0) (b : p.lb (num2 d J e) 0)
    (c : p.lb (num3 d J e) 0) (r : p.lb (num4 d J e) 0) (den : p.lb e 0)
    {k : ℤ} (go : p.ord (g s u)= -k) :
    p.lb (jetP45 s u (e*d.d1 J+J*d.d1 e)) (-5*|k|) := by
  let A := e*d.d1 J+J*d.d1 e
  by_cases az : A=0
  · left; simp only [jetP45,show e*d.d1 J+J*d.d1 e=0 from az,zero_pow (by decide : 15≠0),zero_mul,zero_div]
  have aa : 0≤p.ord A := a.resolve_left az
  have fv : p.lb (u/g s u) k := Or.inr (by rw [p.div un hg,us,go]; omega)
  by_cases h : k≤0
  · obtain ⟨l1,l2,l3,l4,l5⟩ := regP45 s u d J e p hc ht htv hu un hg us a b c r den go h
    rw [directP45 _ _ _ un hg,abs_of_nonpos h,show (-5:ℤ)* -k=5*k by ring]
    exact lowerDirP45 p az un fv l1 l2 l3 l4 l5 (by rw [us];exact regFeeP45 aa h)
  obtain ⟨y,iy⟩ := eighth_coordinates (move_coordinate hc.split ns) (g s u)⁻¹
  have yn : g y u≠0 := by rw [←iy]; exact inv_ne_zero hg
  have inv : g s u*g y u=1 := by rw [←iy,mul_inv_cancel₀ hg]
  have yo : p.ord (g y u)= -(-k) := by
    have := p.mul hg yn
    rw [inv,one_zero] at this
    omega
  obtain ⟨l1,l2,l3,l4,l5⟩ := regP45 y u d J e p hc ht htv hu un yn us a b c r den yo (by omega)
  rw [inverseP45 _ _ _ _ d du inv un hg yn,abs_of_nonneg (by omega : 0≤k)]
  exact lowerInvP45 p az un fv l1 l2 l3 l4 l5 (by rw [us];exact invFeeP45 aa (by omega))

end
end ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
end UnitOfJVPOrd45

-- Source unit JVPGlobal45.lean
section UnitOfJVPGlobal45
namespace ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
noncomputable section
variable {F : Type*} [Field F] [CharP F 2]

variable (s : Coeff F) (u : F) (d : Hasse F) (J e : F) (p : Place F)

private theorem qtailP45 {t : F} (hc : Coordinate d t) (ht : t≠0)
    (htv : p.ord t=1 ∨ p.ord t= -1) (hu : e*u=J) (un : u≠0)
    (hg : g s u≠0) {a k r x : ℤ}
    (ha : p.lb (e*d.d1 J+J*d.d1 e) a) (den : p.lb e k)
    (z : p.lb (t4 s u (e*d.d1 J+J*d.d1 e)) r)
    (cap : r≤7*a-4*p.ord u ∧ x≤2*k+r-p.ord t) :
    let A := e*d.d1 J+J*d.d1 e
    p.lb (A^7*q4 s u/g s u) r ∧ p.lb (A^8*q5 s u/g s u) x := by
  let A := e*d.d1 J+J*d.d1 e
  have gv : p.lb (g s u) (p.ord (g s u)) := Or.inr (le_refl _)
  have zg := z.mul gv
  unfold t4 at zg
  rw [div_mul_cancel₀ _ hg] at zg
  have h4 : p.lb (A^7*q4 s u) (r+p.ord (g s u)) := by
    rw [q4_eq _ _ un,mul_add]
    have := p.pow un 4
    exact zg.add (((ha.power 7 (by decide)).mul (gv.div (pow_ne_zero 4 un))).weaken (by omega))
  obtain ⟨r1,_,_,_⟩ := p.jet_bounds d hc ht htv _ _ h4
  have h5 : A^8*q5 s u=e^2*d.d1 (A^7*q4 s u) := (clear45 (plusOne s) u d J e un hu hc).1
  refine ⟨(h4.div hg).weaken (by omega),?_⟩
  change p.lb (A^8*q5 s u/g s u) x
  rw [h5]
  exact (((den.power 2 (by decide)).mul r1).div hg).weaken (by omega)

theorem poleP45 {t : F} (hc : Coordinate d t) (ht : t≠0) (htv : p.ord t=1)
    (hu : e*u=J) (un : u≠0) (hg : g s u≠0)
    {z : ℤ} (hz : 1≤z) (eo : p.ord e=z) (uo : p.ord u= -z)
    (a : p.lb (e*d.d1 J+J*d.d1 e) 0)
    (b : p.lb (num2 d J e) 0) (c : p.lb (num3 d J e) 0) (r : p.lb (num4 d J e) 0) :
    let A := e*d.d1 J+J*d.d1 e
    p.lb (jetP45 s u A) (2*min 0 (p.ord (u/g s u))) := by
  let A := e*d.d1 J+J*d.d1 e
  by_cases az : A=0
  · left; simp only [jetP45,show e*d.d1 J+J*d.d1 e=0 from az,zero_pow (by decide : 15≠0),zero_mul,zero_div]
  have aa : 0≤p.ord A := a.resolve_left az
  have den : p.lb e z := Or.inr eo.ge
  have gv : p.lb (g s u) (p.ord (g s u)) := Or.inr (le_refl _)
  obtain ⟨a1,a2,a3,a4⟩ := p.jet_bounds d hc ht (Or.inl htv) _ _ gv
  obtain ⟨l1,l2,l3,l4⟩ := jet_lowers s u d J e p hu hg a b c r den a1 a2 a3 a4
    (j₁:=0) (j₂:=0) (j₃:=0) (j₄:=0) (by omega)
  obtain ⟨q4,q5⟩ := qtailP45 s u d J e p hc ht (Or.inl htv) hu un hg a den l4 (x:=0) (by omega)
  have fv : p.lb (u/g s u) (p.ord (u/g s u)) := Or.inr (le_refl _)
  dsimp only
  rw [directP45 _ _ _ un hg]
  exact lowerDirP45 p az un fv l1 l2 l3 q4 q5 (poleFeeP45 aa (by omega))

theorem globalP45 {t : F} (hc : Coordinate d t) (ht : t≠0) (htv : p.ord t= -1)
    (hu : e*u=J) (un : u≠0) (hg : g s u≠0) (u0 : p.ord u ≤ 0) {P z : ℤ}
    (hz : 2*z≤P) (_z0 : 0≤z) (den : p.lb e (-z))
    (a : p.lb (e*d.d1 J+J*d.d1 e) (-P)) (b : p.lb (e*d.d2 J+J*d.d2 e) (-P))
    (c : p.lb (e*d.d3 J+J*d.d3 e) (-P)) (r : p.lb (e*d.d4 J+J*d.d4 e) (-P)) :
    let A := e*d.d1 J+J*d.d1 e
    p.lb (jetP45 s u A) (-15*P+2*min 0 (p.ord (u/g s u)-4*p.ord u)) := by
  let A := e*d.d1 J+J*d.d1 e
  by_cases az : A=0
  · left; simp only [jetP45,show e*d.d1 J+J*d.d1 e=0 from az,zero_pow (by decide : 15≠0),zero_mul,zero_div]
  have aa : -P≤p.ord A := a.resolve_left az
  obtain ⟨e1,e2,e3,_⟩ := p.jet_bounds d hc ht (Or.inr htv) e (-z) den
  obtain ⟨B,C,D⟩ := p.coeff_lb d den (e1.weaken (by omega)) (e2.weaken (by omega))
    (e3.weaken (by omega)) a b c r
  have g0 : p.lb (g s u) (p.ord (g s u)) := Or.inr (le_refl _)
  obtain ⟨g1',g2',g3',g4'⟩ := p.jet_bounds d hc ht (Or.inr htv) _ _ g0
  obtain ⟨l1,l2,l3,l4⟩ := jet_lowers s u d J e p hu hg a B C D den g1' g2' g3' g4'
    (j₁:= -P) (j₂:= -3*P) (j₃:= -4*P) (j₄:= -7*P) (by omega)
  obtain ⟨q4,q5⟩ := qtailP45 s u d J e p hc ht (Or.inr htv) hu un hg a den l4 (x:= -8*P) (by omega)
  have fv : p.lb (u/g s u) (p.ord (u/g s u)) := Or.inr (le_refl _)
  dsimp only
  rw [directP45 _ _ _ un hg]
  exact lowerDirP45 p az un fv l1 l2 l3 q4 q5 (globalFeeP45 aa u0)

theorem multipleOrdP45 {t : F} (hc : Coordinate d t) (ht : t≠0) (htv : p.ord t=1)
    (hu : e*u=J) (un : u≠0) (hg : g s u≠0)
    {m z : ℤ} (hm : 2≤m) (hz : 0≤z) (eo : p.ord e=z) (uo : p.ord u=m-z)
    (am : m-1≤p.ord (e*d.d1 J+J*d.d1 e))
    (b : p.lb (num2 d J e) 0) (c : p.lb (num3 d J e) 0) (r : p.lb (num4 d J e) 0) :
    let A := e*d.d1 J+J*d.d1 e
    p.lb (jetP45 s u A) (2*min 0 (p.ord (u/g s u))-3) := by
  let A := e*d.d1 J+J*d.d1 e
  by_cases az : A=0
  · left; simp only [jetP45,show e*d.d1 J+J*d.d1 e=0 from az,zero_pow (by decide : 15≠0),zero_mul,zero_div]
  have a : p.lb A (m-1) := Or.inr am
  have den : p.lb e z := Or.inr eo.ge
  have gv : p.lb (g s u) (p.ord (g s u)) := Or.inr (le_refl _)
  obtain ⟨a1,a2,a3,a4⟩ := p.jet_bounds d hc ht (Or.inl htv) _ _ gv
  obtain ⟨l1,l2,l3,l4⟩ := jet_lowers s u d J e p hu hg a b c r den a1 a2 a3 a4
    (j₁:= -1) (j₂:= -1) (j₃:= -2) (j₄:= -1) (by omega)
  obtain ⟨q4,q5⟩ := qtailP45 s u d J e p hc ht (Or.inl htv) hu un hg a den l4 (x:= -2) (by omega)
  have fv : p.lb (u/g s u) (p.ord (u/g s u)) := Or.inr (le_refl _)
  dsimp only
  rw [directP45 _ _ _ un hg]
  exact lowerDirP45 p az un fv l1 l2 l3 q4 q5 (multiFeeP45 hm am (by omega))

end
end ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
end UnitOfJVPGlobal45

-- Source unit JVPMultiple45.lean
section UnitOfJVPMultiple45
namespace ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
noncomputable section
variable {F : Type*} [Field F] [CharP F 2]

variable (s : Coeff F) (u : F) (d : Hasse F) (J e : F) (p : Place F)

theorem multipleP45 {t : F} (hc : Coordinate d t) (ht : t≠0) (htv : p.ord t=1)
    (hu : e*u=J) (un : u≠0) (hg : g s u≠0)
    {f : F} (hf : u/g s u=f) (hp : f+1≠0)
    {m z : ℤ} (hm : 2≤m) (hz : 0≤z) (eo : p.ord e=z) (uo : p.ord u=m-z)
    (am : m-1≤p.ord (e*d.d1 J+J*d.d1 e))
    (b : p.lb (num2 d J e) 0) (c : p.lb (num3 d J e) 0) (r : p.lb (num4 d J e) 0) :
    let A := e*d.d1 J+J*d.d1 e
    p.lb (jetP45 s u A) (3*p.ord (f+1)-3) := by
  let A := e*d.d1 J+J*d.d1 e
  by_cases az : A=0
  · left; simp only [jetP45,show e*d.d1 J+J*d.d1 e=0 from az,zero_pow (by decide : 15≠0),zero_mul,zero_div]
  by_cases hv : p.ord f<0
  · have fn : f≠0 := by rw [←hf]; exact div_ne_zero un hg
    have hh := (p.lt fn (one_ne_zero : (1:F)≠0) (by rw [one_zero]; exact hv)).2
    have q := multipleOrdP45 s u d J e p hc ht htv hu un hg hm hz eo uo am b c r
    rw [hf] at q
    exact q.weaken (by omega)
  have vn : 0≤p.ord (f+1) :=
    (Place.lb.add (Or.inr (by omega) : p.lb f 0) (Or.inr (one_zero p).ge)).resolve_left hp
  let w := plusOne s
  have ratio : g w u/g s u=f+1 := by rw [shift_g,add_div,div_self hg,hf,add_comm]
  have hw : g w u ≠ 0 := by
    intro hn
    rw [hn,zero_div] at ratio
    exact hp ratio.symm
  have ac : p.lb A (m-1) := Or.inr am
  have den : p.lb e z := Or.inr eo.ge
  have gv : p.lb (g w u) (p.ord (g w u)) := Or.inr (le_refl _)
  obtain ⟨a1,a2,a3,a4⟩ := p.jet_bounds d hc ht (Or.inl htv) _ _ gv
  obtain ⟨q1,q2,q3,q4⟩ := jet_lowers w u d J e p hu hw ac b c r den a1 a2 a3 a4
    (j₁:= -1) (j₂:= -1) (j₃:= -2) (j₄:= -1) (by omega)
  have hratio : p.lb (g w u/g s u) (p.ord (f+1)) := Or.inr (by rw [ratio])
  have t1s : p.lb (A*g1 w u/g s u) (p.ord (f+1)-1) := by
    have eq : A*g1 w u/g s u = t1 w u A*(g w u/g s u) := by
      unfold t1
      rw [←mul_div_assoc,div_mul_cancel₀ _ hw]
    rw [eq]
    exact (q1.mul hratio).weaken (by omega)
  have t2s : p.lb (t2 s u A) (p.ord (f+1)-1) := by
    have eq : t2 s u A = t2 w u A*(g w u/g s u) := by
      unfold t2
      rw [←mul_div_assoc,div_mul_cancel₀ _ hw]
      rfl
    rw [eq]
    exact (q2.mul hratio).weaken (by omega)
  have t3s : p.lb (t3 s u A) (p.ord (f+1)-2) := by
    have eq : t3 s u A = t3 w u A*(g w u/g s u) := by
      unfold t3
      rw [←mul_div_assoc,div_mul_cancel₀ _ hw]
      rfl
    rw [eq]
    exact (q3.mul hratio).weaken (by omega)
  have z4 : p.lb (A^7*y4 s u/g s u) (p.ord (f+1)-1) := by
    rw [fourth45 _ _ _ un hg,hf,add_comm (1:F)]
    have eq : t4 s u A = t4 w u A*(g w u/g s u) := by
      unfold t4
      rw [←mul_div_assoc,div_mul_cancel₀ _ hw]
      rfl
    have ro := congrArg p.ord ratio
    rw [eq,←ratio]
    exact ((q4.mul hratio).weaken (by omega)).add
      ((((ac.power 3 (by decide)).mul ((ac.div un).power 4 (by decide))).mul hratio).weaken (by omega))
  obtain ⟨y5,_⟩ := tail45 s u d J e p hc ht (Or.inl htv) hu un hg ac b den z4
    (x:=p.ord (f+1)-2) (y:=p.ord (f+1)-2) (by omega)
  have fv : p.lb (u/g s u+1) (p.ord (f+1)) := Or.inr (by rw [hf])
  dsimp only
  rw [shiftedP45 _ _ _ un hg]
  exact lowerShiftP45 p az un fv t1s t2s t3s z4 y5 (nearFeeP45 hm am (by omega) vn)

end
end ProximityPrize.SubmissionBinaryLower.FifthJet.Trial
end UnitOfJVPMultiple45

-- Source unit JVPAdapter45.lean
section UnitOfJVPAdapter45
namespace ProximityPrize.SubmissionBinaryLower.FifthJet
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
open Polynomial B6407NativePlace
noncomputable section

namespace Native
open Trial
variable {F : Type*} [Field F] [CharP F 2]
local notation "E" => FractionRing F[X]
local notation "φ" => algebraMap F[X] E
variable {d : Hasse (FractionRing F[X])}
variable (N : Native (F:=F) d)
include N

theorem global_jetP45 (p : Place E)
    (src : ∀ v : E, ∃ a b : E, v=a^2+φ X*b^2)
    (infty : ∀ a : F[X], p.ord (φ a) = -(a.natDegree:ℤ))
    (s : Coeff E) (J e : F[X]) (hJ : φ J ≠ 0) (he : φ e ≠ 0)
    (hg : g s (φ J / φ e) ≠ 0) (P : ℤ)
    (hz : 2*(e.natDegree:ℤ) ≤ P) (deg : e.natDegree ≤ J.natDegree)
    (cap : ∀ i : ℕ, ((e*hasseDeriv i J + J*hasseDeriv i e).natDegree:ℤ) ≤ P) :
    let A := φ ((J*e).derivative)
    let u := φ J / φ e
    p.lb (jetP45 s u A) (-15*P+2*min 0 (p.ord (u/g s u)-4*p.ord u)) := by
  have xn : φ (X : F[X]) ≠ 0 :=
    (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr X_ne_zero
  have xt : p.ord (φ X) = -1 := by rw [infty,natDegree_X]; norm_num
  have q (i : ℕ) : p.lb (φ e*φ (hasseDeriv i J)+φ J*φ (hasseDeriv i e)) (-P) := by
    right
    rw [← map_mul,← map_mul,← map_add,infty]
    exact neg_le_neg (cap i)
  dsimp only
  rw [← N.Wronskian J e]
  have uo : p.ord (φ J / φ e) ≤0 := by rw [p.div hJ he,infty,infty]; omega
  apply globalP45 s (φ J / φ e) d (φ J) (φ e) p (N.x_coordinate src) xn xt
    (mul_div_cancel₀ _ he) (div_ne_zero hJ he) hg uo hz (by omega)
  · exact Or.inr (infty e).ge
  · rw [N.map1,N.map1]
    exact q 1
  · rw [N.map2,N.map2]
    exact q 2
  · rw [N.map3,N.map3]
    exact q 3
  · rw [N.map4,N.map4]
    exact q 4


theorem finite_jetP45 (p : Place E)
    (src : ∀ v : E, ∃ a b : E, v=a^2+φ X*b^2)
    (x : F) (place : ∀ a : F[X], p.ord (φ a) = (a.rootMultiplicity x : ℤ))
    (s : Coeff E) (J e : F[X]) (hJ : φ J ≠ 0) (he : φ e ≠ 0)
    (ha : φ ((J*e).derivative) ≠ 0)
    (du : d.d1 (φ J / φ e)≠0) (ns : ∀ z : E, z^2≠φ J / φ e)
    (hg : g s (φ J / φ e) ≠ 0) (cop : p.ord (φ J)=1 → p.ord (φ e)=0)
    (f : E) (fn : f≠0) (fp : f+1≠0) (hf : g s (φ J / φ e)=φ J / φ e/f) :
    let A := φ ((J*e).derivative)
    let u := φ J / φ e
    let m := p.ord (φ J)
    tri45 s u = 0 → jetP45 s u A ≠ 0 → TableP45 m (p.ord (φ e)) (p.ord f) (p.ord (f+1)) (p.ord (jetP45 s u A)) := by
  dsimp only
  intro hzP hn
  by_cases hm : p.ord (φ J)=1
  · obtain ⟨av,us,_⟩ := (N.finite_jet_cap p src x place s J e hJ he ha hg).2.2.2.2.2.2 hm (cop hm)
    exact ⟨fun h => by omega,fun h => by omega,fun _ =>
      simpleP45 s (φ J / φ e) _ p (div_ne_zero hJ he) us hg ha av hn ns hzP fn fp hf,fun h => by omega⟩
  classical
  have xn : φ (X-C x) ≠ 0 :=
    (_root_.map_ne_zero_iff (algebraMap F[X] E) (IsFractionRing.injective F[X] E)).mpr (X_sub_C_ne_zero _)
  have xt : p.ord (φ (X-C x)) = 1 := by
    rw [place,rootMultiplicity_X_sub_C]; simp
  have regular (a : F[X]) : 0 ≤ p.ord (φ a) := by rw [place]; exact Int.natCast_nonneg _
  have den : p.lb (φ e) 0 := Or.inr (regular _)
  have jd := p.regular_jets d (N.translated_coordinate src x) xn xt (φ J) (Or.inr (regular _))
  have ed := p.regular_jets d (N.translated_coordinate src x) xn xt (φ e) den
  have base : p.lb (φ J) 0 := Or.inr (regular _)
  have q {x y : E} (hx : p.lb x 0) (hy : p.lb y 0) :
      p.lb (φ e*x+φ J*y) 0 := ((den.mul hx).weaken (by decide)).add ((base.mul hy).weaken (by decide))
  obtain ⟨b,c,r⟩ := p.coeff_lb d den ed.1 ed.2.1 ed.2.2.1 (q jd.1 ed.1)
    (q jd.2.1 ed.2.1) (q jd.2.2.1 ed.2.2.1) (q jd.2.2.2 ed.2.2.2)
  have az : p.lb (φ e*d.d1 (φ J)+φ J*d.d1 (φ e)) (p.ord (φ ((J*e).derivative))) := by
    rw [N.Wronskian]
    exact Or.inr (le_refl _)
  have mt := p.mul hJ he
  rw [← map_mul] at mt
  have hd := (p.jet_bounds d (N.translated_coordinate src x) xn (Or.inl xt)
      (φ (J*e)) (p.ord (φ (J*e))) (Or.inr (le_refl _))).1
  rw [N.map1,hasseDeriv_one] at hd
  have low := hd.resolve_left ha
  have z0 := regular e
  have am : p.ord (φ J)-1 ≤ p.ord (φ ((J*e).derivative)) := by omega
  have fh : φ J / φ e / g s (φ J / φ e)=f := by
    rw [hf]
    exact div_div_cancel₀ (div_ne_zero hJ he)
  rw [←N.Wronskian] at ha am
  have a0 := regular ((J*e).derivative)
  rw [←N.Wronskian] at a0
  rw [←N.Wronskian] at hn ⊢
  let u := φ J / φ e
  let A := φ e*d.d1 (φ J)+φ J*d.d1 (φ e)
  have hc := N.translated_coordinate src x
  have heq : φ e*u=φ J := mul_div_cancel₀ _ he
  have un := div_ne_zero hJ he
  have av : p.lb A 0 := Or.inr a0
  have B := b.weaken (m:=0) (by decide)
  have C' := c.weaken (m:=0) (by decide)
  have D := r.weaken (m:=0) (by decide)
  have uo := p.div hJ he
  have go := p.div un hg
  rw [fh] at go
  refine ⟨?_,?_,fun h => False.elim (hm h),?_⟩
  · intro j0 e0
    have us : p.ord u=0 := by unfold u; omega
    have os : p.ord (g s u)= -p.ord f := by unfold u; omega
    exact (ordinaryP45 s u d (φ J) (φ e) p hc xn xt heq un du hg ns us av B C' D den os).resolve_left hn
  · intro j0 ep
    have q := (poleP45 s u d (φ J) (φ e) p hc xn xt heq un hg ep rfl
      (by unfold u; omega) av B C' D).resolve_left hn
    rw [fh] at q
    exact q
  · intro hm2
    exact (multipleP45 s u d (φ J) (φ e) p hc xn xt heq un hg fh fp hm2 z0 rfl uo am B C' D).resolve_left hn
end Native
end
end ProximityPrize.SubmissionBinaryLower.FifthJet
end UnitOfJVPAdapter45
