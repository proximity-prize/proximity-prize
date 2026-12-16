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
  r≤ t0 ∧ r≤ t2 ∧ r≤ t4 ∧ r≤ t6 ∧
  t≤ t0+t0+t4 ∧ t≤ t0+t1+t1 ∧ t≤ t0+t2+t4 ∧ t≤ t0+t3+t3 ∧
  t≤ t0+t4+t6 ∧ t≤ t1+t1+t2 ∧ t≤ t1+t1+t4 ∧ t≤ t2+t2+t2 ∧
  t≤ t2+t2+t6 ∧ t≤ t2+t4+t6 ∧ t≤ t3+t3+t6 ∧ t≤ t4+t7+t7 ∧
  w≤ t0+t0+t0 ∧ w≤ t0+t0+t2 ∧ w≤ t0+t0+t4 ∧ w≤ t0+t0+t6 ∧
  w≤ t0+t1+t1 ∧ w≤ t0+t3+t5 ∧ w≤ t0+t3+t7 ∧ w≤ t0+t5+t7 ∧
  w≤ t0+t6+t6 ∧ w≤ t1+t1+t4 ∧ w≤ t1+t2+t5 ∧ w≤ t1+t2+t7 ∧
  w≤ t1+t3+t4 ∧ w≤ t1+t3+t6 ∧ w≤ t1+t4+t7 ∧ w≤ t1+t5+t6 ∧
  w≤ t2+t2+t4 ∧ w≤ t2+t2+t6 ∧ w≤ t2+t5+t7 ∧ w≤ t2+t6+t6 ∧
  w≤ t2+t7+t7 ∧ w≤ t3+t4+t7 ∧ w≤ t3+t5+t6 ∧ w≤ t6+t7+t7 ∧
  w-1≤ t0+t3 ∧ w-1≤ t0+t7 ∧ w-1≤ t1+t2 ∧ w-1≤ t1+t6 ∧
  w-1≤ t2+t7 ∧ w-1≤ t3+t6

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
