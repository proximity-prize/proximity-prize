import ProximityPrize.SubmissionBinaryLower.Narrow62Coord
set_option linter.all false

set_option Elab.async false
set_option maxRecDepth 9200
set_option maxHeartbeats 3200000
set_option autoImplicit false

namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Narrow62
open Polynomial
open scoped BigOperators Classical
variable {F : Type} [Field F] [CharP F 2]

def Power62 (a : F[X]) := ∃ z : F[X], a = z^256
private theorem Power62.add {a b : F[X]} (u:Power62 a) (v:Power62 b) : Power62 (a+b) :=
  mix256add u v
private theorem Power62.sub {a b : F[X]} (u:Power62 a) (v:Power62 b) : Power62 (a-b) := by
  rw [sub_eq_add_neg,CharTwo.neg_eq]
  exact u.add v
private theorem Power62.mul {a b : F[X]} (u:Power62 a) (v:Power62 b) : Power62 (a*b) :=
  mix256mul u v
private theorem Power62.pow (a : F[X]) : Power62 (a^256) := ⟨a,rfl⟩

private theorem independent62 {a b c d e f g h i : F[X]}
    (pa:Power62 a) (pb:Power62 b) (pc:Power62 c) (pd:Power62 d) (pe:Power62 e)
    (pf:Power62 f) (pg:Power62 g) (ph:Power62 h) (pi:Power62 i)
    (A B C D E G H J K:F[X])
    (nn: A≠0 ∧ B≠0 ∧ C≠0 ∧ D≠0 ∧ E≠0 ∧ G≠0 ∧ H≠0 ∧ J≠0 ∧ K≠0)
    (sep:Function.Injective (fun j:Fin 9 =>
     ![A.natDegree,B.natDegree,C.natDegree,D.natDegree,E.natDegree,G.natDegree,
       H.natDegree,J.natDegree,K.natDegree] j %256))
    (eq:a*A+b*B+c*C+d*D+e*E+f*G+g*H+h*J+i*K=0):
    a=0∧b=0∧c=0∧d=0∧e=0∧f=0∧g=0∧h=0∧i=0 := by
  obtain ⟨a,rfl⟩:=pa
  obtain ⟨b,rfl⟩:=pb
  obtain ⟨c,rfl⟩:=pc
  obtain ⟨d,rfl⟩:=pd
  obtain ⟨e,rfl⟩:=pe
  obtain ⟨f,rfl⟩:=pf
  obtain ⟨g,rfl⟩:=pg
  obtain ⟨h,rfl⟩:=ph
  obtain ⟨i,rfl⟩:=pi
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=indep9 a b c d e f g h i A B C D E G H J K nn sep eq
  simp

private theorem degrees62 (q v w:ℕ) (vp:0<v) (vl:v<64) (wp:0<w) (wl:w<128)
    (nw:w≠64) (ne:w≠v) (lt:w<v+64) :
    Function.Injective (fun j:Fin 9 =>
      ![q,q+128,q+64,q+v,q+w,q+192,q+128+v,q+128+w,q+64+max v w] j %256) := by
  let P:Fin 9→ℕ:=![0,128,64,v,w,192,128+v,128+w,64+max v w]
  have pi:Function.Injective P:=by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [P] <;> omega
  have bd (j:Fin 9) : P j < 256 := by fin_cases j <;> simp [P] <;> omega
  have eq:![q,q+128,q+64,q+v,q+w,q+192,q+128+v,q+128+w,q+64+max v w] =
      fun j => q+P j:=by
    funext j
    fin_cases j <;> simp [P,add_assoc]
  intro i j h
  rw [eq] at h
  change (q+P i)%256=(q+P j)%256 at h
  have := bd i
  have := bd j
  apply pi
  omega

private theorem ndne62 {p:F[X]} {n:ℕ} (eq:p.natDegree=n) (h:0<n) : p≠0 := by
  intro z;rw [z,natDegree_zero] at eq;omega

noncomputable section
private def help62 (T V N E b : F[X]) := T*(V*E)+b*N*E^2

private theorem grid62 {E L T V W N a b D G : F[X]} {v w:ℕ}
    (en:E≠0) (dl:L.natDegree=128) (dt:T.natDegree=64)
    (dv:V.natDegree=E.natDegree+v) (dw:W.natDegree=2*E.natDegree+w)
    (dn:N.natDegree≤32) (vp:0<v) (vl:v<64) (wp:0<w) (wl:w<128)
    (nw:w≠64) (ne:w≠v) (lt:w<v+64)
    (an:a≠0) (bn:b≠0) (Dn:D≠0)
    (da:a.natDegree=0) (db:b.natDegree=0) (dD:D.natDegree=0) (dG:G.natDegree=0)
    {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈:F[X]}
    (p₀:Power62 x₀) (p₁:Power62 x₁) (p₂:Power62 x₂)
    (p₃:Power62 x₃) (p₄:Power62 x₄) (p₅:Power62 x₅)
    (p₆:Power62 x₆) (p₇:Power62 x₇) (p₈:Power62 x₈)
    (eq:x₀*E^2+x₁*(L*E^2)+x₂*(T*E^2)+x₃*(V*E)+x₄*W+
      x₅*(a*L*T*E^2+help62 T V N E b)+
      x₆*(a*L*(V*E)-b*help62 T V N E b)+
      x₇*(a*L*W-G*help62 T V N E b)+
      x₈*(a*(T*W+G*N*E^2)-D*help62 T V N E b)=0):
    x₀=0∧x₁=0∧x₂=0∧x₃=0∧x₄=0∧x₅=0∧x₆=0∧x₇=0∧x₈=0 := by
  have ln:=ndne62 dl (by decide)
  have tn:=ndne62 dt (by decide)
  have vn:=ndne62 dv (by omega)
  have wn:=ndne62 dw (by omega)
  have e2:=pow_ne_zero 2 en
  let U:=help62 T V N E b
  have d0:(E^2).natDegree=2*E.natDegree:=natDegree_pow E 2
  have d1:(L*E^2).natDegree=2*E.natDegree+128:=by rw[natDegree_mul ln e2,d0,dl];omega
  have d2:(T*E^2).natDegree=2*E.natDegree+64:=by rw[natDegree_mul tn e2,d0,dt];omega
  have d3:(V*E).natDegree=2*E.natDegree+v:=by rw[natDegree_mul vn en,dv];omega
  have nlow (c:F[X]) (hc:c.natDegree=0):(c*N*E^2).natDegree≤2*E.natDegree+32 :=
    natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
  have du:U.natDegree=2*E.natDegree+64+v:=by
    have h:(T*(V*E)).natDegree=2*E.natDegree+64+v:=by
      rw[natDegree_mul tn (mul_ne_zero vn en),dt,d3];omega
    have:=nlow b db
    unfold U help62
    exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h
  have un:=ndne62 du (by omega)
  have d5:(a*L*T*E^2+U).natDegree=2*E.natDegree+192:=by
    have h:(a*L*T*E^2).natDegree=2*E.natDegree+192:=by
      rw[natDegree_mul (mul_ne_zero (mul_ne_zero an ln) tn) e2,
        natDegree_mul (mul_ne_zero an ln) tn,natDegree_mul an ln,d0,dt,da,dl];omega
    exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h
  have d6:(a*L*(V*E)-b*U).natDegree=2*E.natDegree+128+v:=by
    have h:(a*L*(V*E)).natDegree=2*E.natDegree+128+v:=by
      rw[natDegree_mul (mul_ne_zero an ln) (mul_ne_zero vn en),natDegree_mul an ln,da,dl,d3];omega
    have low:=natDegree_mul_le (p:=b) (q:=U)
    exact (natDegree_sub_eq_left_of_natDegree_lt (by omega)).trans h
  have d7:(a*L*W-G*U).natDegree=2*E.natDegree+128+w:=by
    have h:(a*L*W).natDegree=2*E.natDegree+128+w:=by
      rw[natDegree_mul (mul_ne_zero an ln) wn,natDegree_mul an ln,da,dl,dw];omega
    have low:=natDegree_mul_le (p:=G) (q:=U)
    exact (natDegree_sub_eq_left_of_natDegree_lt (by omega)).trans h
  have d8:(a*(T*W+G*N*E^2)-D*U).natDegree=2*E.natDegree+64+max v w:=by
    have h:(T*W).natDegree=2*E.natDegree+64+w:=by rw[natDegree_mul tn wn,dt,dw];omega
    have:=nlow G dG
    have h':(T*W+G*N*E^2).natDegree=2*E.natDegree+64+w:=
      (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h
    have ha:=natDegree_mul an (ndne62 h' (by omega))
    have hd:=natDegree_mul Dn un
    by_cases hv:v<w
    · rw[natDegree_sub_eq_left_of_natDegree_lt (by omega)];omega
    rw[natDegree_sub_eq_right_of_natDegree_lt (by omega)];omega
  refine independent62 p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ (E^2) (L*E^2) (T*E^2) (V*E) W
    (a*L*T*E^2+U) (a*L*(V*E)-b*U) (a*L*W-G*U) (a*(T*W+G*N*E^2)-D*U)
    ⟨e2,mul_ne_zero ln e2,mul_ne_zero tn e2,mul_ne_zero vn en,wn,
      ndne62 d5 (by omega),ndne62 d6 (by omega),ndne62 d7 (by omega),ndne62 d8 (by omega)⟩ ?_ eq
  rw [d0,d1,d2,d3,dw,d5,d6,d7,d8]
  exact degrees62 _ _ _ vp vl wp wl nw ne lt

private theorem mid62 {E L T V W N a b D G : F[X]} {v w:ℕ}
    (en:E≠0) (dl:L.natDegree=128) (dt:T.natDegree=64)
    (dv:V.natDegree=E.natDegree+v) (dw:W.natDegree=2*E.natDegree+w)
    (dn:N.natDegree≤32) (vp:0<v) (vl:v<64) (wp:0<w) (wl:w<128)
    (nw:w≠64) (ne:w≠v) (lt:w<v+64)
    (an:a≠0) (bn:b≠0) (Dn:D≠0)
    (da:a.natDegree=0) (db:b.natDegree=0) (dD:D.natDegree=0) (dG:G.natDegree=0)
    (pa:Power62 a) (pb:Power62 b) (pD:Power62 D) (pG:Power62 G)
    {x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ z₂:F[X]}
    (p₀:Power62 x₀) (p₁:Power62 x₁) (p₂:Power62 x₂)
    (p₃:Power62 y₀) (p₄:Power62 y₁) (p₅:Power62 y₂)
    (p₆:Power62 z₀) (p₇:Power62 z₁) (p₈:Power62 z₂)
    (eq:x₀*E^2+x₁*(L*E^2)+x₂*(T*E^2)+y₀*(V*E)+z₀*W+
      (b*y₁+a*y₂+G*z₁+D*z₂)*(L*T*E^2)+
      y₁*(L*(V*E))+y₂*help62 T V N E b+
      z₁*(L*W)+z₂*(T*W+G*N*E^2)=0):
    x₀=0∧x₁=0∧x₂=0∧y₀=0∧y₁=0∧y₂=0∧z₀=0∧z₁=0∧z₂=0 := by
  have pg:=(((pb.mul p₄).add (pa.mul p₅)).add (pG.mul p₇)).add (pD.mul p₈)
  have q:=grid62 en dl dt dv dw dn vp vl wp wl nw ne lt an bn Dn da db dD dG
    (pa.mul p₀) (pa.mul p₁) (pa.mul p₂) (pa.mul p₃) (pa.mul p₆) pg p₄ p₇ p₈ (by linear_combination a*eq)
  obtain ⟨r0,r1,r2,r3,r6,r,r4,r7,r8⟩:=q
  rw [r4,r7,r8,mul_zero,mul_zero,mul_zero,zero_add,add_zero,add_zero] at r
  exact ⟨(mul_eq_zero.mp r0).resolve_left an,(mul_eq_zero.mp r1).resolve_left an,
    (mul_eq_zero.mp r2).resolve_left an,(mul_eq_zero.mp r3).resolve_left an,r4,
    (mul_eq_zero.mp r).resolve_left an,(mul_eq_zero.mp r6).resolve_left an,r7,r8⟩

private theorem tri62 {E L T R V W N a b c d g h u j k m n t : F[X]} {v w:ℕ}
    (en:E≠0) (dl:L.natDegree=128) (dt:T.natDegree=64)
    (dv:V.natDegree=E.natDegree+v) (dw:W.natDegree=2*E.natDegree+w)
    (dn:N.natDegree≤32) (vp:0<v) (vl:v<64) (wp:0<w) (wl:w<128)
    (nw:w≠64) (ne:w≠v) (lt:w<v+64)
    (an:a≠0) (bn:b≠0) (Dn:d-a*h≠0)
    (da:a.natDegree=0) (db:b.natDegree=0) (dd:d.natDegree=0) (dg:g.natDegree=0)
    (dh:h.natDegree=0)
    (pa:Power62 a) (pb:Power62 b) (pj:Power62 j) (pk:Power62 k) (pm:Power62 m)
    (pn:Power62 n) (pc:Power62 c) (pd:Power62 d) (pg:Power62 g) (ph:Power62 h)
    (pu:Power62 u) (pt:Power62 t)
    (ll:L^2=T+j*L+k) (tt:T^2=N+m*T+n*L+t)
    (rv:R=V+(a*L+b*T+c)*E)
    (rw0:R^2=W+h*(V*E)+(d*L+g*T+u)*E^2)
    {x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ z₂:F[X]}
    (p₀:Power62 x₀) (p₁:Power62 x₁) (p₂:Power62 x₂)
    (p₃:Power62 y₀) (p₄:Power62 y₁) (p₅:Power62 y₂)
    (p₆:Power62 z₀) (p₇:Power62 z₁) (p₈:Power62 z₂)
    (eq:(x₀+x₁*L+x₂*T)*E^2+(y₀+y₁*L+y₂*T)*R*E+(z₀+z₁*L+z₂*T)*R^2=0):
    x₀=0∧x₁=0∧x₂=0∧y₀=0∧y₁=0∧y₂=0∧z₀=0∧z₁=0∧z₂=0 := by
  have dD:(d-a*h).natDegree=0:=Nat.eq_zero_of_le_zero
    ((natDegree_sub_le _ _).trans (max_le dd.le (natDegree_mul_le.trans (by omega))))
  have dG:(g-b*h).natDegree=0:=Nat.eq_zero_of_le_zero
    ((natDegree_sub_le _ _).trans (max_le dg.le (natDegree_mul_le.trans (by omega))))
  have pB:Power62 (a*y₁+d*z₁):=(pa.mul p₄).add (pd.mul p₇)
  have pC:Power62 (b*y₂+g*z₂):=(pb.mul p₅).add (pg.mul p₈)
  have A0:Power62 (x₀+c*y₀+u*z₀+(a*y₁+d*z₁)*k+(b*y₂+g*z₂)*t):=
    (((p₀.add (pc.mul p₃)).add (pu.mul p₆)).add (pB.mul pk)).add (pC.mul pt)
  have A1:Power62 (x₁+c*y₁+u*z₁+(a*y₀+d*z₀)+(a*y₁+d*z₁)*j+(b*y₂+g*z₂)*n):=
    ((((p₁.add (pc.mul p₄)).add (pu.mul p₇)).add ((pa.mul p₃).add (pd.mul p₆))).add (pB.mul pj)).add (pC.mul pn)
  have A2:Power62 (x₂+c*y₂+u*z₂+(b*y₀+g*z₀)+(a*y₁+d*z₁)+(b*y₂+g*z₂)*m):=
    ((((p₂.add (pc.mul p₅)).add (pu.mul p₈)).add ((pb.mul p₃).add (pg.mul p₆))).add pB).add (pC.mul pm)
  have q:=mid62 en dl dt dv dw dn vp vl wp wl nw ne lt an bn Dn da db dD dG
    pa pb (pd.sub (pa.mul ph)) (pg.sub (pb.mul ph)) A0 A1 A2
    (p₃.add (ph.mul p₆)) (p₄.add (ph.mul p₇)) (p₅.add (ph.mul p₈)) p₆ p₇ p₈ (by
      unfold help62
      rw [rw0,rv] at eq
      linear_combination eq-(a*y₁+d*z₁)*E^2*ll-(b*y₂+g*z₂)*E^2*tt)
  obtain ⟨r0,r1,r2,r3,r4,r5,rfl,rfl,rfl⟩:=q
  simp only[mul_zero,add_zero] at r3 r4 r5
  rw [r3] at r0
  simp only[r3,r4,r5,mul_zero,zero_mul,add_zero] at r0 r1 r2
  exact ⟨r0,r1,r2,r3,r4,r5,rfl,rfl,rfl⟩

theorem outer62 {E L T R V W N a b c d g h u j k m n t : F[X]} {v w:ℕ}
    (en:E≠0) (dl:L.natDegree=128) (dt:T.natDegree=64)
    (dv:V.natDegree=E.natDegree+v) (dw:W.natDegree=2*E.natDegree+w)
    (dn:N.natDegree≤32) (vp:0<v) (vl:v<64) (wp:0<w) (wl:w<128)
    (nw:w≠64) (ne:w≠v) (lt:w<v+64)
    (an:a≠0) (bn:b≠0) (Dn:d-a*h≠0)
    (da:a.natDegree=0) (db:b.natDegree=0) (dd:d.natDegree=0) (dg:g.natDegree=0)
    (dh:h.natDegree=0)
    (pa:Power62 a) (pb:Power62 b) (pj:Power62 j) (pk:Power62 k) (pm:Power62 m)
    (pn:Power62 n) (pc:Power62 c) (pd:Power62 d) (pg:Power62 g) (ph:Power62 h)
    (pu:Power62 u) (pt:Power62 t)
    (ll:L^2=T+j*L+k) (tt:T^2=N+m*T+n*L+t)
    (rv:R=V+(a*L+b*T+c)*E)
    (rw0:R^2=W+h*(V*E)+(d*L+g*T+u)*E^2)
    (x₀ y₀ z₀ x₁ y₁ z₁ x₂ y₂ z₂:F[X])
    (rel:x₀^256*E^2+y₀^256*R*E+z₀^256*R^2+
       x₁^256*L*E^2+y₁^256*L*R*E+z₁^256*L*R^2+
       x₂^256*L^2*E^2+y₂^256*L^2*R*E+z₂^256*L^2*R^2=0):
    x₀=0∧y₀=0∧z₀=0∧x₁=0∧y₁=0∧z₁=0∧x₂=0∧y₂=0∧z₂=0:=by
  have pw:=Power62.pow (F:=F)
  have q:=tri62 en dl dt dv dw dn vp vl wp wl nw ne lt an bn Dn da db dd dg dh
    pa pb pj pk pm pn pc pd pg ph pu pt ll tt rv rw0
    ((pw x₀).add (pk.mul (pw x₂))) ((pw x₁).add (pj.mul (pw x₂))) (pw x₂)
    ((pw y₀).add (pk.mul (pw y₂))) ((pw y₁).add (pj.mul (pw y₂))) (pw y₂)
    ((pw z₀).add (pk.mul (pw z₂))) ((pw z₁).add (pj.mul (pw z₂))) (pw z₂) (by
      rw [ll] at rel
      linear_combination rel)
  obtain ⟨x0,x1,x2,y0,y1,y2,z0,z1,z2⟩:=q
  simp only [x2,y2,z2,mul_zero,add_zero] at x0 x1 y0 y1 z0 z1
  exact ⟨eq_zero_of_pow_eq_zero x0,eq_zero_of_pow_eq_zero y0,eq_zero_of_pow_eq_zero z0,
    eq_zero_of_pow_eq_zero x1,eq_zero_of_pow_eq_zero y1,eq_zero_of_pow_eq_zero z1,
    eq_zero_of_pow_eq_zero x2,eq_zero_of_pow_eq_zero y2,eq_zero_of_pow_eq_zero z2⟩

open B6444Field B6407SeedResidue
theorem indep62 [IsAlgClosed F] (η:BF64 →+* F) {e p:F[X]} (en:e≠0) (_cop:IsCoprime p e)
    (_lo:8192 < max (256 * e.natDegree + 128) (256 * p.natDegree))
    (hi:max e.natDegree p.natDegree ≤ 55)
    (bad8:p.natDegree≠e.natDegree+8) (bad16:p.natDegree≠e.natDegree+16)
    (bad32:p.natDegree≠e.natDegree+32)
    (a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂:F[X])
    (rel:let L:=linear η low6;let r:=e*linear η high6+p
         a₀^256*e^2+b₀^256*r*e+c₀^256*r^2+
         a₁^256*L*e^2+b₁^256*L*r*e+c₁^256*L*r^2+
         a₂^256*L^2*e^2+b₂^256*L^2*r*e+c₂^256*L^2*r^2=0):
    a₀=0∧b₀=0∧c₀=0∧a₁=0∧b₁=0∧c₁=0∧a₂=0∧b₂=0∧c₂=0:=by
  obtain ⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,
    dt,dv0,dw0,dn,an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,
    ll,tt,rr,ss⟩:=coord62 η
  let L:=linear η low6
  let R:=e*linear η high6+p
  have dl:L.natDegree=128:=linear_degree η low6 7 (by decide) (by decide +kernel)
  let V:=e*V₀+p
  let W:=e^2*W₀+p^2-h*p*e
  let v:=max 32 (p.natDegree-e.natDegree)
  let w:=max 16 (2*p.natDegree-2*e.natDegree)
  have dv:V.natDegree=e.natDegree+v:=by
    have j:=natDegree_mul en (ndne62 dv0 (by decide))
    unfold V v
    by_cases a:p.natDegree<e.natDegree+32
    · rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
    rw [natDegree_add_eq_right_of_natDegree_lt (by omega)];omega
  have dw:W.natDegree=2*e.natDegree+w:=by
    have j:=natDegree_mul (pow_ne_zero 2 en) (ndne62 dw0 (by decide))
    rw[natDegree_pow] at j
    have d0:=natDegree_pow p 2
    have low:=(natDegree_mul_le (p:=h*p) (q:=e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
    have x:(e^2*W₀+p^2).natDegree=2*e.natDegree+w:=by
      unfold w
      by_cases a:p.natDegree<e.natDegree+8
      · rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
      rw [natDegree_add_eq_right_of_natDegree_lt (by omega)];omega
    unfold W
    unfold w at *
    rw[natDegree_sub_eq_left_of_natDegree_lt (by omega)];omega
  have rv:R=V+(a*L+b*T+c)*e:=by
    unfold R V L
    rw[rr]
    ring
  have rw0:R^2=W+h*(V*e)+(d*L+g*T+u)*e^2:=by
    unfold R W V L
    rw[add_pow_char _ _ 2,mul_pow,ss]
    ring
  exact outer62 en dl dt dv dw dn (by unfold v;omega) (by unfold v;omega)
    (by unfold w;omega) (by unfold w;omega) (by unfold w;omega) (by unfold v w;omega)
    (by unfold v w;omega) an bn Dn da db dd dg dh pa pb pj pk pm pn pc pd pg ph pu pt
    ll tt rv rw0 a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ rel

private theorem peakDegrees62 (q v w r:ℕ)
    (vp:q<v+32) (vl:v<q+64) (wp:q<w+32) (wl:w<q+128)
    (nw:w≠q+64) (ne:w≠v) (lt:w<v+64) (nl:v<w+64)
    (nv:v≠q) (nu:w≠q) (dr:r=w∨r=max v w) :
    Function.Injective (fun j:Fin 9 =>
      ![q,q+128,q+64,v,w,q+192,128+v,128+w,64+r] j %256) := by
  have dr0:q<r+32 ∧ r<q+128 ∧ r≠q ∧ r≠q+64 ∧ w<r+64 ∧ v<r+64 ∧ r<w+64 ∧ r<v+64 := by omega
  clear dr
  intro i j h
  fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> omega
private theorem peakGrid62 {E L T V W N a b D G : F[X]} {v w:ℕ}
    (en:E≠0) (dl:L.natDegree=128) (dt:T.natDegree=64)
    (dv:V.natDegree+E.natDegree=v) (dw:W.natDegree=w)
    (dn:N.natDegree≤32) (vn:V≠0) (wn:W≠0)
    (vp:2*E.natDegree<v+32) (vl:v<2*E.natDegree+64) (wp:2*E.natDegree<w+32) (wl:w<2*E.natDegree+128)
    (nw:w≠2*E.natDegree+64) (ne:w≠v) (lt:w<v+64) (nl:v<w+64)
    (nv:v≠2*E.natDegree) (nu:w≠2*E.natDegree)
    (an:a≠0) (bn:b≠0)
    (da:a.natDegree=0) (db:b.natDegree=0) (dD:D.natDegree=0) (dG:G.natDegree=0)
    {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈:F[X]}
    (p₀:Power62 x₀) (p₁:Power62 x₁) (p₂:Power62 x₂)
    (p₃:Power62 x₃) (p₄:Power62 x₄) (p₅:Power62 x₅)
    (p₆:Power62 x₆) (p₇:Power62 x₇) (p₈:Power62 x₈)
    (eq:x₀*E^2+x₁*(L*E^2)+x₂*(T*E^2)+x₃*(V*E)+x₄*W+
      x₅*(a*L*T*E^2+help62 T V N E b)+
      x₆*(a*L*(V*E)-b*help62 T V N E b)+
      x₇*(a*L*W-G*help62 T V N E b)+
      x₈*(a*(T*W+G*N*E^2)-D*help62 T V N E b)=0):
    x₀=0∧x₁=0∧x₂=0∧x₃=0∧x₄=0∧x₅=0∧x₆=0∧x₇=0∧x₈=0 := by
  have ln:=ndne62 dl (by decide)
  have tn:=ndne62 dt (by decide)
  have e2:=pow_ne_zero 2 en
  let U:=help62 T V N E b
  have d0:(E^2).natDegree=2*E.natDegree:=natDegree_pow E 2
  have d1:(L*E^2).natDegree=2*E.natDegree+128:=by rw[natDegree_mul ln e2,d0,dl]<;>omega
  have d2:(T*E^2).natDegree=2*E.natDegree+64:=by rw[natDegree_mul tn e2,d0,dt]<;>omega
  have d3:(V*E).natDegree=v:=by rw[natDegree_mul vn en,dv]<;>omega
  have nlow (c:F[X]) (hc:c.natDegree=0):(c*N*E^2).natDegree≤2*E.natDegree+32 :=
    natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
  have du:U.natDegree=64+v:=by
    have h:(T*(V*E)).natDegree=64+v:=by
      rw[natDegree_mul tn (mul_ne_zero vn en),dt,d3]<;>omega
    have:=nlow b db
    unfold U help62
    exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h
  have un:=ndne62 du (by omega)
  have d5:(a*L*T*E^2+U).natDegree=2*E.natDegree+192:=by
    have h:(a*L*T*E^2).natDegree=2*E.natDegree+192:=by
      rw[natDegree_mul (mul_ne_zero (mul_ne_zero an ln) tn) e2,
        natDegree_mul (mul_ne_zero an ln) tn,natDegree_mul an ln,d0,dt,da,dl]<;>omega
    exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h
  have d6:(a*L*(V*E)-b*U).natDegree=128+v:=by
    have h:(a*L*(V*E)).natDegree=128+v:=by
      rw[natDegree_mul (mul_ne_zero an ln) (mul_ne_zero vn en),natDegree_mul an ln,da,dl,d3]<;>omega
    have low:=natDegree_mul_le (p:=b) (q:=U)
    exact (natDegree_sub_eq_left_of_natDegree_lt (by omega)).trans h
  have d7:(a*L*W-G*U).natDegree=128+w:=by
    have h:(a*L*W).natDegree=128+w:=by
      rw[natDegree_mul (mul_ne_zero an ln) wn,natDegree_mul an ln,da,dl,dw]<;>omega
    have low:=natDegree_mul_le (p:=G) (q:=U)
    exact (natDegree_sub_eq_left_of_natDegree_lt (by omega)).trans h
  let r:=if D=0 then w else max v w
  have dr:r=w∨r=max v w:=by unfold r;split<;>simp
  have d8:(a*(T*W+G*N*E^2)-D*U).natDegree=64+r:=by
    have h:(T*W).natDegree=64+w:=by rw[natDegree_mul tn wn,dt,dw]<;>omega
    have:=nlow G dG
    have h':(T*W+G*N*E^2).natDegree=64+w:=
      (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h
    have ha:=natDegree_mul an (ndne62 h' (by omega))
    by_cases Dn:D=0
    · unfold r;rw [if_pos Dn,Dn,zero_mul,sub_zero]<;>omega
    unfold r;rw[if_neg Dn]
    have hd:=natDegree_mul Dn un
    by_cases hv:v<w
    · rw[natDegree_sub_eq_left_of_natDegree_lt (by omega)]<;>omega
    rw[natDegree_sub_eq_right_of_natDegree_lt (by omega)]<;>omega
  refine independent62 p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ (E^2) (L*E^2) (T*E^2) (V*E) W
    (a*L*T*E^2+U) (a*L*(V*E)-b*U) (a*L*W-G*U) (a*(T*W+G*N*E^2)-D*U)
    ⟨e2,mul_ne_zero ln e2,mul_ne_zero tn e2,mul_ne_zero vn en,wn,
      ndne62 d5 (by omega),ndne62 d6 (by omega),ndne62 d7 (by omega),ndne62 d8 (by omega)⟩ ?_ eq
  rw [d5,d6,d7,d8,d1,d2,d3,dw,d0]
  exact peakDegrees62 _ _ _ _ vp vl wp wl nw ne lt nl nv nu dr

private theorem peakMid62 {E L T V W N a b D G : F[X]} {v w:ℕ}
    (en:E≠0) (dl:L.natDegree=128) (dt:T.natDegree=64)
    (dv:V.natDegree+E.natDegree=v) (dw:W.natDegree=w)
    (dn:N.natDegree≤32) (vn:V≠0) (wn:W≠0)
    (vp:2*E.natDegree<v+32) (vl:v<2*E.natDegree+64) (wp:2*E.natDegree<w+32) (wl:w<2*E.natDegree+128)
    (nw:w≠2*E.natDegree+64) (ne:w≠v) (lt:w<v+64) (nl:v<w+64)
    (nv:v≠2*E.natDegree) (nu:w≠2*E.natDegree)
    (an:a≠0) (bn:b≠0)
    (da:a.natDegree=0) (db:b.natDegree=0) (dD:D.natDegree=0) (dG:G.natDegree=0)
    (pa:Power62 a) (pb:Power62 b) (pD:Power62 D) (pG:Power62 G)
    {x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ z₂:F[X]}
    (p₀:Power62 x₀) (p₁:Power62 x₁) (p₂:Power62 x₂)
    (p₃:Power62 y₀) (p₄:Power62 y₁) (p₅:Power62 y₂)
    (p₆:Power62 z₀) (p₇:Power62 z₁) (p₈:Power62 z₂)
    (eq:x₀*E^2+x₁*(L*E^2)+x₂*(T*E^2)+y₀*(V*E)+z₀*W+
      (b*y₁+a*y₂+G*z₁+D*z₂)*(L*T*E^2)+
      y₁*(L*(V*E))+y₂*help62 T V N E b+
      z₁*(L*W)+z₂*(T*W+G*N*E^2)=0):
    x₀=0∧x₁=0∧x₂=0∧y₀=0∧y₁=0∧y₂=0∧z₀=0∧z₁=0∧z₂=0 := by
  have pg:=(((pb.mul p₄).add (pa.mul p₅)).add (pG.mul p₇)).add (pD.mul p₈)
  have q:=peakGrid62 en dl dt dv dw dn vn wn vp vl wp wl nw ne lt nl nv nu an bn da db dD dG
    (pa.mul p₀) (pa.mul p₁) (pa.mul p₂) (pa.mul p₃) (pa.mul p₆) pg p₄ p₇ p₈ (by linear_combination a*eq)
  obtain ⟨r0,r1,r2,r3,r6,r,r4,r7,r8⟩:=q
  rw [r4,r7,r8,mul_zero,mul_zero,mul_zero,zero_add,add_zero,add_zero] at r
  exact ⟨(mul_eq_zero.mp r0).resolve_left an,(mul_eq_zero.mp r1).resolve_left an,
    (mul_eq_zero.mp r2).resolve_left an,(mul_eq_zero.mp r3).resolve_left an,r4,
    (mul_eq_zero.mp r).resolve_left an,(mul_eq_zero.mp r6).resolve_left an,r7,r8⟩

private theorem peakTri62 {E L T R V W N a b c d g h u j k m n t : F[X]} {v w:ℕ}
    (en:E≠0) (dl:L.natDegree=128) (dt:T.natDegree=64)
    (dv:V.natDegree+E.natDegree=v) (dw:W.natDegree=w)
    (dn:N.natDegree≤32) (vn:V≠0) (wn:W≠0)
    (vp:2*E.natDegree<v+32) (vl:v<2*E.natDegree+64) (wp:2*E.natDegree<w+32) (wl:w<2*E.natDegree+128)
    (nw:w≠2*E.natDegree+64) (ne:w≠v) (lt:w<v+64) (nl:v<w+64)
    (nv:v≠2*E.natDegree) (nu:w≠2*E.natDegree)
    (an:a≠0) (bn:b≠0)
    (da:a.natDegree=0) (db:b.natDegree=0) (dd:d.natDegree=0) (dg:g.natDegree=0)
    (dh:h.natDegree=0)
    (pa:Power62 a) (pb:Power62 b) (pj:Power62 j) (pk:Power62 k) (pm:Power62 m)
    (pn:Power62 n) (pc:Power62 c) (pd:Power62 d) (pg:Power62 g) (ph:Power62 h)
    (pu:Power62 u) (pt:Power62 t)
    (ll:L^2=T+j*L+k) (tt:T^2=N+m*T+n*L+t)
    (rv:R=V+(a*L+b*T+c)*E)
    (rw0:R^2=W+h*(V*E)+(d*L+g*T+u)*E^2)
    {x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ z₂:F[X]}
    (p₀:Power62 x₀) (p₁:Power62 x₁) (p₂:Power62 x₂)
    (p₃:Power62 y₀) (p₄:Power62 y₁) (p₅:Power62 y₂)
    (p₆:Power62 z₀) (p₇:Power62 z₁) (p₈:Power62 z₂)
    (eq:(x₀+x₁*L+x₂*T)*E^2+(y₀+y₁*L+y₂*T)*R*E+(z₀+z₁*L+z₂*T)*R^2=0):
    x₀=0∧x₁=0∧x₂=0∧y₀=0∧y₁=0∧y₂=0∧z₀=0∧z₁=0∧z₂=0 := by
  have dD:(d-a*h).natDegree=0:=Nat.eq_zero_of_le_zero
    ((natDegree_sub_le _ _).trans (max_le dd.le (natDegree_mul_le.trans (by omega))))
  have dG:(g-b*h).natDegree=0:=Nat.eq_zero_of_le_zero
    ((natDegree_sub_le _ _).trans (max_le dg.le (natDegree_mul_le.trans (by omega))))
  have pB:Power62 (a*y₁+d*z₁):=(pa.mul p₄).add (pd.mul p₇)
  have pC:Power62 (b*y₂+g*z₂):=(pb.mul p₅).add (pg.mul p₈)
  have A0:Power62 (x₀+c*y₀+u*z₀+(a*y₁+d*z₁)*k+(b*y₂+g*z₂)*t):=
    (((p₀.add (pc.mul p₃)).add (pu.mul p₆)).add (pB.mul pk)).add (pC.mul pt)
  have A1:Power62 (x₁+c*y₁+u*z₁+(a*y₀+d*z₀)+(a*y₁+d*z₁)*j+(b*y₂+g*z₂)*n):=
    ((((p₁.add (pc.mul p₄)).add (pu.mul p₇)).add ((pa.mul p₃).add (pd.mul p₆))).add (pB.mul pj)).add (pC.mul pn)
  have A2:Power62 (x₂+c*y₂+u*z₂+(b*y₀+g*z₀)+(a*y₁+d*z₁)+(b*y₂+g*z₂)*m):=
    ((((p₂.add (pc.mul p₅)).add (pu.mul p₈)).add ((pb.mul p₃).add (pg.mul p₆))).add pB).add (pC.mul pm)
  have q:=peakMid62 en dl dt dv dw dn vn wn vp vl wp wl nw ne lt nl nv nu an bn da db dD dG
    pa pb (pd.sub (pa.mul ph)) (pg.sub (pb.mul ph)) A0 A1 A2
    (p₃.add (ph.mul p₆)) (p₄.add (ph.mul p₇)) (p₅.add (ph.mul p₈)) p₆ p₇ p₈ (by
      unfold help62
      rw [rw0,rv] at eq
      linear_combination eq-(a*y₁+d*z₁)*E^2*ll-(b*y₂+g*z₂)*E^2*tt)
  obtain ⟨r0,r1,r2,r3,r4,r5,rfl,rfl,rfl⟩:=q
  simp only[mul_zero,add_zero] at r3 r4 r5
  rw [r3] at r0
  simp only[r3,r4,r5,mul_zero,zero_mul,add_zero] at r0 r1 r2
  exact ⟨r0,r1,r2,r3,r4,r5,rfl,rfl,rfl⟩

theorem peakOuter62 {E L T R V W N a b c d g h u j k m n t : F[X]} {v w:ℕ}
    (en:E≠0) (dl:L.natDegree=128) (dt:T.natDegree=64)
    (dv:V.natDegree+E.natDegree=v) (dw:W.natDegree=w)
    (dn:N.natDegree≤32) (vn:V≠0) (wn:W≠0)
    (vp:2*E.natDegree<v+32) (vl:v<2*E.natDegree+64) (wp:2*E.natDegree<w+32) (wl:w<2*E.natDegree+128)
    (nw:w≠2*E.natDegree+64) (ne:w≠v) (lt:w<v+64) (nl:v<w+64)
    (nv:v≠2*E.natDegree) (nu:w≠2*E.natDegree)
    (an:a≠0) (bn:b≠0)
    (da:a.natDegree=0) (db:b.natDegree=0) (dd:d.natDegree=0) (dg:g.natDegree=0)
    (dh:h.natDegree=0)
    (pa:Power62 a) (pb:Power62 b) (pj:Power62 j) (pk:Power62 k) (pm:Power62 m)
    (pn:Power62 n) (pc:Power62 c) (pd:Power62 d) (pg:Power62 g) (ph:Power62 h)
    (pu:Power62 u) (pt:Power62 t)
    (ll:L^2=T+j*L+k) (tt:T^2=N+m*T+n*L+t)
    (rv:R=V+(a*L+b*T+c)*E)
    (rw0:R^2=W+h*(V*E)+(d*L+g*T+u)*E^2)
    (x₀ y₀ z₀ x₁ y₁ z₁ x₂ y₂ z₂:F[X])
    (rel:x₀^256*E^2+y₀^256*R*E+z₀^256*R^2+
       x₁^256*L*E^2+y₁^256*L*R*E+z₁^256*L*R^2+
       x₂^256*L^2*E^2+y₂^256*L^2*R*E+z₂^256*L^2*R^2=0):
    x₀=0∧y₀=0∧z₀=0∧x₁=0∧y₁=0∧z₁=0∧x₂=0∧y₂=0∧z₂=0:=by
  have pw:=Power62.pow (F:=F)
  have q:=peakTri62 en dl dt dv dw dn vn wn vp vl wp wl nw ne lt nl nv nu an bn da db dd dg dh
    pa pb pj pk pm pn pc pd pg ph pu pt ll tt rv rw0
    ((pw x₀).add (pk.mul (pw x₂))) ((pw x₁).add (pj.mul (pw x₂))) (pw x₂)
    ((pw y₀).add (pk.mul (pw y₂))) ((pw y₁).add (pj.mul (pw y₂))) (pw y₂)
    ((pw z₀).add (pk.mul (pw z₂))) ((pw z₁).add (pj.mul (pw z₂))) (pw z₂) (by
      rw [ll] at rel
      linear_combination rel)
  obtain ⟨x0,x1,x2,y0,y1,y2,z0,z1,z2⟩:=q
  simp only [x2,y2,z2,mul_zero,add_zero] at x0 x1 y0 y1 z0 z1
  exact ⟨eq_zero_of_pow_eq_zero x0,eq_zero_of_pow_eq_zero y0,eq_zero_of_pow_eq_zero z0,
    eq_zero_of_pow_eq_zero x1,eq_zero_of_pow_eq_zero y1,eq_zero_of_pow_eq_zero z1,
    eq_zero_of_pow_eq_zero x2,eq_zero_of_pow_eq_zero y2,eq_zero_of_pow_eq_zero z2⟩


end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Narrow62

