import ProximityPrize.SubmissionBinaryLower.Narrow62Grid
import ProximityPrize.SubmissionBinaryLower.NarrowShift62
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Narrow62
open Polynomial B6444Field
open scoped BigOperators Classical
variable {F : Type} [Field F] [CharP F 2]
noncomputable section

private theorem Padd {a b : F[X]} (u : Power62 a) (v : Power62 b) : Power62 (a+b) :=
 mix256add u v
private theorem Pmul {a b : F[X]} (u : Power62 a) (v : Power62 b) : Power62 (a*b) :=
 mix256mul u v
private theorem Psub {a b : F[X]} (u : Power62 a) (v : Power62 b) : Power62 (a-b) := by
 rw [sub_eq_add_neg,CharTwo.neg_eq]
 exact Padd u v

private def Free (p q r s u v w z : F[X]) : Prop :=
 ∀ ⦃a b c d e f g h : F[X]⦄,
 Power62 a → Power62 b → Power62 c → Power62 d → Power62 e → Power62 f → Power62 g → Power62 h →
 a*p+b*q+c*r+d*s+e*u+f*v+g*w+h*z=0 →
 a=0∧b=0∧c=0∧d=0∧e=0∧f=0∧g=0∧h=0

private theorem baseFree {p q r s u v w z : F[X]} {k t:ℕ}
 (pn:p≠0) (dp:p.natDegree=k) (dq:q.natDegree=k+128)
 (dr:r.natDegree=k+64) (ds:s.natDegree=k+t)
 (du:u.natDegree=k+192) (dv:v.natDegree=k+128+t)
 (dw:w.natDegree=k+64+t) (dz:z.natDegree=k+192+t)
 (tp:0<t) (tl:t<64) : Free p q r s u v w z := by
 intro a b c d e f g h pa pb pc pd pe pf pg ph he
 obtain ⟨a,rfl⟩ := pa
 obtain ⟨b,rfl⟩ := pb
 obtain ⟨c,rfl⟩ := pc
 obtain ⟨d,rfl⟩ := pd
 obtain ⟨e,rfl⟩ := pe
 obtain ⟨f,rfl⟩ := pf
 obtain ⟨g,rfl⟩ := pg
 obtain ⟨h,rfl⟩ := ph
 let m:=if t=1 then 2 else 1
 have mm : m≠t ∧ 0<m ∧ m<64 := by unfold m;split <;>omega
 have nz {A : F[X]} {n:ℕ} (bd:A.natDegree=n) (pos:0<n) : A≠0 := by
  intro x;rw [x,natDegree_zero] at bd;omega
 have sep : Function.Injective (fun j:Fin 9 =>
  ![p.natDegree,q.natDegree,r.natDegree,s.natDegree,u.natDegree,v.natDegree,w.natDegree,z.natDegree,
    ((Polynomial.X:F[X])^(k+m)).natDegree] j%256) := by
   rw [dp,dq,dr,ds,du,dv,dw,dz,natDegree_X_pow]
   let T : Fin 9 → ℕ := ![0,128,64,t,192,128+t,64+t,192+t,m]
   have ih : Function.Injective T := by
    intro x y
    fin_cases x <;> fin_cases y <;> simp [T] <;> omega
   have bd (x:Fin 9):T x < 256 := by fin_cases x <;> simp [T] <;> omega
   have eq : ![k,k+128,k+64,k+t,k+192,k+128+t,k+64+t,k+192+t,k+m]=
    fun j => k+T j := by funext j;fin_cases j <;> simp [T,add_assoc]
   intro i j h
   rw [eq] at h
   change (k+T i)%256=(k+T j)%256 at h
   have := bd i
   have := bd j
   apply ih
   omega
 obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,_⟩ :=
  indep9 a b c d e f g h 0 p q r s u v w z _ ⟨pn,nz dq (by omega),nz dr (by omega),nz ds (by omega),
    nz du (by omega),nz dv (by omega),nz dw (by omega),nz dz (by omega),pow_ne_zero _ X_ne_zero⟩
    sep (by simp [he])
 simp

private theorem gram31 {A M E L T a D j : F[X]} {v:ℕ} (en:E≠0)
 (dl:L.natDegree=128) (dt:T.natDegree=64)
 (dA:A.natDegree=E.natDegree+64) (dM:M.natDegree=2*E.natDegree+v)
 (da:a.natDegree=0) (dD:D.natDegree=0) (dj:j.natDegree=0)
 (vp:0<v) (vl:v<64) :
 Free (E^3) (L*E^3) (A*E^2) (M*E)
  (L*A*E^2+a*T*E^3) (L*M*E+D*T*E^3) (A*M-a*D*T*E^3)
  (L*(A*M)+a*T*M*E+D*T*A*E^2+a*D*L*T*E^3-a*D*j*T*E^3) := by
 have nz {B : F[X]} {n:ℕ} (bd:B.natDegree=n) (pos:0<n) : B≠0 := by
  intro x;rw [x,natDegree_zero] at bd;omega
 have ln := nz dl (by decide)
 have an := nz dA (by omega)
 have mn := nz dM (by omega)
 have e2 := pow_ne_zero 2 en
 have e3 := pow_ne_zero 3 en
 have f2 := natDegree_pow E 2
 have f3 := natDegree_pow E 3
 have am := natDegree_mul an mn
 have amn := mul_ne_zero an mn
 have r1 := natDegree_mul ln e3
 have r2 := natDegree_mul an e2
 have r3 := natDegree_mul mn en
 have r4 := natDegree_mul (mul_ne_zero ln an) e2
 have r5 := natDegree_mul (mul_ne_zero ln mn) en
 have r7 := natDegree_mul ln amn
 rw [natDegree_mul ln an] at r4
 rw [natDegree_mul ln mn] at r5
 have cost {u x : F[X]} {n m : ℕ} (hu:u.natDegree≤n) (hx:x.natDegree≤m) :
   (u*x).natDegree≤n+m := natDegree_mul_le.trans (Nat.add_le_add hu hx)
 have t4 := cost (cost da.le dt.le) f3.le
 have t5 := cost (cost dD.le dt.le) f3.le
 have t6 := cost (cost (cost da.le dD.le) dt.le) f3.le
 have t71 := cost (cost (cost da.le dt.le) dM.le) (le_refl E.natDegree)
 have t72 := cost (cost (cost dD.le dt.le) dA.le) f2.le
 have t73 := cost (cost (cost (cost da.le dD.le) dl.le) dt.le) f3.le
 have t74 := cost (cost (cost (cost da.le dD.le) dj.le) dt.le) f3.le
 refine baseFree (k:=3*E.natDegree) (t:=v) e3 f3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ vp vl
 · omega
 · omega
 · omega
 · rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
 · rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
 · rw [natDegree_sub_eq_left_of_natDegree_lt (by omega)];omega
 have a1 := natDegree_add_eq_left_of_natDegree_lt (show (a*T*M*E).natDegree < (L*(A*M)).natDegree by omega)
 have a2 := natDegree_add_eq_left_of_natDegree_lt
    (show (D*T*A*E^2).natDegree < (L*(A*M)+a*T*M*E).natDegree by omega)
 have a3 := natDegree_add_eq_left_of_natDegree_lt
    (show (a*D*L*T*E^3).natDegree < (L*(A*M)+a*T*M*E+D*T*A*E^2).natDegree by omega)
 rw [natDegree_sub_eq_left_of_natDegree_lt (by omega)]
 omega


private def Linear31 (E L P Q : F[X]) : Prop :=
 ∀ ⦃x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : F[X]⦄,
   Power62 x₀ → Power62 x₁ → Power62 x₂ → Power62 x₃ →
   Power62 y₀ → Power62 y₁ → Power62 y₂ → Power62 y₃ →
   (x₀+y₀*L)*E^3+(x₁+y₁*L)*P*E^2+(x₂+y₂*L)*Q*E+(x₃+y₃*L)*P*Q=0 →
   x₀=0∧x₁=0∧x₂=0∧x₃=0∧y₀=0∧y₁=0∧y₂=0∧y₃=0

private theorem normalized31 {A M E L T a D j k : F[X]} {v:ℕ} (en:E≠0)
 (dl:L.natDegree=128) (dt:T.natDegree=64)
 (dA:A.natDegree=E.natDegree+64) (dM:M.natDegree=2*E.natDegree+v)
 (da:a.natDegree=0) (dD:D.natDegree=0) (dj:j.natDegree=0)
 (vp:0<v) (vl:v<64) (pa:Power62 a) (pD:Power62 D) (pj:Power62 j) (pk:Power62 k)
 (ll:L^2=T+j*L+k) : Linear31 E L (A+a*L*E) (M+D*L*E^2) := by
 intro x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ he
 have gram := gram31 en dl dt dA dM da dD dj vp vl
 have aq := Pmul pa q₃
 have dq := Pmul pD q₃
 have ad := Pmul pa pD
 have z := Padd (Padd (Padd (Pmul pa q₁) (Pmul pD q₂)) (Pmul ad p₃))
    (Pmul (Pmul ad pj) q₃)
 have w := Padd (Padd (Padd (Pmul pa p₁) (Pmul pD p₂)) q₀) (Pmul (Pmul ad pk) q₃)
 have ans := gram (Padd p₀ (Pmul z pk)) (Padd w (Pmul z pj))
  (Padd p₁ (Pmul dq pk)) (Padd p₂ (Pmul aq pk))
  (Padd (Padd q₁ (Pmul pD p₃)) (Pmul dq pj))
  (Padd (Padd q₂ (Pmul pa p₃)) (Pmul aq pj))
  p₃ q₃ (by
   linear_combination he -
    ((a*y₁+D*y₂+a*D*x₃+a*D*j*y₃)*E^3 +
    y₃*(a*M*E+D*A*E^2+a*D*L*E^3))*ll)
 obtain ⟨z0,z1,z2,z3,z4,z5,rfl,rfl⟩ := ans
 simp only [mul_zero,zero_mul,add_zero] at z2 z3 z4 z5
 simp only [z2,z3,z4,z5,mul_zero,zero_mul,add_zero,zero_add] at z0 z1
 exact ⟨z0,z2,z3,rfl,z1,z4,z5,rfl⟩

private theorem transfer31 {E L P Q R b c g u : F[X]}
 (nst : Linear31 E L P Q) (bn : b≠0) (pb : Power62 b) (pc : Power62 c)
 (pg : Power62 g) (pu : Power62 u)
 (eqP : P=R-c*E) (eqQ : Q=b*R^2-g*R*E+(g*c-b*u)*E^2) :
 NarrowShift62.Independent31 E R L := by
 intro a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ he
 let x₀:=a₀^256
 let x₁:=a₁^256
 let x₂:=a₂^256
 let x₃:=a₃^256
 let y₀:=b₀^256
 let y₁:=b₁^256
 let y₂:=b₂^256
 let y₃:=b₃^256
 have src : (x₀+y₀*L)*E^3+(x₁+y₁*L)*R*E^2+(x₂+y₂*L)*R^2*E+(x₃+y₃*L)*R^3=0 := by
  unfold x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃
  linear_combination he
 clear he
 have pw (x : F[X]) : Power62 (x^256) := ⟨_,rfl⟩
 have mx := Psub (Pmul pg pc) (Pmul pb pu)
 have gb := Padd pg (Pmul pc pb)
 have ms := Padd mx (Pmul pc pg)
 have bb := Pmul pb pb
 have f₃ : Power62 (b*x₃) := Pmul pb (pw _)
 have f₂ : Power62 (b*x₂+(g+c*b)*x₃) := Padd (Pmul pb (pw _)) (Pmul gb (pw _))
 have f₁ := Psub (Padd (Pmul bb (pw a₁)) (Pmul pg f₂)) (Pmul ms f₃)
 have f₀ := Padd (Psub (Padd (Pmul bb (pw a₀)) (Pmul pc f₁)) (Pmul mx f₂))
     (Pmul (Pmul pc mx) f₃)
 have g₃ : Power62 (b*y₃) := Pmul pb (pw _)
 have g₂ : Power62 (b*y₂+(g+c*b)*y₃) := Padd (Pmul pb (pw _)) (Pmul gb (pw _))
 have g₁ := Psub (Padd (Pmul bb (pw b₁)) (Pmul pg g₂)) (Pmul ms g₃)
 have g₀ := Padd (Psub (Padd (Pmul bb (pw b₀)) (Pmul pc g₁)) (Pmul mx g₂))
     (Pmul (Pmul pc mx) g₃)
 have resp := nst f₀ f₁ f₂ f₃ g₀ g₁ g₂ g₃ (by
  rw [eqP,eqQ]
  change (a₀^256 + b₀^256*L)*E^3+(a₁^256+b₁^256*L)*R*E^2+
    (x₂+y₂*L)*R^2*E+(x₃+y₃*L)*R^3=0 at src
  linear_combination b*b*src)
 obtain ⟨A0,A1,A2,A3,B0,B1,B2,B3⟩ := resp
 simp only [x₂,x₃,y₂,y₃,bn,mul_eq_zero,or_false,false_or,pow_eq_zero_iff (by decide : 256 ≠ 0)] at A3 B3
 simp only [x₂,x₃,y₂,y₃,A3,B3,zero_pow (by decide : 256 ≠ 0),mul_zero,add_zero,bn,
   mul_eq_zero,false_or,pow_eq_zero_iff (by decide : 256 ≠ 0)] at A2 B2
 simp only [x₂,x₃,y₂,y₃,A2,A3,B2,B3,zero_pow (by decide : 256 ≠ 0),mul_zero,add_zero,sub_zero,bn,
   mul_eq_zero,false_or,pow_eq_zero_iff (by decide : 256 ≠ 0)] at A1 B1
 simp only [x₂,x₃,y₂,y₃,A1,A2,A3,B1,B2,B3,zero_pow (by decide : 256 ≠ 0),mul_zero,add_zero,sub_zero,bn,
   mul_eq_zero,false_or,pow_eq_zero_iff (by decide : 256 ≠ 0)] at A0 B0
 exact ⟨A0,A1,A2,A3,B0,B1,B2,B3⟩


theorem indep31 {E L T R V W a b c d g h u j k : F[X]} {v:ℕ}
 (en:E≠0) (dl:L.natDegree=128) (dt:T.natDegree=64)
 (dv:V.natDegree=E.natDegree+v) (dw:W.natDegree≤2*E.natDegree)
 (vp:0<v) (vl:v<64) (bn:b≠0) (Dn:b*h-g≠0)
 (da:a.natDegree=0) (db:b.natDegree=0) (dd:d.natDegree=0) (dg:g.natDegree=0)
 (dh:h.natDegree=0) (dj:j.natDegree=0)
 (pa:Power62 a) (pb:Power62 b) (pj:Power62 j) (pk:Power62 k)
 (pc:Power62 c) (pd:Power62 d) (pg:Power62 g) (ph:Power62 h) (pu:Power62 u)
 (ll:L^2=T+j*L+k)
 (rv:R=V+(a*L+b*T+c)*E)
 (rw0:R^2=W+h*(V*E)+(d*L+g*T+u)*E^2) :
 NarrowShift62.Independent31 E R L := by
 let A := V+b*T*E
 let M := (b*h-g)*V*E+b*W
 let D := b*d-g*a
 have nd {p q : F[X]} (dp:p.natDegree=0) (dq:q.natDegree=0) : (p*q).natDegree=0 :=
    Nat.eq_zero_of_le_zero (natDegree_mul_le.trans (by omega))
 have sub {p q : F[X]} (dp:p.natDegree=0) (dq:q.natDegree=0) : (p-q).natDegree=0 :=
    Nat.eq_zero_of_le_zero ((natDegree_sub_le _ _).trans (by omega))
 have nD : D.natDegree=0 := sub (nd db dd) (nd dg da)
 have tn : T≠0 := by intro z;rw [z,natDegree_zero] at dt;omega
 have vn : V≠0 := by intro z;rw [z,natDegree_zero] at dv;omega
 have dA : A.natDegree=E.natDegree+64 := by
  have t := natDegree_mul (mul_ne_zero bn tn) en
  rw [natDegree_mul bn tn] at t
  unfold A
  rw [natDegree_add_eq_right_of_natDegree_lt (by omega)]
  omega
 have dM : M.natDegree=2*E.natDegree+v := by
  have t := natDegree_mul (mul_ne_zero Dn vn) en
  rw [natDegree_mul Dn vn,sub (nd db dh) dg] at t
  have u := natDegree_mul_le (p:=b) (q:=W)
  unfold M
  rw [natDegree_add_eq_left_of_natDegree_lt (by omega)]
  omega
 have base := normalized31 en dl dt dA dM da nD dj vp vl pa
   (Psub (Pmul pb pd) (Pmul pg pa)) pj pk ll
 apply transfer31 base bn pb pc pg pu
 · unfold A
   rw [rv]
   ring
 · unfold M D
   rw [rw0,rv]
   ring

end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Narrow62
