import ProximityPrize.SubmissionBinaryLower.Narrow62Eight
import ProximityPrize.SubmissionBinaryLower.NarrowShift62
set_option Elab.async false

set_option linter.all false

section UnitNarrow62LowSlope
section EarlierProof
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Narrow62
open Polynomial B6444Field
variable {F : Type} [Field F] [CharP F 2]

private theorem wlin :
    atIndex coW62 0 + coh62 * atIndex coV62 0 =
    (cod62 + cog62 * coj62) * atIndex low6 0 := by decide +kernel
private theorem tlin : atIndex coT62 0 = coj62 * atIndex low6 0 := by decide +kernel

theorem slope62 (η : BF64 →+* F) (g:F[X]) (dg:g.natDegree=0)
    (nz:C (η cod62)-(C (η cog62)+g)*C (η coj62)≠0) :
    (linear η coW62+C (η coh62)*linear η coV62+g*linear η coT62).derivative≠0 := by
  intro bad
  have e := congrArg (fun p:F[X] => p.coeff 0) bad
  rw [eq_C_of_natDegree_eq_zero dg] at nz e
  rw [CharTwo.sub_eq_add,← map_add,← map_mul,← map_add] at nz
  have non : η cod62 + (η cog62 + g.coeff 0) * η coj62 ≠ 0 :=
    fun h => nz (by rw [h,map_zero])
  have first (xs : List BF64) : (linear η xs).coeff 1 = η (atIndex xs 0) :=
    coeff_linear η xs 0
  rw [coeff_derivative, coeff_zero] at e
  simp only [Nat.cast_zero,zero_add,one_mul,mul_one,coeff_add,coeff_C_mul,first] at e
  have ww := congrArg η wlin
  simp only [map_add,map_mul] at ww
  rw [ww,tlin,map_mul] at e
  exact mul_ne_zero non ((map_ne_zero η).mpr (by decide +kernel : atIndex low6 0 ≠ 0))
    (by linear_combination e)

theorem slope262 (η : BF64 →+* F) (s:F) (sq: s^2 * η coj62=η cod62) :
    s+η coa62+η cob62*η coj62≠0 := by
  intro e
  rw [add_assoc] at e
  have ss := eq_neg_of_add_eq_zero_left e
  rw [ss,neg_sq,← map_mul,← map_add,← map_pow,← map_mul] at sq
  have absurd : (coa62 + cob62*coj62)^2 * coj62 ≠ cod62 := by
    rw [pow_two]
    decide +kernel
  exact absurd (η.injective sq)
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Narrow62
end EarlierProof

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Narrow62
open Polynomial B6444Field
variable {F : Type} [Field F] [CharP F 2]

private theorem highMismatch :
    (cod62 - cog62*coj62)*atIndex coT62 6 ≠ coj62*atIndex (sq coV62) 6 := by
  rw [CharTwo.sub_eq_add]
  decide +kernel

theorem lowSlope62 (η : BF64 →+* F) (P Q:F[X]) (dP:P.natDegree=0) (dQ:Q.natDegree=0)
    (U:F[X]) (eq:linear η coW62 + C (η coh62)*linear η coV62 +
      P*linear η coT62 + Q + U^2=0) :
    C (η cog62)+P ≠ 0 ∧ 0<(linear η coV62 + U).natDegree := by
  have ds : (U^2).derivative=0 := by
    rw [pow_two, derivative_mul, mul_comm U, CharTwo.add_self_eq_zero]
  have de := congrArg derivative eq
  rw [derivative_add,ds,add_zero,derivative_add,eq_C_of_natDegree_eq_zero dQ,
    derivative_C,add_zero,map_zero] at de
  have same : C (η cod62)=(C (η cog62)+P)*C (η coj62) := by
    by_contra mis
    exact slope62 η P dP (sub_ne_zero.mpr mis) de
  constructor
  · intro zero
    rw [zero,zero_mul] at same
    exact C_ne_zero.mpr ((map_ne_zero η).mpr (by decide +kernel : cod62 ≠ 0)) same
  rw [eq_C_of_natDegree_eq_zero dP,← map_add,← map_mul] at same
  have fixed := C_injective same
  by_contra low
  have hi : ((linear η coV62 + U)^2).coeff (2^6)=0 :=
    coeff_eq_zero_of_natDegree_lt (by rw [natDegree_pow]; omega)
  have us : U^2 = linear η coW62 + C (η coh62)*linear η coV62 +
      P*linear η coT62 + Q := by
    apply sub_eq_zero.mp
    rw [CharTwo.sub_eq_add,add_comm,eq]
  have vs : (linear η coV62)^2=linear η (sq coV62) :=
    (B6444Field.lsq (C.comp η) coV62 Polynomial.X).symm
  have w0 : (linear η coW62).coeff (2^6)=0 :=
    coeff_eq_zero_of_natDegree_lt ((linear_degree_le η coW62 4 (by decide)).trans_lt (by decide))
  have v0 : (linear η coV62).coeff (2^6)=0 :=
    coeff_eq_zero_of_natDegree_lt ((linear_degree_le η coV62 5 (by decide)).trans_lt (by decide))
  have q0 : Q.coeff (2^6)=0 := coeff_eq_zero_of_natDegree_lt (by rw [dQ]; decide)
  rw [add_pow_char _ _ 2,vs,us,eq_C_of_natDegree_eq_zero dP] at hi
  simp only [coeff_add,coeff_C_mul,w0,v0,q0,mul_zero,zero_add,add_zero,coeff_linear] at hi
  have rel : η (atIndex (sq coV62) 6)=P.coeff 0 * η (atIndex coT62 6) := by
    apply sub_eq_zero.mp
    rw [CharTwo.sub_eq_add]
    exact hi
  apply highMismatch
  apply η.injective
  rw [map_mul,map_sub,map_mul,map_mul,rel,fixed]
  ring

end ProximityPrize.SubmissionBinaryLower.B6444Jet.Narrow62
end UnitNarrow62LowSlope

section UnitNarrow62Tall
section EarlierProof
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
end EarlierProof

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7500
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Narrow62
open Polynomial B6444Field B6407SeedResidue
open scoped BigOperators Classical
variable {F : Type} [Field F] [CharP F 2]
noncomputable section

private theorem drop62 (A B : F[X]) (hb:0<B.natDegree) :
    ∃ K:F[X], K.natDegree=0 ∧ (A-K*B).natDegree≤A.natDegree ∧ (A-K*B).natDegree≠B.natDegree ∧
       ((A-K*B)=A ∨ (A-K*B).natDegree<B.natDegree) := by
  by_cases eq:A.natDegree=B.natDegree
  · let K:=C (A.leadingCoeff/B.leadingCoeff)
    have b:B≠0:=by intro e;rw[e,natDegree_zero] at hb;omega
    have r:(A-K*B).coeff B.natDegree=0:=by
      unfold K
      rw[coeff_sub,coeff_C_mul,←eq,coeff_natDegree,eq,coeff_natDegree,
        div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr b),sub_self]
    have l:(A-K*B).natDegree≤A.natDegree:=
      (natDegree_sub_le _ _).trans (max_le le_rfl ((natDegree_C_mul_le ..).trans eq.ge))
    have n:(A-K*B).natDegree≠B.natDegree:=by
      intro h
      rw[←h,coeff_natDegree,leadingCoeff_eq_zero] at r
      rw [r,natDegree_zero] at h
      omega
    exact ⟨K,natDegree_C _,l,n,.inr (by omega)⟩
  exact ⟨0,by simp,by simp,by simpa using eq,Or.inl (by simp)⟩

private theorem dropRight62 (A B D:F[X]) (hb:0<B.natDegree) (hd:0<D.natDegree)
    (h:D.natDegree<B.natDegree) :
    ∃ K J:F[X], K.natDegree=0 ∧ J.natDegree=0 ∧ (A-K*B-J*D).natDegree≤A.natDegree ∧
       (A-K*B-J*D).natDegree≠B.natDegree ∧ (A-K*B-J*D).natDegree≠D.natDegree := by
  obtain ⟨K,k,kl,kn,_⟩:=drop62 A B hb
  obtain ⟨J,j,jl,jn,t⟩:=drop62 (A-K*B) D hd
  refine ⟨K,J,k,j,jl.trans kl,?_,jn⟩
  rcases t with t | t
  · rw[t];exact kn
  omega

theorem dropTwo62 (A B D:F[X]) (hb:0<B.natDegree) (hd:0<D.natDegree)
    (h:D.natDegree≠B.natDegree) :
    ∃ K J:F[X], K.natDegree=0 ∧ J.natDegree=0 ∧ (A-K*B-J*D).natDegree≤A.natDegree ∧
       (A-K*B-J*D).natDegree≠B.natDegree ∧ (A-K*B-J*D).natDegree≠D.natDegree := by
  rcases lt_or_gt_of_ne h with lt|gt
  · exact dropRight62 A B D hb hd lt
  obtain ⟨J,K,j,k,t,b,d⟩:=dropRight62 A D B hd hb gt
  refine ⟨K,J,k,j,?_⟩
  rw[sub_right_comm]
  exact ⟨t,d,b⟩

theorem constpow62 [IsAlgClosed F] {A:F[X]} (d:A.natDegree=0) : Power62 A := by
  rw [eq_C_of_natDegree_eq_zero d]
  obtain ⟨q,e⟩ := IsAlgClosed.exists_pow_nat_eq (A.coeff 0) (n:=256) (by decide)
  exact ⟨C q, by rw [←map_pow,e]⟩

private theorem low32 (η:BF64 →+* F) {e p K A B J:F[X]}
    (he:0<e.natDegree) (cop:IsCoprime p e)
    (k:K.natDegree=0) (a:A.natDegree=0) (b:B.natDegree=0) (j:J.natDegree=0)
    (V W:F[X]) (v:V=e*linear η coV62+p-K*e)
    (w:W=e^2*linear η coW62+p^2-C (η coh62)*p*e-A*(linear η coT62*e^2)-B*(V*e)-J*e^2)
    (low:W.natDegree<e.natDegree):
    C (η coh62)+B=0 ∧ C (η cog62)+A≠0 ∧ e.natDegree<V.natDegree := by
  obtain ⟨U,R,rl,eq⟩:=decompose62 e p he
  have en:e≠0:=by intro z;rw[z,natDegree_zero] at he;omega
  have rn:R≠0:=by
    intro z
    have nd:e∣p:=⟨U,by rw[←eq,z,zero_add]⟩
    have uni:=cop.isUnit_of_dvd' nd (dvd_refl e)
    have:=natDegree_eq_zero_of_isUnit uni
    omega
  let H:=C (η coh62)+B
  let P:=linear η coW62+U^2-C (η coh62)*U-A*linear η coT62-B*(linear η coV62+U-K)-J
  have id:W=e^2*P+(R^2-H*R*e):=by
    rw[w,v,←eq,add_pow_char _ _ 2];unfold H P;ring
  have dh:H.natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le (natDegree_C _).le b.le))
  have dv:(R^2-H*R*e).natDegree<2*e.natDegree:=by
    have dn:=(natDegree_mul_le (p:=H*R) (q:=e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
    apply lt_of_le_of_lt (natDegree_sub_le _ _)
    rw [natDegree_pow]
    omega
  have pz:P=0:=by
    by_contra hp
    have d:=natDegree_mul (pow_ne_zero 2 en) hp
    rw[natDegree_pow] at d
    rw[id,natDegree_add_eq_left_of_natDegree_lt (by omega)] at low
    omega
  have hz:H=0:=by
    by_contra hn
    have d:=natDegree_mul (mul_ne_zero hn rn) en
    rw[natDegree_mul hn rn,dh] at d
    have:=natDegree_pow R 2
    rw[id,pz,mul_zero,zero_add,natDegree_sub_eq_right_of_natDegree_lt (by omega)] at low
    omega
  have eb:B=C (η coh62):=by
    rw [eq_neg_of_add_eq_zero_right hz,CharTwo.neg_eq]
  have q:linear η coW62+C (η coh62)*linear η coV62+A*linear η coT62+(J+B*K)+U^2=0:=by
    unfold P at pz
    rw[eb] at pz ⊢
    simp only[sub_eq_add_neg,CharTwo.neg_eq] at pz
    linear_combination pz-C (η coh62)*U*CharTwo.two_eq_zero (R:=F[X])
  have lowj:(J+B*K).natDegree=0:=Nat.eq_zero_of_le_zero
    ((natDegree_add_le _ _).trans (max_le j.le (natDegree_mul_le.trans (by omega))))
  obtain ⟨n,t⟩:=lowSlope62 η A (J+B*K) a lowj U q
  refine ⟨hz,n,?_⟩
  have deg:0<(linear η coV62+U-K).natDegree:=by
    rw[natDegree_sub_eq_left_of_natDegree_lt (by omega)];exact t
  have pn:linear η coV62+U-K≠0:=by intro z;rw[z,natDegree_zero] at deg;omega
  have dm:=natDegree_mul en pn
  have ve:V=e*(linear η coV62+U-K)+R:=by
    rw[v,←eq];ring
  rw[ve,natDegree_add_eq_left_of_natDegree_lt (by omega)]
  omega

private theorem sparse32 (η:BF64 →+* F) (A:F[X]) (ha:A.natDegree=0) :
    let P:=(linear η coV62)^2-A*linear η coT62
    P.natDegree≤32 ∨ 64≤P.natDegree:=by
  intro P
  by_cases h:P.natDegree≤32
  · exact Or.inl h
  right
  have nz:P≠0:=by intro eq;rw[eq,natDegree_zero] at h;omega
  have k:P.coeff P.natDegree≠0:=by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr nz
  have se:(linear η coV62)^2=linear η (B6444Field.sq coV62):=by
    unfold linear;rw[lsq]
  have s:Sparse P:=by
    intro n hn nn
    unfold P at nn
    rw[se,coeff_sub,eq_C_of_natDegree_eq_zero ha,coeff_C_mul] at nn
    by_cases x:(linear η (B6444Field.sq coV62)).coeff n=0
    · exact sparse_linear η coT62 n hn (by intro t;rw[x,t,mul_zero,sub_zero] at nn;contradiction)
    exact sparse_linear _ _ _ hn x
  obtain ⟨j,hj⟩:=s _ (by omega) k
  rcases le_or_gt j 5 with l|l
  · have:=Nat.pow_le_pow_right (by decide:0<2) l
    omega
  have:=Nat.pow_le_pow_right (by decide:0<2) (show 6≤j by omega)
  omega

private theorem bound32 (η:BF64 →+* F) {e p K A B J:F[X]}
    (en:e≠0) (gap:p.natDegree=e.natDegree+32)
    (k:K.natDegree=0) (a:A.natDegree=0) (b:B.natDegree=0) (j:J.natDegree=0)
    (V W:F[X]) (v:V=e*linear η coV62+p-K*e)
    (w:W=e^2*linear η coW62+p^2-C (η coh62)*p*e-A*(linear η coT62*e^2)-B*(V*e)-J*e^2)
    (d:W.natDegree<2*e.natDegree+64) (q:V.natDegree≤e.natDegree):
    W.natDegree≤2*e.natDegree+32:=by
  let P:=(linear η coV62)^2-A*linear η coT62
  let R:=e^2*linear η coW62+(V+K*e)^2-C (η coh62)*p*e-B*(V*e)-J*e^2
  have id:W=P*e^2+R:=by
    unfold P R
    rw[w,v,sub_add_cancel,add_pow_char _ _ 2]
    linear_combination -(linear η coV62*e)^2*CharTwo.two_eq_zero (R:=F[X])
  have dw:(linear η coW62).natDegree≤16:=linear_degree_le η coW62 4 (by decide)
  have de:=natDegree_pow e 2
  have d1:(K*e).natDegree≤e.natDegree:=natDegree_mul_le.trans (by omega)
  have d2:(V+K*e).natDegree≤e.natDegree:=(natDegree_add_le _ _).trans (max_le q d1)
  have dr:R.natDegree≤2*e.natDegree+32:=by
    unfold R
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
      (max_le ((natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans
        (max_le (natDegree_mul_le.trans (by omega)) ?_)) ?_)) ?_)) (natDegree_mul_le.trans (by omega)))
    · rw[natDegree_pow];omega
    · exact natDegree_mul_le.trans ((Nat.add_le_add (natDegree_C_mul_le _ _) le_rfl).trans (by omega))
    · exact natDegree_mul_le.trans ((Nat.add_le_add le_rfl natDegree_mul_le).trans (by omega))
  rcases sparse32 η A a with x|x
  · change P.natDegree≤32 at x
    rw[id]
    exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) dr)
  change 64≤P.natDegree at x
  have pn:P≠0:=by intro t;rw[t,natDegree_zero] at x;omega
  have d3:=natDegree_mul pn (pow_ne_zero 2 en)
  rw[id,natDegree_add_eq_left_of_natDegree_lt (by omega)] at d
  omega

theorem thirtytwo62 [IsAlgClosed F] (η:BF64 →+* F) {e p:F[X]} (en:e≠0) (cop:IsCoprime p e)
    (lo:8192 < max (256 * e.natDegree + 128) (256 * p.natDegree))
    (hi:max e.natDegree p.natDegree ≤ 55) (gap:p.natDegree=e.natDegree+32) :
    NarrowShift62.Independent e (e*linear η high6+p) (linear η low6) ∨
      (12288≤256*p.natDegree ∧ NarrowShift62.Independent31 e (e*linear η high6+p) (linear η low6)):=by
  obtain ⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,
    dt,dv0,dw0,dn,an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,
    ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=coordExplicit62 η
  let L:=linear η low6
  let R:=e*linear η high6+p
  have dl:L.natDegree=128:=linear_degree η low6 7 degreeCheck67low6.1 degreeCheck67low6.2
  have dj:j.natDegree=0:=by rw[ej,natDegree_C]
  have he:0<e.natDegree:=by omega
  have wt:=pow_ne_zero 2 en
  have e2:=natDegree_pow e 2
  obtain ⟨K,dK,dv,nv,_⟩:=drop62 (e*V₀+p) e he
  let V:=e*V₀+p-K*e
  change V.natDegree≠e.natDegree at nv
  have dv1:V.natDegree≤e.natDegree+32:=
    dv.trans ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) gap.le))
  have vn:V≠0:=by
    intro vz
    have nd:e∣p:=⟨K-V₀,by unfold V at vz;linear_combination vz⟩
    have uni:=cop.isUnit_of_dvd' nd (dvd_refl e)
    have:=natDegree_eq_zero_of_isUnit uni
    omega
  have t0:T≠0:=by intro z;rw[z,natDegree_zero] at dt;omega
  have td:=natDegree_mul t0 wt
  let W₁:=e^2*W₀+p^2-h*p*e
  have ds:W₁.natDegree≤2*e.natDegree+64:=by
    unfold W₁
    have:=natDegree_pow p 2
    apply (natDegree_sub_le _ _).trans
    exact max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by omega)) (by omega)))
      (natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega)))
  obtain ⟨A,dA,la,na,_⟩:=drop62 W₁ (T*e^2) (by omega)
  have dw1:(W₁-A*(T*e^2)).natDegree<2*e.natDegree+64:=by omega
  have dve:=natDegree_mul vn en
  obtain ⟨B,J,dB,dJ,lw,ne,nu⟩:=dropTwo62 (W₁-A*(T*e^2)) (V*e) (e^2)
    (by omega) (by omega) (by omega)
  let W:=W₁-A*(T*e^2)-B*(V*e)-J*e^2
  have nw:W.natDegree<2*e.natDegree+64:=lw.trans_lt dw1
  change W.natDegree≠(V*e).natDegree at ne
  change W.natDegree≠(e^2).natDegree at nu
  have wn:W≠0:=by
    intro wz
    have nd:e∣p^2:=⟨-e*W₀+h*p+A*T*e+B*V+J*e,by unfold W W₁ at wz;linear_combination wz⟩
    have uni:=cop.pow_left (m:=2)
    have:=natDegree_eq_zero_of_isUnit (uni.isUnit_of_dvd' nd (dvd_refl e))
    omega
  have pv:V=e*linear η coV62+p-K*e:=by rw[←eV]
  have pw:W=e^2*linear η coW62+p^2-C (η coh62)*p*e-A*(linear η coT62*e^2)-B*(V*e)-J*e^2:=by
    rw[←eW,←eh,←eT]
  have rv:R=V+(a*L+b*T+(c+K))*e:=by
    unfold V L R
    rw[rr]
    ring
  have rw0:R^2=W+(h+B)*(V*e)+(d*L+(g+A)*T+(u+J+h*K))*e^2:=by
    unfold W W₁ V L R
    rw[add_pow_char _ _ 2,mul_pow,ss]
    ring
  have ph':Power62 (h+B):=mix256add ph (constpow62 dB)
  have pg':Power62 (g+A):=mix256add pg (constpow62 dA)
  have pc':Power62 (c+K):=mix256add pc (constpow62 dK)
  have pu':Power62 (u+J+h*K):=mix256add (mix256add pu (constpow62 dJ)) (mix256mul ph (constpow62 dK))
  have dh':(h+B).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le))
  have dg':(g+A).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dg.le dA.le))
  by_cases big:2*e.natDegree<W.natDegree+32
  · left
    have lt:W.natDegree<V.natDegree+e.natDegree+64:=by
      by_cases q:V.natDegree≤e.natDegree
      · have:=bound32 η en gap dK dA dB dJ V W pv pw nw q;omega
      omega
    exact peakOuter62 en dl dt (V:=V) (W:=W) rfl rfl dn vn wn (by omega) (by omega) big
      (by omega) (by omega) (by omega) lt (by omega) (by omega) (by omega)
      an bn da db dd dg' dh' pa pb pj pk pm pn pc' pd pg' ph' pu' pt ll tt rv rw0
  right
  obtain ⟨hz,gn,q⟩:=low32 η he cop dK dA dB dJ V W pv pw (by omega)
  rw[←eh] at hz
  rw[←eg] at gn
  have D:b*(h+B)-(g+A)≠0:=by rw[hz,mul_zero,zero_sub];exact neg_ne_zero.mpr gn
  refine ⟨by omega,?_⟩
  exact indep31 (v:=V.natDegree-e.natDegree) en dl dt (V:=V) (W:=W) (by omega)
    (by omega) (by omega) (by omega) bn D da db dd dg' dh' dj pa pb pj pk pc' pd pg' ph' pu' ll rv rw0

end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Narrow62
end UnitNarrow62Tall

section UnitNarrow62Sixteen
section EarlierProof
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Narrow62
open Polynomial B6444Field
open scoped BigOperators Classical
variable {F : Type} [Field F] [CharP F 2]
noncomputable section

private def obstruction16 {K : Type} [Field K] (h w₀ w₁ w₂ w₃ w₄ w₅ : K) :=
 ((((w₀^2+h^2*w₁)^2+h^6*w₂)^2+h^14*w₃)^2+h^30*w₄)^2+h^62*w₅

private def at16 (i:ℕ) :=
 cob62^2 * atIndex coW62 i + cob62*(cog62+cob62*coh62)*atIndex coV62 i

private theorem bad16Num :
 obstruction16 cog62 (at16 0) (at16 1) (at16 2) (at16 3) (at16 4) (at16 5) ≠ 0 := by decide +kernel

private theorem vanish16 (h x₀ x₁ x₂ x₃ x₄ : F) :
 obstruction16 h (h*x₀) (x₀^2+h*x₁) (x₁^2+h*x₂) (x₂^2+h*x₃) (x₃^2+h*x₄) (x₄^2)=0 := by
 unfold obstruction16
 have h1 : (h*x₀)^2+h^2*(x₀^2+h*x₁)=h^3*x₁ := by
  rw [mul_pow,mul_add,←add_assoc,CharTwo.add_self_eq_zero];ring
 have h2 : (h^3*x₁)^2+h^6*(x₁^2+h*x₂)=h^7*x₂ := by
  rw [mul_pow,←pow_mul,show 3*2=6 by decide,mul_add,←add_assoc,CharTwo.add_self_eq_zero];ring
 have h3 : (h^7*x₂)^2+h^14*(x₂^2+h*x₃)=h^15*x₃ := by
  rw [mul_pow,←pow_mul,show 7*2=14 by decide,mul_add,←add_assoc,CharTwo.add_self_eq_zero];ring
 have h4 : (h^15*x₃)^2+h^30*(x₃^2+h*x₄)=h^31*x₄ := by
  rw [mul_pow,←pow_mul,show 15*2=30 by decide,mul_add,←add_assoc,CharTwo.add_self_eq_zero];ring
 rw [h1,h2,h3,h4,mul_pow,←pow_mul,show 31*2=62 by decide,CharTwo.add_self_eq_zero]

private theorem obstruct16 (η : BF64 →+* F) (A : F[X]) (da : A.natDegree≤16)
    {H:F[X]} (eq:C (η cob62)*H=C (η cog62)) :
 0 < (linear η coW62-(H-C (η coh62))*linear η coV62+A^2-H*A).natDegree := by
 by_contra! lo
 let auxA:=C (η cob62)*A
 have dz:auxA.natDegree≤16:=(natDegree_C_mul_le _ _).trans da
 have k:=natDegree_mul_le (p:=(C (η cob62))^2)
   (q:=linear η coW62-(H-C (η coh62))*linear η coV62+A^2-H*A)
 rw[natDegree_pow,natDegree_C] at k
 have v:(C (η cob62))^2*(linear η coW62-(H-C (η coh62))*linear η coV62+A^2-H*A)=
    C (η (cob62^2))*linear η coW62+C (η (cob62*(cog62+cob62*coh62)))*linear η coV62+auxA^2+C (η cog62)*auxA := by
   simp only[auxA,sub_eq_add_neg,CharTwo.neg_eq,map_pow,map_mul,map_add]
   rw[←eq]
   ring
 rw[v] at k
 have step (n : ℕ) : η (at16 n) = (auxA^2).coeff (2^n) + η cog62*auxA.coeff (2^n) := by
  have hi := coeff_eq_zero_of_natDegree_lt (n:=2^n) (k.trans_lt (by have := (show 0 < (2:ℕ)^n by positivity);omega))
  rw [coeff_add,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,coeff_linear,coeff_linear] at hi
  rw [at16,map_add,map_mul,map_mul]
  rw[add_assoc] at hi
  exact (eq_neg_of_add_eq_zero_left hi).trans (CharTwo.neg_eq _)
 have no := (map_ne_zero η).mpr bad16Num
 simp only [obstruction16,map_add,map_mul,map_pow,step,coeffSquare62] at no
 apply no
 norm_num [coeff_eq_zero_of_natDegree_lt (dz.trans_lt (show 16<32 by decide))]
 exact vanish16 _ _ _ _ _ _

theorem degree16 (η : BF64 →+* F) {e p:F[X]} (he : 0<e.natDegree)
    (dp : p.natDegree ≤ e.natDegree+16) {H:F[X]} (eq:C (η cob62)*H=C (η cog62)) :
 2*e.natDegree < (e^2*linear η coW62+p^2-C (η coh62)*p*e-(H-C (η coh62))*(e*linear η coV62+p)*e).natDegree := by
 obtain ⟨A,B,bl,ef⟩ := decompose62 e p he
 have en : e≠0 := by intro z;rw [z,natDegree_zero] at he;omega
 have da := quotBound62 A B e p _ en dp bl.le ef
 have o := obstruct16 η A da eq
 have nz : linear η coW62-(H-C (η coh62))*linear η coV62+A^2-H*A ≠0 := by
  intro z;rw [z,natDegree_zero] at o;omega
 have h := natDegree_mul (pow_ne_zero 2 en) nz
 rw [natDegree_pow] at h
 have b0:η cob62≠0:=(map_ne_zero η).mpr (by decide +kernel)
 have d:=congrArg natDegree eq
 rw[natDegree_C_mul b0,natDegree_C] at d
 have t : (B^2-H*B*e).natDegree≤2*e.natDegree := by
   apply (natDegree_sub_le _ _).trans
   rw [natDegree_pow]
   exact max_le (by omega) (natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega)))
 have eq' : e^2*linear η coW62+p^2-C (η coh62)*p*e-(H-C (η coh62))*(e*linear η coV62+p)*e=
   e^2*(linear η coW62-(H-C (η coh62))*linear η coV62+A^2-H*A)+(B^2-H*B*e) := by
  rw [← ef,add_pow_char _ _ 2];ring
 rw [eq',natDegree_add_eq_left_of_natDegree_lt (by omega)]
 omega

end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Narrow62
end EarlierProof

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7500
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Narrow62
open Polynomial B6444Field B6407SeedResidue
open scoped BigOperators Classical
variable {F : Type} [Field F] [CharP F 2]
noncomputable section


private theorem low16 (η:BF64 →+* F) {e p B J:F[X]}
    (he:0<e.natDegree) (cop:IsCoprime p e)
    (b:B.natDegree=0) (j:J.natDegree=0)
    (V W:F[X]) (v:V=e*linear η coV62+p)
    (w:W=e^2*linear η coW62+p^2-C (η coh62)*p*e-B*(V*e)-J*e^2) :
    e.natDegree≤W.natDegree := by
  by_contra! low
  obtain ⟨U,R,rl,eq⟩:=decompose62 e p he
  have en:e≠0:=by intro z;rw[z,natDegree_zero] at he;omega
  have rn:R≠0:=by
    intro z
    have nd:e∣p:=⟨U,by rw[←eq,z,zero_add]⟩
    have uni:=cop.isUnit_of_dvd' nd (dvd_refl e)
    have:=natDegree_eq_zero_of_isUnit uni
    omega
  let H:=C (η coh62)+B
  let P:=linear η coW62+U^2-C (η coh62)*U-B*(linear η coV62+U)-J
  have id:W=e^2*P+(R^2-H*R*e):=by
    rw[w,v,←eq,add_pow_char _ _ 2];unfold H P;ring
  have dh:H.natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le (natDegree_C _).le b.le))
  have dv:(R^2-H*R*e).natDegree<2*e.natDegree:=by
    have dn:=(natDegree_mul_le (p:=H*R) (q:=e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
    apply lt_of_le_of_lt (natDegree_sub_le _ _)
    rw [natDegree_pow]
    omega
  have pz:P=0:=by
    by_contra hp
    have d:=natDegree_mul (pow_ne_zero 2 en) hp
    rw[natDegree_pow] at d
    rw[id,natDegree_add_eq_left_of_natDegree_lt (by omega)] at low
    omega
  have hz:H=0:=by
    by_contra hn
    have d:=natDegree_mul (mul_ne_zero hn rn) en
    rw[natDegree_mul hn rn,dh] at d
    have:=natDegree_pow R 2
    rw[id,pz,mul_zero,zero_add,natDegree_sub_eq_right_of_natDegree_lt (by omega)] at low
    omega
  have eb:B=C (η coh62):=by
    rw [eq_neg_of_add_eq_zero_right hz,CharTwo.neg_eq]
  have q:linear η coW62+C (η coh62)*linear η coV62+0*linear η coT62+J+U^2=0:=by
    unfold P at pz
    rw[eb] at pz
    simp only[sub_eq_add_neg,CharTwo.neg_eq] at pz
    linear_combination pz-C (η coh62)*U*CharTwo.two_eq_zero (R:=F[X])

  have ds : (U^2).derivative=0 := by
    rw [pow_two,derivative_mul,mul_comm U,CharTwo.add_self_eq_zero]
  have de := congrArg derivative q
  rw [derivative_add,ds,add_zero,derivative_add,eq_C_of_natDegree_eq_zero j,
    derivative_C,add_zero,map_zero] at de
  apply slope62 η 0 natDegree_zero _ de
  rw [add_zero,←map_mul,←map_mul,←map_sub,←map_sub]
  exact C_ne_zero.mpr ((map_ne_zero η).mpr (by rw [CharTwo.sub_eq_add];decide +kernel))

theorem sixteen62 [IsAlgClosed F] (η:BF64 →+* F) {e p:F[X]} (en:e≠0) (cop:IsCoprime p e)
    (lo:8192 < max (256 * e.natDegree + 128) (256 * p.natDegree))
    (_hi:max e.natDegree p.natDegree ≤ 55) (gap:p.natDegree=e.natDegree+16) :
    NarrowShift62.Independent e (e*linear η high6+p) (linear η low6) ∨
      (12288≤256*p.natDegree ∧ NarrowShift62.Independent31 e (e*linear η high6+p) (linear η low6)):=by
  obtain ⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,
    dt,dv0,dw0,dn,an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,
    ll,tt,rr,ss,eT,eV,eW,eN,ea,eb,ej,ek,em,en0,ec,ed,eg,eh,eu,et⟩:=coordExplicit62 η
  let L:=linear η low6
  let R:=e*linear η high6+p
  have dl:L.natDegree=128:=linear_degree η low6 7 degreeCheck67low6.1 degreeCheck67low6.2
  have dj:j.natDegree=0:=by rw[ej,natDegree_C]
  have he:0<e.natDegree:=by omega
  have wt:=pow_ne_zero 2 en
  have e2:=natDegree_pow e 2

  let V:=e*V₀+p
  have nz : V₀≠0 := by intro z;rw [z,natDegree_zero] at dv0;omega
  have dv : V.natDegree=e.natDegree+32 := by
    have k:=natDegree_mul en nz
    unfold V
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega)]
    omega
  have vn:V≠0:=by intro z;rw[z,natDegree_zero] at dv;omega
  let W₁:=e^2*W₀+p^2-h*p*e
  have ds:W₁.natDegree≤2*e.natDegree+32:=by
    unfold W₁
    have:=natDegree_pow p 2
    apply (natDegree_sub_le _ _).trans
    exact max_le ((natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by omega)) (by omega)))
      (natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega)))

  have dve:=natDegree_mul vn en
  obtain ⟨B,J,dB,dJ,lw,ne,nu⟩:=dropTwo62 W₁ (V*e) (e^2)
    (by omega) (by omega) (by omega)
  let W:=W₁-B*(V*e)-J*e^2
  have nw:W.natDegree≤2*e.natDegree+32:=lw.trans ds
  change W.natDegree≠(V*e).natDegree at ne
  change W.natDegree≠(e^2).natDegree at nu
  have pv:V=e*linear η coV62+p:=by rw[←eV]
  have pw:W=e^2*linear η coW62+p^2-C (η coh62)*p*e-B*(V*e)-J*e^2:=by
    rw[←eW,←eh]
  have low:=low16 η he cop dB dJ V W pv pw
  have wn:W≠0:=by intro wz;rw[wz,natDegree_zero] at low;omega
  have rv:R=V+(a*L+b*T+c)*e:=by
    unfold V L R
    rw[rr]
    ring
  have rw0:R^2=W+(h+B)*(V*e)+(d*L+g*T+(u+J))*e^2:=by
    unfold W W₁ V L R
    rw[add_pow_char _ _ 2,mul_pow,ss]
    ring
  have ph':Power62 (h+B):=mix256add ph (constpow62 dB)
  have pu':Power62 (u+J):=mix256add pu (constpow62 dJ)
  have dh':(h+B).natDegree=0:=Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (max_le dh.le dB.le))
  by_cases big:2*e.natDegree<W.natDegree+32
  · left
    exact peakOuter62 en dl dt (V:=V) (W:=W) rfl rfl dn vn wn (by omega) (by omega) big
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      an bn da db dd dg dh' pa pb pj pk pm pn pc pd pg ph' pu' pt ll tt rv rw0
  right
  have D:b*(h+B)-g≠0:=by
    intro z
    have eq:=sub_eq_zero.mp z
    rw[eb,eg] at eq
    have big':=degree16 η he gap.le eq
    have eq' : e^2*linear η coW62+p^2-C (η coh62)*p*e-((h+B)-C (η coh62))*(e*linear η coV62+p)*e =
        W+J*e^2 := by rw[←eh,pw,pv,←eh];ring
    rw [eq'] at big'
    have t:(W+J*e^2).natDegree≤2*e.natDegree:=
      (natDegree_add_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans (by omega)))
    omega
  refine ⟨by omega,?_⟩
  exact indep31 en dl dt dv (W:=W) (by omega) (by decide) (by decide)
    bn D da db dd dg dh' dj pa pb pj pk pc pd pg ph' pu' ll rv rw0

end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Narrow62
end UnitNarrow62Sixteen

section UnitNarrow62
set_option autoImplicit false
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open Polynomial B6444Field B6407SeedResidue
open scoped BigOperators Classical
noncomputable section
namespace Narrow62
variable {F : Type} [Field F]

section StratumAndPrice62
variable [CharP F 2]

variable {S : Source F} {p : F[X]} (η : BF64 →+* F)
local notation "Hi" => linear η high6
local notation "Lo" => linear η low6
attribute [local irreducible] linear

theorem dualLayers1 (f : Frame S 256 8192 Hi Lo p)
    (k c n r M : ℕ)
    (cc : max S.e.natDegree p.natDegree ≤ c)
    (pos : 0 < r) (low : r ≤ 256)
    (high : k + 8192 + n * S.U.natDegree < (M + 1) * r)
    (count : (c + k + 1) * r < (n + 1) * (2 * (k + 1)))
    (pass : ∀ A1 A0 : F[X], A1.natDegree ≤ k → A0.natDegree ≤ k →
      S.U ∣ A1 * Hi + A0 → A1 = 0 ∧ A0 = 0) : Cut S M := by
  have dh : (Hi).natDegree = 8192 := linear_degree η high6 13 degreeCheck67high6.1 degreeCheck67high6.2
  obtain ⟨e0,e1⟩:=f.hiAxis61 dh (by decide) c cc
  obtain ⟨_, _, pu, pv⟩ := f.pack (le_refl _)
  have dv : (S.e ^ S.ℓ).natDegree ≤ S.U.natDegree := by rw [natDegree_pow, f.len, f.top]; omega
  let u := S.e ^ S.ℓ
  let B (z : Fin (n + 1) × Fin 2 × Fin (k + 1)) : F[X] :=
    Hi ^ z.2.1.val * Polynomial.X ^ z.2.2.val * u ^ z.1.val * S.U ^ (n - z.1.val)
  have pk (z : Fin (n + 1) × Fin 2 × Fin (k + 1)) : Packed S 1 (n * S.ℓ) (c + k) (B z) := by
    have p1 : Packed S 1 0 c (Hi ^ z.2.1.val) := by
      have hz : z.2.1.val = 0 ∨ z.2.1.val = 1 := by omega
      rcases hz with h0 | h1
      · rw [h0, pow_zero]; exact e0
      · rw [h1, pow_one]; exact e1
    have p2 : Packed S 1 0 (c + k) (Hi ^ z.2.1.val * Polynomial.X ^ z.2.2.val) :=
      (p1.shift z.2.2.val).raise (by have := z.2.2.isLt; omega)
    have q := (p2.mul (pv.pow z.1.val)).mul (pu.pow (n - z.1.val))
    simp only [mul_zero, add_zero, zero_add] at q
    rw [← add_mul, Nat.add_sub_of_le (show z.1.val ≤ n by omega)] at q
    exact q
  have top (z : Fin (n + 1) × Fin 2 × Fin (k + 1)) : (B z).natDegree ≤ k + 8192 + n * S.U.natDegree := by
    have d1 : z.2.1.val ≤ 1 := by omega
    have d2 : z.2.2.val ≤ k := by have := z.2.2.isLt; omega
    apply natDegree_mul_le.trans
    apply (Nat.add_le_add natDegree_mul_le le_rfl).trans
    rw [add_assoc]
    refine Nat.add_le_add ?_ ?_
    · apply natDegree_mul_le.trans
      rw [natDegree_pow, dh, natDegree_X_pow]
      omega
    · have h1 : (u ^ z.1.val).natDegree ≤ z.1.val * S.U.natDegree := by
        rw [natDegree_pow]; exact Nat.mul_le_mul_left _ dv
      have h2 : (S.U ^ (n - z.1.val)).natDegree ≤ (n - z.1.val) * S.U.natDegree := by
        rw [natDegree_pow]
      apply le_trans (Nat.add_le_add h1 h2)
      rw [← add_mul, Nat.add_sub_of_le (show z.1.val ≤ n by omega)]
  have inj (w : Fin (n + 1) × Fin 2 × Fin (k + 1) → F) (ne : w ≠ 0) : (∑ z, C (w z) * B z) ≠ 0 := by
    let rA (j : Fin (n + 1)) (b : Fin 2) : F[X] := row (fun t => w (j, b, t))
    let W (j : Fin (n + 1)) : F[X] := rA j 1 * Hi + rA j 0
    have hW (j : Fin (n + 1)) (hd : S.U ∣ W j) : rA j 1 = 0 ∧ rA j 0 = 0 :=
      pass (rA j 1) (rA j 0) (row_deg _) (row_deg _) hd
    have hpass (j : Fin (n + 1)) (hd : S.U ∣ W j) : W j = 0 := by
      obtain ⟨h1, h0⟩ := hW j hd
      simp [W, h1, h0]
    intro zero
    have hsum : (∑ j : Fin (n + 1), W j * u ^ j.val * S.U ^ (n - j.val)) = 0 := by
      rw [← zero, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro j _
      rw [Fintype.sum_prod_type, Fin.sum_univ_two]
      have mk (b : Fin 2) :
          (∑ t : Fin (k + 1), C (w (j, b, t)) * B (j, b, t)) =
            rA j b * Hi ^ b.val * u ^ j.val * S.U ^ (n - j.val) := by
        unfold rA row
        rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro t _
        unfold B; ring
      rw [mk 0, mk 1]
      unfold W; simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one]; ring
    have z := Pole53.layers f.un f.redU n W hpass hsum
    apply ne
    funext ⟨j, b, t⟩
    obtain ⟨h1, h0⟩ := hW j (by rw [z j]; exact dvd_zero _)
    fin_cases b
    · exact row_zero _ h0 t
    · exact row_zero _ h1 t
  have nc : (c + k + 1) * r < Fintype.card (Fin (n + 1) × Fin 2 × Fin (k + 1)) := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using count
  obtain ⟨g, gn, dg, w⟩ := interpolateWith S B 1 (n * S.ℓ) (c + k) r _ pk top inj (by rw [f.len]; exact low) nc
  exact ⟨r, pos, g, gn, dg.trans_lt high, w⟩

private theorem separate62 (y : ℕ) (lo : 2151 ≤ y) (dy : 256 ∣ y) (a : y ≠ 4096) (b : y ≠ 8192) :
    Function.Injective (fun z : Fin (1 + 1) × Fin (16 + 1) × Fin (0 + 1) × Fin (255 + 1) =>
      z.1.val * 8192 + z.2.1.val * y + z.2.2.1.val * 0 + z.2.2.2.val) := by
  have aux (i j i' j' x x' : ℕ) (li : i ≤ 1) (lxx : x ≤ 255) (lx : x' ≤ 255)
      (h : i * 8192 + j * y + x = i' * 8192 + j' * y + x') (li' : i' ≤ 1) : j ≤ j' := by
    by_contra! ne
    obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le ne.le
    rw [hv, add_mul] at h
    have sm : v ≤ 3 := by
      by_contra! bad
      have bound : 4 * 2151 ≤ v * y := Nat.mul_le_mul bad lo
      omega
    have big : 1 ≤ v := by omega
    interval_cases v <;> omega
  rintro ⟨i, j, k, x⟩ ⟨i', j', k', x'⟩ eq
  simp only [Nat.mul_zero, add_zero] at eq
  have jj := aux _ _ _ _ _ _ (by omega) (by omega) (by omega) eq (by omega)
  have jj' := aux _ _ _ _ _ _ (by omega) (by omega) (by omega) eq.symm (by omega)
  rw [le_antisymm jj jj'] at eq
  ext <;> dsimp only <;> omega

theorem sep62 (f : Frame S 256 8192 Hi Lo p) : S.U.Separable := by
  have sq (q:F[X]) : (q^2).derivative=0 := by
    rw [pow_two, derivative_mul, mul_comm q, CharTwo.add_self_eq_zero]
  have hd (q:F[X]) : (q^256).derivative=0 := by
    rw [show (256:ℕ)=128*2 by decide,pow_mul,sq]
  have hl : (Lo).derivative=C (η (elt 15106501456131604877)) := by
    simp only [linear,low6,B6444Field.leval,RingHom.comp_apply,derivative_add,derivative_mul,
      derivative_C,derivative_X,sq,mul_zero,mul_one,zero_mul,zero_add,add_zero,map_zero]
  have hu : S.U.derivative=C (η (elt 15106501456131604877))*S.e^S.ℓ := by
    rw [f.eu,f.len,derivative_add,derivative_mul,hd,hd,hl,mul_zero,add_zero,add_zero]
  have zn : (elt 15106501456131604877) ≠ 0 := by decide +kernel
  have nn : η (elt 15106501456131604877) ≠ 0 := fun h=>zn (η.injective (h.trans (map_zero η).symm))
  change IsCoprime S.U S.U.derivative
  rw [hu]
  have u : IsUnit (C (η (elt 15106501456131604877)) : F[X]) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr nn)
  obtain ⟨Q,hQ⟩ := (u.dvd : (C (η (elt 15106501456131604877)) : F[X]) ∣ 1)
  obtain ⟨a,b,e⟩ := f.redU
  refine ⟨a,b*Q,?_⟩
  linear_combination e-(b*S.e^S.ℓ)*hQ

theorem pass62 [IsAlgClosed F] (f : Frame S 256 8192 Hi Lo p)
    {R : Finset F} (rt : B6445Zero.Joint S R)
    (lo : 3200 ≤ S.U.natDegree) (hi : S.U.natDegree ≤ 9344)
    (k : ℕ) (kr : k + max S.e.natDegree p.natDegree < R.card)
    (ku : k + (8319 + 164*S.U.natDegree)/256 < S.U.natDegree)
    (A B : F[X]) (da : A.natDegree ≤ k) (db : B.natDegree ≤ k)
    (dvd : S.U ∣ A * Hi + B) : A = 0 ∧ B = 0 := by
  have u : ∀ x:F, S.U.eval x = 0 → (A * Hi + B).eval x = 0 := by
    obtain ⟨Q,eq⟩ := dvd
    intro x hx
    rw [eq,eval_mul,hx,zero_mul]
  have z : A * p + B * S.e = 0 := by
    apply B6445Zero.vanish_on _ R
    · exact lt_of_le_of_lt ((natDegree_add_le _ _).trans (max_le
        (natDegree_mul_le.trans (Nat.add_le_add da (le_max_right ..)))
        (natDegree_mul_le.trans (Nat.add_le_add db (le_max_left ..))))) kr
    intro x hx
    have j := (rt x hx).1
    have a := u x (rt x hx).2.1
    rw [f.ej,eval_add,eval_mul] at j
    rw [eval_add,eval_mul] at a
    rw [eval_add,eval_mul,eval_mul]
    linear_combination A.eval x*j+S.e.eval x*a-A.eval x*S.e.eval x*(Hi).eval x*CharTwo.two_eq_zero (R:=F)
  have zero : A = 0 := by
    by_contra an
    let T := S.U.roots.toFinset
    have card : T.card = S.U.natDegree := by
      rw [show T=S.U.roots.toFinset from rfl,Multiset.toFinset_card_of_nodup (nodup_roots (sep62 η f)),
        IsAlgClosed.card_roots_eq_natDegree]
    have good : B6445Zero.Joint S (T \ A.roots.toFinset) := by
      intro x hx
      obtain ⟨xT, xA⟩ := Finset.mem_sdiff.mp hx
      have vx : S.U.eval x=0 := (mem_roots f.un).mp (Multiset.mem_toFinset.mp xT)
      have ax : A.eval x≠0 := fun h=>xA (Multiset.mem_toFinset.mpr ((mem_roots an).mpr h))
      have a := u x vx
      have j := congrArg (eval x) z
      rw [eval_add,eval_mul] at a
      rw [eval_add,eval_mul,eval_mul,eval_zero] at j
      refine ⟨?_, vx, ?_⟩
      · apply mul_left_cancel₀ ax
        rw [f.ej,eval_add,eval_mul,mul_zero]
        linear_combination j+S.e.eval x*a-B.eval x*S.e.eval x*CharTwo.two_eq_zero (R:=F)
      intro h
      obtain ⟨C0,D0,cd⟩:=f.redU
      have e0:=congrArg (eval x) cd
      rw [f.len,eval_add,eval_mul,eval_mul,vx,eval_pow,h,zero_pow (by decide),mul_zero,mul_zero,zero_add,eval_one] at e0
      exact zero_ne_one e0
    have c:=B6445Zero.cut_card (Uniform53.price6a η f lo hi) good
    have b:T.card ≤ (T \ A.roots.toFinset).card + A.roots.toFinset.card := Finset.card_le_card_sdiff_add_card
    have d:=A.roots.toFinset_card_le.trans (card_roots' A)
    omega
  rw [zero,zero_mul,zero_add] at z
  exact ⟨zero,(mul_eq_zero.mp z).resolve_right f.en⟩

theorem price62 [IsAlgClosed F] (f : Frame S 256 8192 Hi Lo p)
    {R : Finset F} (rt : B6445Zero.Joint S R) (hi : S.U.natDegree ≤ 8192) :
    3 * R.card ≤ 4300 + S.U.natDegree := by
  have d:=f.top
  by_cases small : S.U.natDegree < 3200
  · have low : R.card ≤ S.U.natDegree := by
      by_contra! h
      exact f.un (B6445Zero.vanish_on S.U R h (fun x hx => (rt _ hx).2.1))
    by_cases epos:0<S.e.natDegree
    · have c := B6445Zero.cut_card (Pole53.at6_9344 η f epos (by omega)) rt
      omega
    by_cases tiny : S.U.natDegree ≤ 2150
    · omega
    have e0:S.e.natDegree=0:=by omega
    have cc:0+max 0 p.natDegree≤32:=by omega
    obtain ⟨u,v⟩:=f.axes e0 (T:=S.U.natDegree) (by omega) cc
    have cut : Cut S ((8447 + 16 * S.U.natDegree) / 29) := by
      apply grid u v (flat S) 1 16 0 255 29 _ (by decide) (by rw [f.len]; decide)
      · exact separate62 _ (by omega) (by omega) (by omega) (by omega)
      · omega
      · decide
    have c:=B6445Zero.cut_card cut rt
    omega
  by_contra! h
  by_cases sm : S.U.natDegree ≤ 4480
  · have c:=B6445Zero.cut_card (Uniform53.price6a η f (by omega) (by omega)) rt
    omega
  by_cases med : S.U.natDegree ≤ 7808
  · have cut := dualLayers1 η f 1500 31 130 255 ((9692+130*S.U.natDegree)/255)
      (by omega) (by decide) (by decide) (by omega) (by decide)
      (pass62 η f rt (by omega) (by omega) 1500 (by omega) (by omega))
    have c := B6445Zero.cut_card cut rt
    omega
  have cut := dualLayers1 η f 2720 32 128 255 ((10912+128*S.U.natDegree)/255)
      (by omega) (by decide) (by decide) (by omega) (by decide)
      (pass62 η f rt (by omega) (by omega) 2720 (by omega) (by omega))
  have c := B6445Zero.cut_card cut rt
  omega

theorem high62 [PerfectRing F 2] (f : Frame S 256 8192 Hi Lo p)
    {R : Finset F} (rt : B6445Zero.Joint S R) (lo : 14208 ≤ S.U.natDegree) :
    3 * R.card ≤ 4550 + S.U.natDegree := by
  have d:=f.top
  by_cases hi:S.U.natDegree ≤ 17152
  · have c:=B6445Zero.cut_card (Narrow61.price61 η f (by omega) hi) rt
    omega
  by_cases med:S.U.natDegree ≤ 20352
  · have hd:(Hi).natDegree=8192:=linear_degree η high6 13 degreeCheck67high6.1 degreeCheck67high6.2
    have cut:=f.rectHiInner61 hd 2 1 800 80 5 ((17184+S.U.natDegree)/5)
      (by omega) (by decide) (by omega) (by decide) (by decide) (by omega) (by decide)
    have c:=B6445Zero.cut_card cut rt
    omega
  have j:=f.jd
  have b:R.card ≤ S.J.natDegree:=by
    by_contra! h
    exact f.jn (B6445Zero.vanish_on S.J R h (fun x hx=>(rt x hx).1))
  omega

theorem finish_joint62 [IsAlgClosed F] {R : Finset F}
    (f : Frame S 256 8192 Hi Lo p) (rt : B6445Zero.Joint S R) :
    3 * R.card ≤ 4550 + S.U.natDegree := by
  by_cases h:S.U.natDegree≤8192
  · have := price62 η f rt h
    omega
  by_cases l:14208≤S.U.natDegree
  · exact high62 η f rt l
  have t:=f.top
  have lo:8192<S.U.natDegree:=by omega
  have hi:S.U.natDegree≤14080:=by omega
  have lo':8192 < max (256 * S.e.natDegree + 128) (256 * p.natDegree):=by omega
  have hi':max S.e.natDegree p.natDegree ≤ 55:=by omega
  have hd:(Hi).natDegree=8192:=linear_degree η high6 13 degreeCheck67high6.1 degreeCheck67high6.2
  have cop:IsCoprime p S.e:=by
    obtain ⟨u,v,eq⟩:=f.red
    rw[f.ej] at eq
    refine ⟨u,u*Hi+v,?_⟩
    linear_combination eq
  by_cases d16:p.natDegree=S.e.natDegree+16
  · rcases sixteen62 η f.en cop lo' hi' d16 with a|⟨s,a⟩
    · exact NarrowShift62.price f rt hd lo.le hi a
    exact NarrowShift62.price31 f rt hd (by omega) hi a
  by_cases d32:p.natDegree=S.e.natDegree+32
  · rcases thirtytwo62 η f.en cop lo' hi' d32 with a|⟨s,a⟩
    · exact NarrowShift62.price f rt hd lo.le hi a
    exact NarrowShift62.price31 f rt hd (by omega) hi a
  apply NarrowShift62.price f rt hd lo.le hi
  by_cases d8:p.natDegree=S.e.natDegree+8
  · exact eight62 η f.en cop lo' hi' d8
  exact indep62 η f.en cop lo' hi' d8 d16 d32

end StratumAndPrice62
end Narrow62
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
end
end UnitNarrow62

section UnitZSimple60
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6445Zero
open Polynomial B6444Field B6444Jet B6430Wall1Hasse2
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
variable {S:Source F} {η:BF64 →+* F} {p:F[X]}
variable {a b c Zp W:F[X]}
open B6407NativePlace (sum_multiplicities_le_degree sum_multiplicities_eq_degree)
section
theorem der_order48 (p:F[X]) (x:F) (hp':p.derivative≠0):
  p.rootMultiplicity x-1≤p.derivative.rootMultiplicity x:=by
 set k:=p.rootMultiplicity x with hk
 by_cases h0:k=0
 ·omega
 ·have hdvd:(Polynomial.X-Polynomial.C x)^k∣p:=hk ▸ pow_rootMultiplicity_dvd p x
  rcases hdvd with ⟨q,hq⟩
  have hpow:(Polynomial.X-Polynomial.C x)^k=(Polynomial.X-Polynomial.C x)^(k-1)*(Polynomial.X-Polynomial.C x):=by
   conv_lhs=> rw[← Nat.sub_add_cancel (Nat.pos_of_ne_zero h0),pow_succ]
  have hderiv:(Polynomial.X-Polynomial.C x)^(k-1)∣p.derivative:=by
   rw[hq,derivative_mul,derivative_pow]
   refine dvd_add ?_ ?_
   ·refine ⟨C (k:F)*(Polynomial.X-Polynomial.C x).derivative*q, ?_⟩
    ring
   ·rw[hpow]
    exact ⟨(Polynomial.X-Polynomial.C x)*q.derivative,by ring⟩
  exact (Polynomial.le_rootMultiplicity_iff hp').mpr hderiv
theorem twice_der47 (P:F[X]):P.derivative.derivative=0:=by
 have hddP:P.derivative.derivative=0:=by
  ext n
  rw[Polynomial.coeff_derivative,Polynomial.coeff_derivative,Polynomial.coeff_zero]
  have hmul:((n:F)+1)*((n:F)+1+1)=0:=by
   have h2F:(2:F)=0:=CharTwo.two_eq_zero
   by_cases hev:n % 2=0
   ·have:((n+2:ℕ):F)=0:=by
     have hdiv:n+2=2*((n+2)/2):=by omega
     calc
      ((n+2:ℕ):F)=((2*((n+2)/2):ℕ):F):=congrArg Nat.cast hdiv
      _=(2:F)*(((n+2)/2:ℕ):F):=by push_cast;rfl
      _=0:=by rw[h2F,zero_mul]
    have hrew:(n:F)+1+1=((n+2:ℕ):F):=by push_cast;ring
    rw[hrew,this,mul_zero]
   ·have:((n+1:ℕ):F)=0:=by
     have hdiv:n+1=2*((n+1)/2):=by omega
     calc
      ((n+1:ℕ):F)=((2*((n+1)/2):ℕ):F):=congrArg Nat.cast hdiv
      _=(2:F)*(((n+1)/2:ℕ):F):=by push_cast;rfl
      _=0:=by rw[h2F,zero_mul]
    have hrew:(n:F)+1=((n+1:ℕ):F):=by push_cast;ring
    rw[hrew,this,zero_mul]
  calc
   P.coeff (n+1+1)*(((n+1:ℕ):F)+1)*((n:F)+1)
    = P.coeff (n+1+1)*(((n:F)+1)*((n:F)+1+1)):=by push_cast;ring
   _=0:=by rw[hmul,mul_zero]
 exact hddP
end
section
theorem derivative_odd60 (p:F[X]) (x:F) (pn:p≠0)
  (odd:p.rootMultiplicity x%2=1):
  p.derivative≠0∧p.derivative.rootMultiplicity x+1=p.rootMultiplicity x:=by
 let m:=p.rootMultiplicity x
 let ell:=Polynomial.X-C x
 obtain ⟨g,e,gd⟩:=p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd pn x
 have gn:g.eval x≠0:=fun z=> gd (dvd_iff_isRoot.mpr z)
 have mc:(m:F)≠0:=by
  intro zero
  have d:=(CharP.cast_eq_zero_iff F 2 m).mp zero
  have t:=Nat.mod_eq_zero_of_dvd d
  change m%2=1 at odd
  omega
 have mp:m-1+1=m:=by change m%2=1 at odd;omega
 let H:=C (m:F)*g+ell*g.derivative
 have Hx:H.eval x≠0:=by
  simpa [H,ell,eval_add,eval_mul] using (mul_ne_zero mc gn)
 have Hn:H≠0:=fun z=> Hx (by simp[z])
 have h:p.derivative=ell^(m-1)*H:=by
  rw[e,derivative_mul,derivative_X_sub_C_pow]
  change C (m:F)*ell^(m-1)*g+ell^m*g.derivative=_
  conv_lhs=> arg 2;arg 1;rw[←mp,pow_succ]
  unfold H
  ring
 have en:p.derivative≠0:=by
  rw[h]
  exact mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) Hn
 refine ⟨en,?_⟩
 rw[h,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) Hn),
  rootMultiplicity_eq_zero Hx]
 change ((Polynomial.X-C x)^(m-1)).rootMultiplicity x+0+1=m
 rw[rootMultiplicity_X_sub_C_pow,add_zero,mp]
abbrev Split60 (S:Source F) (η:BF64 →+* F) (p:F[X]):=
 Frame S 256 8192 (linear η high6) (linear η low6) p
theorem reversed60 (f:Split60 S η p) (k:ℕ)
  (sm:k< S.J.natDegree) (gap:S.J.natDegree+k< S.U.natDegree)
  (w:Bool × Bool × Fin (k+1)→F) (hn:w≠0):
  (∑ i,C (w i)*square S.J S.e S.U (S.e^S.ℓ) k i)≠0:=by
 let u:Bool × Bool × Fin (k+1)→F:=fun z=> w (z.2.1,z.1,z.2.2)
 have un:u≠0:=by
  intro z
  apply hn
  funext ⟨i,j,t⟩
  exact congrFun z (j,i,t)
 have ind:=square_independent k f.un f.jn f.redU f.red (by rw[f.jd];omega) sm gap u un
 have eq:(∑ i,C (w i)*square S.J S.e S.U (S.e^S.ℓ) k i) =
   ∑ i,C (u i)*square S.U (S.e^S.ℓ) S.J S.e k i:=by
  simp only[Fintype.sum_prod_type]
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro t _
  unfold u square
  ring
 rw[eq]
 exact ind
theorem make_split60 (η:BF64 →+* F) (u v M:F[X])
  (un:u≠0) (vn:v≠0) (red:IsCoprime u v)
  (sm:u.natDegree=v.natDegree+8192)
  (eq:M=linear η low6+(linear η high6)^(2^8)):
  ∃ (S:Source F) (p:F[X]),Split60 S η p∧S.J=u∧S.e=v ∧
   S.U=M*v^(2^8)+u^(2^8):=by
 let Lp:=linear η low6
 let Hp:=linear η high6
 let p:=u+Hp*v
 let U:=M*v^(2^8)+u^(2^8)
 let S:Source F:=⟨v,u,U,2^8⟩
 have ej:u=Hp*v+p:=by
  unfold p
  linear_combination -(Hp*v)*CharTwo.two_eq_zero (R:=F[X])
 have eu:U=Lp*v^(2^8)+p^(2^8):=by
  unfold U p
  rw[eq,add_pow_char_pow _ _ 2,mul_pow]
  unfold Lp Hp
  ring
 have dt:Lp.natDegree=128:=linear_degree η low6 7 (by decide) (by decide +kernel)
 have ln:Lp≠0:=by intro n;rw[n,natDegree_zero] at dt;omega
 have top:U.natDegree=max (256*v.natDegree+128) (256*p.natDegree):=by
  have d1:(Lp*v^(2^8)).natDegree=256*v.natDegree+128:=by
   rw[natDegree_mul ln (pow_ne_zero _ vn),dt,natDegree_pow,add_comm]
   rfl
  have d2:(p^(2^8)).natDegree=256*p.natDegree:=natDegree_pow _ _
  rw[eu]
  rcases lt_or_gt_of_ne (show (Lp*v^(2^8)).natDegree≠(p^(2^8)).natDegree by omega) with lt|gt
  ·rw[natDegree_add_eq_right_of_natDegree_lt lt,d2,max_eq_right (by omega)]
  ·rw[natDegree_add_eq_left_of_natDegree_lt gt,d1,max_eq_left (by omega)]
 have nz:U≠0:=by intro n;rw[n,natDegree_zero] at top;omega
 have cop:IsCoprime U (v^(2^8)):=by
  have r:IsCoprime (u^(2^8)) (v^(2^8)):=red.pow
  obtain ⟨a,b,t⟩:=r
  refine ⟨a,b-a*M,?_⟩
  unfold U
  linear_combination t
 exact ⟨S,p,⟨rfl,⟨8,rfl⟩,un,vn,nz,red,cop,add_linear _ _,add_linear _ _,ej,eu,sm,top⟩,
  rfl,rfl,rfl⟩
theorem make_jet60 [IsAlgClosed F] (η:BF64 →+* F) (M B J D:F[X]) (μ:F)
  (eq:M=linear η low6+(linear η high6)^(2^8))
  (deg:M.natDegree=2097152) (dn:D≠0) (jn:J≠0)
  (mn:M≠0) (nn:μ≠0)
  (small:B.natDegree≤422222)
  (id:J=M*D+C μ*B) (zero: ∀ i,i<8→hasseD (2^i) J D=0):
  ∃ (S:Source F) (p g:F[X]),Split60 S η p∧g≠0 ∧
   J=g*S.J^(2^8)∧D=g*S.e^(2^8)∧S.U.natDegree+g.natDegree=B.natDegree:=by
 obtain ⟨g,u,v,gn,un,vn,cop,hj,hd⟩:=pair_frob J D jn dn 8 zero
 have lo:(C μ*B).natDegree<(M*D).natDegree:=by
  rw[natDegree_C_mul nn,natDegree_mul mn dn,deg];omega
 have sz:u.natDegree=v.natDegree+8192:=by
  have deg':J.natDegree=(M*D).natDegree:=by
   rw[id,natDegree_add_eq_left_of_natDegree_lt lo]
  rw[natDegree_mul mn dn,hj,hd,natDegree_mul gn (pow_ne_zero _ un),
   natDegree_mul gn (pow_ne_zero _ vn),natDegree_pow,natDegree_pow,deg] at deg'
  norm_num at deg'
  omega
 obtain ⟨S,p,f,us,vs,hu⟩:=make_split60 η u v M un vn cop sz eq
 have src:S.U*g=C μ*B:=by
  rw[hu]
  rw[hj,hd] at id
  linear_combination id+M*(g*v^(2^8))*CharTwo.two_eq_zero (R:=F[X])
 have degs:=congrArg natDegree src
 rw[natDegree_mul f.un gn,natDegree_C_mul nn] at degs
 exact ⟨S,p,g,f,gn,by rw[us,hj],by rw[vs,hd],degs⟩
private theorem cut60aux (f:Split60 S η p) {R:Finset F} (rt:Joint S R)
  (c:ℕ) (b:S.e.natDegree+max S.e.natDegree p.natDegree≤c)
  (gap:S.J.natDegree+3*c<S.U.natDegree) (sm:3*c<S.J.natDegree):
  3*R.card≤S.J.natDegree+3*c+S.U.natDegree:=by
 obtain ⟨pj,pe,pu,pv⟩:=f.pack b
 have d:=f.top
 have a:=new_square_cut S c (3*c) ((S.J.natDegree+3*c+S.U.natDegree)/3) pj pe pu pv
  (by rw[f.jd];omega) (by rw[natDegree_pow,f.len];omega) (reversed60 f _ sm gap)
  (by rw[f.len];decide) (by omega) (by omega)
 have high:=cut_card a rt
 omega
def JointPrice62 (L:Type) [Field L] [CharP L 2] : Prop :=
 ∀ {S:Source L} {η:BF64 →+* L} {p:L[X]} (f:Split60 S η p) {R:Finset L},
   Joint S R → 8192<S.U.natDegree → 3*R.card≤4550+S.U.natDegree
theorem jointPrice62 (L:Type) [Field L] [CharP L 2] [IsAlgClosed L] : JointPrice62 L := by
 intro S η p f R rt _
 exact Narrow62.finish_joint62 η f rt
theorem finish_jet60 [IsAlgClosed F] (price:JointPrice62 F) (η:BF64 →+* F) (M B J D:F[X]) (μ:F)
  (eq:M=linear η low6+(linear η high6)^(2^8))
  (deg:M.natDegree=2097152) (jn:J≠0) (mn:M≠0) (nn:μ≠0)
  (h:ℕ) (s R:Finset F)
  (triples exc:Finset F) (sep:Disjoint s exc) (dis:Disjoint (s ∪ exc) triples)
  (outside:Finset F) (away:Disjoint ((s ∪ exc) ∪ triples) outside)
  (hit4: ∀ x∈outside,4≤B.rootMultiplicity x)
  (bn:B≠0) (derB:D=B.derivative) (hit3: ∀ x∈triples,16≤ B.rootMultiplicity x)
  (bd:B.natDegree≤ s.card+h)
  (small:s.card+h ≤422222)
  (der:D.derivative=0)
  (id:J=M*D+C μ*B) (zero: ∀ i,i<8→hasseD (2^i) J D=0)
  (hit: ∀ x∈R,M.eval x=0∧B.eval x=0∧D.eval x≠0)
  (dirty: ∀ x∈s,x∉R→4≤B.rootMultiplicity x)
  (first: ∀ x∈s ∪ exc,x∉R→B.eval x=0∧D.eval x=0):
  R.card=0 ∨
   2*s.card+2*exc.card+16*triples.card+4*outside.card≤4550+h:=by
 by_cases empty:R.card=0
 ·omega
 obtain ⟨x,hx⟩:=Finset.card_pos.mp (Nat.pos_of_ne_zero empty)
 have dn:D≠0:=by intro n;apply (hit _ hx).2.2;rw[n,eval_zero]
 obtain ⟨S,p,g,f,gn,hj,hd,dy⟩:=make_jet60 η M B J D μ eq deg dn jn mn nn (bd.trans small) id zero
 have joint:Joint S R:=by
  intro y hy
  obtain ⟨m,b,d⟩:=hit y hy
  have j:J.eval y=0:=by rw[id,eval_add,eval_mul,eval_mul,m,b,zero_mul,mul_zero,add_zero]
  rw[hd,eval_mul,eval_pow] at d
  have ge:=(mul_ne_zero_iff.mp d).1
  have en:S.e.eval y≠0:=by intro n;apply d;rw[n,zero_pow (by decide:(2:ℕ)^8≠0),mul_zero]
  rw[hj,eval_mul,eval_pow] at j
  have j0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp j).resolve_left ge)
  have hs:S.U=M*S.e^(2^8)+S.J^(2^8):=by
   rw[eq,f.ej,f.eu,f.len,show (256:ℕ)=2^8 by decide,add_pow_char_pow _ _ 2,mul_pow]
   linear_combination -((linear η high6)^(2^8)*S.e^(2^8))*CharTwo.two_eq_zero (R:=F[X])
  exact ⟨j0,by rw[hs,eval_add,eval_mul,eval_pow,eval_pow,m,j0,zero_mul,
   zero_pow (by decide:(2:ℕ)^8≠0),add_zero],en⟩
 have gd:g.derivative=0:=by
  have ep:S.e^(2^8)≠0:=by
   intro ez
   exact dn (by rw[hd,ez,mul_zero])
  have pd:(S.e^(2^8)).derivative=0:=by
   rw[derivative_pow]
   have cast:((2^8:ℕ):F)=0:=by rw[Nat.cast_pow,Nat.cast_ofNat,CharTwo.two_eq_zero,zero_pow (by decide:(8:ℕ)≠0)]
   rw[cast,C_0,zero_mul,zero_mul]
  rw[hd,derivative_mul,pd,mul_zero,add_zero] at der
  exact (mul_eq_zero.mp der).resolve_right ep
 have lost (y:F) (hy:y∈(s ∪ exc) \ R):0< g.rootMultiplicity y:=by
  obtain ⟨ins,out⟩:=Finset.mem_sdiff.mp hy
  obtain ⟨b,d⟩:=first y ins out
  have j:J.eval y=0:=by rw[id,eval_add,eval_mul,eval_mul,d,b,mul_zero,mul_zero,add_zero]
  apply (rootMultiplicity_pos gn).mpr
  by_contra ng
  change g.eval y≠0 at ng
  rw[hj,eval_mul,eval_pow] at j
  rw[hd,eval_mul,eval_pow] at d
  have j0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp j).resolve_left ng)
  have e0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp d).resolve_left ng)
  obtain ⟨u,v,w⟩:=f.red
  have t:=congrArg (eval y) w
  simp only[eval_add,eval_mul,j0,e0,mul_zero,add_zero,eval_one] at t
  exact zero_ne_one t
 have lost2 (y:F) (hy:y∈(s ∪ exc) \ R):2≤ g.rootMultiplicity y:=by
  have gv:g.IsRoot y:=(rootMultiplicity_pos gn).mp (lost y hy)
  obtain ⟨q,hq⟩:=dvd_iff_isRoot.mpr gv
  have qv:=congrArg (eval y) gd
  rw[hq,derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,one_mul,
   eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero,eval_zero] at qv
  rw[le_rootMultiplicity_iff gn,_root_.sq,hq]
  exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr qv)
 have deep (y:F) (k:ℕ) (hy:k+1≤B.rootMultiplicity y):k≤g.rootMultiplicity y:=by
  have lowD:k≤D.rootMultiplicity y:=by
   rw[derB]
   have d':=der_order48 B y (by rwa [← derB])
   omega
  have lowJ:k≤J.rootMultiplicity y:=by
   rw[le_rootMultiplicity_iff jn,id]
   exact dvd_add (dvd_mul_of_dvd_right ((le_rootMultiplicity_iff dn).mp lowD) _)
    (dvd_mul_of_dvd_right ((le_rootMultiplicity_iff bn).mp (by omega)) _)
  by_contra ng
  have e0:S.e.eval y=0:=by
   by_contra nz
   have ed:(S.e^(2^8)).rootMultiplicity y=0:=by
    by_contra! h
    have r:=(rootMultiplicity_pos (pow_ne_zero _ f.en)).mp (Nat.pos_of_ne_zero h)
    exact pow_ne_zero _ nz (by simpa only [eval_pow] using (show (S.e^(2^8)).eval y=0 from r))
   rw[hd,rootMultiplicity_mul (show g*S.e^(2^8)≠0 by rwa [← hd]),ed] at lowD
   omega
  have j0:S.J.eval y=0:=by
   by_contra nz
   have ed:(S.J^(2^8)).rootMultiplicity y=0:=by
    by_contra! h
    have r:=(rootMultiplicity_pos (pow_ne_zero _ f.jn)).mp (Nat.pos_of_ne_zero h)
    exact pow_ne_zero _ nz (by simpa only [eval_pow] using (show (S.J^(2^8)).eval y=0 from r))
   rw[hj,rootMultiplicity_mul (show g*S.J^(2^8)≠0 by rwa [← hj]),ed] at lowJ
   omega
  obtain ⟨u,v,w⟩:=f.red
  have t:=congrArg (eval y) w
  simp only[eval_add,eval_mul,j0,e0,mul_zero,add_zero,eval_one] at t
  exact zero_ne_one t
 have even60 (y:F):g.rootMultiplicity y%2=0:=by
  by_contra ne
  exact (derivative_odd60 g y gn (by omega)).1 gd
 have highloss (y:F) (hy:y∈triples):16≤g.rootMultiplicity y:=by
  have r:=deep y 15 (hit3 y hy)
  have:=even60 y
  omega
 have awayloss (y:F) (hy:y∈outside):4≤g.rootMultiplicity y:=by
  have r:=deep y 3 (hit4 y hy)
  have:=even60 y
  omega
 have plus (y:F) (hy:y∈(s ∪ exc) \ R):
   2+(if y∈s then 2 else 0)≤g.rootMultiplicity y:=by
  split
  next hh=>
   have r:=deep y 3 (dirty y hh (Finset.mem_sdiff.mp hy).2)
   have:=even60 y
   omega
  next=>exact lost2 y hy
 have dis3:Disjoint ((s ∪ exc) \ R) triples:=
  Finset.disjoint_left.mpr fun _ hy ht=> Finset.disjoint_left.mp dis (Finset.mem_sdiff.mp hy).1 ht
 have dis4:Disjoint (((s ∪ exc) \ R) ∪ triples) outside:=
  Disjoint.mono_left (Finset.union_subset_union (Finset.sdiff_subset) (Finset.Subset.refl _)) away
 have total:=sum_multiplicities_le_degree g ((((s ∪ exc) \ R) ∪ triples) ∪ outside)
 rw[Finset.sum_union dis4,Finset.sum_union dis3] at total
 have inter:=Finset.card_le_card (show R ∩ (s ∪ exc) ⊆ R from Finset.inter_subset_left)
 have more:=(Nat.add_le_add (Nat.add_le_add (Finset.sum_le_sum plus) (Finset.sum_le_sum highloss))
    (Finset.sum_le_sum awayloss)).trans total
 rw[Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,←Finset.sum_filter,
   Finset.sum_const,smul_eq_mul,Finset.sum_const,smul_eq_mul,Finset.sum_const,smul_eq_mul] at more
 have eq:((s ∪ exc) \ R).filter (fun y=>y∈s)=s \ R:=by ext;simp;tauto
 rw[eq,Finset.card_sdiff,Finset.card_sdiff,Finset.card_union_of_disjoint sep] at more
 have inter2:=Finset.card_le_card (show R ∩ s ⊆ R from Finset.inter_subset_left)
 have inter3:=Finset.card_le_card (show R ∩ s ⊆ s from Finset.inter_subset_right)
 have high:3*R.card≤4550+S.U.natDegree:=by
  by_cases hi:S.U.natDegree≤8192
  · have low:=Narrow62.price62 η f joint hi
    omega
  exact price f joint (lt_of_not_ge hi)
 omega
end
end
end ProximityPrize.SubmissionBinaryLower.B6445Zero
end
section
set_option maxHeartbeats 1950000
set_option maxRecDepth 5600
namespace ProximityPrize.SubmissionBinaryLower.B6445Zero
open B6443Zero B6430Wall1Hasse2 B6430ZeroMiddleDirect
open Polynomial B6444Field B6444Jet
open B6407NativePlace (sum_multiplicities_le_degree sum_multiplicities_eq_degree)
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {F:Type} [Field F] [CharP F 2]
section
theorem both60 (x:F) (J D:F[X]) (k:ℕ) (hn:hasseD k J D≠0):
  J.rootMultiplicity x+D.rootMultiplicity x≤(hasseD k J D).rootMultiplicity x+k:=by
 apply Nat.sub_le_iff_le_add.mp
 apply (le_rootMultiplicity_iff hn).mpr
 have loss (P:F[X]):(X-C x)^(P.rootMultiplicity x-k)∣hasseDeriv k P:=by
  obtain ⟨U,h⟩:=pow_rootMultiplicity_dvd P x
  have t:=order43_loss x U (P.rootMultiplicity x) k
  rwa [←h] at t
 apply dvd_add
 ·have h:=mul_dvd_mul (pow_rootMultiplicity_dvd D x) (loss J)
  rw[←pow_add] at h
  exact (pow_dvd_pow _ (by omega)).trans h
 ·have h:=mul_dvd_mul (pow_rootMultiplicity_dvd J x) (loss D)
  rw[←pow_add] at h
  exact (pow_dvd_pow _ (by omega)).trans h
private theorem exclude20_71 (x:F) (J D:F[X]) (jn:J≠0) (dn:D≠0)
 (hz:hasseD 2 J D=0) (he:D.rootMultiplicity x=2) (hj:J.rootMultiplicity x=20):False:=by
 let T:=X-C x
 obtain ⟨U,eq⟩:=pow_rootMultiplicity_dvd D x
 have ux:U.eval x≠0:=by
  intro h
  apply (rootMultiplicity_le_iff dn x _).mp le_rfl
  rw[pow_succ]
  obtain ⟨a,ha⟩:=dvd_iff_isRoot.mpr (show IsRoot U x from h)
  exact ⟨a,eq.trans (by rw[ha,mul_assoc])⟩
 obtain ⟨V,jq⟩:=pow_rootMultiplicity_dvd J x
 have vx:V.eval x≠0:=by
  intro h
  apply (rootMultiplicity_le_iff jn x _).mp le_rfl
  rw[pow_succ]
  obtain ⟨a,ha⟩:=dvd_iff_isRoot.mpr (show IsRoot V x from h)
  exact ⟨a,jq.trans (by rw[ha,mul_assoc])⟩
 have dd:D=T^(2^1)*U:=by rw[he] at eq;exact eq
 have jj:J=(T^5)^(2^2)*V:=by rw[hj] at jq;rw[←pow_mul];exact jq
 have nn:(T^5)^(2^2)≠0:=left_ne_zero_of_mul (jj ▸ jn)
 have tt:T.derivative=1:=by simp[T]
 unfold hasseD at hz
 rw[jj,dd,order43_frob _ _ 2 2 (by decide),if_neg (by decide:¬2=2^2),add_zero,
  order43_frob _ _ 1 2 (by decide),if_pos (by decide:2=2^1),tt,one_pow,one_mul,
  mul_left_comm (T^(2^1)*U),mul_assoc ((T^5)^(2^2)),←mul_add] at hz
 have h:=congrArg (eval x) ((mul_eq_zero.mp hz).resolve_left nn)
 simp[T,eval_mul,eval_pow,eval_add,eval_sub,vx,ux] at h
theorem low_price60 (a j h d r n m v u w p:ℕ)
  (nn:n≤1) (mm:m≤1) (vv:v≤1) (tr:v=1→16≤h) (trJ:v=1→16≤j)
  (grad:2*a+10*u+j=5*w+12*n+8*m) (even:j%2=0) (dev:d%2=0)
  (clean:m=1→h=0→0<a) (other:m=0→h=0→z43other a j)
  (slim:n=0→m=0→h=1→0<j→a=0)
  (der:h+m≤d+1)
  (unit:m=0→h≤1→0<j→d=0)
  (hi:p≤4∨p=8∨p=16) (div:d=0→(p=8→8∣j)∧(p=16→16∣j)) (extra:p=16→d=2→j≠20) (loss:j+d≤r+p):
  20*j+1620*v≤60*a+146*n+260*m+100*h+25*r:=by
 have ph:p≤16:=by clear * - hi;omega
 have gap:j≤16+r:=by clear * - ph loss;omega
 by_cases big:4≤h
 ·clear * - der ph loss vv tr trJ big;omega
 have vz:v=0:=by clear * - vv tr big;omega
 by_cases neg:j=0
 ·clear * - vz neg;omega
 have pos:0<j:=by clear * - neg;omega
 by_cases met:m=1
 ·have paid:=clean met
  clear * - gap met paid vz;omega
 have m0:m=0:=by clear * - met mm;omega
 by_cases h00:h=0
 ·have ds:=unit m0 (by rw[h00];decide) pos
  obtain ⟨d8,d16⟩:=div ds
  rcases other m0 h00 with ne|⟨dv,q,eq⟩
  ·clear * - vz ne grad m0 loss hi d8 d16 even
   rcases hi with hi|hi|hi
   ·omega
   ·have h8:=d8 hi
    by_cases eq:j=8
    ·by_cases an:a=3
     ·by_cases nn:n=0<;>omega
     omega
    omega
   ·have h16:=d16 hi
    by_cases eq:j=16
    ·by_cases an:a=6
     ·by_cases nn:n=0<;>omega
     omega
    omega
  by_cases z:q=0
  ·clear * - vz eq z dv grad m0 loss hi d8 d16
   rcases hi with hi|hi|hi
   ·by_cases a0:a=0<;>omega
   ·have h8:=d8 hi
    omega
   ·have h16:=d16 hi
    omega
  by_cases pp:p=16
  ·have hp:=d16 pp
   have high:16<j:=by clear * - eq z;omega
   clear * - hp loss pp vz high eq dv
   by_cases ap:a=0
   ·omega
   omega
  clear * - eq z hi loss pp vz d8 dv
  rcases hi with hi|hi|hi
  ·omega
  ·have hp:=d8 hi
   by_cases a0:a=0
   ·have q2:2≤q:=by omega
    omega
   have a4:4≤a:=by omega
   omega
  ·omega
 by_cases hh:h=1
 ·have ds:=unit m0 (by omega) pos
  obtain ⟨d8,d16⟩:=div ds
  have nz:n=0→a=0:=fun h0=>slim h0 m0 hh pos
  clear * - loss hh grad hi vz nz d8 d16 m0 nn pos
  rcases hi with h4|h8|h16
  ·omega
  ·have hp:=d8 h8
   by_cases hn:n=0
   ·have ha:=nz hn
    have dj:5∣j:=by omega
    have lo:40≤j:=by omega
    omega
   omega
  have hp:=d16 h16
  by_cases hn:n=0
  ·have ha:=nz hn
   have dj:5∣j:=by omega
   have lo:80≤j:=by omega
   omega
  have hn1:n=1:=by omega
  by_cases b:j=16
  ·have ha:3≤a:=by omega
   omega
  have lo:32≤j:=by omega
  omega
 have d2:2≤d:=by clear * - h00 hh der dev;omega
 have h2:2≤h:=by omega
 clear * - h2 loss hi ph grad even vz m0 pos d2 extra dev nn
 by_cases an:2≤a
 ·omega
 by_cases al:a=0
 ·by_cases nl:n=0
  ·have dj:10∣j:=by omega
   by_cases jj:j=20
   ·have lo:p≤8∨4≤d:=by by_cases z:p=16;have:=extra z;omega;omega
    omega
   omega
  have nn1:n=1:=by omega
  have b:j≤12∨22≤j:=by omega
  omega
 have a1:a=1:=by omega
 by_cases nl:n=0
 ·have b:j≤8∨18≤j:=by omega
  omega
 omega
end
section
private theorem unit_of_ord60 (P:F[X]) (x:F) (pn:P≠0) (zero:P.rootMultiplicity x=0):P.eval x≠0:=
 fun t=>Nat.ne_of_gt ((rootMultiplicity_pos pn).mpr t) zero
theorem small_hasse60 [IsAlgClosed F] (a M J B H W:F[X]) (μ:F) (s₀ s tr:Finset F)
  (hn:H≠0) (bn:B≠0) (jn:J≠0) (dn:B.derivative≠0) (mn:μ≠0)
  (eq:J=M*B.derivative+C μ*B) (jd:J.derivative=0) (bo:B=H*z43_poly s)
  (grad:∀ x,2*a.rootMultiplicity x+10*M.rootMultiplicity x+J.rootMultiplicity x=
    5*W.rootMultiplicity x+(if x∈s₀ then 12 else 0)+(if x∈s then 8 else 0))
  (hit:∀ x∈tr,16≤ H.rootMultiplicity x) (domain:∀ x∈tr,M.eval x=0)
  (clean:∀ x∈s,H.rootMultiplicity x=0→0<a.rootMultiplicity x)
  (other:∀ x∉s,H.rootMultiplicity x=0→z43other (a.rootMultiplicity x) (J.rootMultiplicity x))
  (slim:∀ x∉s₀,x∉s→H.rootMultiplicity x=1→0<J.rootMultiplicity x→a.rootMultiplicity x=0)
  (k:ℕ) (low:k<5) (nz:hasseD (2^k) J B.derivative≠0)
  (van:∀ i,i<k→hasseD (2^i) J B.derivative=0):
  20*J.natDegree+1620*tr.card≤60*a.natDegree+146*s₀.card+260*s.card+100*H.natDegree+
    25*(hasseD (2^k) J B.derivative).natDegree:=by
 let roots:=J.roots.toFinset ∪ tr
 let num (S:Finset F) (x:F):ℕ:=if x∈S then 1 else 0
 have numle (S:Finset F) (x:F):num S x≤1:=by unfold num;split<;>decide
 have pt (x:F) (_:x∈roots):20*J.rootMultiplicity x+1620*num tr x≤
    60*a.rootMultiplicity x+146*num s₀ x+260*num s x+100*H.rootMultiplicity x+
    25*(hasseD (2^k) J B.derivative).rootMultiplicity x:=by
  have bv:B.rootMultiplicity x=H.rootMultiplicity x+num s x:=by
   rw[bo,rootMultiplicity_mul (mul_ne_zero hn (z43_poly_n _)),z43_poly_ord]
  have d:=der_order48 B x dn
  have o:2^k≤4∨2^k=8∨2^k=16:=by interval_cases k<;>decide
  refine low_price60 _ _ _ (B.derivative.rootMultiplicity x) _ (num s₀ x) (num s x) (num tr x)
    (M.rootMultiplicity x) (W.rootMultiplicity x) (2^k) (numle _ x) (numle _ x) (numle _ x)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ o ?_ ?_ (both60 x _ _ _ nz)
  ·intro hx;exact hit x (by simpa [num] using hx)
  ·intro hx
   have mem:x∈tr:=by simpa [num] using hx
   have hh:=hit x mem
   have lowB:16≤B.rootMultiplicity x:=by omega
   have lowD:15≤B.derivative.rootMultiplicity x:=by omega
   rw[le_rootMultiplicity_iff jn,eq]
   apply dvd_add
   ·rw[show (16:ℕ)=1+15 by decide,pow_add,pow_one]
    exact mul_dvd_mul (dvd_iff_isRoot.mpr (domain x mem)) ((le_rootMultiplicity_iff dn).mp lowD)
   exact dvd_mul_of_dvd_right ((le_rootMultiplicity_iff bn).mp lowB) _
  ·have e:=grad x
   unfold num
   split_ifs at *<;>exact e
  ·by_contra odd
   exact (derivative_odd60 J x jn (by omega)).1 jd
  ·by_contra odd
   exact (derivative_odd60 B.derivative x dn (by omega)).1 (twice_der47 B)
  ·intro hx;exact clean x (by simpa [num] using hx)
  ·intro hx;exact other x (by simpa [num] using hx)
  ·intro h₀ h₁
   exact slim x (by simpa [num] using h₀) (by simpa [num] using h₁)
  ·omega
  ·intro hm h0 hp
   by_contra hh
   have dz:B.derivative.eval x=0:=(rootMultiplicity_pos dn).mp (Nat.pos_of_ne_zero hh)
   have z:J.eval x=0:=(rootMultiplicity_pos jn).mp hp
   rw[eq,eval_add,eval_mul,eval_mul,dz,mul_zero,zero_add,eval_C] at z
   have be:B.IsRoot x:=(mul_eq_zero.mp z).resolve_left mn
   have pr:=(rootMultiplicity_pos bn).mpr be
   exact z43_unit1 B x bn (by omega) dz
  ·intro dz
   have v:=order43_div x J B.derivative jn (unit_of_ord60 _ x dn dz) k van
   exact ⟨fun e=>e ▸ v,fun e=>e ▸ v⟩
  ·intro hp he hj
   have kk:1<k:=by by_contra! h;interval_cases k<;>norm_num at hp
   exact exclude20_71 x J B.derivative jn dn (van 1 kk) he hj
 have h:=Finset.sum_le_sum pt
 simp only[Finset.sum_add_distrib,←Finset.mul_sum] at h
 have count (S:Finset F):(∑ x∈roots,num S x)=(roots ∩ S).card:=by
  unfold num
  rw[←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.sum_const,smul_eq_mul,mul_one]
 rw[count,count,count,Finset.inter_eq_right.mpr (show tr⊆roots from Finset.subset_union_right),
  sum_multiplicities_eq_degree J roots Finset.subset_union_left] at h
 have a1:=sum_multiplicities_le_degree a roots
 have a2:=sum_multiplicities_le_degree H roots
 have a3:=sum_multiplicities_le_degree (hasseD (2^k) J B.derivative) roots
 have a4:=Finset.card_le_card (show roots ∩ s₀⊆s₀ from Finset.inter_subset_right)
 have a5:=Finset.card_le_card (show roots ∩ s⊆s from Finset.inter_subset_right)
 omega
end
end ProximityPrize.SubmissionBinaryLower.B6445Zero
end
section
set_option maxHeartbeats 1950000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.B6443Zero
open B6430ZeroMiddleDirect B6430Wall1Hasse2
open Polynomial B6445Zero
open B6407NativePlace (sum_multiplicities_le_degree sum_multiplicities_eq_degree)
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {F:Type} [Field F] [CharP F 2]
theorem short_clear60 (a c M W d v:F[X]) (μ:F) (mn:μ≠0) (wn:W≠0)
  (dn:d≠0) (grad:(a*c).derivative=W)
  (normal:C μ*(a*c*d^4)=W*M*d^4+C μ*(a^2*v^4)):
  ∃ U:F[X],M.derivative=C μ∧C μ*U^4=a^2*(C μ*(a*c)+W*M):=by
 have wd:W.derivative=0:=by rw[←grad];exact twice_der47 _
 have de:=congrArg derivative normal
 simp only[derivative_mul,derivative_C,derivative_add,char2_derivative_pow4,char2_derivative_sq,
  zero_mul,mul_zero,zero_add,add_zero,wd,grad] at de
 have md:M.derivative=C μ:=by
  apply mul_left_cancel₀ (mul_ne_zero wn (pow_ne_zero 4 dn))
  linear_combination -de
 have un:C μ*C (μ⁻¹)=(1:F[X]):=by rw[←map_mul,mul_inv_cancel₀ mn,map_one]
 have eq:C μ*(a*v)^4=d^4*(a^2*(C μ*(a*c)+W*M)):=by
  linear_combination -(a^2)*normal- (a^2*W*M*d^4)*CharTwo.two_eq_zero (R:=F[X])
 have dv:d∣a*v:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:4≠0)).mp
  refine ⟨C (μ⁻¹)*(a^2*(C μ*(a*c)+W*M)),?_⟩
  linear_combination C (μ⁻¹)*eq-((a*v)^4)*un
 obtain ⟨U,h⟩:=dv
 rw[h,mul_pow] at eq
 refine ⟨U,md,mul_left_cancel₀ (pow_ne_zero 4 dn) ?_⟩
 linear_combination eq
private theorem fourth60 (x y:F[X]):(x+y)^4=x^4+y^4:=by
 rw[show (4:ℕ)=2*2 by decide,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,
  ← pow_mul,← pow_mul]
theorem short_root60 (a c M W P V n m H U:F[X]) (μ:F) (mn:μ≠0)
  (m0:M≠0) (md:M.derivative=C μ)
  (fr:P=a*V^4+c*W^4) (grad:(a*c).derivative=W)
  (factor:P*n^12*m^7=a*M^11*H)
  (form:C μ*U^4=a^2*(C μ*(a*c)+W*M)):
  ∃ A:F[X],M^3*A=n^4*m^2*(a*V+W*U) ∧
   C μ*A^4=(a*n)^4*(H*m).derivative:=by
 let B:=H*m
 let R:=n^4*m^2*(a*V+W*U)
 have jj:=z43_gradient a c M W P V n m H fr grad factor
 change a^2*M^10*(M*B).derivative=_ at jj
 rw[derivative_mul,md] at jj
 rw[fr] at factor
 have eq:C μ*R^4=(M^3)^4*((a*n)^4*B.derivative):=by
  dsimp only[R]
  rw[mul_pow,mul_pow,fourth60,mul_pow,mul_pow]
  dsimp only[B] at jj ⊢
  linear_combination W^4*n^16*m^8*form-a^2*M*n^4*jj+C μ*a^3*n^4*m*factor +
   (C μ*n^4*m*a^4*M^11*H)*CharTwo.two_eq_zero (R:=F[X])
 have un:C μ*C (μ⁻¹)=(1:F[X]):=by rw[←map_mul,mul_inv_cancel₀ mn,map_one]
 have dv:M^3∣R:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:4≠0)).mp
  refine ⟨C (μ⁻¹)*((a*n)^4*B.derivative),?_⟩
  linear_combination C (μ⁻¹)*eq-R^4*un
 obtain ⟨A,h⟩:=dv
 rw[h,mul_pow] at eq
 refine ⟨A,h.symm,mul_left_cancel₀ (pow_ne_zero 4 (pow_ne_zero 3 m0)) ?_⟩
 change (M^3)^4*(C μ*A^4)=(M^3)^4*((a*n)^4*B.derivative)
 linear_combination eq
theorem short_derive60 (a c M W V n m U A u l:F[X])
  (rel: M^3*A=n^4*m^2*(a*V+W*U)) (grad:(a*c).derivative=W)
  (vp:V=a*l+c*u) (ud:u.derivative=0) (ld:l.derivative=0):
  M^2*(M*A).derivative=n^4*m^2*W*(u+U.derivative):=by
 have wd:W.derivative=0:=by rw[←grad];exact twice_der47 _
 have eq:M^2*(M*A)=n^4*m^2*(a^2*l+a*c*u+W*U):=by
  rw[vp] at rel
  linear_combination rel
 have de:=congrArg derivative eq
 rw[derivative_mul,char2_derivative_sq,zero_mul,zero_add] at de
 conv_rhs at de =>
  rw[derivative_mul,derivative_mul,char2_derivative_sq,char2_derivative_pow4,zero_mul,mul_zero,
   zero_add,zero_mul,zero_add,derivative_add,derivative_add,derivative_mul,derivative_mul,grad,
   derivative_mul,wd,ud,ld,char2_derivative_sq]
 linear_combination de
end ProximityPrize.SubmissionBinaryLower.B6443Zero
end
section
set_option maxHeartbeats 1950000
set_option maxRecDepth 5600
namespace ProximityPrize.SubmissionBinaryLower.B6443Zero
open Polynomial B6445Zero B6430ZeroMiddleDirect
open B6407NativePlace (sum_multiplicities_le_degree sum_multiplicities_eq_degree)
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {F:Type} [Field F] [CharP F 2]
private theorem short_identity60 (M B A J:F[X]) (μ:F)
  (md:M.derivative=C μ) (je:J=(M*B).derivative):
  C μ*(A*B).derivative=A.derivative*J+(M*A).derivative*B.derivative:=by
 rw[je,derivative_mul,derivative_mul,derivative_mul,md]
 linear_combination -(A.derivative*M*B.derivative)*CharTwo.two_eq_zero (R:=F[X])
private theorem short_order60 (M B A a n m J W r:F[X]) (μ:F) (x:F)
  (mn:μ≠0) (md:M.derivative=C μ) (je:J=(M*B).derivative)
  (jn:J≠0) (wn:W≠0) (M0:M≠0) (an:a≠0) (nn:n≠0) (mm:m≠0)
  (simple:m.rootMultiplicity x≤1)
  (Ae:C μ*A^4=(a*n)^4*B.derivative)
  (der:M^2*(M*A).derivative=n^4*m^2*W*r)
  (grad:a^2*M^10*J=W^5*n^12*m^8)
  (cost:ℕ) (good:cost=0∨(cost=40∧16≤B.rootMultiplicity x))
  (en:(A*B).derivative≠0):
  2*a.rootMultiplicity x+J.rootMultiplicity x+cost≤5*(A*B).derivative.rootMultiplicity x:=by
 have An:A≠0:=by intro e;apply en;rw[e,zero_mul,derivative_zero]
 have cn:C μ≠0:=C_ne_zero.mpr mn
 have bn:B.derivative≠0:=by
  intro e;apply mul_ne_zero cn (pow_ne_zero 4 An)
  rw[Ae,e,mul_zero]
 have val:=congrArg (fun p:F[X]=>p.rootMultiplicity x) grad
 rw[rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 an) (pow_ne_zero 10 M0)) jn),
   rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 an) (pow_ne_zero 10 M0)),
   rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 5 wn) (pow_ne_zero 12 nn)) (pow_ne_zero 8 mm)),
   rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 5 wn) (pow_ne_zero 12 nn)),
   rootMultiplicity_pow_eq _ an,rootMultiplicity_pow_eq _ M0,rootMultiplicity_pow_eq _ wn,
   rootMultiplicity_pow_eq _ nn,rootMultiplicity_pow_eq _ mm] at val
 have ao:=congrArg (fun p:F[X]=>p.rootMultiplicity x) Ae
 rw[rootMultiplicity_mul (mul_ne_zero cn (pow_ne_zero 4 An)),rootMultiplicity_C_ne_zero _ mn,
  rootMultiplicity_pow_eq _ An,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 4 (mul_ne_zero an nn)) bn),
  rootMultiplicity_pow_eq _ (mul_ne_zero an nn),rootMultiplicity_mul (mul_ne_zero an nn)] at ao
 have pay:cost=0∨(cost=40∧15≤J.rootMultiplicity x∧15≤B.derivative.rootMultiplicity x):=by
  rcases good with hz|⟨c,hb⟩
  ·exact .inl hz
  have b0:B≠0:=by intro e;rw[e,rootMultiplicity_zero] at hb;omega
  have q:=der_order48 (M*B) x (by rwa [←je])
  rw[←je,rootMultiplicity_mul (mul_ne_zero M0 b0)] at q
  have w:=der_order48 B x bn
  exact .inr ⟨c,by omega,by omega⟩
 let k:=(2*a.rootMultiplicity x+J.rootMultiplicity x+cost+4)/5
 have l:(X-C x)^k∣A.derivative*J:=by
  by_cases dz:A.derivative=0
  ·rw[dz,zero_mul];exact dvd_zero _
  rw[←le_rootMultiplicity_iff (mul_ne_zero dz jn),rootMultiplicity_mul (mul_ne_zero dz jn)]
  have dr:=der_order48 A x dz
  dsimp only[k]
  rcases pay with zero | pay
  case inr => omega
  by_cases ay:a.rootMultiplicity x=1
  ·by_cases nz:n.rootMultiplicity x=0
   ·have jp:0<J.rootMultiplicity x:=by omega
    omega
   omega
  omega
 have z:(X-C x)^k∣(M*A).derivative*B.derivative:=by
  by_cases dz:(M*A).derivative=0
  ·rw[dz,zero_mul];exact dvd_zero _
  have nz:n^4*m^2*W*r≠0:=by rw[←der];exact mul_ne_zero (pow_ne_zero 2 M0) dz
  have dd:=congrArg (fun p:F[X]=>p.rootMultiplicity x) der
  rw[rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 M0) dz),rootMultiplicity_pow_eq _ M0,
   rootMultiplicity_mul nz,rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 nn)
     (pow_ne_zero 2 mm)) wn),rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 4 nn) (pow_ne_zero 2 mm)),
   rootMultiplicity_pow_eq _ nn,rootMultiplicity_pow_eq _ mm] at dd
  rw[←le_rootMultiplicity_iff (mul_ne_zero dz bn),rootMultiplicity_mul (mul_ne_zero dz bn)]
  dsimp only[k]
  omega
 have h:=dvd_add l z
 rw[←short_identity60 M B A J μ md je,←le_rootMultiplicity_iff (mul_ne_zero cn en),
  rootMultiplicity_mul (mul_ne_zero cn en),rootMultiplicity_C_ne_zero _ mn] at h
 dsimp only[k] at h
 omega
theorem short_zero60 [IsAlgClosed F] (M B A a n m J W r:F[X]) (μ:F)
  (mn:μ≠0) (md:M.derivative=C μ) (je:J=(M*B).derivative)
  (jn:J≠0) (wn:W≠0) (M0:M≠0) (an:a≠0) (nn:n≠0) (mm:m≠0)
  (simple:∀ x,m.rootMultiplicity x≤1)
  (Ae:C μ*A^4=(a*n)^4*B.derivative)
  (der:M^2*(M*A).derivative=n^4*m^2*W*r)
  (grad:a^2*M^10*J=W^5*n^12*m^8)
  (tr:Finset F) (hit:∀ y∈tr,16≤B.rootMultiplicity y)
  (sz:B.natDegree<M.natDegree)
  (space:12*a.natDegree+20*n.natDegree+21*B.natDegree<4*M.natDegree+160*tr.card):
  M^2*A*J=B*(n^4*m^2*W*r):=by
 have flat:(A*B).derivative=0:=by
  by_contra en
  let s:=a.roots.toFinset ∪ J.roots.toFinset ∪ tr
  have hv (x:F) (_:x∈s):=short_order60 M B A a n m J W r μ x mn md je jn wn M0 an nn mm (simple x) Ae der grad
    (if x∈tr then 40 else 0) (by
     split
     ·exact .inr ⟨rfl,hit x (by assumption)⟩
     ·exact .inl rfl) en
  have cost:=Finset.sum_le_sum hv
  have sum:(∑ x∈s,if x∈tr then (40:ℕ) else 0)=tr.card*40:=by
   rw[←Finset.sum_filter,Finset.sum_const,smul_eq_mul]
   have f:s.filter (fun x=>x∈tr)=tr:=by ext;simp[s];tauto
   rw[f]
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,sum,
   sum_multiplicities_eq_degree a s (fun _ h=>Finset.mem_union_left _ (Finset.mem_union_left _ h)),
   sum_multiplicities_eq_degree J s (fun _ h=>Finset.mem_union_left _ (Finset.mem_union_right _ h))] at cost
  have top:=sum_multiplicities_le_degree (A*B).derivative s
  have cn:C μ≠0:=C_ne_zero.mpr mn
  have An:A≠0:=by intro e;apply en;rw[e,zero_mul,derivative_zero]
  have bn:B.derivative≠0:=by
   intro e;apply mul_ne_zero cn (pow_ne_zero 4 An)
   rw[Ae,e,mul_zero]
  have dc:=congrArg natDegree Ae
  rw[natDegree_C_mul mn,natDegree_pow,natDegree_mul (pow_ne_zero 4 (mul_ne_zero an nn)) bn,
   natDegree_pow,natDegree_mul an nn] at dc
  have db:=natDegree_derivative_le B
  have ep:=(natDegree_derivative_le (A*B)).trans ((Nat.sub_le _ _).trans natDegree_mul_le)
  have jd:J.natDegree=M.natDegree+B.derivative.natDegree:=by
   rw[je,derivative_mul,md,add_comm,natDegree_add_eq_left_of_natDegree_lt,natDegree_mul M0 bn]
   rw[natDegree_C_mul mn,natDegree_mul M0 bn]
   omega
  omega
 rw[←der,je]
 have e:(A*B).derivative=0:=flat
 rw[derivative_mul] at e
 rw[derivative_mul,derivative_mul]
 linear_combination M^3*e-(M^3*B*A.derivative)*CharTwo.two_eq_zero (R:=F[X])
end ProximityPrize.SubmissionBinaryLower.B6443Zero
end
set_option maxHeartbeats 1950000
set_option maxRecDepth 5600
namespace ProximityPrize.SubmissionBinaryLower.B6443Zero
open Polynomial B6445Zero B6430ZeroMiddleDirect
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {F:Type} [Field F] [CharP F 2]
private theorem low60 (p:F[X]) (x:F) (ne:p≠0) (m:ℕ) (lt:m≤p.rootMultiplicity x):
  (X-C x)^m∣p:=(le_rootMultiplicity_iff ne).mp lt
private theorem simple_u60 (a c W P V u l:F[X]) (x:F)
  (κ:ℕ) (k:1≤κ) (an:a≠0) (cn:c≠0) (wn:W≠0) (pn:P≠0)
  (fr:P=a*V^4+c*W^4) (vp:V=a*l+c*u)
  (cd:κ≤c.rootMultiplicity x) (ld:(X-C x)^κ∣l)
  (ap:2≤a.rootMultiplicity x) (wd:a.rootMultiplicity x+κ-1≤W.rootMultiplicity x)
  (pp:P.rootMultiplicity x=a.rootMultiplicity x+4*κ):u.eval x≠0:=by
 intro uz
 have up:X-C x∣u:=dvd_iff_isRoot.mpr uz
 have vd:(X-C x)^(κ+1)∣V:=by
  rw[vp]
  apply dvd_add
  ·rw[add_comm,pow_add];exact mul_dvd_mul (low60 a x an 1 (by omega)) ld
  ·rw[pow_succ];exact mul_dvd_mul (low60 c x cn _ cd) up
 let j:=a.rootMultiplicity x+4*κ+1
 have high:(X-C x)^j∣P:=by
  rw[fr]
  apply dvd_add
  ·have v:=(mul_dvd_mul (low60 a x an _ le_rfl) (pow_dvd_pow_of_dvd vd 4))
   rw[←pow_mul,←pow_add] at v
   exact (pow_dvd_pow _ (by unfold j;omega)).trans v
  ·have r:=mul_dvd_mul (low60 c x cn _ cd) (pow_dvd_pow_of_dvd (low60 W x wn _ le_rfl) 4)
   rw[←pow_mul,←pow_add] at r
   exact (pow_dvd_pow _ (by unfold j;omega)).trans r
 rw[←le_rootMultiplicity_iff pn] at high
 dsimp only[j] at high
 omega
private theorem simple_U60 (a c W M U:F[X]) (x:F) (μ:F)
  (mn:μ≠0) (cn:c≠0) (wn:W≠0) (M0:M≠0) (an:a≠0)
  (form:C μ*U^4=a^2*(C μ*(a*c)+W*M))
  (mp:M.rootMultiplicity x=1) (ap:2≤a.rootMultiplicity x)
  (cp:1≤c.rootMultiplicity x) (wp:2≤W.rootMultiplicity x):U.derivative.eval x=0:=by
 by_cases uz:U=0
 ·rw[uz,derivative_zero,eval_zero]
 have dv:(X-C x)^5∣C μ*U^4:=by
  rw[form,show 5=2*2+1 by decide,pow_add,pow_mul]
  refine mul_dvd_mul (pow_dvd_pow_of_dvd (low60 a x an _ ap) 2) (dvd_add ?_ ?_)
  ·exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (low60 c x cn _ cp) _) _
  ·exact dvd_mul_of_dvd_right (low60 M x M0 1 mp.ge) _
 rw[←le_rootMultiplicity_iff (mul_ne_zero (C_ne_zero.mpr mn) (pow_ne_zero 4 uz)),
  rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr mn) (pow_ne_zero 4 uz)),
  rootMultiplicity_pow_eq _ uz,rootMultiplicity_C_ne_zero μ mn] at dv
 obtain ⟨b,hb⟩:=low60 U x uz 2 (by omega)
 rw[hb,derivative_mul,char2_derivative_sq,zero_mul,zero_add,eval_mul,eval_pow,eval_sub,
  eval_X,eval_C,sub_self,zero_pow (by decide:2≠0),zero_mul]
theorem simple60 [IsAlgClosed F] (a c W M P V u l n m H d v:F[X]) (μ:F) (x:F)
  (mn:μ≠0) (dn:d≠0) (an:a≠0) (cn:c≠0) (wn:W≠0) (pn:P≠0)
  (M0:M≠0) (nn:n≠0) (mm:m≠0) (hn:H≠0) (simple:∀ y,m.rootMultiplicity y≤1)
  (normal:C μ*(a*c*d^4)=W*M*d^4+C μ*(a^2*v^4))
  (fr:P=a*V^4+c*W^4) (grad:(a*c).derivative=W)
  (factor:P*n^12*m^7=a*M^11*H)
  (vp:V=a*l+c*u) (ud:u.derivative=0) (ld:l.derivative=0)
  (tr:Finset F) (hit:∀ y∈tr,16≤(H*m).rootMultiplicity y)
  (sz:(H*m).natDegree<M.natDegree)
  (space:12*a.natDegree+20*n.natDegree+21*(H*m).natDegree<4*M.natDegree+160*tr.card)
  (mp:M.rootMultiplicity x=1) (np:n.rootMultiplicity x=0)
  (bp:H.rootMultiplicity x+m.rootMultiplicity x=1)
  (κ:ℕ) (kt:κ+2*m.rootMultiplicity x=3)
  (cd:κ≤c.rootMultiplicity x) (lp:(X-C x)^κ∣l)
  (wd:a.rootMultiplicity x+κ-1≤W.rootMultiplicity x)
  (pp:P.rootMultiplicity x=a.rootMultiplicity x+4*κ):
  a.rootMultiplicity x≤1:=by
 by_contra! h
 have sm:=simple x
 obtain ⟨U,md,form⟩:=short_clear60 a c M W d v μ mn wn dn grad normal
 obtain ⟨A,rel,ae⟩:=short_root60 a c M W P V n m H U μ mn M0 md fr grad factor form
 have dl:=short_derive60 a c M W V n m U A u l rel grad vp ud ld
 let B:=H*m
 let J:=(M*B).derivative
 have b0:B≠0:=mul_ne_zero hn mm
 have bo:B.rootMultiplicity x=1:=by rw[show B=H*m from rfl,rootMultiplicity_mul b0,bp]
 have bx:B.derivative.eval x≠0:=z43_unit1 B x b0 bo
 have bd:B.derivative≠0:=fun e=>bx (by rw[e,eval_zero])
 have an0:A≠0:=by
  intro e
  apply mul_ne_zero (pow_ne_zero 4 (mul_ne_zero an nn)) bd
  rw[←ae,e,zero_pow (by decide:4≠0),mul_zero]
 have jg:a^2*M^10*J=W^5*n^12*m^8:=z43_gradient a c M W P V n m H fr grad factor
 have nn0:=mul_ne_zero (mul_ne_zero (pow_ne_zero 5 wn) (pow_ne_zero 12 nn)) (pow_ne_zero 8 mm)
 have jn:J≠0:=fun e=>nn0 (by rw[←jg,e,mul_zero])
 have ev:=short_zero60 M B A a n m J W (u+U.derivative) μ mn md rfl jn wn M0 an nn mm simple ae dl jg tr hit sz space
 have uv:=simple_u60 a c W P V u l x κ (by omega) an cn wn pn fr vp cd lp h wd pp
 have Uv:=simple_U60 a c W M U x μ mn cn wn M0 an form mp h (by omega) (by omega)
 have rv:(u+U.derivative).eval x≠0:=by rw[eval_add,Uv,add_zero];exact uv
 have rn:u+U.derivative≠0:=fun e=>rv (by rw[e,eval_zero])
 have w0:=mul_ne_zero (mul_ne_zero (pow_ne_zero 4 nn) (pow_ne_zero 2 mm)) wn
 have eq:=congrArg (fun p:F[X]=>p.rootMultiplicity x) ev
 rw[rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 M0) an0) jn),
  rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 M0) an0),rootMultiplicity_pow_eq _ M0,
  rootMultiplicity_mul (mul_ne_zero b0 (mul_ne_zero w0 rn)),rootMultiplicity_mul (mul_ne_zero w0 rn),
  rootMultiplicity_mul w0,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 4 nn) (pow_ne_zero 2 mm)),
  rootMultiplicity_pow_eq _ nn,rootMultiplicity_pow_eq _ mm,rootMultiplicity_eq_zero rv,mp,np,bo] at eq
 have ao:=congrArg (fun p:F[X]=>p.rootMultiplicity x) ae
 rw[rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr mn) (pow_ne_zero 4 an0)),
  rootMultiplicity_C_ne_zero _ mn,rootMultiplicity_pow_eq _ an0,
  rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 4 (mul_ne_zero an nn)) bd),
  rootMultiplicity_pow_eq _ (mul_ne_zero an nn),rootMultiplicity_mul (mul_ne_zero an nn),
  rootMultiplicity_eq_zero bx,np] at ao
 have jo:=congrArg (fun p:F[X]=>p.rootMultiplicity x) jg
 rw[rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 an) (pow_ne_zero 10 M0)) jn),
  rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 an) (pow_ne_zero 10 M0)),
  rootMultiplicity_mul nn0,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 5 wn) (pow_ne_zero 12 nn)),
  rootMultiplicity_pow_eq _ an,rootMultiplicity_pow_eq _ M0,rootMultiplicity_pow_eq _ wn,
  rootMultiplicity_pow_eq _ nn,rootMultiplicity_pow_eq _ mm,np,mp] at jo
 omega
end ProximityPrize.SubmissionBinaryLower.B6443Zero
end UnitZSimple60

section UnitZMiss63
section EarlierProof
section
namespace ProximityPrize.SubmissionBinaryLower.B6443Zero
open B6430ZeroMiddleDirect B6430Wall1Hasse2
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N Ndom)
open B6401ContactKerD B6401QuotInterp B6401KerDOrders
open B6407Table4Common B6407Table4Common.KerD45Data B6407Table4Common.KerD45Syzygy
open B6407ExteriorNative B6407TerminalResultant B6407ProfileTowerMinors B6407ZeroMiddle
open B6407NativePlace (sum_multiplicities_le_degree sum_multiplicities_eq_degree)
open B6407H16Total (nativeExceptional)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
open B6445Zero
variable {F:Type} [Field F] [CharP F 2]

/-- Every simple root of H*m is a locator root. At a putative exterior
simple root the differentiated identity forces A to vanish, hence a also
vanishes. The gradient and the order of its derivative then disagree. -/
theorem root_support63 [IsAlgClosed F] (a c W M P V u l n m H d v:F[X]) (μ:F) (x:F)
  (mn:μ≠0) (dn:d≠0) (an:a≠0) (cn:c≠0) (wn:W≠0) (pn:P≠0)
  (M0:M≠0) (nn:n≠0) (mm:m≠0) (hn:H≠0) (simple:∀ y,m.rootMultiplicity y≤1)
  (normal:C μ*(a*c*d^4)=W*M*d^4+C μ*(a^2*v^4))
  (fr:P=a*V^4+c*W^4) (grad:(a*c).derivative=W)
  (factor:P*n^12*m^7=a*M^11*H)
  (vp:V=a*l+c*u) (ud:u.derivative=0) (ld:l.derivative=0)
  (tr:Finset F) (hit:∀ y∈tr,16≤(H*m).rootMultiplicity y)
  (sz:(H*m).natDegree<M.natDegree)
  (space:12*a.natDegree+20*n.natDegree+21*(H*m).natDegree<4*M.natDegree+160*tr.card)
  (np:n.eval x≠0) (bp:(H*m).eval x=0) (db:(H*m).derivative.eval x≠0):
  M.eval x=0:=by
 by_contra hx
 obtain ⟨U,md,form⟩:=short_clear60 a c M W d v μ mn wn dn grad normal
 obtain ⟨A,rel,ae⟩:=short_root60 a c M W P V n m H U μ mn M0 md fr grad factor form
 have dl:=short_derive60 a c M W V n m U A u l rel grad vp ud ld
 let B:=H*m
 let J:=(M*B).derivative
 have b0:B≠0:=mul_ne_zero hn mm
 have bx:B.derivative.eval x≠0:=db
 have bd:B.derivative≠0:=fun e=>bx (by rw[e,eval_zero])
 have an0:A≠0:=by
  intro e
  apply mul_ne_zero (pow_ne_zero 4 (mul_ne_zero an nn)) bd
  rw[←ae,e,zero_pow (by decide:4≠0),mul_zero]
 have jg:a^2*M^10*J=W^5*n^12*m^8:=z43_gradient a c M W P V n m H fr grad factor
 have nn0:=mul_ne_zero (mul_ne_zero (pow_ne_zero 5 wn) (pow_ne_zero 12 nn)) (pow_ne_zero 8 mm)
 have jn:J≠0:=fun e=>nn0 (by rw[←jg,e,mul_zero])
 have ev:=short_zero60 M B A a n m J W (u+U.derivative) μ mn md rfl jn wn M0 an nn mm simple ae dl jg tr hit sz space
 have jx:J.eval x≠0:=by
  unfold J
  rw[derivative_mul,eval_add,eval_mul,show B.eval x=0 from bp,mul_zero,zero_add,eval_mul]
  exact mul_ne_zero hx bx
 have ag:A.eval x=0:=by
  have e:=congrArg (eval x) ev
  simp only [eval_mul,eval_pow,show B.eval x=0 from bp,zero_mul] at e
  exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right jx)).resolve_left (pow_ne_zero _ hx)
 have ax:a.eval x=0:=by
  have e:=congrArg (eval x) ae
  rw[eval_mul,eval_pow,ag,zero_pow (by decide:4≠0),mul_zero,eval_mul,eval_pow,eval_mul] at e
  exact (mul_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp e.symm).resolve_right bx))).resolve_right np
 have pos:0<a.rootMultiplicity x:=(rootMultiplicity_pos an).mpr ax
 have jo:=congrArg (fun p:F[X]=>p.rootMultiplicity x) jg
 rw[rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 an) (pow_ne_zero 10 M0)) jn),
  rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 an) (pow_ne_zero 10 M0)),
  rootMultiplicity_pow_eq _ an,rootMultiplicity_pow_eq _ M0,
  rootMultiplicity_mul nn0,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 5 wn) (pow_ne_zero 12 nn)),
  rootMultiplicity_pow_eq _ wn,rootMultiplicity_pow_eq _ nn,rootMultiplicity_pow_eq _ mm,
  rootMultiplicity_eq_zero hx,rootMultiplicity_eq_zero jx] at jo
 have d:=der_order48 (a*c) x (grad.symm ▸ wn)
 rw[grad,rootMultiplicity_mul (mul_ne_zero an cn)] at d
 omega

theorem native_support63 {D:KerD45Data} (S:KerD45Syzygy D)
  (mid:D.gj 1=0)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  {H:L[X]} (hn:H≠0) (eq:z43_rhs D=z43_lhs D*H)
  (h:ℕ) (upper:8*(D.W_F-5242874)+12*D.n0+7*D.n1≤h+2097176)
  (small:D.n1+h≤422222) (room:12*(D.W_F-5242874)+20*D.n0+21*(D.n1+h)<4*2097152+160*D.n3)
  (triples:(z43_sites D 3).card=D.n3) (hit:∀ x∈z43_sites D 3,16≤H.rootMultiplicity x)
  (x:L) (bp:(H*z43_poly (z43_sites D 1)).eval x=0)
  (db:(H*z43_poly (z43_sites D 1)).derivative.eval x≠0):
  (Ndom.map ι).eval x=0:=by
 by_contra hx
 have none:∀i:I,ι (BinaryIRSProfile.domain i)≠x:=by
  intro j hj
  apply hx
  rw[← hj]
  apply (rootMultiplicity_pos z43_mn).mp
  rw[rootMultiplicity_Ndom_node]
  decide
 let i:I:=Classical.arbitrary I
 have hmap_ne:∀ p:K[X],p≠0 → p.map ι≠0 :=
  fun p hp => (Polynomial.map_ne_zero_iff ι.injective).mpr hp
 have hCne:(D.gj 0+D.gj 2*C ((D.y i) ^ 4)).map ι≠0 :=
  hmap_ne _ (zero_middle_resultant_identity S mid (D.y i)).2.2.2.1
 obtain ⟨μ,_,_,mn,_,_,_,nform⟩:=zero_middle_normal_form_clear43 S mid R T normal
 obtain ⟨d,v,dn,form⟩:=nform (D.y i)
 obtain ⟨_,grad,wn,_,_,res⟩:=zero_middle_resultant_identity S mid (D.y i)
 let c:=(D.gj 0+D.gj 2*C (D.y i^4)).map ι
 let a:=(D.gj 2).map ι
 let u:=((D.A0sh (D.y i) 2).comp (X^2)).map ι
 let l:=((D.A0sh (D.y i) 0).comp (X^2)).map ι
 let M:=Ndom.map ι
 let W:=(D.gj 2*D.gj 0).derivative.map ι
 let n:=z43_poly (z43_sites D 0)
 let m:=z43_poly (z43_sites D 1)
 have nn:n≠0:=z43_poly_n _
 have mm:m≠0:=z43_poly_n _
 have md:∀ x,m.rootMultiplicity x≤1:=by intro x;unfold m;rw[z43_poly_ord];split<;>omega
 have m0:ι μ≠0:=fun t=>mn (ι.injective (t.trans (map_zero ι).symm))
 have ff:C (ι μ)*(a*c*(d.map ι)^4)=W*M*(d.map ι)^4+C (ι μ)*(a^2*(v.map ι)^4):=by
  simpa only [Polynomial.map_C,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,a,c,W,M]
   using congrArg (Polynomial.map ι) form
 have rr:D.ResY.map ι=a*(a*l+c*u)^4+c*W^4:=by
  simpa only [Polynomial.map_C,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,a,c,W,l,u]
   using congrArg (Polynomial.map ι) res
 have gg:(a*c).derivative=W:=by
  unfold a c W
  rw[←Polynomial.map_mul,derivative_map,grad]
 have du:u.derivative=0:=by unfold u;rw[derivative_map,derivative_comp_X_sq_char2,Polynomial.map_zero]
 have dl:l.derivative=0:=by unfold l;rw[derivative_map,derivative_comp_X_sq_char2,Polynomial.map_zero]
 have bz0:(H*m).natDegree<M.natDegree:=by
  unfold m M
  rw[natDegree_mul hn mm,z43_poly_deg,z43_first,z43_M]
  have ff:=z43_factor_deg D hn eq
  omega
 have hits (x:L) (hx:x∈z43_sites D 3):16≤(H*m).rootMultiplicity x:=by
  rw[rootMultiplicity_mul (mul_ne_zero hn mm)]
  exact (hit x hx).trans (Nat.le_add_right _ _)
 have space:12*a.natDegree+20*n.natDegree+21*(H*m).natDegree<4*M.natDegree+160*(z43_sites D 3).card:=by
  rw[triples]
  unfold n m M a
  rw[natDegree_mul hn mm,z43_poly_deg,z43_poly_deg,z43_zero,z43_first,z43_M]
  have aa:=z43_t D
  have ff:=z43_factor_deg D hn eq
  omega
 have np:n.eval x≠0:=by
  intro hx'
  have pos:0<n.rootMultiplicity x:=(rootMultiplicity_pos nn).mpr hx'
  unfold n at pos
  rw[z43_poly_ord,ite_eq_right (z43_away_not_mem none D 0)] at pos
  omega
 apply hx
 exact root_support63 a c W M (D.ResY.map ι) (a*l+c*u) u l n m H (d.map ι) (v.map ι) (ι μ)
  x m0 (hmap_ne d dn) (z43_an D) hCne (hmap_ne _ wn) (z43_fn D) z43_mn nn mm hn
  md ff rr gg eq rfl du dl _ hits bz0 space np bp db
end ProximityPrize.SubmissionBinaryLower.B6443Zero
end
end EarlierProof
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6445Zero
open Polynomial B6444Field B6444Jet B6430Wall1Hasse2
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
variable {S:Source F} {η:BF64 →+* F} {p:F[X]}
variable {a b c Zp W:F[X]}
open B6407NativePlace (sum_multiplicities_le_degree sum_multiplicities_eq_degree)
def MassPrice63 (L:Type) [Field L] [CharP L 2] : Prop :=
 ∀ {S:Source L} {η:BF64 →+* L} {p:L[X]} (f:Split60 S η p) {R:Finset L},
   Joint S R → 4*R.card≤512+3*S.U.natDegree ∧ 5*R.card≤1024+3*S.U.natDegree ∧ 6*R.card≤1536+3*S.U.natDegree

theorem finish_jet63 [IsAlgClosed F] (price:MassPrice63 F) (η:BF64 →+* F) (M B J D:F[X]) (μ:F)
  (eq:M=linear η low6+(linear η high6)^(2^8))
  (deg:M.natDegree=2097152) (jn:J≠0) (mn:M≠0) (nn:μ≠0)
  (h:ℕ) (s R:Finset F)
  (triples exc:Finset F) (sep:Disjoint s exc) (dis:Disjoint (s ∪ exc) triples)
  (outside:Finset F) (away:Disjoint ((s ∪ exc) ∪ triples) outside)
  (hit4: ∀ x∈outside,4≤B.rootMultiplicity x)
  (bn:B≠0) (derB:D=B.derivative) (hit3: ∀ x∈triples,16≤ B.rootMultiplicity x)
  (bd:B.natDegree≤ s.card+h)
  (small:s.card+h ≤422222)
  (der:D.derivative=0)
  (id:J=M*D+C μ*B) (zero: ∀ i,i<8→hasseD (2^i) J D=0)
  (hit: ∀ x∈R,M.eval x=0∧B.eval x=0∧D.eval x≠0)
  (dirty: ∀ x∈s,x∉R→4≤B.rootMultiplicity x)
  (simple:∀ x,B.eval x=0→D.eval x≠0→M.eval x=0)
  (domain:∀ x∈(s ∪ exc) ∪ triples,M.eval x=0)
  (first: ∀ x∈s ∪ exc,x∉R→B.eval x=0∧D.eval x=0):
  R.card=0 ∨
   (s.card+2*exc.card+16*triples.card+2*outside.card≤512+h ∧
    2*s.card+2*exc.card+16*triples.card+2*outside.card≤1024+h ∧
    3*s.card+2*exc.card+16*triples.card+2*outside.card≤1536+h):=by
 by_cases empty:R.card=0
 ·omega
 obtain ⟨x,hx⟩:=Finset.card_pos.mp (Nat.pos_of_ne_zero empty)
 have dn:D≠0:=by intro n;apply (hit _ hx).2.2;rw[n,eval_zero]
 obtain ⟨S,p,g,f,gn,hj,hd,dy⟩:=make_jet60 η M B J D μ eq deg dn jn mn nn (bd.trans small) id zero
 have joint:Joint S R:=by
  intro y hy
  obtain ⟨m,b,d⟩:=hit y hy
  have j:J.eval y=0:=by rw[id,eval_add,eval_mul,eval_mul,m,b,zero_mul,mul_zero,add_zero]
  rw[hd,eval_mul,eval_pow] at d
  have ge:=(mul_ne_zero_iff.mp d).1
  have en:S.e.eval y≠0:=by intro n;apply d;rw[n,zero_pow (by decide:(2:ℕ)^8≠0),mul_zero]
  rw[hj,eval_mul,eval_pow] at j
  have j0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp j).resolve_left ge)
  have hs:S.U=M*S.e^(2^8)+S.J^(2^8):=by
   rw[eq,f.ej,f.eu,f.len,show (256:ℕ)=2^8 by decide,add_pow_char_pow _ _ 2,mul_pow]
   linear_combination -((linear η high6)^(2^8)*S.e^(2^8))*CharTwo.two_eq_zero (R:=F[X])
  exact ⟨j0,by rw[hs,eval_add,eval_mul,eval_pow,eval_pow,m,j0,zero_mul,
   zero_pow (by decide:(2:ℕ)^8≠0),add_zero],en⟩
 have gd:g.derivative=0:=by
  have ep:S.e^(2^8)≠0:=by
   intro ez
   exact dn (by rw[hd,ez,mul_zero])
  have pd:(S.e^(2^8)).derivative=0:=by
   rw[derivative_pow]
   have cast:((2^8:ℕ):F)=0:=by rw[Nat.cast_pow,Nat.cast_ofNat,CharTwo.two_eq_zero,zero_pow (by decide:(8:ℕ)≠0)]
   rw[cast,C_0,zero_mul,zero_mul]
  rw[hd,derivative_mul,pd,mul_zero,add_zero] at der
  exact (mul_eq_zero.mp der).resolve_right ep
 have lost (y:F) (hy:y∈(s ∪ exc) \ R):0< g.rootMultiplicity y:=by
  obtain ⟨ins,out⟩:=Finset.mem_sdiff.mp hy
  obtain ⟨b,d⟩:=first y ins out
  have j:J.eval y=0:=by rw[id,eval_add,eval_mul,eval_mul,d,b,mul_zero,mul_zero,add_zero]
  apply (rootMultiplicity_pos gn).mpr
  by_contra ng
  change g.eval y≠0 at ng
  rw[hj,eval_mul,eval_pow] at j
  rw[hd,eval_mul,eval_pow] at d
  have j0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp j).resolve_left ng)
  have e0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp d).resolve_left ng)
  obtain ⟨u,v,w⟩:=f.red
  have t:=congrArg (eval y) w
  simp only[eval_add,eval_mul,j0,e0,mul_zero,add_zero,eval_one] at t
  exact zero_ne_one t
 have lost2 (y:F) (hy:y∈(s ∪ exc) \ R):2≤ g.rootMultiplicity y:=by
  have gv:g.IsRoot y:=(rootMultiplicity_pos gn).mp (lost y hy)
  obtain ⟨q,hq⟩:=dvd_iff_isRoot.mpr gv
  have qv:=congrArg (eval y) gd
  rw[hq,derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,one_mul,
   eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero,eval_zero] at qv
  rw[le_rootMultiplicity_iff gn,_root_.sq,hq]
  exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr qv)
 have deep (y:F) (k:ℕ) (hy:k+1≤B.rootMultiplicity y):k≤g.rootMultiplicity y:=by
  have lowD:k≤D.rootMultiplicity y:=by
   rw[derB]
   have d':=der_order48 B y (by rwa [← derB])
   omega
  have lowJ:k≤J.rootMultiplicity y:=by
   rw[le_rootMultiplicity_iff jn,id]
   exact dvd_add (dvd_mul_of_dvd_right ((le_rootMultiplicity_iff dn).mp lowD) _)
    (dvd_mul_of_dvd_right ((le_rootMultiplicity_iff bn).mp (by omega)) _)
  by_contra ng
  have e0:S.e.eval y=0:=by
   by_contra nz
   have ed:(S.e^(2^8)).rootMultiplicity y=0:=by
    by_contra! h
    have r:=(rootMultiplicity_pos (pow_ne_zero _ f.en)).mp (Nat.pos_of_ne_zero h)
    exact pow_ne_zero _ nz (by simpa only [eval_pow] using (show (S.e^(2^8)).eval y=0 from r))
   rw[hd,rootMultiplicity_mul (show g*S.e^(2^8)≠0 by rwa [← hd]),ed] at lowD
   omega
  have j0:S.J.eval y=0:=by
   by_contra nz
   have ed:(S.J^(2^8)).rootMultiplicity y=0:=by
    by_contra! h
    have r:=(rootMultiplicity_pos (pow_ne_zero _ f.jn)).mp (Nat.pos_of_ne_zero h)
    exact pow_ne_zero _ nz (by simpa only [eval_pow] using (show (S.J^(2^8)).eval y=0 from r))
   rw[hj,rootMultiplicity_mul (show g*S.J^(2^8)≠0 by rwa [← hj]),ed] at lowJ
   omega
  obtain ⟨u,v,w⟩:=f.red
  have t:=congrArg (eval y) w
  simp only[eval_add,eval_mul,j0,e0,mul_zero,add_zero,eval_one] at t
  exact zero_ne_one t
 have even60 (y:F):g.rootMultiplicity y%2=0:=by
  by_contra ne
  exact (derivative_odd60 g y gn (by omega)).1 gd
 have highloss (y:F) (hy:y∈triples):16≤g.rootMultiplicity y:=by
  have r:=deep y 15 (hit3 y hy)
  have:=even60 y
  omega
 have awayloss (y:F) (hy:y∈outside):4≤g.rootMultiplicity y:=by
  have r:=deep y 3 (hit4 y hy)
  have:=even60 y
  omega
 have plus (y:F) (hy:y∈(s ∪ exc) \ R):
   2+(if y∈s then 2 else 0)≤g.rootMultiplicity y:=by
  split
  next hh=>
   have r:=deep y 3 (dirty y hh (Finset.mem_sdiff.mp hy).2)
   have:=even60 y
   omega
  next=>exact lost2 y hy
 have dis3:Disjoint ((s ∪ exc) \ R) triples:=
  Finset.disjoint_left.mpr fun _ hy ht=> Finset.disjoint_left.mp dis (Finset.mem_sdiff.mp hy).1 ht
 let U:=S.U.roots.toFinset
 let T:=U.filter (fun x=> M.eval x=0)
 have uc:U.card=S.U.natDegree:=by
  unfold U
  rw[Multiset.toFinset_card_of_nodup (nodup_roots (Narrow62.sep62 η f)),
   IsAlgClosed.card_roots_eq_natDegree]
 have uz (x:F) (hx:x∈U):S.U.eval x=0:=
  (mem_roots f.un).mp (Multiset.mem_toFinset.mp hx)
 have hs:S.U=M*S.e^(2^8)+S.J^(2^8):=by
  rw[eq,f.ej,f.eu,f.len,show (256:ℕ)=2^8 by decide,add_pow_char_pow _ _ 2,mul_pow]
  linear_combination -((linear η high6)^(2^8)*S.e^(2^8))*CharTwo.two_eq_zero (R:=F[X])
 have ext:Joint S T:=by
  intro x hx
  obtain ⟨mem,me⟩:=Finset.mem_filter.mp hx
  have ue:=uz x mem
  have jx:S.J.eval x=0:=by
   rw[hs,eval_add,eval_mul,me,zero_mul,zero_add,eval_pow] at ue
   exact eq_zero_of_pow_eq_zero ue
  refine ⟨jx,ue,?_⟩
  intro ex
  obtain ⟨a,b,h⟩:=f.red
  have z:=congrArg (eval x) h
  simp only[eval_add,eval_mul,jx,ex,mul_zero,add_zero,eval_one] at z
  exact zero_ne_one z
 have inc:R⊆T:=by
  intro x hx
  exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots f.un).mpr (joint x hx).2.1),(hit x hx).1⟩
 have tr:=Finset.card_le_card inc
 have ts:T⊆U:=Finset.filter_subset _ _
 have miss:(U \ T).card=S.U.natDegree-T.card:=by
  rw[Finset.card_sdiff_of_subset ts,uc]
 have us:=Finset.card_le_card ts
 have bz (x:F) (hx:x∈U):B.eval x=0:=by
  apply (mul_eq_zero.mp (show μ*B.eval x=0 from ?_)).resolve_left nn
  have z:=congrArg (eval x) id
  have e:=uz x hx
  rw[hs,eval_add,eval_mul,eval_pow,eval_pow] at e
  rw[hj,hd,eval_mul,eval_pow,eval_add,eval_mul,eval_mul,eval_pow,eval_mul,eval_C] at z
  linear_combination -z+g.eval x*e-(M.eval x*g.eval x*S.e.eval x^(2^8))*CharTwo.two_eq_zero (R:=F)
 have extra (x:F) (hx:x∈U \ T):2≤g.rootMultiplicity x:=by
  obtain ⟨mem,miss⟩:=Finset.mem_sdiff.mp hx
  have ne:M.eval x≠0:=fun e=>miss (Finset.mem_filter.mpr ⟨mem,e⟩)
  have dx:D.eval x=0:=by by_contra bad;exact ne (simple x (bz x mem) bad)
  have jx:J.eval x=0:=by rw[id,eval_add,eval_mul,eval_mul,dx,bz x mem,mul_zero,mul_zero,add_zero]
  have pos:0<g.rootMultiplicity x:=by
   apply (rootMultiplicity_pos gn).mpr
   by_contra neg
   rw[hj,eval_mul,eval_pow] at jx
   rw[hd,eval_mul,eval_pow] at dx
   have e0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp dx).resolve_left neg)
   have j0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp jx).resolve_left neg)
   obtain ⟨a,b,r⟩:=f.red
   have z:=congrArg (eval x) r
   simp only[eval_add,eval_mul,j0,e0,mul_zero,add_zero,eval_one] at z
   exact zero_ne_one z
  have:=even60 x
  omega
 let V:=U \ T
 have dis4:Disjoint (((s ∪ exc) \ R) ∪ triples) (outside ∪ V):=by
  refine Disjoint.mono_left (Finset.union_subset_union Finset.sdiff_subset (Finset.Subset.refl _)) ?_
  apply Finset.disjoint_union_right.mpr
  refine ⟨away,Finset.disjoint_left.mpr ?_⟩
  intro x hx hm
  obtain ⟨a,b⟩:=Finset.mem_sdiff.mp hm
  exact b (Finset.mem_filter.mpr ⟨a,domain x hx⟩)
 have aux (x:F) (hx:x∈outside ∪ V):
   2+(if x∈outside ∩ V then 2 else 0)≤g.rootMultiplicity x:=by
  by_cases a:x∈outside
  ·have:=awayloss x a;split<;>omega
  have:=extra x ((Finset.mem_union.mp hx).resolve_left a)
  simp [a,this]
 have total:=sum_multiplicities_le_degree g ((((s ∪ exc) \ R) ∪ triples) ∪ (outside ∪ V))
 rw[Finset.sum_union dis4,Finset.sum_union dis3] at total
 have inter:=Finset.card_le_card (show R ∩ (s ∪ exc) ⊆ R from Finset.inter_subset_left)
 have more:=(Nat.add_le_add (Nat.add_le_add (Finset.sum_le_sum plus) (Finset.sum_le_sum highloss))
    (Finset.sum_le_sum aux)).trans total
 simp only[Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,←Finset.sum_filter] at more
 have eq1:((s ∪ exc) \ R).filter (fun y=>y∈s)=s \ R:=by ext;simp;tauto
 have eq2:(outside ∪ V).filter (fun x=>x∈outside ∩ V)=outside ∩ V:=by ext;simp;tauto
 rw[eq1,eq2,Finset.card_sdiff,Finset.card_sdiff,Finset.card_union_of_disjoint sep] at more
 have both:=Finset.card_union_add_card_inter outside V
 change V.card=S.U.natDegree-T.card at miss
 have inter2:=Finset.card_le_card (show R ∩ s ⊆ R from Finset.inter_subset_left)
 have inter3:=Finset.card_le_card (show R ∩ s ⊆ s from Finset.inter_subset_right)
 obtain ⟨tiny,low,high⟩:=price f ext
 right
 clear * - more inter inter2 inter3 tr tiny low high dy both miss uc us bd
 omega
end
end ProximityPrize.SubmissionBinaryLower.B6445Zero
end
end UnitZMiss63

section UnitZGlobal60
section
namespace ProximityPrize.SubmissionBinaryLower.B6443Zero
open B6430ZeroMiddleDirect B6430Wall1Hasse2
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N Ndom)
open B6401ContactKerD B6401QuotInterp B6401KerDOrders
open B6407Table4Common B6407Table4Common.KerD45Data B6407Table4Common.KerD45Syzygy
open B6407ExteriorNative B6407TerminalResultant B6407ProfileTowerMinors B6407ZeroMiddle
open B6407NativePlace (sum_multiplicities_le_degree sum_multiplicities_eq_degree)
open B6407H16Total (nativeExceptional)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
theorem short_native60 {D:KerD45Data} (S:KerD45Syzygy D)
  (mid:D.gj 1=0)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  {H:L[X]} (hn:H≠0) (eq:z43_rhs D=z43_lhs D*H)
  (h:ℕ) (upper:8*(D.W_F-5242874)+12*D.n0+7*D.n1≤h+2097176)
  (small:D.n1+h≤422222) (room:12*(D.W_F-5242874)+20*D.n0+21*(D.n1+h)<4*2097152+160*D.n3)
  (triples:(z43_sites D 3).card=D.n3) (hit:∀ x∈z43_sites D 3,16≤H.rootMultiplicity x)
  (i:I)
  (case1:(D.k i=1∧H.rootMultiplicity (z43_node i)=0)∨
    (D.k i=2∧H.rootMultiplicity (z43_node i)=1)):
  ((D.gj 2).map ι).rootMultiplicity (z43_node i)≤1 ∧
    (D.k i=2→((D.gj 2).map ι).rootMultiplicity (z43_node i)=0):=by
 have hmap_ne:∀ p:K[X],p≠0 → p.map ι≠0 :=
  fun p hp => (Polynomial.map_ne_zero_iff ι.injective).mpr hp
 have hu:=z43_normal S mid R T normal (D.y i) (z43_node i)
 dsimp only at hu
 have hM:(Ndom.map ι).rootMultiplicity (z43_node i)=1:=rootMultiplicity_Ndom_node i
 rw[hM,mul_one] at hu
 obtain ⟨hmod,hm_ge,h1,hform⟩:=hu
 have hnode:z43_node i=ι (BinaryIRSProfile.domain i):=rfl
 have hL:(X-C (z43_node i)) ^ (2*D.k i)∣((D.A0sh (D.y i) 0).comp (X ^ 2)).map ι:=by
  rw[hnode]
  simpa only [Fin.val_zero,Nat.sub_zero] using
   pow_dvd_map_comp_X_sq (D.local_shifted_ords i 0).1
 have hB:(X-C (z43_node i)) ^ (2*(D.k i-2))∣((D.A0sh (D.y i) 2).comp (X ^ 2)).map ι :=
  pow_dvd_map_comp_X_sq (D.local_shifted_ords i 2).1
 have hord:=ord_ResY_lower_bound S mid (D.y i) (z43_node i) (2*D.k i) (2*(D.k i-2)) hL hB
 have hC_dvd:(X-C (z43_node i)) ^ (2*D.k i-1)∣(D.gj 0+D.gj 2*C ((D.y i) ^ 4)).map ι:=by
  have hrec:=native_receiver_power D mid i
  have heq:D.gj 2*C (D.y i) ^ 4+D.gj 0=D.gj 0+D.gj 2*C ((D.y i) ^ 4):=by
   rw[← map_pow]; ring
  rw[heq] at hrec
  have hm:=_root_.map_dvd (Polynomial.mapRingHom ι) hrec
  rw[hnode]
  simpa only [Polynomial.coe_mapRingHom,Polynomial.map_pow,
   Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] using hm
 have hCne:(D.gj 0+D.gj 2*C ((D.y i) ^ 4)).map ι≠0 :=
  hmap_ne _ (zero_middle_resultant_identity S mid (D.y i)).2.2.2.1
 have hCge:2*D.k i-1≤((D.gj 0+D.gj 2*C ((D.y i) ^ 4)).map ι).rootMultiplicity (z43_node i) :=
  (Polynomial.le_rootMultiplicity_iff hCne).mpr hC_dvd
 obtain ⟨μ,_,_,mn,_,_,_,nform⟩:=zero_middle_normal_form_clear43 S mid R T normal
 obtain ⟨d,v,dn,form⟩:=nform (D.y i)
 obtain ⟨_,grad,wn,_,_,res⟩:=zero_middle_resultant_identity S mid (D.y i)
 let c:=(D.gj 0+D.gj 2*C (D.y i^4)).map ι
 let a:=(D.gj 2).map ι
 let u:=((D.A0sh (D.y i) 2).comp (X^2)).map ι
 let l:=((D.A0sh (D.y i) 0).comp (X^2)).map ι
 let M:=Ndom.map ι
 let W:=(D.gj 2*D.gj 0).derivative.map ι
 let n:=z43_poly (z43_sites D 0)
 let m:=z43_poly (z43_sites D 1)
 have nn:n≠0:=z43_poly_n _
 have mm:m≠0:=z43_poly_n _
 have md:∀ x,m.rootMultiplicity x≤1:=by intro x;unfold m;rw[z43_poly_ord];split<;>omega
 have m0:ι μ≠0:=fun t=>mn (ι.injective (t.trans (map_zero ι).symm))
 have ff:C (ι μ)*(a*c*(d.map ι)^4)=W*M*(d.map ι)^4+C (ι μ)*(a^2*(v.map ι)^4):=by
  simpa only [Polynomial.map_C,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,a,c,W,M]
   using congrArg (Polynomial.map ι) form
 have rr:D.ResY.map ι=a*(a*l+c*u)^4+c*W^4:=by
  simpa only [Polynomial.map_C,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,a,c,W,l,u]
   using congrArg (Polynomial.map ι) res
 have gg:(a*c).derivative=W:=by
  unfold a c W
  rw[←Polynomial.map_mul,derivative_map,grad]
 have du:u.derivative=0:=by unfold u;rw[derivative_map,derivative_comp_X_sq_char2,Polynomial.map_zero]
 have dl:l.derivative=0:=by unfold l;rw[derivative_map,derivative_comp_X_sq_char2,Polynomial.map_zero]
 have bz0:(H*m).natDegree<M.natDegree:=by
  unfold m M
  rw[natDegree_mul hn mm,z43_poly_deg,z43_first,z43_M]
  have ff:=z43_factor_deg D hn eq
  omega
 have hits (x:L) (hx:x∈z43_sites D 3):16≤(H*m).rootMultiplicity x:=by
  rw[rootMultiplicity_mul (mul_ne_zero hn mm)]
  exact (hit x hx).trans (Nat.le_add_right _ _)
 have space:12*a.natDegree+20*n.natDegree+21*(H*m).natDegree<4*M.natDegree+160*(z43_sites D 3).card:=by
  rw[triples]
  unfold n m M a
  rw[natDegree_mul hn mm,z43_poly_deg,z43_poly_deg,z43_zero,z43_first,z43_M]
  have aa:=z43_t D
  have ff:=z43_factor_deg D hn eq
  omega
 have r:=z43_eqnode D hn eq i
 have nz:n.rootMultiplicity (z43_node i)=0:=by
  unfold n
  rw[z43_order0,ite_eq_right (by omega)]
 have bz:H.rootMultiplicity (z43_node i)+m.rootMultiplicity (z43_node i)=1:=by
  unfold m;rw[z43_order0];split<;>omega
 have kt:2*D.k i-1+2*m.rootMultiplicity (z43_node i)=3:=by
  unfold m;rw[z43_order0];split<;>omega
 have pp:(D.ResY.map ι).rootMultiplicity (z43_node i)=a.rootMultiplicity (z43_node i)+4*(2*D.k i-1):=by
  unfold a;split_ifs at r<;>omega
 have aa:=simple60 a c W M (D.ResY.map ι) (a*l+c*u) u l n m H (d.map ι) (v.map ι) (ι μ)
  (z43_node i) m0 (hmap_ne d dn) (z43_an D) hCne (hmap_ne _ wn) (z43_fn D) z43_mn nn mm hn
  md ff rr gg eq rfl du dl _ hits bz0 space hM nz bz _ kt hCge
  ((pow_dvd_pow _ (Nat.sub_le _ _)).trans hL) (by unfold a W;omega) pp
 refine ⟨aa,?_⟩
 intro hk
 unfold a at aa pp
 rw[hk] at hord pp hCge
 omega
end ProximityPrize.SubmissionBinaryLower.B6443Zero
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.B6445Zero
open Polynomial B6444Field B6444Jet B6430Wall1Hasse2
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
open B6443Zero
private theorem bad60 (j k:ℕ) (lo:5≤k) (hi:k<8) (dj:2^k∣j) (cl:z43clean 1 j):2^k+64≤j:=by
 obtain ⟨_,w,_,e,g,_⟩:=cl
 interval_cases k<;>norm_num at dj ⊢<;>omega
theorem jet60 [IsAlgClosed F] (price:MassPrice63 F)
  (M a H W:F[X]) (μ:F) (s₀ s:Finset F) (t h:ℕ)
  (mn:M≠0) (hn:H≠0) (nn:μ≠0)
  (lin: ∀ i,M.coeff i≠0 → ∃ k:ℕ,i=2^k)
  (md:M.derivative=C μ)
  (hd:H.natDegree≤ h) (ad:a.natDegree≤ t)
  (η:BF64 →+* F) (R:Finset F) (ex v off:ℕ)
  (dirty:hasseD 2 (M*(H*z43_poly s)).derivative (H*z43_poly s).derivative=0 →
    ∀ x∈s,x∉R→4≤(H*z43_poly s).rootMultiplicity x)
  (split:M=linear η low6+(linear η high6)^(2^8))
  (deg:M.natDegree=2097152) (small:s.card+h≤422222)
  (room:60*t+146*s₀.card+290*s.card+130*h<20*M.natDegree+1620*v)
  (exc:Finset F) (eCount:exc.card=ex)
  (two:2*s.card+2*ex+16*v+4*off≤2*(s.filter fun x=>H.rootMultiplicity x=0).card+h)
  (strong:hasseD 2 (M*(H*z43_poly s)).derivative (H*z43_poly s).derivative=0→
   3*s.card+2*ex+16*v+4*off≤3*(s.filter fun x=>H.rootMultiplicity x=0).card+h)
  (triples:Finset F) (cnt:triples.card=v) (dis:Disjoint s triples)
  (hit3: ∀ x∈triples,16≤ H.rootMultiplicity x)
  (outside:Finset F) (count:outside.card=off) (away:Disjoint ((s ∪ exc) ∪ triples) outside)
  (hit4:∀ x∈outside,4≤H.rootMultiplicity x)
  (grad:∀ x,2*a.rootMultiplicity x+10*M.rootMultiplicity x+(M*(H*z43_poly s)).derivative.rootMultiplicity x=
    5*W.rootMultiplicity x+(if x∈s₀ then 12 else 0)+(if x∈s then 8 else 0))
  (ones:∀ x∈s,H.rootMultiplicity x=0→a.rootMultiplicity x=1)
  (slim:∀ x∉s₀,x∉s→H.rootMultiplicity x=1→0<(M*(H*z43_poly s)).derivative.rootMultiplicity x→a.rootMultiplicity x=0)
  (hit: ∀ x∈R,M.eval x=0∧(H*z43_poly s).eval x=0∧(H*z43_poly s).derivative.eval x≠0)
  (sepExc:Disjoint s exc) (sepTriple:Disjoint exc triples)
  (support:∀ x,(H*z43_poly s).eval x=0→(H*z43_poly s).derivative.eval x≠0→M.eval x=0)
  (domain:∀ x∈(s ∪ exc) ∪ triples,M.eval x=0)
  (first: ∀ x∈s ∪ exc,x∉R→(H*z43_poly s).eval x=0∧(H*z43_poly s).derivative.eval x=0)
  (jn:(M*(H*z43_poly s)).derivative≠0)
  (one: ∀ x∈s,H.rootMultiplicity x=0 →
   z43clean (a.rootMultiplicity x) ((M*(H*z43_poly s)).derivative.rootMultiplicity x))
  (other: ∀ x ∉ s,H.rootMultiplicity x=0 →
   z43other (a.rootMultiplicity x) ((M*(H*z43_poly s)).derivative.rootMultiplicity x)):
  2*s.card+2*ex+16*v+4*off≤h ∨ (s.card+2*ex+16*v+2*off≤512+h ∧ 2*s.card+2*ex+16*v+2*off≤1024+h ∧ 3*s.card+2*ex+16*v+2*off≤1536+h)∨93*s.card+32*(2*ex+16*v+4*off)≤35*h:=by
 let clean:=s.filter fun x=> H.rootMultiplicity x=0
 let B:=H*z43_poly s
 let J:=(M*B).derivative
 have bn:B≠0:=mul_ne_zero hn (z43_poly_n s)
 have bd:B.natDegree≤ s.card+h:=by
  unfold B
  rw[natDegree_mul hn (z43_poly_n _),z43_poly_deg]
  omega
 have eq:J=M*B.derivative+C μ*B:=by rw[←md,add_comm];exact derivative_mul
 have sd:(C μ*B).natDegree≤ s.card+h:=by
  rw[natDegree_mul (C_ne_zero.mpr nn) bn,natDegree_C,zero_add];exact bd
 have cap (i:ℕ):=order43_cap M J B.derivative (C μ*B) i lin eq (s.card+h)
  ((natDegree_derivative_le B).trans ((Nat.sub_le _ _).trans bd)) sd
 have good: ∀ x∈clean,z43clean (a.rootMultiplicity x) (J.rootMultiplicity x) ∧
    B.derivative.eval x≠0:=by
  intro x hx
  obtain ⟨hs,hx⟩:=Finset.mem_filter.mp hx
  refine ⟨one x hs hx,z43_unit1 B x bn ?_⟩
  rw[rootMultiplicity_mul bn,hx,z43_poly_ord,ite_eq_left hs]
 have dep:=(natDegree_derivative_le B).trans ((Nat.sub_le _ _).trans bd)
 change 2*s.card+2*ex+16*v+4*off≤2*clean.card+h at two
 by_cases emp:clean.card=0
 ·left;clear * - emp two;omega
 right
 obtain ⟨x,hx⟩:=Finset.card_pos.mp (Nat.pos_of_ne_zero emp)
 have db:B.derivative≠0:=fun z=> (good x hx).2 (by rw[z,eval_zero])
 have jl:M.natDegree+B.derivative.natDegree≤ J.natDegree:=by
  rw[eq,natDegree_add_eq_left_of_natDegree_lt (by rw[natDegree_mul mn db];linarith only[sd,deg,small,Nat.zero_le B.derivative.natDegree]),
   natDegree_mul mn db]
 have pay3 (x:F) (hx:x∈triples):16≤ B.rootMultiplicity x:=by
  unfold B
  rw[rootMultiplicity_mul bn]
  exact (hit3 x hx).trans (Nat.le_add_right _ _)
 have pay4 (x:F) (hx:x∈outside):4≤B.rootMultiplicity x:=by
  unfold B
  rw[rootMultiplicity_mul bn]
  exact (hit4 x hx).trans (Nat.le_add_right _ _)
 by_cases some:∃ k:ℕ,k<8∧hasseD (2^k) J B.derivative≠0
 ·let k:=Nat.find some
  obtain ⟨hi,nz⟩:k<8∧hasseD (2^k) J B.derivative≠0:=Nat.find_spec some
  have van (i:ℕ) (lt:i<k):hasseD (2^i) J B.derivative=0:=by
   by_contra ne
   exact Nat.find_min some lt ⟨by omega,ne⟩
  by_cases low:k<5
  ·have cut:=small_hasse60 a M J B H W μ s₀ s triples hn bn jn db nn eq (twice_der47 _) rfl
    grad hit3 (fun y hy=>domain y (Finset.mem_union_right _ hy)) (fun y hy hh=>(one y hy hh).1) other slim k low nz van
   have d:=cap (2^k)
   clear * - room cut jl d dep ad hd cnt
   omega
  right
  have pay (y:F) (hy:y∈clean):64≤(hasseD (2^k) J B.derivative).rootMultiplicity y:=by
   have dv:=order43_div y J B.derivative jn (good y hy).2 k van
   have cl:=(good y hy).1
   obtain ⟨m,o⟩:=Finset.mem_filter.mp hy
   rw[ones y m o] at cl
   have c:=bad60 _ k (by omega) hi dv cl
   have r:=order43_R y J B.derivative _ nz
   clear * - c r;omega
  have mass:=(Finset.sum_le_sum pay).trans ((B6407NativePlace.sum_multiplicities_le_degree _ clean).trans (cap _))
  rw[Finset.sum_const,smul_eq_mul] at mass
  have gold:=strong (van 1 (by omega))
  change 3*s.card+2*ex+16*v+4*off≤3*clean.card+h at gold
  clear * - gold dep mass
  omega
 push Not at some
 have disAll:Disjoint (s ∪ exc) triples:=Finset.disjoint_union_left.mpr ⟨dis,sepTriple⟩
 have paid:=finish_jet63 price η M B J B.derivative μ split deg jn mn nn h s R triples exc sepExc disAll
  outside away pay4 bn rfl pay3 bd small (twice_der47 B) eq some hit (dirty (some 1 (by decide))) support domain first
 rcases paid with none|paid
 ·have nx:x∈R:=by
   by_contra hh
   exact (good x hx).2 (first x (Finset.mem_union_left _ (Finset.mem_filter.mp hx).1) hh).2
  exact False.elim ((Nat.ne_of_gt (Finset.card_pos.mpr ⟨x,nx⟩)) none)
 left
 rwa [count,eCount,cnt] at paid
end
end ProximityPrize.SubmissionBinaryLower.B6445Zero
end
namespace ProximityPrize.SubmissionBinaryLower.B6445Zero
open B6443Zero B6444Field
open B6430ZeroMiddleDirect B6430Wall1Hasse2
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N Ndom)
open B6401ContactKerD B6401QuotInterp B6401KerDOrders
open B6407Table4Common B6407Table4Common.KerD45Data B6407Table4Common.KerD45Syzygy
open B6407ExteriorNative B6407TerminalResultant B6407ProfileTowerMinors B6407ZeroMiddle
open B6407NativePlace (sum_multiplicities_le_degree sum_multiplicities_eq_degree)
open B6407H16Total (nativeExceptional)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
section
noncomputable def simple_sites (D:KerD45Data) (H:L[X]):Finset L:=
 let B:=H*z43_poly (z43_sites D 1)
 (Finset.univ.map z43_node).filter (fun x=> B.eval x=0∧B.derivative.eval x≠0)
theorem z46_off_domain {D:KerD45Data} (S:KerD45Syzygy D)
  (mid:D.gj 1=0)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  {H:L[X]} (hn:H≠0) (eq:z43_rhs D=z43_lhs D*H)
  (outside:Finset L) (common: ∀ x∈outside,(∀ i:I,ι (BinaryIRSProfile.domain i)≠x) ∧
   ((D.gj 2).map ι).eval x=0∧((D.gj 0).map ι).eval x=0):
  ((∑ i,H.rootMultiplicity (z43_node i))+4*outside.card≤ H.natDegree) ∧
  (∀ x∈outside,4≤H.rootMultiplicity x):=by
 let nodes:=Finset.univ.map z43_node
 have dis:Disjoint nodes outside:=by
  refine Finset.disjoint_left.mpr ?_
  intro x h hx
  obtain ⟨i,_,hi⟩:=Finset.mem_map.mp h
  exact (common x hx).1 i hi
 have credit (x:L) (hx:x∈outside):4≤ H.rootMultiplicity x:=by
  obtain ⟨away,ax,cx⟩:=common x hx
  have away': ∀ i,z43_node i≠x:=away
  have e:=z43_eqord D hn eq x
  rw[rootMultiplicity_Ndom_outside x away,ite_eq_right (z43_away_not_mem away' D 0),
    ite_eq_right (z43_away_not_mem away' D 1),mul_zero,add_zero,add_zero,add_zero] at e
  have u:=z43_normal S mid R T normal 0 x
  dsimp only at u
  have l:=ord_ResY_lower_bound S mid 0 x 0 0 (by simp) (by simp)
  simp only[mul_zero,add_zero] at l
  have an:=(Polynomial.map_ne_zero_iff ι.injective).mpr D.g2_ne_zero
  have cn:=(Polynomial.map_ne_zero_iff ι.injective).mpr
   (zero_middle_resultant_identity S mid 0).2.2.2.1
  have ap:=(rootMultiplicity_pos an).mpr (show ((D.gj 2).map ι).IsRoot x from ax)
  have cp:0<((D.gj 0+D.gj 2*C ((0:K)^4)).map ι).rootMultiplicity x:=by
   apply (rootMultiplicity_pos cn).mpr
   simpa [Polynomial.IsRoot] using cx
  have w:=u.2.1
  omega
 refine ⟨?_,credit⟩
 have hits:=Finset.sum_le_sum credit
 rw[Finset.sum_const,smul_eq_mul] at hits
 have d:=sum_multiplicities_le_degree H (nodes ∪ outside)
 rw[Finset.sum_union dis] at d
 unfold nodes at d
 rw[Finset.sum_map] at d
 omega
private theorem derivative_odd48 {F:Type*} [Field F] [CharP F 2] (p:F[X]) (x:F) (pn:p≠0)
  (odd:p.rootMultiplicity x%2=1):
  p.derivative≠0∧p.derivative.rootMultiplicity x+1=p.rootMultiplicity x:=by
 let m:=p.rootMultiplicity x
 let ell:=Polynomial.X-C x
 obtain ⟨g,e,gd⟩:=p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd pn x
 have gn:g.eval x≠0:=fun z=> gd (dvd_iff_isRoot.mpr z)
 have mc:(m:F)≠0:=by
  intro zero
  have d:=(CharP.cast_eq_zero_iff F 2 m).mp zero
  have t:=Nat.mod_eq_zero_of_dvd d
  change m%2=1 at odd
  omega
 have mp:m-1+1=m:=by change m%2=1 at odd;omega
 let H:=C (m:F)*g+ell*g.derivative
 have Hx:H.eval x≠0:=by
  simpa [H,ell,eval_add,eval_mul] using (mul_ne_zero mc gn)
 have Hn:H≠0:=fun z=> Hx (by simp[z])
 have h:p.derivative=ell^(m-1)*H:=by
  rw[e,derivative_mul,derivative_X_sub_C_pow]
  change C (m:F)*ell^(m-1)*g+ell^m*g.derivative=_
  conv_lhs=> arg 2;arg 1;rw[←mp,pow_succ]
  unfold H
  ring
 have en:p.derivative≠0:=by
  rw[h]
  exact mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) Hn
 refine ⟨en,?_⟩
 rw[h,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) Hn),
  rootMultiplicity_eq_zero Hx]
 change ((Polynomial.X-C x)^(m-1)).rootMultiplicity x+0+1=m
 rw[rootMultiplicity_X_sub_C_pow,add_zero,mp]
private theorem no_single48 {D:KerD45Data} (S:KerD45Syzygy D)
  (mid:D.gj 1=0) (cap: ∀ i,D.k i≤3)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  {H:L[X]} (hn:H≠0) (eq:z43_rhs D=z43_lhs D*H)
  (i:I) (hk:D.k i=1):H.rootMultiplicity (z43_node i)≠1:=by
 intro small
 have hmap_ne: ∀ p:K[X],p≠0→p.map ι≠0:=
  fun p hp=> (Polynomial.map_ne_zero_iff ι.injective).mpr hp
 have hu:=z43_normal S mid R T normal (D.y i) (z43_node i)
 dsimp only at hu
 have hM:(Ndom.map ι).rootMultiplicity (z43_node i)=1:=rootMultiplicity_Ndom_node i
 rw[hM,mul_one] at hu
 obtain ⟨hmod,hm_ge,h1,hform⟩:=hu
 have hnode:z43_node i=ι (BinaryIRSProfile.domain i):=rfl
 have hC_dvd:(X-C (z43_node i))^(2*D.k i-1)∣(D.gj 0+D.gj 2*C ((D.y i)^4)).map ι:=by
  have hrec:=native_receiver_power D mid i
  have heq:D.gj 2*C (D.y i)^4+D.gj 0=D.gj 0+D.gj 2*C ((D.y i)^4):=by
   rw[← map_pow];ring
  rw[heq] at hrec
  have hm:=_root_.map_dvd (Polynomial.mapRingHom ι) hrec
  rw[hnode]
  simpa only [Polynomial.coe_mapRingHom,Polynomial.map_pow,
   Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] using hm
 have hCne:(D.gj 0+D.gj 2*C ((D.y i)^4)).map ι≠0:=
  hmap_ne _ (zero_middle_resultant_identity S mid (D.y i)).2.2.2.1
 have hCge:2*D.k i-1≤((D.gj 0+D.gj 2*C ((D.y i)^4)).map ι).rootMultiplicity (z43_node i):=
  (Polynomial.le_rootMultiplicity_iff hCne).mpr hC_dvd
 have hb:=mul_ne_zero hn (z43_poly_n (z43_sites D 1))
 have hz:=mul_ne_zero z43_mn hb
 have q:(Ndom.map ι*(H*z43_poly (z43_sites D 1))).rootMultiplicity (z43_node i)=3:=by
  rw[rootMultiplicity_mul hz,hM,rootMultiplicity_mul hb,z43_order0,hk,small]
  decide
 have j:=(derivative_odd48 _ (z43_node i) hz (by rw[q])).2
 rw[q] at j
 change (z43J D H).rootMultiplicity (z43_node i)+1=3 at j
 have g:=(z43_gradient_native S mid eq).2 (z43_node i)
 simp only[z43_site,hk,one_ne_zero,↓reduceIte,hM,mul_one,add_zero,z43W] at g
 omega
private theorem order_four52 {F:Type*} [Field F] [CharP F 2] {J D:F[X]} {x:F}
  (jn:J≠0) (dn:D≠0) (four:4∣J.rootMultiplicity x) (hz:hasseD 2 J D=0)
  (two:D.rootMultiplicity x=2):False:=by
 obtain ⟨U,hU⟩:=pow_rootMultiplicity_dvd J x
 have hu:U.eval x≠0:=by
  intro h
  apply (rootMultiplicity_le_iff jn x _).mp le_rfl
  rw[pow_succ]
  obtain ⟨v,hv⟩:=dvd_iff_isRoot.mpr (show IsRoot U x from h)
  exact ⟨v,hU.trans (by rw[hv,mul_assoc])⟩
 obtain ⟨d,hd⟩:=four
 let A:=(Polynomial.X-C x)^d
 have eq:J=A^(2^2)*U:=by
  unfold A
  rw[←pow_mul,show d*2^2=J.rootMultiplicity x by omega]
  exact hU
 have an:A^(2^2)≠0:=by intro n;rw[eq,n,zero_mul] at jn;contradiction
 unfold hasseD at hz
 rw[eq,order43_frob _ _ 2 2 (by decide),ite_eq_right (by decide:(2:ℕ)≠2^2),add_zero,
  mul_left_comm D,mul_assoc (A^_),←mul_add] at hz
 have z:hasseD 2 D U=0:=by
  unfold hasseD
  have e:=(mul_eq_zero.mp hz).resolve_left an
  linear_combination e
 have div:4∣D.rootMultiplicity x:=order43_step x D U dn hu 1 (by omega) z
 omega
private theorem no_double52 {D:KerD45Data} (S:KerD45Syzygy D)
  (mid:D.gj 1=0) (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  {H:L[X]} (hn:H≠0) (eq:z43_rhs D=z43_lhs D*H)
  (hz:hasseD 2 (z43J D H) (H*z43_poly (z43_sites D 1)).derivative=0)
  (i:I) (hk:D.k i=1):H.rootMultiplicity (z43_node i)≠2:=by
 intro h
 have pm:(Ndom.map ι).rootMultiplicity (z43_node i)=1:=rootMultiplicity_Ndom_node i
 have hb:=mul_ne_zero hn (z43_poly_n (z43_sites D 1))
 have ord:(H*z43_poly (z43_sites D 1)).rootMultiplicity (z43_node i)=3:=by
  rw[rootMultiplicity_mul hb,h,z43_order0,hk]
  decide
 obtain ⟨dn,t⟩:=derivative_odd48 _ (z43_node i) hb (by rw[ord])
 obtain ⟨jn,g⟩:=z43_gradient_native S mid eq
 have u:=g (z43_node i)
 have c:=(z43_normal S mid R T normal (D.y i) (z43_node i)).1
 simp only[z43_site,hk,one_ne_zero,↓reduceIte,pm,mul_one,add_zero,z43W] at u c
 exact order_four52 (x:=z43_node i) jn dn (by omega) hz (by omega)
theorem doubled48 {D:KerD45Data} (S:KerD45Syzygy D)
  (mid:D.gj 1=0) (cap: ∀ i,D.k i≤3)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  {H:L[X]} (hn:H≠0) (eq:z43_rhs D=z43_lhs D*H)
  (k:ℕ) (ck:k≤3) (strong:k=3→hasseD 2 (z43J D H) (H*z43_poly (z43_sites D 1)).derivative=0)
  (off:ℕ) (d:(∑ i,H.rootMultiplicity (z43_node i))+4*off≤ H.natDegree):
  let exc:=(Finset.univ.filter fun i:I=> D.k i=2 ∧
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0).map z43_node
  k*D.n1+(∑ x∈exc,H.rootMultiplicity x)+16*D.n3+4*off ≤
   k*((z43_sites D 1).filter fun x=> H.rootMultiplicity x=0).card+H.natDegree:=by
 intro exc
 let clean:=(z43_sites D 1).filter fun x=> H.rootMultiplicity x=0
 let cost (i:I):=(if D.k i=2∧D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0 then
   H.rootMultiplicity (z43_node i) else 0)+(if 3≤ D.k i then 16 else 0)
 have pt: ∀ i∈(Finset.univ:Finset I),
   k*(if D.k i=1 then 1 else 0)+cost i ≤
   k*(if z43_node i∈clean then 1 else 0)+H.rootMultiplicity (z43_node i):=by
  intro i _
  have hl:=(z43_local S mid cap R T normal i).1
  have hh:=z43_eqnode D hn eq i
  by_cases hk:D.k i=1
  ·have nb:cost i=0:=by simp[cost,hk]
   have no:=no_single48 S mid cap R T normal hn eq i hk
   have no2 (h3:k=3):=no_double52 S mid R T normal hn eq (strong h3) i hk
   simp only[clean,Finset.mem_filter,z43_site,hk,true_and,nb,↓reduceIte]
   split_ifs<;>simp only[mul_one,mul_zero]<;>omega
  ·rw[ite_eq_right hk,mul_zero]
   unfold cost z43bonus at *
   split_ifs at hl ⊢<;>omega
 have hb: ∑ i,cost i=(∑ x∈exc,H.rootMultiplicity x)+16*D.n3:=by
  unfold cost exc KerD45Data.n3
  rw[Finset.sum_add_distrib,Finset.sum_map,← Finset.sum_filter,← Finset.sum_filter,
   Finset.sum_const,smul_eq_mul]
  ring
 have h:=Finset.sum_le_sum pt
 rw[Finset.sum_add_distrib,hb,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at h
 have hc: ∑ i,(if z43_node i∈clean then (1:ℕ) else 0)≤ clean.card:=by
  have f: ∑ x∈Finset.univ.map z43_node,(if x∈clean then (1:ℕ) else 0)≤ clean.card:=by
   rw[←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
   exact Finset.card_le_card fun _ h=> (Finset.mem_filter.mp h).2
  simpa only [Finset.sum_map] using f
 have c1: ∑ i,(if D.k i=1 then (1:ℕ) else 0)=D.n1:=by
  unfold KerD45Data.n1
  rw[Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,smul_eq_mul,mul_one]
 change k*D.n1+(∑ x∈exc,H.rootMultiplicity x)+16*D.n3+4*off≤k*clean.card+_
 rw[c1] at h
 have cut:=Nat.mul_le_mul_left k hc
 omega
end
section
theorem split60:Ndom.map ι =
  linear (ι.comp (algebraMap BF64 K)) low6+(linear (ι.comp (algebraMap BF64 K)) high6)^(2^8):=by
 have map (xs:List BF64):(linear (algebraMap BF64 K) xs).map ι =
    linear (ι.comp (algebraMap BF64 K)) xs:=by
  have e:(mapRingHom ι).comp (C.comp (algebraMap BF64 K)) =
    C.comp (ι.comp (algebraMap BF64 K)):=by ext;simp
  unfold linear
  have h:=leval_map (C.comp (algebraMap BF64 K)) (mapRingHom ι) xs (Polynomial.X:K[X])
  rw[e] at h
  simpa using h
 rw[split6,Polynomial.map_add,Polynomial.map_pow,map,map]
theorem z45_global (price:MassPrice63 L) {D:KerD45Data} (S:KerD45Syzygy D)
  (mid:D.gj 1=0) (cap: ∀ i,D.k i≤3)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (outside:Finset L) (common: ∀ x∈outside,(∀ i:I,ι (BinaryIRSProfile.domain i)≠x) ∧
   ((D.gj 2).map ι).eval x=0∧((D.gj 0).map ι).eval x=0)
  (h:ℕ) (upper:8*(D.W_F-5242874)+12*D.n0+7*D.n1≤ h+2097176)
  (low:D.n1+h≤422222)
  (ad:((D.gj 2).map ι).natDegree≤D.n0+D.n1+h)
  (room:103*D.n0+175*D.n1+95*h<20971520+810*D.n3)
  (space:12*(D.W_F-5242874)+20*D.n0+21*(D.n1+h)<4*2097152+160*D.n3):
  2*D.n1+2*nativeExceptional D+16*D.n3+4*outside.card≤h ∨ (D.n1+2*nativeExceptional D+16*D.n3+2*outside.card≤512+h ∧ 2*D.n1+2*nativeExceptional D+16*D.n3+2*outside.card≤1024+h ∧ 3*D.n1+2*nativeExceptional D+16*D.n3+2*outside.card≤1536+h) ∨
   93*D.n1+32*(2*nativeExceptional D+16*D.n3+4*outside.card)≤35*h:=by
 obtain ⟨H,hn,eq⟩:=z43_construct S mid cap R T normal
 have deg:H.natDegree≤ h:=by
  have d:=z43_factor_deg D hn eq
  omega
 obtain ⟨loss,pay4⟩:=z46_off_domain S mid R T normal hn eq outside common
 have jn:=(z43_gradient_native S mid eq).1
 obtain ⟨md,nn,_⟩:=B6407ExteriorNative.locator_structure
 have nn':ι (Ndom.coeff 1)≠0:=fun z=> nn (ι.injective (z.trans (map_zero ι).symm))
 have md':(Ndom.map ι).derivative=C (ι (Ndom.coeff 1)):=by
  rw[derivative_map,md,Polynomial.map_C]
 let B:=H*z43_poly (z43_sites D 1)
 have bn:B≠0:=mul_ne_zero hn (z43_poly_n _)
 have hit: ∀ x∈simple_sites D H,
   (Ndom.map ι).eval x=0∧B.eval x=0∧B.derivative.eval x≠0:=by
  intro x hx
  obtain ⟨mem,h⟩:=Finset.mem_filter.mp hx
  obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp mem
  refine ⟨?_,h⟩
  exact (rootMultiplicity_pos z43_mn).mp (by change 0<(Ndom.map ι).rootMultiplicity (ι (BinaryIRSProfile.domain i));rw[rootMultiplicity_Ndom_node i];decide)
 have doubled:=doubled48 S mid cap R T normal hn eq 2 (by decide) (by omega) outside.card loss
 have triples:(z43_sites D 3).card=D.n3:=by
  rw[z43_sites,Finset.card_map]
  unfold KerD45Data.n3
  apply congrArg Finset.card
  ext i
  simp only[Finset.mem_filter,Finset.mem_univ,true_and]
  have:=cap i
  omega
 have sep:Disjoint (z43_sites D 1) (z43_sites D 3):=by
  refine Finset.disjoint_left.mpr ?_
  intro x h hx
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  have:=(z43_site D 1 i).mp h
  have:=(Finset.mem_filter.mp hi).2
  omega
 have ht (x:L) (hx:x∈z43_sites D 3):16≤ H.rootMultiplicity x:=by
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  have h3:=(Finset.mem_filter.mp hi).2
  have hl:=(z43_local S mid cap R T normal i).1
  have hh:=z43_eqnode D hn eq i
  simp[z43bonus,h3] at hl hh
  omega
 let exc:=(Finset.univ.filter fun i:I=> D.k i=2 ∧
  D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0).map z43_node
 have count:exc.card=nativeExceptional D:=Finset.card_map _
 have hx (x:L) (hx:x∈exc):0<((D.gj 2).map ι).rootMultiplicity x ∧
   0<H.rootMultiplicity x:=by
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  have mem:=(Finset.mem_filter.mp hi).2
  constructor
  ·apply (rootMultiplicity_pos (z43_an D)).mpr
   change ((D.gj 2).map ι).eval (ι (BinaryIRSProfile.domain i))=0
   rw[eval_map_apply,zero_middle_leading_eval_zero_of_exc D mid i mem.2,map_zero]
  ·have hl:=(z43_local S mid cap R T normal i).1
   have hh:=z43_eqnode D hn eq i
   have hb:1≤ z43bonus D i:=by rw[z43bonus,ite_eq_left mem];omega
   omega
 have sepExc:Disjoint (z43_sites D 1) exc:=by
  refine Finset.disjoint_left.mpr ?_
  intro x h1 h2
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp h2
  have h1':=(z43_site D 1 i).mp h1
  have h2':=(Finset.mem_filter.mp hi).2.1
  omega
 have weighted:2*D.n1+(∑ x∈exc,H.rootMultiplicity x)+16*D.n3+4*outside.card≤
   2*((z43_sites D 1).filter fun x=>H.rootMultiplicity x=0).card+h:=
  doubled.trans (Nat.add_le_add_left deg _)
 have sepTriple:Disjoint exc (z43_sites D 3):=by
  refine Finset.disjoint_left.mpr ?_
  intro x h2 h3
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp h2
  have h3':=(z43_site D 3 i).mp h3
  have h2':=(Finset.mem_filter.mp hi).2.1
  omega
 have first: ∀ x∈z43_sites D 1 ∪ exc,x∉simple_sites D H→B.eval x=0∧B.derivative.eval x=0:=by
  intro x hy miss
  have mem:x∈Finset.univ.map z43_node:=by
   rcases Finset.mem_union.mp hy with h1|h2
   ·obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp h1
    exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
   ·obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp h2
    exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have xr:B.eval x=0:=by
   apply (rootMultiplicity_pos bn).mp
   unfold B
   rw[rootMultiplicity_mul bn,z43_poly_ord]
   rcases Finset.mem_union.mp hy with h1|h2
   ·rw[ite_eq_left h1]; omega
   ·exact (hx x h2).2.trans_le (Nat.le_add_right _ _)
  refine ⟨xr,?_⟩
  by_contra n
  exact miss (Finset.mem_filter.mpr ⟨mem,xr,n⟩)
 have dirty (hz:hasseD 2 (z43J D H) B.derivative=0) (x:L)
   (hx:x∈z43_sites D 1) (miss:x∉simple_sites D H):4≤B.rootMultiplicity x:=by
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  have hk:=(Finset.mem_filter.mp hi).2
  have no:=no_single48 S mid cap R T normal hn eq i hk
  have no2:=no_double52 S mid R T normal hn eq hz i hk
  have zero:=(first _ (Finset.mem_union_left _ ((z43_site D 1 i).mpr hk)) miss).2
  have small:B.rootMultiplicity (z43_node i)≠1:=fun h=>z43_unit1 B _ bn h zero
  unfold B at small ⊢
  rw[rootMultiplicity_mul bn,z43_order0,hk] at small ⊢
  simp only[↓reduceIte] at small ⊢
  omega
 have top:=short_native60 S mid R T normal hn eq h upper low space triples ht
 have payExc:2*nativeExceptional D≤∑ x∈exc,H.rootMultiplicity x:=by
  have pt (x:L) (hh:x∈exc):2≤H.rootMultiplicity x:=by
   obtain ⟨a,b⟩:=hx x hh
   obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hh
   have ki:=(Finset.mem_filter.mp hi).2.1
   by_contra! small
   have z:=(top i (.inr ⟨ki,by omega⟩)).2 ki
   exact (Nat.ne_of_gt a) z
  simpa only [Finset.sum_const,smul_eq_mul,count,mul_comm] using Finset.sum_le_sum pt
 have ones (x:L) (h1:x∈z43_sites D 1) (hz:H.rootMultiplicity x=0):
   ((D.gj 2).map ι).rootMultiplicity x=1:=by
  have hp:=(z43_good S mid cap R T normal hn eq x h1 hz).1
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp h1
  have ki:=(Finset.mem_filter.mp hi).2
  exact Nat.le_antisymm (top i (.inl ⟨ki,hz⟩)).1 hp
 have slim (x:L) (h0:x∉z43_sites D 0) (h1:x∉z43_sites D 1)
   (hh:H.rootMultiplicity x=1) (hj:0<(z43J D H).rootMultiplicity x):
   ((D.gj 2).map ι).rootMultiplicity x=0:=by
  have o:B.rootMultiplicity x=1:=by
   unfold B;rw[rootMultiplicity_mul bn,z43_poly_ord,ite_eq_right h1,add_zero,hh]
  have z:(z43J D H).eval x=0:=(rootMultiplicity_pos jn).mp hj
  have bz:B.eval x=0:=(rootMultiplicity_pos bn).mp (by rw[o];decide)
  change (Ndom.map ι*B).derivative.eval x=0 at z
  rw[derivative_mul,eval_add,eval_mul,bz,mul_zero,zero_add,eval_mul] at z
  have nz:=(mul_eq_zero.mp z).resolve_right (z43_unit1 B x bn o)
  have pos:=(rootMultiplicity_pos z43_mn).mpr nz
  obtain ⟨i,rfl⟩:∃i,z43_node i=x:=by
   by_contra! none
   have m:=rootMultiplicity_Ndom_outside x none
   exact (Nat.ne_of_gt pos) m
  have k0:D.k i≠0:=fun v=>h0 ((z43_site D 0 i).mpr v)
  have k1:D.k i≠1:=fun v=>h1 ((z43_site D 1 i).mpr v)
  have k3:D.k i≠3:=by
   intro v
   have c:=ht _ ((z43_site D 3 i).mpr v)
   clear * - c hh;omega
  have k2:D.k i=2:=by have u:=cap i;clear * - k0 k1 k3 u;omega
  exact (top i (.inr ⟨k2,hh⟩)).2 k2
 have away:Disjoint ((z43_sites D 1 ∪ exc) ∪ z43_sites D 3) outside:=by
  refine Finset.disjoint_left.mpr ?_
  intro x mem out
  have none:=(common x out).1
  rcases Finset.mem_union.mp mem with mem|mem
  ·rcases Finset.mem_union.mp mem with mem|mem
   ·exact z43_away_not_mem none D 1 mem
   obtain ⟨i,_,e⟩:=Finset.mem_map.mp mem
   exact none i e
  exact z43_away_not_mem none D 3 mem
 have domain:∀ x∈(z43_sites D 1 ∪ exc) ∪ z43_sites D 3,(Ndom.map ι).eval x=0:=by
  intro x hx
  have mem:x∈Finset.univ.map z43_node:=by
   rcases Finset.mem_union.mp hx with h|h
   ·rcases Finset.mem_union.mp h with h|h
    ·obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp h
     exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
    obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp h
    exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
   obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp h
   exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp mem
  apply (rootMultiplicity_pos z43_mn).mp
  change 0<(Ndom.map ι).rootMultiplicity (ι (BinaryIRSProfile.domain i))
  rw[rootMultiplicity_Ndom_node]
  decide
 have bd:=jet60 price (Ndom.map ι) ((D.gj 2).map ι) H (z43W D) (ι (Ndom.coeff 1))
  (z43_sites D 0) (z43_sites D 1) (D.n0+D.n1+h) h z43_mn hn nn' z43_linear md' deg ad
  _ (simple_sites D H) (nativeExceptional D) D.n3 outside.card dirty split60 z43_M
  (by rw[z43_first];exact low) (by rw[z43_zero,z43_first,z43_M];clear * - room;omega)
  exc count (by rw[z43_first];clear * - payExc weighted;omega) (by
   intro hz
   rw[z43_first]
   have r:=(doubled48 S mid cap R T normal hn eq 3 (by decide) (fun _=>hz) outside.card loss).trans
    (Nat.add_le_add_left deg _)
   unfold exc at payExc;clear * - payExc r;omega)
  (z43_sites D 3) triples sep ht outside rfl away pay4 (z43_gradient_native S mid eq).2 ones slim
  hit sepExc sepTriple (native_support63 S mid R T normal hn eq h upper low space triples ht) domain first jn (z43_good S mid cap R T normal hn eq) (z43_rest S mid R T normal hn eq)
 simp only[z43_first] at bd
 exact bd
end
end ProximityPrize.SubmissionBinaryLower.B6445Zero
end
end UnitZGlobal60
