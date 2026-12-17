import ProximityPrize.SubmissionBinaryLower.FourthABMove48
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthProjectiveGrid47
import ProximityPrize.SubmissionBinaryLower.FourthTJetBase50
import ProximityPrize.SubmissionBinaryLower.BlockFourthTJetInput50
import ProximityPrize.SubmissionBinaryLower.FourthABForce48
set_option autoImplicit false
section
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}

attribute [local irreducible] Ndom
open Family47 B6430Wall1R
namespace AbForce48
noncomputable section
set_option maxHeartbeats 2600000
variable {s : KerD45Syzygy D} {t:K[X]}

theorem reduce50 {t h H M:K[X]} (tn:t≠0) (ht:h∣t) (cp:IsCoprime t H) (F:K[X])
    (pm:t∣H*M+h*F) : ∀v:K[X],t=h*v → ∃m:K[X],M=h*m ∧ v∣H*m+F := by
  intro v hv
  have hn:=ne_zero_of_dvd_ne_zero tn ht
  have hm:= (cp.of_isCoprime_of_dvd_left ht).dvd_of_dvd_mul_left
    ((dvd_add_left (dvd_mul_right h F)).mp (ht.trans pm))
  obtain ⟨m,e⟩:=hm
  refine ⟨m,e,(mul_dvd_mul_iff_left hn).mp ?_⟩
  rw [←hv,mul_add,mul_left_comm h H m,←e]
  exact pm

theorem mix_scale50 (A B F l h v m n:K[X]) :
    mix A B F (h*v*l) (h*m) (h*n)=h^2*mix A B F (v*l) m n:=by unfold mix;ring

theorem main_pow50 (t h A B F l m n N κ H L₀:K[X]) (tn:t≠0) (ht:h∣t)
    (cp:IsCoprime t H)
    (pa:t^2∣(t*H*(h*A)).derivative) (pb:t^2∣(t*H*(h*B)).derivative)
    (pc:t^2∣(t*H*(h*F)).derivative)
    (pm:t∣H*m+L₀*(h*F)) (pn:t∣H*n+L₀*(h*B)) (pz:t∣L₀*(h*A)) :
    let a:=t^4*(h*A)
    let b:=t^2*(h*B)
    let c:=h*F
    t^18*h^5 ∣ op a κ (N*(b*mix a b c l (t*m) (t^3*n)+c*base a b c)) := by
  dsimp only
  rw [mix_pow,base_pow]
  let J:=N*h^2*(B*mix A B F (t*l) m n + h^2*F*base A B F)
  have e : N*(t^2*(h*B)*(t^6*h^2*mix A B F (t*l) m n)+h*F*(t^8*h^4*base A B F)) =
      (t^2)^4*(h*J) := by unfold J;ring
  rw [e,LinearJet.Pencil.Reduced.Equiv.op_power,op_mul_flat _ _ _
    _ (derivative_fourth _) (hasse2_fourth _),mul_comm h A,Span47.Square.op_scale47]
  have hn:=ne_zero_of_dvd_ne_zero tn ht
  obtain ⟨v,hv⟩:=ht
  have vt:v∣t:=⟨h,by rw [hv,mul_comm]⟩
  have vn:=ne_zero_of_dvd_ne_zero tn vt
  have cv:=cp.of_isCoprime_of_dvd_left vt
  have cut (X₀:K[X]) (p:t^2∣(t*H*(h*X₀)).derivative) :
      v^2∣(v*H*X₀).derivative := by
    rw [show t*H*(h*X₀)=h^2*(v*H*X₀) by rw [hv];ring,
      derivative_mul,derivative_square,zero_mul,zero_add,hv,mul_pow] at p
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ hn)).mp p
  have db:=jet_base50 vn cv (cut A pa) (cut B pb) (cut F pc)
  rw [mul_left_comm L₀ h] at pm pn pz
  obtain ⟨m₀,hm,pm₀⟩:=reduce50 (h:=h) tn ⟨v,hv⟩ cp (L₀*F) pm v hv
  obtain ⟨n₀,hn₀,pn₀⟩:=reduce50 (h:=h) tn ⟨v,hv⟩ cp (L₀*B) pn v hv
  rw [hv] at pz
  have dm:=jet_mix50 (A:=A) (B:=B) (F:=F) (m:=m₀) (n:=n₀) (L:=L₀) l cv
    pm₀ pn₀ ((mul_dvd_mul_iff_left hn).mp pz)
  let J₀:=N*(B*mix A B F (v*l) m₀ n₀+F*base A B F)
  have je:J=h^4*J₀:=by unfold J J₀;rw [hm,hn₀,hv,mix_scale50];ring
  have dv:v^2∣A*J₀:=by
    unfold J₀
    rw [mul_left_comm A,mul_add,mul_left_comm A B]
    exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right dm _)
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right db _) _)) _
  obtain ⟨W,hw⟩:=jet_op50 κ vn cv (cut A pa) dv
  exact ⟨W, by rw [je,op_mul_flat _ _ _ _ (derivative_fourth _) (hasse2_fourth _),hw,hv];ring⟩

open B6407Prefix.Sphere47
open Projective47 B6407Prefix B6430Wall1Hasse2

theorem g_factor50 (tp:TInput47 D t) (ct:ChartNative47 D) :
    ∃r:K[X], r=EuclideanDomain.gcd t (D.gj 0) ∧ r∣t ∧ Tloss47 D t ≤ r.natDegree ∧ r∣D.gj 0 ∧
      ∀x:K[X],t∣(x*D.gj 0).derivative → r∣x := by
  let r:=EuclideanDomain.gcd t (D.gj 0)
  have rt:r∣t:=EuclideanDomain.gcd_dvd_left _ _
  have rc:r∣D.gj 0:=EuclideanDomain.gcd_dvd_right _ _
  obtain ⟨m2,m1,a,b,ea,eb,_⟩:=tp.charges
  have cop:IsCoprime r (D.gj 0).derivative:=by
    apply (zcop _ _).mpr
    intro x
    by_cases h:zmap x r=0
    · right
      have van {p:K[X]} (rp:r∣p):zmap x p=0:=by obtain ⟨w,rfl⟩:=rp; rw [map_mul,h,zero_mul]
      have ht:=van rt
      refine primitive_at ct x ?_ ?_ (van rc) ?_ ?_ (van (rt.trans m1))
        (van (rt.trans ((dvd_pow_self _ (by decide : 3≠0)).trans m2)))
      · rw [ea,map_mul,map_pow,ht];simp
      · rw [eb,map_mul,map_pow,ht];simp
      · rw [ea,derivative_mul,derivative_fourth,zero_mul,zero_add,map_mul,map_pow,ht];simp
      · rw [eb,derivative_mul,derivative_square,zero_mul,zero_add,map_mul,map_pow,ht];simp
    exact .inl h
  refine ⟨r,rfl,rt,?_,rc,?_⟩
  · let A:=Finset.univ.filter fun i=> D.k i=1 ∧ t.eval (BinaryIRSProfile.domain i)=0
    have jn:Tloss47 D t=(loc A).natDegree:=(loc_deg A).symm
    rw [jn]
    apply natDegree_le_of_dvd _ (ne_zero_of_dvd_ne_zero tp.tn rt)
    rw [←pow_one (loc A)]
    apply loc_dvd_pow
    intro i hi
    obtain ⟨_,hk,hx⟩:=Finset.mem_filter.mp hi
    rw [pow_one]
    apply EuclideanDomain.dvd_gcd
    · exact dvd_iff_isRoot.mpr hx
    have h:=native_shifted_slope_contact (D:=D) i
    rw [hk,show 2*1-1=1 by decide,pow_one,native_quartic_at_scalar,ea,eb] at h
    have e:=(dvd_iff_isRoot.mp h)
    simp only [IsRoot,eval_add,eval_mul,eval_pow,hx,zero_pow (by decide : (4:ℕ)≠0),
      zero_pow (by decide : (2:ℕ)≠0),zero_mul,zero_add] at e
    exact dvd_iff_isRoot.mpr e
  · intro x dx
    rw [derivative_mul] at dx
    apply cop.dvd_of_dvd_mul_right
    exact (dvd_add_right (dvd_mul_of_dvd_right rc x.derivative)).mp (rt.trans dx)

theorem clear_move50 (f:Twin s) (fc:f.C0.derivative=0) (tp:TInput47 D t) (jet:Jet50 D t) (ct:ChartNative47 D) :
    ∃r:K[X], r=EuclideanDomain.gcd t (D.gj 0) ∧ r∣t ∧ Tloss47 D t ≤ r.natDegree ∧
      t^18*r^5∣f.E*f.C0^2 := by
  obtain ⟨r,re,rt,rd,rc,rp⟩:=g_factor50 tp ct
  refine ⟨r,re,rt,rd,?_⟩
  have cp:=clear_high tp
  have cg:IsCoprime t (loc (highPlaneSites s)):=cp.of_isCoprime_of_dvd_right
    (LinearJet.Pencil.site_dvd s _ (fun i hi=>Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩))
  have co:IsCoprime t (loc (off s)):=cp.of_isCoprime_of_dvd_right
    (LinearJet.Pencil.site_dvd s _ (fun i hi=>Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩))
  have cc:IsCoprime t (loc (highPlaneSites s)^8*loc (off s)^8):=cg.pow_right.mul_right co.pow_right
  have cr:=cc.of_isCoprime_of_dvd_left rt
  apply (cc.pow_left.mul_left cr.pow_left).dvd_of_dvd_mul_left
  rw [←site_low f fc]
  obtain ⟨A,B,m,n,H,L₀,ha,hb,em,en,cH,pa,pb,pc,pm,pn,pz⟩:=jet
  obtain ⟨X₁,h1⟩:=rp _ (jet_deriv50 tp.tn cH pa pc)
  obtain ⟨X₂,h2⟩:=rp _ (jet_deriv50 tp.tn cH pb pc)
  obtain ⟨X₃,h3⟩:=rc
  rw [ha,hb,h1,h2,h3,em,en]
  rw [h1] at pa pz
  rw [h2] at pb pn
  rw [h3] at pc pm
  exact main_pow50 _ _ _ _ _ _ _ _ _ _ _ _ tp.tn rt cH pa pb pc pm pn pz

end
end AbForce48
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}

attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
namespace Family47
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

noncomputable section
namespace T47
open Matrix

section
def lossTail (D:KerD45Data) (t R V S A B m e y0:K[X]) : Fin 7→ K[X] :=
  let H:=R*V
  let L:=R*S.derivative+R.derivative*S
  let c:=D.gj 0
  ![t^2*H*(Mi D 0+c.derivative*y0),(t*H*c).derivative,t*(H*(m+t*B.derivative*y0)+L*c),
    (t*H*B).derivative,t*(H*(e+t*A.derivative*y0)+L*B),(t*H*A).derivative,t*(L*A)]

theorem lossRow (D:KerD45Data) (t R V S A B m e y0:K[X]) (a b:Fin 7→ K[X]) (i:Fin 7) :
    let H:=R*V
    let u:=a i
    let n:=b i
    (projVandermonde a b i ⬝ᵥ lossTail D t R V S A B m e y0) =
      (projVandermonde a b i ⬝ᵥ tail50 t R V S A B (D.gj 0) m e)+
      t^2*H*n^2*(Mi D 0*n^4+y0*ph50 A.derivative B.derivative (D.gj 0).derivative u n) := by
  norm_num [lossTail,tail50,dotProduct,Fin.sum_univ_succ,projVandermonde_apply,Fin.rev,ph50]
  <;> ring

def plain (D:KerD45Data) (t A B m e u n:K[X]) :=
    Mi D 0*t^2*n^6+t*n^4*m*u^2+t*n^2*e*u^4+
    t*n*u*(ph50 A.derivative B.derivative (D.gj 0).derivative u n)+
      (t.derivative*n*u+t*(n.derivative*u+n*u.derivative))*ph50 A B (D.gj 0) u n

theorem plain_lift (D:KerD45Data) (t A B m e u n:K[X])
    (pa:D.gj 2=t^4*A) (pb:D.gj 1=t^2*B) (pm:Mi D 1=t*m) (pe:Mi D 2=t^3*e) :
    liftC D u (n*t) = t^4*plain D t A B m e u n := by
  simp only [plain,liftC,liftF,liftH,pa,pb,pm,pe,derivative_mul,derivative_fourth,derivative_square]
  unfold ph50
  ring

theorem lossDiv (D:KerD45Data) (t R V S A B m e y0 h:K[X]) (a b:Fin 7→ K[X]) (i:Fin 7)
    (pa:D.gj 2=t^4*A) (pb:D.gj 1=t^2*B) (pm:Mi D 1=t*m) (pe:Mi D 2=t^3*e)
    (tn:t≠0) (graph:t^6*h∣liftC D (a i) (b i*t))
    (xa:h∣A) (xb:h∣B) (xc:h∣D.gj 0)
    (da:t*h∣(t*A).derivative) (db:t*h∣(t*B).derivative) (dc:t*h∣(t*D.gj 0).derivative)
    (xx:K[X]) (sl:xx.derivative=0) (ue:a i=xx*V+t*(b i*y0)) (ne:b i=R+xx*S) :
    t^2*h∣(projVandermonde a b i ⬝ᵥ lossTail D t R V S A B m e y0) :=by
  let L:=R*S.derivative+R.derivative*S
  let u:=a i
  let n:=b i
  let W:=n*y0
  have H := elim50 t R V S W xx u n sl ue ne
  have d : h∣ph50 A B (D.gj 0) u n:=
    dvd_add (dvd_add (dvd_mul_of_dvd_left xa _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left xb _) _))
      (dvd_mul_of_dvd_left xc _)
  have f : t*h∣t.derivative*ph50 A B (D.gj 0) u n+
      t*ph50 A.derivative B.derivative (D.gj 0).derivative u n:=by
    convert dvd_add (dvd_add (dvd_mul_of_dvd_left da (u^4))
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left db (u^2)) (n^2)))
      (dvd_mul_of_dvd_left dc (n^4)) using 1
    simp only [derivative_mul,ph50]; ring
  rw [plain_lift D _ _ _ _ _ _ _ pa pb pm pe,
    show t^6*h=t^4*(t^2*h) by ring] at graph
  obtain ⟨K₀,h₀⟩:=(mul_dvd_mul_iff_left (pow_ne_zero 4 tn)).mp graph
  obtain ⟨K₁,h₁⟩:=d
  obtain ⟨K₂,h₂⟩:=f
  rw [lossRow,row50]
  refine ⟨R*V*K₀-(L*W*u+R*n*(V.derivative*W+V*W.derivative))*K₁-R*n^2*V*y0*K₂,?_⟩
  dsimp only [L,u,n,W,plain] at *
  linear_combination R*V*h₀-(ph50 A B (D.gj 0) (a i) (b i))*H-
    t^2*(R*S.derivative+R.derivative*S)*(b i*y0)*(a i)*h₁-
    t^2*R*(b i)*(V.derivative*(b i*y0)+V*(b i*y0).derivative)*h₁-
    t*R*(b i)^2*V*y0*h₂+
    t^2*R*V*(b i)^2*y0*ph50 A.derivative B.derivative (D.gj 0).derivative (a i) (b i)*CharTwo.two_eq_zero (R:=K[X])
end
section
theorem lossShift50 (D:KerD45Data) (t R V S A B m e y0 h:K[X]) (a b:Fin 7→ K[X]) (i:Fin 7)
    (pa:D.gj 2=t^4*A) (pb:D.gj 1=t^2*B) (pm:Mi D 1=t*m) (pe:Mi D 2=t^3*e)
    (tn:t≠0) (graph:t^6*h∣liftC D (a i) (b i*t))
    (xa:h∣A) (xb:h∣B) (xc:h∣D.gj 0)
    (da:t*h∣(t*A).derivative) (db:t*h∣(t*B).derivative) (dc:t*h∣(t*D.gj 0).derivative)
    (dc0:t∣t.derivative*D.gj 0) (da0:t∣t.derivative*A) (db0:t∣t.derivative*B)
    (Q xx:K[X]) (sl:xx.derivative=0) (ue:a i=xx*V+t*(b i*y0+h*Q)) (ne:b i=R+xx*S) :
    t^2*h∣(projVandermonde a b i ⬝ᵥ lossTail D t R V S A B m e y0) :=by
  let L:=R*S.derivative+R.derivative*S
  let u:=a i
  let n:=b i
  let W:=n*y0+h*Q
  have H := elim50 t R V S W xx u n sl ue ne
  have d : h∣ph50 A B (D.gj 0) u n:=
    dvd_add (dvd_add (dvd_mul_of_dvd_left xa _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left xb _) _))
      (dvd_mul_of_dvd_left xc _)
  have d0:t∣t.derivative*ph50 A B (D.gj 0) u n:=by
    simp only [ph50,mul_add,←mul_assoc]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left da0 _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left db0 _) _))
      (dvd_mul_of_dvd_left dc0 _)
  have f : t*h∣t.derivative*ph50 A B (D.gj 0) u n+
      t*ph50 A.derivative B.derivative (D.gj 0).derivative u n:=by
    convert dvd_add (dvd_add (dvd_mul_of_dvd_left da (u^4))
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left db (u^2)) (n^2)))
      (dvd_mul_of_dvd_left dc (n^4)) using 1
    simp only [derivative_mul,ph50]; ring
  rw [plain_lift D _ _ _ _ _ _ _ pa pb pm pe,
    show t^6*h=t^4*(t^2*h) by ring] at graph
  obtain ⟨K₀,h₀⟩:=(mul_dvd_mul_iff_left (pow_ne_zero 4 tn)).mp graph
  obtain ⟨K₁,h₁⟩:=d
  obtain ⟨K₂,h₂⟩:=f
  obtain ⟨K₃,h₃⟩:=d0
  rw [lossRow,row50]
  refine ⟨R*V*K₀-(L*W*u+R*n*(V.derivative*W+V*W.derivative))*K₁-R*n^2*V*y0*K₂-R*n*V*Q*K₃,?_⟩
  dsimp only [L,u,n,W,plain] at *
  linear_combination R*V*h₀-(ph50 A B (D.gj 0) (a i) (b i))*H-
    t^2*(R*S.derivative+R.derivative*S)*(b i*y0+h*Q)*(a i)*h₁-
    t^2*R*(b i)*(V.derivative*(b i*y0+h*Q)+V*(b i*y0+h*Q).derivative)*h₁-
    t*R*(b i)^2*V*y0*h₂-t*R*(b i)*V*h*Q*h₃+
    t^2*R*V*(b i)^2*y0*ph50 A.derivative B.derivative (D.gj 0).derivative (a i) (b i)*CharTwo.two_eq_zero (R:=K[X])
end
end T47
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}

attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
namespace Family47
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

noncomputable section
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)

section
def localRecv (u:v.Equiv w) (i:I) (y:K) (a b:I→ K) := p.r u.z*v.t*C (a i+y^q*b i)+v.u u.z y

theorem nodeMany (pa:Span47.Param47 S 84 f.a) (α:K) :
    ∃T:Finset K,T⊆u.V ∧ 7≤ T.card ∧
      ∀y∈T,¬(X-C α)^(rootMultiplicity α (j.h u.z)+1) ∣j.h y := by
  let V:=u.V.filter (fun y=>(X-C α)^(rootMultiplicity α (j.h u.z)+1)∣j.h y)
  have vs:V⊆S:=fun y hy=>(u.good _ (Finset.mem_filter.mp hy).1).mem
  have sm:V.card≤84:=by
    by_contra! h
    let m:=rootMultiplicity α (j.h u.z)+1
    have dt:(X-C α)^m*j.A∣f.a u.z:=by
      rw [pa.interpolate vs h _ u.hz.mem]
      apply Finset.dvd_sum
      intro y hy
      rw [j.ea _ (vs hy)]
      exact dvd_mul_of_dvd_right (mul_dvd_mul (Finset.mem_filter.mp hy).2 (dvd_refl _)) _
    rw [j.ea _ u.hz.mem] at dt
    have d:=(le_rootMultiplicity_iff (j.hn u.z u.hz.mem)).mpr
      ((mul_dvd_mul_iff_right j.an).mp dt)
    exact Nat.not_succ_le_self _ d
  refine ⟨u.V\V,Finset.sdiff_subset,?_,?_⟩
  · have:=u.size
    have:=Finset.card_le_card_sdiff_add_card (s:=u.V) (t:=V)
    omega
  · intro y hy z
    exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hy).1,z⟩)

theorem nodeSplit (Z₁ F₁ h r l t P₀:K[X]) (α:K)
    (xn:h≠0) (rn:r≠0) (ln:l≠0) (tn:t≠0)
    (eq:h^2*((r*t*(l*t))^6*F₁)=h*r*(P₀*l)*l^4*t^6*Z₁)
    (ef:X-C α∣F₁) (ef0:t^6∣Z₁)
    (lo:¬(X-C α)^(rootMultiplicity α h+1)∣P₀) :
    t^6*(X-C α)∣Z₁:=by
  let k:=X-C α
  have e:P₀*Z₁=t^6*(h*r^5*l*F₁):=by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero xn rn) (mul_ne_zero (pow_ne_zero 5 ln) (pow_ne_zero 6 tn)))
    linear_combination -eq
  obtain ⟨Q,hq⟩:=ef0
  rw [hq,mul_left_comm P₀] at e
  have div:(X-C α)^(rootMultiplicity α h+1)∣P₀*Q:= by
    rw [mul_left_cancel₀ (pow_ne_zero 6 tn) e,pow_succ]
    exact mul_dvd_mul (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_rootMultiplicity_dvd h α) _) _) ef
  rw [hq]
  apply mul_dvd_mul (dvd_refl _)
  by_contra ng
  exact lo (((irreducible_X_sub_C _).coprime_iff_not_dvd.mpr ng).pow_left.dvd_of_dvd_mul_right div)

theorem nodeChange (D:KerD45Data) (t A B m e u n r:K[X])
    (pa:D.gj 2=t^4*A) (pb:D.gj 1=t^2*B) (pm:Mi D 1=t*m) (pe:Mi D 2=t^3*e)
    (tn:t≠0) (g:liftC D u (n*t)=0)
    (da:t∣t.derivative*A) (db:t∣t.derivative*B) (dc:t∣t.derivative*D.gj 0) :
    t^6∣liftC D (u+t*r) (n*t) :=by
  rw [T47.plain_lift D _ _ _ _ _ _ _ pa pb pm pe] at g ⊢
  have gz:=(mul_eq_zero.mp g).resolve_left (pow_ne_zero 4 tn)
  rw [show t^6=t^4*t^2 by ring]
  apply mul_dvd_mul (dvd_refl _)
  let f := T47.ph50 A B (D.gj 0) u n
  let e1:= T47.ph50 A.derivative B.derivative (D.gj 0).derivative u n
  have d:t∣t.derivative*f:=by
    simp only [f,T47.ph50,mul_add,←mul_assoc]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left da _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left db _) _))
      (dvd_mul_of_dvd_left dc _)
  obtain ⟨K₀,h₀⟩:=d
  let Z0:=t.derivative*n*u+t*(n.derivative*u+n*u.derivative)
  let Z1:=n.derivative*r+n*r.derivative
  refine ⟨t*n^4*m*r^2+t^3*n^2*e*r^4+
    n*r*e1+t*n*(u+t*r)*(A.derivative*t^2*r^4+B.derivative*r^2*n^2)+
    Z1*f+(Z0+t^2*Z1)*(A*t^2*r^4+B*r^2*n^2),?_⟩
  simp only [T47.plain,derivative_add,derivative_mul (f:=t),add_pow_char _ _ 2,
    show (u+t*r)^4=u^4+(t*r)^4 by rw [show 4=2*2 from rfl,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,pow_mul,pow_mul],
    f,T47.ph50,e1,Z0,Z1] at *
  linear_combination gz+t*t.derivative*n*r*
    ((A*u^4+B*u^2*n^2+D.gj 0*n^4)+t^2*(A*t^2*r^4+B*r^2*n^2))*CharTwo.two_eq_zero (R:=K[X])
end
section
theorem recvnode50 (x:Pin f w g P Az) (y:K) (hy:y∈S) (i:I) (hk:g.k i=1) :
    X-C (BinaryIRSProfile.domain i) ∣ p.con w y (C (u₀ i+y^q*u₁ i)) 1 :=by
  let d:=x.d y hy
  rw [x.cform p y hy,cOne,derivative_C,zero_mul,add_zero,←d.received i]
  have h:=B6407HighThreeProfile.native_even_ordinate_contact (D:=d.D) i 0 (Or.inl rfl)
  rw [d.orders,hk,coeff_zero_eq_eval_zero,taylor_eval,zero_add] at h
  exact (dvd_pow_self _ (by decide:2*1-0≠0)).trans h

theorem nodegraph50 (x:Pin f w g P Az) (rt:IsCoprime (p.r u.z) v.t) (hq:q=1∨q=2)
    (i:I) (hk:g.k i=1) {y:K} (hy:y∈u.V)
    (lo:¬(X-C (BinaryIRSProfile.domain i))^(rootMultiplicity (BinaryIRSProfile.domain i) (j.h u.z)+1) ∣j.h y) :
    v.t^6*(X-C (BinaryIRSProfile.domain i)) ∣ liftC (x.d u.z u.hz.mem).D (u.localRecv i y u₀ u₁) (p.r y*v.t) :=by
  let T:=C (u₀ i+y^q*u₁ i)
  have he:=u.pull y hy (u.localRecv i y u₀ u₁) (u.denom y)
  have d:u.localRecv i y u₀ u₁=p.r u.z*v.t*T+v.u u.z y:=rfl
  rw [d,u.down y T,show p.r u.z*v.t*u.denom y=u.denom u.z*u.denom y*1 by rw [mul_one];rfl,
    p.con_mul,←d,x.cform p u.z u.hz.mem] at he
  refine nodeSplit _ _ _ _ _ _ _ _ (j.hn u.z u.hz.mem) u.hz.rn (u.good y hy).rn v.tn
    he (recvnode50 (p:=p) x y (u.good y hy).mem i hk) ?_ lo
  obtain ⟨⟨E,pe⟩,⟨M,pm⟩,A,B,pa,pb,da,db,dc⟩:=u.tcharges47 x hq rt
  rw [x.m2 _ u.hz.mem] at pe
  rw [x.m1 _ u.hz.mem] at pm
  rw [x.c _ u.hz.mem] at dc
  rw [show u.localRecv i y u₀ u₁ = u.numer y+v.t*(p.r u.z*(T-w.P y)) by rw [d,numer];ring]
  exact nodeChange _ _ _ _ _ _ _ _ _ ((x.a u.z u.hz.mem).symm.trans pa) ((x.b u.z u.hz.mem).symm.trans pb)
    pm pe v.tn ((x.cform p u.z u.hz.mem _ _).symm.trans (u.imagecon x hy)) da db dc

theorem nodecop50 (hq:q=1∨q=2) (rt:IsCoprime (p.r u.z) v.t)
    (i:I) (a b:I→ K) {y z:K} (ne:y≠z) :
    IsCoprime v.t (u.localRecv i y a b*p.r z-u.localRecv i z a b*p.r y) :=by
  have e:u.localRecv i y a b*p.r z-u.localRecv i z a b*p.r y=
    (u.numer y*p.r z-u.numer z*p.r y)+v.t*(p.r u.z*
      ((C (a i+y^q*b i)-w.P y)*p.r z-(C (a i+z^q*b i)-w.P z)*p.r y)):=by
    simp only [localRecv,numer];ring
  rw [e]
  exact (u.ncomp hq rt ne).add_mul_left_right _

theorem nodeexpand50 (i:I) (a b:I→ K) (y:K) :
    u.localRecv i y a b=(C (u.z^q)+C (y^q))*(v.V+
      v.t*(p.r u.z*C (b i)+p.r₁*C (a i+u.z^q*b i)))+v.t*(p.r y*C (a i+u.z^q*b i)) :=by
  simp only [localRecv,Pencil.r,Reduced.u,LinearJet.x,map_add,map_mul]
  linear_combination -(p.r₀*C (u.z^q)*C (b i)+C (u.z^q)*p.r₁*C (y^q)*C (b i)+C (u.z^q)^2*p.r₁*C (b i)+p.r₁*C (a i)*C (y^q))*v.t*CharTwo.two_eq_zero (R:=K[X])
end
end LinearJet.Pencil.Reduced.Equiv
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}

attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open B6407Prefix B6430Wall1R
structure Node50 (D:KerD45Data) (t h:K[X]) where
  A:K[X]
  B:K[X]
  m:K[X]
  n:K[X]
  H:K[X]
  L0:K[X]
  y:K[X]
  ea:D.gj 2=t^4*A
  eb:D.gj 1=t^2*B
  em:Family47.Mi D 1=t*m
  en:Family47.Mi D 2=t^3*n
  hc:IsCoprime t H
  ld:L0.derivative=0
  yd:y.derivative=0
  pa:t^2*h∣(t*H*A).derivative
  pb:t^2*h∣(t*H*B).derivative
  pc:t^2*h∣(t*H*D.gj 0).derivative
  pl:h∣Family47.Mi D 0+(D.gj 0).derivative*y
  pm:t*h∣H*(m+t*B.derivative*y)+L0*D.gj 0
  pn:t*h∣H*(n+t*A.derivative*y)+L0*B
  pz:t*h∣L0*A

namespace Family47
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

noncomputable section
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
open AbForce48

theorem nodeInput (x:Pin f w g P Az) (hq:q=1∨q=2) (rt:IsCoprime (p.r u.z) v.t) (pa:Span47.Param47 S 84 f.a)
    (tp:TInput47 (x.d u.z u.hz.mem).D v.t) (i:I) (hk:g.k i=1) (ht:v.t.eval (BinaryIRSProfile.domain i)=0) :
    Nonempty (Node50 (x.d u.z u.hz.mem).D v.t (X-C (BinaryIRSProfile.domain i))) :=by
  let d:=x.d u.z u.hz.mem
  let h:=X-C (BinaryIRSProfile.domain i)
  have th:h∣v.t:=dvd_iff_isRoot.mpr ht
  obtain ⟨A,B,M,E,H,L₀,ea,eb,pm,pe,cH,da,db,dc,_⟩:=u.jet50 x hq rt
  obtain ⟨r,re,rr,_,rc,rp⟩:=g_factor50 tp (x.chart _ _)
  have xc:h∣d.D.gj 0:=by
    have q0:=native_shifted_slope_contact (D:=d.D) i
    rw [d.orders,hk,show 2*1-1=1 by decide,pow_one,native_quartic_at_scalar,ea,eb] at q0
    have e:=dvd_iff_isRoot.mp q0
    simp only [IsRoot,eval_add,eval_mul,eval_pow,ht,zero_pow (by decide : (4:ℕ)≠0),
      zero_pow (by decide : (2:ℕ)≠0),zero_mul,zero_add] at e
    exact dvd_iff_isRoot.mpr e
  have hr:h∣r:=by rw [re];exact EuclideanDomain.dvd_gcd th xc
  have xa:=hr.trans (rp _ (jet_deriv50 v.tn cH da dc))
  have xb:=hr.trans (rp _ (jet_deriv50 v.tn cH db dc))
  have tr (Q:K[X]) (k:h∣Q) (q:v.t^2∣(v.t*H*Q).derivative) : v.t*h∣(v.t*Q).derivative:=by
    rw [show v.t*H*Q=H*(v.t*Q) by ring,derivative_mul] at q
    apply (cH.mul_left (cH.of_isCoprime_of_dvd_left th)).dvd_of_dvd_mul_left
    exact (dvd_add_right (dvd_mul_of_dvd_right (mul_dvd_mul (dvd_refl _) k) H.derivative)).mp
      ((show v.t*h∣v.t^2 by rw [pow_two];exact mul_dvd_mul (dvd_refl _) th).trans q)
  obtain ⟨U,sub,sz,lo⟩:=u.nodeMany pa (BinaryIRSProfile.domain i)
  let a : Fin 7 ↪ ↥U := (Fin.castLEEmb sz).trans (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm.toEmbedding
  let z:=fun l:Fin 7=>(a l).val
  let m:=fun l:Fin 7=>u.localRecv i (z l) u₀ u₁
  let n:=fun l:Fin 7=>p.r (z l)
  have cop (k l:Fin 7) (hkl:k≠l) : IsCoprime (v.t^2*h) (m l*n k-m k*n l) := by
    have e:=u.nodecop50 hq rt i u₀ u₁ (y:=z l) (z:=z k) (fun w=>hkl (a.injective (Subtype.ext w.symm)))
    exact e.pow_left.mul_left (e.of_isCoprime_of_dvd_left th)
  let R:=p.r u.z
  let y:=C (u₀ i+u.z^q*u₁ i)
  let W:=v.V+v.t*(R*C (u₁ i)+p.r₁*y)
  have WC:IsCoprime v.t (R*W):=rt.symm.mul_right (v.cop.add_mul_left_right _)
  have ok (k:Fin 7) :=T47.lossDiv d.D v.t R W p.r₁ A B M E y h m n k ea eb pm pe v.tn
    (u.nodegraph50 x rt hq i hk (sub (a k).property) (lo _ (a k).property))
    xa xb xc (tr _ xa da) (tr _ xb db) (tr _ xc dc)
    (C (u.z^q)+C ((z k)^q)) (by simp only [map_add, derivative_C, zero_add]) (u.nodeexpand50 i u₀ u₁ (z k))
    (by unfold n R Pencil.r LinearJet.x;linear_combination -C (u.z^q)*p.r₁*CharTwo.two_eq_zero (R:=K[X]))
  have sols:=T47.solve m n _ _ cop ok
  have one (Q:K[X]) (p:v.t^2*h∣v.t*Q) : v.t*h∣Q :=
    (mul_dvd_mul_iff_left v.tn).mp (by rwa [←mul_assoc,←pow_two])
  have zero:h∣Mi d.D 0+(d.D.gj 0).derivative*y:=by
    apply (WC.of_isCoprime_of_dvd_left th).dvd_of_dvd_mul_left
    apply (mul_dvd_mul_iff_left (pow_ne_zero 2 v.tn)).mp
    rw [←mul_assoc]; exact sols 0
  have ld:(R*p.r₁.derivative+R.derivative*p.r₁).derivative=0:=by
    rw [←add_comm (R.derivative*p.r₁),←derivative_mul,derivative_twice_zero]
  exact ⟨⟨A,B,M,E,R*W,_,y,ea,eb,pm,pe,WC,ld,derivative_C,
    sols 5,sols 3,sols 1,zero,one _ (sols 2),one _ (sols 4),one _ (sols 6)⟩⟩

end LinearJet.Pencil.Reduced.Equiv
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}

attribute [local irreducible] Ndom
open Family47 B6430Wall1R
namespace AbForce48
noncomputable section
set_option maxHeartbeats 2600000
variable {s : KerD45Syzygy D} {t:K[X]}

section
theorem tnode_diff {τ H a b:K[X]} (cp:IsCoprime τ H)
    (pa:τ∣(H*a).derivative) (pb:τ∣(H*b).derivative) : τ∣(a*b).derivative := by
  apply cp.dvd_of_dvd_mul_left
  rw [show H*(a*b).derivative =
      b*(H*a).derivative+a*(H*b).derivative by
    simp only [derivative_mul]
    linear_combination -(H.derivative*a*b)*CharTwo.two_eq_zero (R:=K[X])]
  exact dvd_add (dvd_mul_of_dvd_right pa _) (dvd_mul_of_dvd_right pb _)

theorem tnode_base {τ H a b c:K[X]} (cp:IsCoprime τ H)
    (pa:τ∣(H*a).derivative) (pb:τ∣(H*b).derivative) (pc:τ∣(H*c).derivative) :
    τ^2∣base a b c := by
  exact dvd_add (pow_dvd_pow_of_dvd (tnode_diff cp pa pc) 2)
    (by rw [pow_two];exact mul_dvd_mul (tnode_diff cp pa pb) (tnode_diff cp pb pc))

theorem tnode_first {τ H a J:K[X]} (cp:IsCoprime τ H)
    (pa:τ∣(H*a).derivative) (pj:τ^2∣a*J) : τ^2∣a.derivative^2*J := by
  have cy:IsCoprime (τ^2) (H^2):=cp.pow_left.pow_right
  apply cy.dvd_of_dvd_mul_left
  rw [show H^2*(a.derivative^2*J)=(H*a).derivative^2*J+H.derivative^2*a*(a*J) by
    rw [derivative_mul,add_pow_char _ _ 2]
    linear_combination -(H.derivative^2*a^2*J)*CharTwo.two_eq_zero (R:=K[X])]
  exact dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd pa 2) _) (dvd_mul_of_dvd_right pj _)

theorem tnode_op {τ H a h M κ J:K[X]} (tn:τ≠0) (td:τ.derivative=0)
    (mh:hasseDeriv 2 M=κ*M.derivative) (mn:h∣M) (cp:IsCoprime τ H)
    (pa:τ∣(H*a).derivative) (pj:τ^2∣a*J) (dj:τ^2*h∣a*(a*J).derivative) :
    τ^2*h∣op a κ (M*J) := by
  rw [Span47.Square.op_L47,mul_left_comm a M]
  have k: L κ M=0:=by unfold L;rw [mh,CharTwo.add_self_eq_zero]
  have k2:L κ (τ^2)=0:=by unfold L;rw [hasse2_square,td,derivative_square];simp
  have f:=tnode_first cp pa pj
  obtain ⟨U,eu⟩:=pj
  have u:h∣a*U.derivative:=by
    rw [eu,derivative_mul,derivative_square,zero_mul,zero_add,mul_left_comm a] at dj
    exact (mul_dvd_mul_iff_left (pow_ne_zero 2 tn)).mp dj
  rw [eu,Span47.delta_product,k,zero_mul,add_zero,Span47.delta_product,
    derivative_square,k2,zero_mul,zero_mul,add_zero,add_zero,derivative_mul,derivative_square,
    zero_mul,zero_add,mul_add]
  apply dvd_add
  · apply dvd_add
    · convert dvd_mul_of_dvd_left (mul_dvd_mul (dvd_refl (τ^2)) mn) (a*L κ U) using 1
      ring
    convert dvd_mul_of_dvd_right (mul_dvd_mul (dvd_refl (τ^2)) u) M.derivative using 1
    ring
  convert mul_dvd_mul f mn using 1
  ring

theorem tnode_finish {a b c τ M H h κ Z₀:K[X]} (tn:τ≠0) (td:τ.derivative=0)
    (hm:h∣M) (ht:h∣τ) (mh:hasseDeriv 2 M=κ*M.derivative) (cp:IsCoprime τ H)
    (pa:τ∣(H*a).derivative) (pb:τ∣(H*b).derivative) (pc:τ∣(H*c).derivative)
    (zm:τ^2∣a*Z₀) (zd:Z₀.derivative=0) :
    τ^2*h∣op a κ (M*(b*Z₀+c*base a b c)) := by
  have v:=tnode_base cp pa pb pc
  have e:(base a b c).derivative=0:=by
    simp only [base,map_add,derivative_square,derivative_mul (f:=(a*b).derivative),
      derivative_twice_zero,mul_zero,zero_mul,add_zero]
  refine tnode_op tn td mh hm cp pa ?_ ?_
  · rw [mul_add,mul_left_comm a b]
    exact dvd_add (dvd_mul_of_dvd_right zm _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right v _) _)
  rw [mul_add a,←mul_assoc a b,←mul_assoc a c,map_add,derivative_mul,zd,mul_zero,add_zero,
    derivative_mul (f:=a*c),e,mul_zero,add_zero,mul_add]
  apply dvd_add
  · rw [mul_left_comm a,mul_comm (a*b).derivative]
    exact mul_dvd_mul zm (ht.trans (tnode_diff cp pa pb))
  rw [mul_left_comm a,mul_comm (a*c).derivative]
  exact mul_dvd_mul (dvd_mul_of_dvd_right v _) (ht.trans (tnode_diff cp pa pc))

end
section
theorem tnode_shift (s:KerD45Syzygy D) (y:K[X]) (i j:Fin 3) :
    (D.gj i*D.gj j).derivative*(s.R+delta s*y)=delta s*(D.gj i*(Mi D j+(D.gj j).derivative*y)+
      D.gj j*(Mi D i+(D.gj i).derivative*y)) := by
  rw [mul_add,jet s i j,derivative_mul]; ring

theorem tnode_zero52 (s:KerD45Syzygy D):
    base (D.gj 2) (D.gj 1) (D.gj 0)*s.R^2=(delta s)^2*
      mix (D.gj 2) (D.gj 1) (D.gj 0) (Mi D 0) (Mi D 1) (Mi D 2):=by
  unfold base mix
  rw [add_mul,←mul_pow,show ∀a b r:K[X],a*b*r^2=(a*r)*(b*r) from fun a b r=>by ring,
    jet s 2 0,jet s 2 1,jet s 1 0]
  ring

theorem tnode_mixed (s:KerD45Syzygy D) (y:K[X]) :
    mix (D.gj 2) (D.gj 1) (D.gj 0) (Mi D 0+(D.gj 0).derivative*y)
        (Mi D 1+(D.gj 1).derivative*y) (Mi D 2+(D.gj 2).derivative*y)=
    mix (D.gj 2) (D.gj 1) (D.gj 0) (Mi D 0) (Mi D 1) (Mi D 2)+
       y^2*base (D.gj 2) (D.gj 1) (D.gj 0) := by
  have e:base (D.gj 2) (D.gj 1) (D.gj 0)*(s.R+delta s*y)^2=(delta s)^2*
      mix (D.gj 2) (D.gj 1) (D.gj 0) (Mi D 0+(D.gj 0).derivative*y)
        (Mi D 1+(D.gj 1).derivative*y) (Mi D 2+(D.gj 2).derivative*y):=by
    unfold base mix
    rw [add_mul,←mul_pow,show ∀a b r:K[X],a*b*r^2=(a*r)*(b*r) from fun a b r=>by ring,
      tnode_shift s y 2 0,tnode_shift s y 2 1,tnode_shift s y 1 0]
    ring
  apply mul_left_cancel₀ (pow_ne_zero 2 (delta_nonzero s))
  rw [←e,add_pow_char _ _ 2,mul_add,mul_add,←tnode_zero52 s]
  ring

theorem tnode_mixscaled (s:KerD45Syzygy D) (y g v A B F l m n:K[X])
    (tn:t≠0) (gn:g≠0) (tv:t=g*v)
    (pa:D.gj 2=t^4*(g*A)) (pb:D.gj 1=t^2*(g*B)) (pc:D.gj 0=g*F)
    (pl:Mi D 0=l) (pm:Mi D 1=t*(g*m)) (pn:Mi D 2=t^3*(g*n)) :
    let Z₀:=mix A B F (v*l) m n
    Z₀.derivative=0 ∧
    mix A B F (v*(l+(g*F).derivative*y)) (m+v*(g*B).derivative*y) (n+v*(g*A).derivative*y)
      =Z₀+(t*y)^2*base A B F :=by
  dsimp only
  have d:=tnode_mixed s y
  have w:(mix (D.gj 2) (D.gj 1) (D.gj 0) (Mi D 0) (Mi D 1) (Mi D 2)).derivative=0:=by
    have e:=congrArg derivative (tnode_zero52 s)
    have db:(base (D.gj 2) (D.gj 1) (D.gj 0)).derivative=0:=by
      simp only [base,map_add,derivative_square,derivative_mul (f:=(D.gj 2*D.gj 1).derivative),
        derivative_twice_zero,mul_zero,zero_mul,add_zero]
    rw [derivative_mul,derivative_square,db,zero_mul,mul_zero,zero_add,
      derivative_mul,derivative_square,zero_mul,zero_add] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero _ (delta_nonzero s))
  have ea:t^3*(g*n)+(t^4*(g*A)).derivative*y=t^3*(g*(n+v*(g*A).derivative*y)):=by
    rw [derivative_mul,derivative_fourth,zero_mul,zero_add,tv];ring
  have eb:t*(g*m)+(t^2*(g*B)).derivative*y=t*(g*(m+v*(g*B).derivative*y)):=by
    rw [derivative_mul,derivative_square,zero_mul,zero_add,tv];ring
  rw [pa,pb,pc,pl,pm,pn,ea,eb,mix_pow,mix_pow,base_pow,
    show t*(l+(g*F).derivative*y)=g*v*(l+(g*F).derivative*y) by rw [tv],
    mix_scale50,show t*l=g*v*l by rw [tv],mix_scale50] at d
  rw [pa,pb,pc,pl,pm,pn,mix_pow,show t*l=g*v*l by rw [tv],mix_scale50] at w
  constructor
  · have dw:=w
    simp only [derivative_mul,derivative_square,show (t^6).derivative=0 by
      rw [show 6=3*2 from rfl,pow_mul,derivative_square],mul_zero,zero_mul,zero_add] at dw
    exact (mul_eq_zero.mp ((mul_eq_zero.mp dw).resolve_left (mul_ne_zero (pow_ne_zero 6 tn)
      (pow_ne_zero 2 gn)))).resolve_left (pow_ne_zero 2 gn)
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 6 tn) (pow_ne_zero 2 gn)) (pow_ne_zero 2 gn))
  linear_combination d

end
section
theorem tnode_flat {v h U:K[X]} (vn:v≠0) (vd:v.derivative=0) (hd:h.derivative=1)
    (u:v*h∣U) (ud:v*h∣U.derivative) : v*h^2∣U := by
  obtain ⟨D₀,e⟩:=u
  rw [e,mul_assoc,derivative_mul,vd,zero_mul,zero_add,derivative_mul,hd,one_mul] at ud
  have d:=(mul_dvd_mul_iff_left vn).mp ud
  obtain ⟨J,ej⟩:=(dvd_add_left (dvd_mul_right h D₀.derivative)).mp d
  exact ⟨J,by rw [e,ej];ring⟩

theorem tnode_cut {F A t g v H h:K[X]} (gn:g≠0) (vn:v≠0)
    (tv:t=g*v) (cp:IsCoprime v (H*F))
    (hf:t^2*h∣(t*H*(g*F)).derivative) (ha:t^2*h∣(t*H*(g*A)).derivative)
    (hd:h.derivative=1) :
    v.derivative=0 ∧ v*h^2∣(H*A).derivative:=by
  have cut (P:K[X]) (k:t^2*h∣(t*H*(g*P)).derivative) : v^2*h∣(v*(H*P)).derivative:=by
    rw [show t*H*(g*P)=g^2*(v*(H*P)) by rw [tv];ring,derivative_mul,derivative_square,
      zero_mul,zero_add,tv,mul_pow,mul_assoc] at k
    exact (mul_dvd_mul_iff_left (pow_ne_zero 2 gn)).mp k
  have fv:=(cut F hf)
  rw [pow_two,mul_assoc,derivative_mul] at fv
  have q:v∣v.derivative:=cp.dvd_of_dvd_mul_right
    ((dvd_add_left (dvd_mul_right v _)).mp ((dvd_mul_right v _).trans fv))
  have vd:v.derivative=0:=by
    by_cases z:v.natDegree=0
    · exact derivative_of_natDegree_zero z
    by_contra n
    exact (Nat.not_le_of_lt (natDegree_derivative_lt z)) (natDegree_le_of_dvd q n)
  have f:=cut A ha
  rw [pow_two,mul_assoc,derivative_mul,vd,zero_mul,zero_add] at f
  refine ⟨vd,tnode_flat vn vd hd ((mul_dvd_mul_iff_left vn).mp f) ?_⟩
  rw [derivative_twice_zero]
  exact dvd_zero _

theorem tnode_step {v H L₀ h m F:K[X]} (vn:v≠0) (vd:v.derivative=0) (hd:h.derivative=1)
    (cp:IsCoprime (v*h^2) H) (ld:L₀.derivative=0) (md:m.derivative=0)
    (fc:v*h^2∣(H*F).derivative)
    (pm:v*h∣H*m+L₀*F) : v*h^2∣H*m+L₀*F :=by
  apply cp.dvd_of_dvd_mul_left
  rw [show H*(H*m+L₀*F)=H^2*m+L₀*(H*F) by ring]
  apply tnode_flat vn vd hd
  · convert dvd_mul_of_dvd_right pm H using 1
    ring
  rw [map_add,derivative_mul,derivative_square,md,mul_zero,zero_mul,zero_add,zero_add,
    derivative_mul (f:=L₀),ld,zero_mul,zero_add]
  apply dvd_mul_of_dvd_right
  exact (mul_dvd_mul (dvd_refl v) (dvd_pow_self _ (by decide:2≠0))).trans fc

theorem tnode_mov {t g v y A m:K[X]} (tn:t≠0) (gn:g≠0) (tv:t=g*v)
    (vd:v.derivative=0) (yd:y.derivative=0) (md:(t*(g*m)).derivative=0) :
    (m+v*(g*A).derivative*y).derivative=0 := by
  have e:(t*g).derivative=0:=by
    rw [show t*g=g^2*v by rw [tv];ring,derivative_mul,derivative_square,vd,zero_mul,mul_zero,zero_add]
  rw [←mul_assoc,derivative_mul,e,zero_mul,zero_add] at md
  have m0:=(mul_eq_zero.mp md).resolve_left (mul_ne_zero tn gn)
  simp only [map_add,m0,derivative_mul (f:=v*(g*A).derivative),derivative_mul (f:=v),vd,
    derivative_twice_zero,yd,mul_zero,zero_mul,add_zero]

theorem tnode_coprime {t g v F c:K[X]} (gn:g≠0) (tv:t=g*v) (gc:c=g*F)
    (ge:g=EuclideanDomain.gcd t c) : IsCoprime v F:=by
  refine ⟨EuclideanDomain.gcdA t c,EuclideanDomain.gcdB t c,?_⟩
  apply mul_left_cancel₀ gn
  rw [mul_one]
  calc
    _ = t*EuclideanDomain.gcdA t c + c*EuclideanDomain.gcdB t c := by
      linear_combination -(EuclideanDomain.gcdA t c)*tv - (EuclideanDomain.gcdB t c)*gc
    _ = g := by rw [←EuclideanDomain.gcd_eq_gcd_ab,←ge]

end
section
theorem mix_unit50 {A B F H L m n:K[X]} (l:K[X]) (cp:IsCoprime t H)
    (pm:t∣H*m+L*F) (pn:t∣H*n+L*B) (pz:t∣L*A):
    t∣mix A B F (t*l) m n:=by
  obtain ⟨U,pu⟩:=pm
  obtain ⟨V,pv⟩:=pn
  obtain ⟨Z₀,hz⟩:=pz
  have pm:H*m=t*U+L*F:=by linear_combination pu-L*F*CharTwo.two_eq_zero (R:=K[X])
  have pn:H*n=t*V+L*B:=by linear_combination pv-L*B*CharTwo.two_eq_zero (R:=K[X])
  have num:H^2*mix A B F (t*l) m n=mix A B F (t*(H*l)) (H*m) (H*n):=by unfold mix;ring
  have cy:IsCoprime t (H^2):=cp.pow_right
  apply cy.dvd_of_dvd_mul_left
  rw [num,pm,pn,mix,show A*(t*U+L*F)+B*(t*V+L*B)=
    t*(A*U+B*V+Z₀*F)+L*B^2 by linear_combination F*hz,
    show A*(t*(H*l))+F*(t*V+L*B)=t*(A*H*l+F*V)+F*L*B by ring,add_pow_char _ _ 2]
  refine ⟨t*((A*H*l+F*V)^2+(A*U+B*V+Z₀*F)*(B*H*l+F*U))+
    L*(F^2*(A*U+B*V+Z₀*F)+B^2*(B*H*l+F*U)),?_⟩
  linear_combination F^2*L^2*B^2*CharTwo.two_eq_zero (R:=K[X])


theorem tnode_core (s:KerD45Syzygy D) (h g v A B F l m n H L₀ y:K[X])
    (tn:t≠0) (gn:g≠0) (tv:t=g*v)
    (hd:h.derivative=1) (hm:h∣Ndom) (hg:h∣g)
    (ea:D.gj 2=t^4*(g*A)) (eb:D.gj 1=t^2*(g*B)) (ec:D.gj 0=g*F)
    (el:Mi D 0=l) (em:Mi D 1=t*(g*m)) (en:Mi D 2=t^3*(g*n))
    (cp:IsCoprime t H) (cf:IsCoprime v F)
    (ld:L₀.derivative=0) (yd:y.derivative=0)
    (pa:t^2*h∣(t*H*(g*A)).derivative) (pb:t^2*h∣(t*H*(g*B)).derivative)
    (pc:t^2*h∣(t*H*(g*F)).derivative)
    (pl:h∣l+(g*F).derivative*y)
    (pm:v*h∣H*(m+v*(g*B).derivative*y)+L₀*F)
    (pn:v*h∣H*(n+v*(g*A).derivative*y)+L₀*B)
    (pz:v*h∣L₀*A) :
    (∀f:Twin s,(v*h^2)^2*h∣op A f.κ (Ndom*(B*mix A B F (v*l) m n+F*base A B F))) ∧
    (v*h^2)^3∣A*(mix A B F (v*l) m n)^2+B*mix A B F (v*l) m n*base A B F+F*(base A B F)^2:=by
  have vn:v≠0:=right_ne_zero_of_mul (tv ▸ tn : g*v≠0)
  have vt:v∣t:=by rw [tv];exact dvd_mul_left _ _
  have gt:g∣t:=by rw [tv];exact dvd_mul_right _ _
  have cv:=(cp.of_isCoprime_of_dvd_left vt)
  have ch:=(cp.of_isCoprime_of_dvd_left (hg.trans gt))
  have ct:IsCoprime (v*h^2) H:=cv.mul_left ch.pow_left
  have pv:=cv.mul_right cf
  obtain ⟨vd,ac⟩:=tnode_cut gn vn tv pv pc pa hd
  have bc:=(tnode_cut gn vn tv pv pc pb hd).2
  have cc:=(tnode_cut gn vn tv pv pc pc hd).2
  have md:(m+v*(g*B).derivative*y).derivative=0:=by
    apply tnode_mov tn gn tv vd yd
    rw [←em];exact derivative_comp_square _
  have nd:(n+v*(g*A).derivative*y).derivative=0:=by
    apply tnode_mov tn gn tv vd yd
    have d:(t^2*(t*(g*n))).derivative=0:=by
      rw [←mul_assoc,←pow_succ,←en]
      exact derivative_comp_square _
    rw [derivative_mul,derivative_square,zero_mul,zero_add] at d
    exact (mul_eq_zero.mp d).resolve_left (pow_ne_zero 2 tn)
  have mc:=tnode_step vn vd hd ct ld md cc pm
  have nc:=tnode_step vn vd hd ct ld nd bc pn
  have zc:=tnode_step (m:=0) vn vd hd ct ld derivative_zero ac
      (by rw [mul_zero,zero_add];exact pz)
  rw [mul_zero,zero_add] at zc
  have lc:h^2∣l+(g*F).derivative*y:=by
    have d:(l+(g*F).derivative*y).derivative=0:=by
      rw [←el,map_add,derivative_mul,derivative_twice_zero,yd,mul_zero,zero_mul,zero_add,add_zero]
      exact derivative_comp_square _
    have e:=tnode_flat one_ne_zero derivative_one hd (by rw [one_mul]; exact pl : 1*h∣l+(g*F).derivative*y)
      (by rw [d];exact dvd_zero _)
    rwa [one_mul] at e
  have tn':v*h^2≠0:=mul_ne_zero vn (pow_ne_zero 2 (ne_zero_of_dvd_ne_zero gn hg))
  have td:(v*h^2).derivative=0:=by rw [derivative_mul,vd,derivative_square,zero_mul,mul_zero,zero_add]
  obtain ⟨zd,zm⟩:=tnode_mixscaled s y g v A B F l m n tn gn tv ea eb ec el em en
  have db:=tnode_base ct ac bc cc
  obtain ⟨o,eo⟩:=lc
  have dc:=jet_mix50 o ct mc nc zc
  rw [eo,←mul_assoc v] at zm
  rw [zm,mul_add] at dc
  have dm:(v*h^2)^2∣A*mix A B F (v*l) m n:=
    (dvd_add_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right db _) _)).mp dc
  refine ⟨fun f=>tnode_finish tn' td hm (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide:2≠0)) v)
    f.mh ct ac bc cc dm zd,?_⟩
  have dw:=mix_unit50 o ct mc nc zc
  rw [zm] at dw
  let M:=mix A B F (v*l) m n
  let Q:=base A B F
  have d:v*h^2∣M:=(dvd_add_left (dvd_mul_of_dvd_right
    ((dvd_pow_self _ (by decide:2≠0)).trans db) _)).mp dw
  rw [pow_succ _ 2,pow_two M,←mul_assoc A]
  exact dvd_add (dvd_add (mul_dvd_mul dm d)
    (by rw [mul_comm (B*M)];exact mul_dvd_mul db (dvd_mul_of_dvd_right d _)))
      (by rw [pow_two Q];exact dvd_mul_of_dvd_right (mul_dvd_mul db
        ((dvd_pow_self _ (by decide:2≠0)).trans db)) _)

end
end
end AbForce48
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
