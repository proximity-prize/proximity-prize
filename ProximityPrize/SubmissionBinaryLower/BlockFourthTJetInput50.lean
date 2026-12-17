import ProximityPrize.SubmissionBinaryLower.PackOfFourthTVal47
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

variable {D:KerD45Data}

attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
namespace Family47
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

noncomputable section
namespace T47
open Matrix

def tail50 (t R V S A B c m n:K[X]):Fin 7→ K[X]:=
  let H:=R*V
  let L:=R*S.derivative+R.derivative*S
  ![0,(t*H*c).derivative,t*(H*m+L*c),(t*H*B).derivative,
      t*(H*n+L*B),(t*H*A).derivative,t*(L*A)]

theorem elim50 (t R V S W xx u n:K[X])
    (sl:xx.derivative=0) (ue:u=xx*V+t*W) (ne:n=R+xx*S):
    let H:=R*V
    let L:=R*S.derivative+R.derivative*S
    H*(t.derivative*n*u+t*(n.derivative*u+n*u.derivative))=
      (t*H).derivative*n*u+t*L*u^2+
      t^2*(L*W*u+R*n*(V.derivative*W+V*W.derivative))+
      t*t.derivative*(R*n*V*W):=by
  dsimp only
  have en:R*n.derivative+R.derivative*n=(R*S.derivative+R.derivative*S)*xx:=by
    rw [ne,derivative_add,derivative_mul,sl]
    linear_combination R*R.derivative*CharTwo.two_eq_zero (R:=K[X])
  have eu:V*u.derivative+V.derivative*u=t*(V.derivative*W+V*W.derivative)+V*t.derivative*W:=by
    rw [ue,derivative_add,derivative_mul,sl,derivative_mul]
    linear_combination V*V.derivative*xx*CharTwo.two_eq_zero (R:=K[X])
  have dn:xx*V=u+t*W:=by rw [ue,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  rw [derivative_mul,derivative_mul]
  linear_combination t*V*u*en+t*R*n*eu+t*u*(R*S.derivative+R.derivative*S)*dn-
    t*n*u*(R.derivative*V+R*V.derivative)*CharTwo.two_eq_zero (R:=K[X])

def ph50 (A B c u n:K[X]):=A*u^4+B*u^2*n^2+c*n^4

theorem raw50 (D:KerD45Data) (t A B m e u n:K[X])
    (pa:D.gj 2=t^4*A) (pb:D.gj 1=t^2*B) (pm:Mi D 1=t*m) (pe:Mi D 2=t^3*e)
    (tn:t≠0) (graph:liftC D u (n*t)=0):
    Mi D 0*t^2*n^6+t*n^4*m*u^2+t*n^2*e*u^4+
    t*n*u*(ph50 A.derivative B.derivative (D.gj 0).derivative u n)+
      (t.derivative*n*u+t*(n.derivative*u+n*u.derivative))*ph50 A B (D.gj 0) u n=0:=by
  apply mul_left_cancel₀ (pow_ne_zero 4 tn)
  simp only [liftC,liftF,liftH,pa,pb,pm,pe,derivative_mul,derivative_fourth,derivative_square] at graph
  unfold ph50
  linear_combination graph

theorem row50 (t R V S A B c m e:K[X]) (a b:Fin 7→ K[X]) (i:Fin 7):
    let H:=R*V
    let L:=R*S.derivative+R.derivative*S
    let u:=a i
    let n:=b i
    (projVandermonde a b i ⬝ᵥ tail50 t R V S A B c m e) =
      H*(t*n^4*m*u^2+t*n^2*e*u^4+t*n*u*ph50 A.derivative B.derivative c.derivative u n)+
      ((t*H).derivative*n*u+t*L*u^2)*ph50 A B c u n:=by
  norm_num [tail50,dotProduct,Fin.sum_univ_succ,projVandermonde_apply,Fin.rev,ph50,derivative_mul]
  <;> ring

theorem divis50 (D:KerD45Data) (t R V S A B m e:K[X]) (a b:Fin 7→ K[X]) (i:Fin 7)
    (pa:D.gj 2=t^4*A) (pb:D.gj 1=t^2*B) (pm:Mi D 1=t*m) (pe:Mi D 2=t^3*e)
    (tn:t≠0) (graph:liftC D (a i) (b i*t)=0)
    (da:t∣t.derivative*A) (db:t∣t.derivative*B) (dc:t∣t.derivative*D.gj 0)
    (W xx:K[X]) (sl:xx.derivative=0) (ue:a i=xx*V+t*W) (ne:b i=R+xx*S):
    t^2∣(projVandermonde a b i ⬝ᵥ tail50 t R V S A B (D.gj 0) m e):=by
  let L:=R*S.derivative+R.derivative*S
  let u:=a i
  let n:=b i
  have H:=elim50 t R V S W xx u n sl ue ne
  have d:t∣t.derivative*ph50 A B (D.gj 0) u n:=by
    simp only [ph50,mul_add,←mul_assoc]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left da _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left db _) _))
      (dvd_mul_of_dvd_left dc _)
  obtain ⟨C₀,h₀⟩:=d
  have fk:=raw50 D t A B m e u n pa pb pm pe tn graph
  rw [row50]
  refine ⟨-(R*V*(Mi D 0)*n^6+(L*W*u+R*n*(V.derivative*W+V*W.derivative))*ph50 A B (D.gj 0) u n+
    R*n*V*W*C₀),?_⟩
  dsimp only [L,u,n] at *
  linear_combination R*V*fk-(ph50 A B (D.gj 0) (a i) (b i))*H-t*R*(b i)*V*W*h₀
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

variable {D:KerD45Data}

attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
def Jet50 (D:KerD45Data) (t:K[X]):Prop:=
  ∃A B m n H L:K[X],D.gj 2=t^4*A∧D.gj 1=t^2*B∧Family47.Mi D 1=t*m∧Family47.Mi D 2=t^3*n ∧
  IsCoprime t H∧t^2∣(t*H*A).derivative∧t^2∣(t*H*B).derivative∧t^2∣(t*H*D.gj 0).derivative ∧
  t∣H*m+L*D.gj 0∧t∣H*n+L*B∧t∣L*A

namespace Family47
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

noncomputable section
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)

theorem jet50 (x:Pin f w g P Az) (hq:q=1∨q=2) (rt:IsCoprime (p.r u.z) v.t):
    Jet50 (x.d u.z u.hz.mem).D v.t:=by
  let d:=x.d u.z u.hz.mem
  obtain ⟨⟨E,pe⟩,⟨M,pm⟩,A,B,pa,pb,da,db,dc⟩:=u.tcharges47 x hq rt
  rw [x.m2 _ u.hz.mem] at pe
  rw [x.m1 _ u.hz.mem] at pm
  rw [x.c _ u.hz.mem] at dc
  have l:7≤ u.V.card:=le_trans (by decide) u.size
  let e:Fin 7 ↪ ↥u.V:=(Fin.castLEEmb l).trans (Fintype.equivFinOfCardEq (Fintype.card_coe u.V)).symm.toEmbedding
  let z:=fun l:Fin 7=>(e l).val
  let m:=fun l:Fin 7=>u.numer (z l)
  let n:=fun l:Fin 7=>p.r (z l)
  have cop (i l:Fin 7) (h:i≠l):IsCoprime (v.t^2) (m l*n i-m i*n l):=by
    exact (u.ncomp hq rt (fun w=>h (e.injective (Subtype.ext w.symm)))).pow_left
  have ok (i:Fin 7):=T47.divis50 d.D v.t (p.r u.z) v.V p.r₁ A B M E m n i
    ((x.a u.z u.hz.mem).symm.trans pa) ((x.b u.z u.hz.mem).symm.trans pb) pm pe v.tn
    ((x.cform p u.z u.hz.mem _ _).symm.trans (u.imagecon x (e i).property)) da db dc
    (p.r u.z*w.P (z i)) (C (u.z^q)+C ((z i)^q)) (by simp only [map_add,derivative_C,zero_add]) (by unfold m numer Reduced.u LinearJet.x;ring)
    (by unfold n Pencil.r LinearJet.x;linear_combination -C (u.z^q)*p.r₁*CharTwo.two_eq_zero (R:=K[X]))
  have sols:=T47.solve m n _ _ cop ok
  have one (R:K[X]) (h:v.t^2∣v.t*R):v.t∣R:=
    (mul_dvd_mul_iff_left v.tn).mp (by rwa [←pow_two])
  exact ⟨A,B,M,E,_,_,(x.a u.z u.hz.mem).symm.trans pa,(x.b u.z u.hz.mem).symm.trans pb,
    pm,pe,rt.symm.mul_right v.cop,sols 5,sols 3,sols 1,one _ (sols 2),one _ (sols 4),one _ (sols 6)⟩

end LinearJet.Pencil.Reduced.Equiv
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
