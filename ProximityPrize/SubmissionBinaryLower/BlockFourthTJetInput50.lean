import ProximityPrize.SubmissionBinaryLower.PackOfFourthTVal47
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
open ucb ucZ ucK ubw
open ucD
namespace Wz
variable {S:Finset K} {q:ℕ} {Kc Kl:I->K} {g:Model Kc Kl q} {P:K->K[X]} {Az:K->Finset I}
variable {f:Wz S q} {w:f.ARE} {j:f.vP} {p:j.AAA} {v:p.Reduced}
noncomputable section
namespace T47
open Matrix
def GZK (t R V S A B c m n:K[X]):Fin 7->K[X]:=
 let H:=R*V
 let L:=R*S.derivative+R.derivative*S
 ![0,(t*H*c).derivative,t*(H*m+L*c),(t*H*B).derivative,
   t*(H*n+L*B),(t*H*A).derivative,t*(L*A)]
theorem Ik4 (t R V S W xx u n:K[X])
  (sl:xx.derivative=0) (ue:u=xx*V+t*W) (ne:n=R+xx*S):
  let H:=R*V
  let L:=R*S.derivative+R.derivative*S
  H*(t.derivative*n*u+t*(n.derivative*u+n*u.derivative))=
   (t*H).derivative*n*u+t*L*u^2+
   t^2*(L*W*u+R*n*(V.derivative*W+V*W.derivative))+
   t*t.derivative*(R*n*V*W):=by
 dsimp only
 have en:R*n.derivative+R.derivative*n=(R*S.derivative+R.derivative*S)*xx:=by
  rw[ne,derivative_add,derivative_mul,sl]
  linear_combination R*R.derivative*CharTwo.two_eq_zero (R:=K[X])
 have eu:V*u.derivative+V.derivative*u=t*(V.derivative*W+V*W.derivative)+V*t.derivative*W:=by
  rw[ue,derivative_add,derivative_mul,sl,derivative_mul]
  linear_combination V*V.derivative*xx*CharTwo.two_eq_zero (R:=K[X])
 have dn:xx*V=u+t*W:=by rw[ue,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 rw[derivative_mul,derivative_mul]
 linear_combination t*V*u*en+t*R*n*eu+t*u*(R*S.derivative+R.derivative*S)*dn-
  t*n*u*(R.derivative*V+R*V.derivative)*CharTwo.two_eq_zero (R:=K[X])
def Bnp (A B c u n:K[X]):=A*u^4+B*u^2*n^2+c*n^4
theorem PeD (D:Mt) (t A B m e u n:K[X])
  (pa:D.gj 2=t^4*A) (pb:D.gj 1=t^2*B) (pm:Mi D 1=t*m) (pe:Mi D 2=t^3*e)
  (tn:t≠0) (graph:AV2 D u (n*t)=0):
  Mi D 0*t^2*n^6+t*n^4*m*u^2+t*n^2*e*u^4+
  t*n*u*(Bnp A.derivative B.derivative (D.gj 0).derivative u n)+
   (t.derivative*n*u+t*(n.derivative*u+n*u.derivative))*Bnp A B (D.gj 0) u n=0:=by
 apply mul_left_cancel₀ (pow_ne_zero 4 tn)
 simp only[AV2,liftF,ATn,pa,pb,pm,pe,derivative_mul,ufG,uc9] at graph
 unfold Bnp
 linear_combination graph
theorem CHY (t R V S A B c m e:K[X]) (a b:Fin 7->K[X]) (i:Fin 7):
  let H:=R*V
  let L:=R*S.derivative+R.derivative*S
  let u:=a i
  let n:=b i
  (projVandermonde a b i ⬝ᵥ GZK t R V S A B c m e)=
   H*(t*n^4*m*u^2+t*n^2*e*u^4+t*n*u*Bnp A.derivative B.derivative c.derivative u n)+
   ((t*H).derivative*n*u+t*L*u^2)*Bnp A B c u n:=by
 norm_num[GZK,dotProduct,Fin.sum_univ_succ,projVandermonde_apply,Fin.rev,Bnp,derivative_mul]
 <;>ring
theorem Mw2 (D:Mt) (t R V S A B m e:K[X]) (a b:Fin 7->K[X]) (i:Fin 7)
  (pa:D.gj 2=t^4*A) (pb:D.gj 1=t^2*B) (pm:Mi D 1=t*m) (pe:Mi D 2=t^3*e)
  (tn:t≠0) (graph:AV2 D (a i) (b i*t)=0)
  (da:t∣t.derivative*A) (db:t∣t.derivative*B) (dc:t∣t.derivative*D.gj 0)
  (W xx:K[X]) (sl:xx.derivative=0) (ue:a i=xx*V+t*W) (ne:b i=R+xx*S):
  t^2∣(projVandermonde a b i ⬝ᵥ GZK t R V S A B (D.gj 0) m e):=by
 let L:=R*S.derivative+R.derivative*S
 let u:=a i
 let n:=b i
 have H:=Ik4 t R V S W xx u n sl ue ne
 have d:t∣t.derivative*Bnp A B (D.gj 0) u n:=by
  simp only[Bnp,mul_add,<-mul_assoc]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left da _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left db _) _))
   (dvd_mul_of_dvd_left dc _)
 obtain ⟨XP,h₀⟩:=d
 have fk:=PeD D t A B m e u n pa pb pm pe tn graph
 rw[CHY]
 refine ⟨-(R*V*(Mi D 0)*n^6+(L*W*u+R*n*(V.derivative*W+V*W.derivative))*Bnp A B (D.gj 0) u n+
  R*n*V*W*XP),?_⟩
 dsimp only[L,u,n] at*
 linear_combination R*V*fk-(Bnp A B (D.gj 0) (a i) (b i))*H-t*R*(b i)*V*W*h₀
end T47
end
end Wz
section
def Brs (D:Mt) (t:K[X]):Prop:=
 ∃A B m n H L:K[X],D.gj 2=t^4*A/\D.gj 1=t^2*B/\Wz.Mi D 1=t*m/\Wz.Mi D 2=t^3*n/\
 IsCoprime t H/\t^2∣(t*H*A).derivative/\t^2∣(t*H*B).derivative/\t^2∣(t*H*D.gj 0).derivative/\
 t∣H*m+L*D.gj 0/\t∣H*n+L*B/\t∣L*A
namespace Wz
variable {S:Finset K} {q:ℕ} {Kc Kl:I->K} {g:Model Kc Kl q} {P:K->K[X]} {Az:K->Finset I}
variable {f:Wz S q} {w:f.ARE} {j:f.vP} {p:j.AAA} {v:p.Reduced}
noncomputable section
namespace vP.AAA.Reduced.Equiv
variable (u:v.Equiv w)
theorem Dbs (x:Pin f w g P Az) (hq:q=1\/q=2) (rt:IsCoprime (p.r u.z) v.t):
  Brs (x.d u.z u.hz.mem).D v.t:=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨⟨E,pe⟩,⟨M,pm⟩,A,B,pa,pb,da,db,dc⟩:=u.IEB x hq rt
 rw[x.m2 _ u.hz.mem] at pe
 rw[x.m1 _ u.hz.mem] at pm
 rw[x.c _ u.hz.mem] at dc
 have l:7<=u.V.card:=le_trans (by decide) u.size
 let e:Fin 7 ↪ ↥u.V:=(Fin.castLEEmb l).trans (Fintype.equivFinOfCardEq (Fintype.card_coe u.V)).symm.toEmbedding
 let z:=fun l:Fin 7=>(e l).val
 let m:=fun l:Fin 7=>u.ASr (z l)
 let n:=fun l:Fin 7=>p.r (z l)
 have WU (i l:Fin 7) (h:i≠l):IsCoprime (v.t^2) (m l*n i-m i*n l):=by
  exact (u.IvT hq rt (fun w=>h (e.injective (Subtype.ext w.symm)))).pow_left
 have ok (i:Fin 7):=T47.Mw2 d.D v.t (p.r u.z) v.V p.AIo A B M E m n i
  ((x.a u.z u.hz.mem).symm.trans pa) ((x.b u.z u.hz.mem).symm.trans pb) pm pe v.tn
  ((x.CRr p u.z u.hz.mem _ _).symm.trans (u.D0U x (e i).property)) da db dc
  (p.r u.z*w.P (z i)) (C (u.z^q)+C ((z i)^q)) (by simp only[map_add,derivative_C,zero_add]) (by unfold m ASr Reduced.u vP.x;ring)
  (by unfold n AAA.r vP.x;linear_combination -C (u.z^q)*p.AIo*CharTwo.two_eq_zero (R:=K[X]))
 have BV8:=T47.solve m n _ _ WU ok
 have one (R:K[X]) (h:v.t^2∣v.t*R):v.t∣R:=
  (mul_dvd_mul_iff_left v.tn).mp (by rwa [<-pow_two])
 exact ⟨A,B,M,E,_,_,(x.a u.z u.hz.mem).symm.trans pa,(x.b u.z u.hz.mem).symm.trans pb,
  pm,pe,rt.symm.mul_right v.WU,BV8 5,BV8 3,BV8 1,one _ (BV8 2),one _ (BV8 4),one _ (BV8 6)⟩
