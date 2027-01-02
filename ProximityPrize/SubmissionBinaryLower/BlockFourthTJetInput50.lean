import ProximityPrize.SubmissionBinaryLower.PackOfFourthTVal47
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
open ucb ucZ ucK ubw
open Ew
namespace ubr
variable {S:Finset K}{q:ℕ}{u₀ u₁:I->K}{g:Model u₀ u₁ q}{P:K->K[X]}{Az:K->Finset I}
variable {f:ubr S q}{w:f.abH}{j:f.HE}{p:j.Iu}{v:p.NO}
noncomputable section
namespace T47
open Matrix
def cVU(t R V S A B c m n:K[X]):Fin 7->K[X]:=
 let H:=R*V
 let L:=R*S.derivative+R.derivative*S
 ![0,(t*H*c).derivative,t*(H*m+L*c),(t*H*B).derivative,
  t*(H*n+L*B),(t*H*A).derivative,t*(L*A)]
lemma eBx(t R V S W a u n:K[X])
  (b:a.derivative=0)(c:u=a*V+t*W)(g:n=R+a*S):
  let H:=R*V
  let L:=R*S.derivative+R.derivative*S
  H*(t.derivative*n*u+t*(n.derivative*u+n*u.derivative))=
   (t*H).derivative*n*u+t*L*u^2+
   t^2*(L*W*u+R*n*(V.derivative*W+V*W.derivative))+
   t*t.derivative*(R*n*V*W):=by
 dsimp only
 have e:R*n.derivative+R.derivative*n=(R*S.derivative+R.derivative*S)*a:=by
  rw[g,derivative_add,derivative_mul,b]
  linear_combination R*R.derivative*CharTwo.two_eq_zero (R:=K[X])
 have f:V*u.derivative+V.derivative*u=t*(V.derivative*W+V*W.derivative)+V*t.derivative*W:=by
  rw[c,derivative_add,derivative_mul,b,derivative_mul]
  linear_combination V*V.derivative*a*CharTwo.two_eq_zero (R:=K[X])
 have d:a*V=u+t*W:=by rw[c,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 rw[derivative_mul,derivative_mul]
 linear_combination t*V*u*e+t*R*n*f+t*u*(R*S.derivative+R.derivative*S)*d-
  t*n*u*(R.derivative*V+R*V.derivative)*CharTwo.two_eq_zero (R:=K[X])
def aDy(A B c u n:K[X]):=A*u^4+B*u^2*n^2+c*n^4
lemma jT6(D:kA)(t A B m e u n:K[X])
  (b:D.gj 2=t^4*A)(c:D.gj 1=t^2*B)(f:Mi D 1=t*m)(d:Mi D 2=t^3*e)
  (g:t≠0)(a:alz D u (n*t)=0):
  Mi D 0*t^2*n^6+t*n^4*m*u^2+t*n^2*e*u^4+
  t*n*u*(aDy A.derivative B.derivative (D.gj 0).derivative u n)+
   (t.derivative*n*u+t*(n.derivative*u+n*u.derivative))*aDy A B (D.gj 0) u n=0:=by
 apply mul_left_cancel₀ (pow_ne_zero 4 g)
 simp only[alz,liftF,acq,b,c,f,d,derivative_mul,ufG,RA] at a
 unfold aDy
 linear_combination a
lemma bja(t R V S A B c m e:K[X])(a b:Fin 7->K[X])(i:Fin 7):
  let H:=R*V
  let L:=R*S.derivative+R.derivative*S
  let u:=a i
  let n:=b i
  (projVandermonde a b i ⬝ᵥ cVU t R V S A B c m e)=
   H*(t*n^4*m*u^2+t*n^2*e*u^4+t*n*u*aDy A.derivative B.derivative c.derivative u n)+
   ((t*H).derivative*n*u+t*L*u^2)*aDy A B c u n:=by
 norm_num[cVU,dotProduct,Fin.sum_univ_succ,projVandermonde_apply,Fin.rev,aDy,derivative_mul]
<;>ring
lemma hIP(D:kA)(t R V S A B m e:K[X])(a b:Fin 7->K[X])(i:Fin 7)
  (l:D.gj 2=t^4*A)(o:D.gj 1=t^2*B)(q:Mi D 1=t*m)(p:Mi D 2=t^3*e)
  (s:t≠0)(c:alz D (a i) (b i*t)=0)
  (g:t∣t.derivative*A)(db:t∣t.derivative*B)(h:t∣t.derivative*D.gj 0)
  (W f:K[X])(r:f.derivative=0)(v:a i=f*V+t*W)(k:b i=R+f*S):
  t^2∣(projVandermonde a b i ⬝ᵥ cVU t R V S A B (D.gj 0) m e):=by
 let L:=R*S.derivative+R.derivative*S
 let u:=a i
 let n:=b i
 have H:=eBx t R V S W f u n r v k
 have d:t∣t.derivative*aDy A B (D.gj 0) u n:=by
  simp only[aDy,mul_add,<-mul_assoc]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left g _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left db _) _))
   (dvd_mul_of_dvd_left h _)
 obtain⟨C₀,h₀⟩:=d
 have j:=jT6 D t A B m e u n l o q p s c
 rw[bja]
 refine⟨-(R*V*(Mi D 0)*n^6+(L*W*u+R*n*(V.derivative*W+V*W.derivative))*aDy A B (D.gj 0) u n+
  R*n*V*W*C₀),?_⟩
 dsimp only[L,u,n] at *
 linear_combination R*V*j-(aDy A B (D.gj 0) (a i) (b i))*H-t*R*(b i)*V*W*h₀
end T47
end
end ubr
section
def aDZ(D:kA)(t:K[X]):Prop:=
 ∃A B m n H L:K[X],D.gj 2=t^4*A/\D.gj 1=t^2*B/\ubr.Mi D 1=t*m/\ubr.Mi D 2=t^3*n /\
 IsCoprime t H/\t^2∣(t*H*A).derivative/\t^2∣(t*H*B).derivative/\t^2∣(t*H*D.gj 0).derivative /\
 t∣H*m+L*D.gj 0/\t∣H*n+L*B/\t∣L*A
namespace ubr
variable {S:Finset K}{q:ℕ}{u₀ u₁:I->K}{g:Model u₀ u₁ q}{P:K->K[X]}{Az:K->Finset I}
variable {f:ubr S q}{w:f.abH}{j:f.HE}{p:j.Iu}{v:p.NO}
noncomputable section
namespace HE.Iu.NO.Equiv
variable (u:v.Equiv w)
lemma biY(x:Pin f w g P Az)(s:q=1\/q=2)(o:IsCoprime (p.r u.z) v.t):
  aDZ (x.d u.z u.hz.mem).D v.t:=by
 let d:=x.d u.z u.hz.mem
 obtain⟨⟨E,pe⟩,⟨M,pm⟩,A,B,pa,pb,da,db,dc⟩:=u.eik x s o
 rw[x.m2 _ u.hz.mem] at pe
 rw[x.m1 _ u.hz.mem] at pm
 rw[x.c _ u.hz.mem] at dc
 have l:7<=u.V.card:=le_trans (by decide) u.size
 let e:Fin 7 ↪ ↥u.V:=(Fin.castLEEmb l).trans (Fintype.equivFinOfCardEq (Fintype.card_coe u.V)).symm.toEmbedding
 let z:=fun l:Fin 7=>(e l).val
 let m:=fun l:Fin 7=>u.ac3 (z l)
 let n:=fun l:Fin 7=>p.r (z l)
 have XA (i l:Fin 7)(h:i≠l):IsCoprime (v.t^2) (m l*n i-m i*n l):=by
  exact(u.eLx s o (fun w=>h (e.injective (Subtype.ext w.symm)))).pow_left
 have y (i:Fin 7):=T47.hIP d.D v.t (p.r u.z) v.V p.r₁ A B M E m n i
  ((x.a u.z u.hz.mem).symm.trans pa) ((x.b u.z u.hz.mem).symm.trans pb) pm pe v.tn
  ((x.aRv p u.z u.hz.mem _ _).symm.trans (u.bsM x (e i).property)) da db dc
  (p.r u.z*w.P (z i)) (C (u.z^q)+C ((z i)^q)) (by simp only[map_add,derivative_C,zero_add]) (by unfold m ac3 NO.u HE.x;ring)
  (by unfold n Iu.r HE.x;linear_combination -C (u.z^q)*p.r₁*CharTwo.two_eq_zero (R:=K[X]))
 have j:=T47.solve m n _ _ XA y
 have k (R:K[X])(h:v.t^2∣v.t*R):v.t∣R:=
  (mul_dvd_mul_iff_left v.tn).mp (by rwa [<-pow_two])
 exact⟨A,B,M,E,_,_,(x.a u.z u.hz.mem).symm.trans pa,(x.b u.z u.hz.mem).symm.trans pb,
  pm,pe,o.symm.mul_right v.XA,j 5,j 3,j 1,k _ (j 2),k _ (j 4),k _ (j 6)⟩
