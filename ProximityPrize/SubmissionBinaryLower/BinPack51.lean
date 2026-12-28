import ProximityPrize.SubmissionBinaryLower.PackOfFourthTVal47
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
section
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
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
  rw[ne,derivative_add,derivative_mul,sl]
  linear_combination R*R.derivative*CharTwo.two_eq_zero (R:=K[X])
 have eu:V*u.derivative+V.derivative*u=t*(V.derivative*W+V*W.derivative)+V*t.derivative*W:=by
  rw[ue,derivative_add,derivative_mul,sl,derivative_mul]
  linear_combination V*V.derivative*xx*CharTwo.two_eq_zero (R:=K[X])
 have dn:xx*V=u+t*W:=by rw[ue,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 rw[derivative_mul,derivative_mul]
 linear_combination t*V*u*en+t*R*n*eu+t*u*(R*S.derivative+R.derivative*S)*dn-
  t*n*u*(R.derivative*V+R*V.derivative)*CharTwo.two_eq_zero (R:=K[X])
def ph50 (A B c u n:K[X]):=A*u^4+B*u^2*n^2+c*n^4
theorem raw50 (D:ubN) (t A B m e u n:K[X])
  (pa:D.gj 2=t^4*A) (pb:D.gj 1=t^2*B) (pm:Mi D 1=t*m) (pe:Mi D 2=t^3*e)
  (tn:t≠0) (graph:liftC D u (n*t)=0):
  Mi D 0*t^2*n^6+t*n^4*m*u^2+t*n^2*e*u^4+
  t*n*u*(ph50 A.derivative B.derivative (D.gj 0).derivative u n)+
   (t.derivative*n*u+t*(n.derivative*u+n*u.derivative))*ph50 A B (D.gj 0) u n=0:=by
 apply mul_left_cancel₀ (pow_ne_zero 4 tn)
 simp only[liftC,liftF,liftH,pa,pb,pm,pe,derivative_mul,ufG,uc9] at graph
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
 norm_num[tail50,dotProduct,Fin.sum_univ_succ,projVandermonde_apply,Fin.rev,ph50,derivative_mul]
 <;> ring
theorem uAtZ (D:ubN) (t R V S A B m e:K[X]) (a b:Fin 7→ K[X]) (i:Fin 7)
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
  simp only[ph50,mul_add,←mul_assoc]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left da _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left db _) _))
   (dvd_mul_of_dvd_left dc _)
 obtain ⟨C₀,h₀⟩:=d
 have fk:=raw50 D t A B m e u n pa pb pm pe tn graph
 rw[row50]
 refine ⟨-(R*V*(Mi D 0)*n^6+(L*W*u+R*n*(V.derivative*W+V*W.derivative))*ph50 A B (D.gj 0) u n+
  R*n*V*W*C₀),?_⟩
 dsimp only[L,u,n] at *
 linear_combination R*V*fk-(ph50 A B (D.gj 0) (a i) (b i))*H-t*R*(b i)*V*W*h₀
end T47
end
end ubr
section
def Jet50 (D:ubN) (t:K[X]):Prop:=
 ∃A B m n H L:K[X],D.gj 2=t^4*A∧D.gj 1=t^2*B∧ubr.Mi D 1=t*m∧ubr.Mi D 2=t^3*n ∧
 IsCoprime t H∧t^2∣(t*H*A).derivative∧t^2∣(t*H*B).derivative∧t^2∣(t*H*D.gj 0).derivative ∧
 t∣H*m+L*D.gj 0∧t∣H*n+L*B∧t∣L*A
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
theorem jet50 (x:Pin f w g P Az) (hq:q=1∨q=2) (rt:IsCoprime (p.r u.z) v.t):
  Jet50 (x.d u.z u.hz.mem).D v.t:=by
 let d:=x.d u.z u.hz.mem
 obtain ⟨⟨E,pe⟩,⟨M,pm⟩,A,B,pa,pb,da,db,dc⟩:=u.uAXl x hq rt
 rw[x.m2 _ u.hz.mem] at pe
 rw[x.m1 _ u.hz.mem] at pm
 rw[x.c _ u.hz.mem] at dc
 have l:7≤ u.V.card:=le_trans (by decide) u.size
 let e:Fin 7 ↪ ↥u.V:=(Fin.castLEEmb l).trans (Fintype.equivFinOfCardEq (Fintype.card_coe u.V)).symm.toEmbedding
 let z:=fun l:Fin 7=>(e l).val
 let m:=fun l:Fin 7=>u.numer (z l)
 let n:=fun l:Fin 7=>p.r (z l)
 have cop (i l:Fin 7) (h:i≠l):IsCoprime (v.t^2) (m l*n i-m i*n l):=by
  exact (u.ncomp hq rt (fun w=>h (e.injective (Subtype.ext w.symm)))).pow_left
 have ok (i:Fin 7):=T47.uAtZ d.D v.t (p.r u.z) v.V p.r₁ A B M E m n i
  ((x.a u.z u.hz.mem).symm.trans pa) ((x.b u.z u.hz.mem).symm.trans pb) pm pe v.tn
  ((x.cform p u.z u.hz.mem _ _).symm.trans (u.imagecon x (e i).property)) da db dc
  (p.r u.z*w.P (z i)) (C (u.z^q)+C ((z i)^q)) (by simp only[map_add,derivative_C,zero_add]) (by unfold m numer Reduced.u LinearJet.x;ring)
  (by unfold n Pencil.r LinearJet.x;linear_combination -C (u.z^q)*p.r₁*CharTwo.two_eq_zero (R:=K[X]))
 have sols:=T47.solve m n _ _ cop ok
 have one (R:K[X]) (h:v.t^2∣v.t*R):v.t∣R:=
  (mul_dvd_mul_iff_left v.tn).mp (by rwa [←pow_two])
 exact ⟨A,B,M,E,_,_,(x.a u.z u.hz.mem).symm.trans pa,(x.b u.z u.hz.mem).symm.trans pb,
  pm,pe,rt.symm.mul_right v.cop,sols 5,sols 3,sols 1,one _ (sols 2),one _ (sols 4),one _ (sols 6)⟩
end LinearJet.Pencil.Reduced.Equiv
end
end ubr
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end
section
section
set_option maxHeartbeats 600000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucD.Jet49
open Polynomial ubi ucn
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
open u3Y
variable [Infinite L]
structure Shift (p q:BiPoly L) (x y:L):Prop where
 pc:p.natDegree≤5
 qc:q.natDegree=4
 rn:resultant p q 5 4≠0
 prim:residue (shiftBi x 0 p)≠0∨residue (shiftBi x 0 q)≠0
 he:∀j,j%2=1→(shiftBi x y q).coeff j=0
 fe:∀j,(shiftBi x y p).coeff (2*j+1)=((shiftBi x y q).coeff (2*j)).derivative
namespace Shift
variable {p q:BiPoly L} {x y:L} (s:Shift p q x y)
def uAC5 (p q:BiPoly L) (x y:L) (n B bon:ℕ):Prop:=
 ∀g:Curve L,g.f=shiftBi x y p→g.h=shiftBi x y q→Curve.Fit54 g n B bon
include s in
theorem choose:
  ∃g:Curve L,g.f=shiftBi x y p∧g.h=shiftBi x y q∧g.a≠0∧g.Prim ∧
   resultant g.f g.h 5 4≠0 ∧
   (resultant g.f g.h 5 4).rootMultiplicity 0=(resultant p q 5 4).rootMultiplicity x:=by
 obtain ⟨g,gf,gh,an⟩:=Curve.from_pair _ _ ((uo8 p x y).le.trans s.pc)
  ((uo8 q x y).trans s.qc) s.he s.fe
 have v:resultant g.f g.h 5 4=taylor x (resultant p q 5 4):=by
  rw[gf,gh,shift_res p q x y s.pc s.qc]
 have z (u:BiPoly L) (n:residue (shiftBi x 0 u)≠0):residue (shiftBi x y u)≠0:=by
  rw[urd] at n ⊢
  intro w
  have d:u.map (evalRingHom x)=0:=(taylorEquiv y).injective (by simpa using w)
  exact n (by rw[d];simp)
 exact ⟨g,gf,gh,an,by rw[Curve.Prim,gf,gh];exact s.prim.imp (z p) (z q),
  by rw[v];exact fun a=>s.rn ((taylorEquiv x).injective (by simpa using a)),
  by rw[v];exact u2b s.rn x⟩
theorem shift_sol (g:Curve L) (gf:g.f=shiftBi x y p) (gh:g.h=shiftBi x y q)
  {B:ℕ} (P:L[X]) (h:q.eval P≠0) (e:p.eval P=q.eval P*P.derivative)
  (b:(q.eval P).rootMultiplicity x≤ B):
  ∃t:g.Sect B,t.P=taylor x P-C y∧t.r=(q.eval P).rootMultiplicity x:=by
 let R:=taylor x P-C y
 have eq:g.h.eval R=taylor x (q.eval P):=by rw[gh];exact unu _ _ _ _
 have un:g.h.eval R≠0:=by
  rw[eq]
  exact fun z=>h ((taylorEquiv x).injective (by simpa using z))
 have sol:g.f.eval R=g.h.eval R*R.derivative:=by
  rw[eq,gf];unfold R
  rw[unu,e,taylor_mul,taylor_derivative,derivative_sub,derivative_C,sub_zero]
 have r:(g.h.eval R).rootMultiplicity 0=(q.eval P).rootMultiplicity x:=by
  rw[eq];exact u2b h x
 exact ⟨⟨R,un,sol,r.le.trans b⟩,rfl,r⟩
theorem uDAM (g:Curve L) (gh:g.h=shiftBi x y q) (r:ℕ):
  upW x r (q.coeff 4) (q.coeff 2)=upW 0 r g.a g.b:=by
 have h (j:ℕ):(g.h.comp (X+C (C y))).coeff j=taylor x (q.coeff j):=by
  rw[gh,shiftBi,comp_assoc,add_comp,C_comp,X_comp,←add_assoc,add_right_comm,
   CharTwo.add_self_eq_zero,zero_add,comp_X,coeff_map]
  simp[taylor_apply,add_comm]
 have h4:=h 4
 have h2:=h 2
 have sq0:(X+C (C y))^2=X^2+(C (C y))^2:=CharTwo.add_sq _ _
 have q4:(X+C (C y))^4=X^4+(C (C y))^4:=add_pow_char_pow _ _ 2 2
 simp only[Curve.h,add_comp,mul_comp,pow_comp,C_comp,X_comp,sq0,q4,
  coeff_add,coeff_C_mul,coeff_X_pow,←C_pow,coeff_C] at h4 h2
 norm_num at h4 h2
 have rot (P:L[X]):(taylor x P).rootMultiplicity 0=P.rootMultiplicity x:=by
  by_cases z:P=0
  ·simp[z]
  exact u2b z x
 have iff0 (P:L[X]):taylor x P=0↔P=0:=
  ⟨fun e=>(taylorEquiv x).injective (by simpa using e),fun e=>by simp[e]⟩
 simp only[upW,h4,h2,iff0,rot]
include s in
theorem base (B:ℕ) {bon:ℕ} (check:uAC5 p q x y 0 B bon):
  ∃d:Deck L,5*d.cost+10000^2*bon≤10000^2*(4*(resultant p q 5 4).rootMultiplicity x+25) ∧
   ∀P:L[X],q.eval P≠0→ p.eval P=q.eval P*P.derivative→
    (q.eval P).rootMultiplicity x≤ B→
    d.reward (taylor x P)=10000*(q.eval P).rootMultiplicity x ∧
    d.count (taylor x P)≤(q.eval P).rootMultiplicity x:=by
 obtain ⟨g,gf,gh,an,hp,rn,h⟩:=s.choose
 obtain ⟨d,v,f⟩:=raw51 g hp B an rn (check g gf gh)
 obtain ⟨a,c,_,_,m⟩:=translate d y
 refine ⟨a,by rwa [c,←h],?_⟩
 intro P qn e b
 obtain ⟨t,r,u⟩:=shift_sol g gf gh P qn e b
 rw[(m _).1,(m _).2,←r,←u]
 exact f t
include s in
theorem make (n B:ℕ) (nn:n≤5)
  (pf:OrdinaryOrder (shiftBi x y p) n) (ph:OrdinaryOrder (shiftBi x y q) n)
  (ex:¬OrdinaryOrder (shiftBi x y p) (n+1)∨¬OrdinaryOrder (shiftBi x y q) (n+1)) {bon:ℕ} (check:uAC5 p q x y n B bon):
  ∃d:Deck L,Rate d n ((resultant p q 5 4).rootMultiplicity x) (bon) ∧
   (3≤ n→ n≤4→ [y]∈d.keys∧d.wt [y]=70500) ∧
   (n=5→ [y]∈d.keys∧d.wt [y]=100000) ∧
   (1≤ n→ n≤2→ [y]∈d.keys∧40500≤d.wt [y]) ∧
   ∀P:L[X],q.eval P≠0→ p.eval P=q.eval P*P.derivative→
    (q.eval P).rootMultiplicity x≤ B→
    d.reward (taylor x P)=10000*(q.eval P).rootMultiplicity x+
     (if P.eval x=y then (if n=5 then 50000 else 40500) else 0) ∧
    d.count (taylor x P)+(if P.eval x=y then 2 else 0)≤
     (q.eval P).rootMultiplicity x+(if n≤2 then 4 else 0):=by
 obtain ⟨g,gf,gh,an,hp,rn,h⟩:=s.choose
 have a:g.Core n:=⟨by rw[gf];exact pf,by rw[gh];exact ph,by rw[gf,gh];exact ex,nn⟩
 obtain ⟨d,v,j,j5,j1,f⟩:=g.mint n B a hp an rn (check g gf gh)
 obtain ⟨a,c,k,w,m⟩:=translate d y
 refine ⟨a,by rw[Rate,c,←h];exact v,fun i l=>⟨k (j i l).1,w.trans (j i l).2⟩,
  fun h5=>⟨k (j5 h5).1,w.trans (j5 h5).2⟩,fun i l=>⟨k (j1 i l).1,by rw[w];exact (j1 i l).2⟩,?_⟩
 intro P qn e b
 obtain ⟨t,r,u⟩:=shift_sol g gf gh P qn e b
 have y0:t.P.eval 0=0↔P.eval x=y:=by
  simp[r,taylor_apply,eval_comp,sub_eq_zero]
 have z:=f t
 rw[if_congr y0 rfl rfl,if_congr y0 rfl rfl] at z
 rw[(m _).1,(m _).2,←r,←u]
 exact z
end Shift
end ProximityPrize.SubmissionBinaryLower.ucD.Jet49
end
end
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucD.Jet49
open Polynomial ubi ucn
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
open u3Y
variable [Infinite L]
namespace Shift
variable {p q:BiPoly L} {x:L} (s:Shift p q x 0)
theorem uB7c (g:Curve L) (gf:g.f=shiftBi x 0 p) (gh:g.h=shiftBi x 0 q) (r:ℕ):
  uoT x r (q.coeff 4) (q.coeff 2) (p.coeff 2)=uoT 0 r g.a g.b g.v:=by
 have shift (h:BiPoly L) (i:ℕ):(shiftBi x 0 h).coeff i=taylor x (h.coeff i):=by
  simp[shiftBi,taylor_apply,add_comm]
 have h4:=shift q 4
 have h2:=shift q 2
 have v2:=shift p 2
 rw[←gh] at h4 h2
 rw[←gf] at v2
 simp only[Curve.h,Curve.f,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] at h4 h2 v2
 norm_num at h4 h2 v2
 have rot (P:L[X]):(taylor x P).rootMultiplicity 0=P.rootMultiplicity x:=by
  by_cases z:P=0
  ·simp[z]
  exact u2b z x
 have iff0 (P:L[X]):taylor x P=0↔P=0:=
  ⟨fun e=>(taylorEquiv x).injective (by simpa using e),fun e=>by simp[e]⟩
 simp only[uoT,h4,h2,v2,ne_eq,iff0,rot]
include s in
theorem uBUu (B:ℕ) (big:25≤(resultant p q 5 4).rootMultiplicity x):
  ∃d:Deck L,d.cost+20000000*uoT x ((resultant p q 5 4).rootMultiplicity x)
   (q.coeff 4) (q.coeff 2) (p.coeff 2)≤10000^2*(resultant p q 5 4).rootMultiplicity x ∧
   ∀P:L[X],q.eval P≠0→ p.eval P=q.eval P*P.derivative→
    (q.eval P).rootMultiplicity x≤ B→
    d.reward (taylor x P)=10000*(q.eval P).rootMultiplicity x ∧
    d.count (taylor x P)≤(q.eval P).rootMultiplicity x:=by
 obtain ⟨g,gf,gh,an,hp,rn,h⟩:=s.choose
 obtain ⟨d,v,f⟩:=rawD53 g hp B an rn (by rwa [h])
 refine ⟨d,by rwa [uB7c g gf gh,←h],?_⟩
 intro P qn e b
 obtain ⟨t,r,u⟩:=shift_sol g gf gh P qn e b
 rw[map_zero,sub_zero] at r
 rw[←r,←u]
 exact f t
end Shift
end ProximityPrize.SubmissionBinaryLower.ucD.Jet49
end
end
set_option maxHeartbeats 2000000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucD.Jet49
open Polynomial ubi ucn
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
structure At (p q:BiPoly L) (k n:ℕ):Prop where
 fp:OrdinaryOrder p n
 fq:OrdinaryOrder q n
 ex:¬OrdinaryOrder p (n+1)∨¬OrdinaryOrder q (n+1)
 shape:n=2*k-1∨n=2*k
 cap:n≤5
theorem at_two {p q:BiPoly L} (a:OrdinaryOrder p 3) (b:OrdinaryOrder q 3)
  (u:¬OrdinaryOrder p 5∨¬OrdinaryOrder q 5):∃n,At p q 2 n:=by
 by_cases z:OrdinaryOrder p 4∧OrdinaryOrder q 4
 ·exact ⟨4,z.1,z.2,u,Or.inr rfl,by decide⟩
 exact ⟨3,a,b,not_and_or.mp z,Or.inl rfl,by decide⟩
theorem at_three {p q:BiPoly L} (a:OrdinaryOrder q 5) (b:¬OrdinaryOrder q 6)
  (u:OrdinaryOrder (corrected p q) 7):At p q 3 5:=by
 refine ⟨?_,a,Or.inr b,Or.inl rfl,by decide⟩
 intro i j ij
 have t:=u (i+1) j (by omega)
 rw[corrected,coeff_add,coeff_C_mul,coeff_add,coeff_X_mul] at t
 cases j with
 | zero=> simpa using t
 | succ j=>rw[coeff_X_mul,a (i+1) j (by omega),add_zero] at t;exact t
def bump (r k:ℕ):=20000000*(r-(45+21*(if k≤1 then 1 else 0)))
theorem rate_cap (d:Deck L) (r k n:ℕ) {e:ℕ} (rate:Rate d n r e) (cap:45+21*(if k≤1 then 1 else 0)≤ r+e)
  (low:k≤3) (shape:n=2*k-1∨n=2*k) (t:n≤5):
  d.cost+bump (r+e) k+3050000000*(if k=0 then 1 else 0)+1420000000*(if k=1 then 1 else 0)≤
   10000^2*r+3870250000+3229750000*(if 3≤ k then 1 else 0):=by
 have a:(n=0)↔k=0:=by omega
 have b:(n=1∨n=2)↔k=1:=by omega
 have v:n=5↔3≤ k:=by omega
 have l:n≤2↔k≤1:=by omega
 simp only[Rate,a,b,v,l] at rate
 unfold bump
 set i:=if k=0 then 1 else 0
 set j:=if k=1 then 1 else 0
 set w:=if 3≤ k then 1 else 0
 set z:=if k≤1 then 1 else 0
 omega
theorem earn_cap (r d c k n:ℕ) (low:k≤3) (shape:n=2*k-1∨n=2*k) (t:n≤5)
  (v:Prop) [Decidable v] (ft:k=3→ v)
  (e:d=10000*r+(if v then (if n=5 then 50000 else 40500) else 0))
  (a:c+(if v then 2 else 0)≤ r+(if n≤2 then 4 else 0)):
  10000*r+40500*(if v then 1 else 0)+9500*(if 3≤ k then 1 else 0)≤ d ∧
  c+2*(if v then 1 else 0)≤ r+4*((if k=0 then 1 else 0)+(if k=1 then 1 else 0)):=by
 by_cases z:v
 ·simp only[z,ite_true] at *
  split_ifs at *<;> omega
 have h:k≠3:=mt ft z
 simp only[z,ite_false] at *
 split_ifs at *<;> omega
theorem Shift.strong [Infinite L] {p q:BiPoly L} {x y:L} (s:Shift p q x y) (B k n:ℕ)
  (a:At (shiftBi x y p) (shiftBi x y q) k n) (low:k≤3)
  {bon:ℕ} (cap:45+21*(if k≤1 then 1 else 0)≤(resultant p q 5 4).rootMultiplicity x+bon)
  (force:k=3→∀P:L[X],p.eval P=q.eval P*P.derivative→ P.eval x=y) (check:Shift.uAC5 p q x y n B bon):
  ∃d:Deck L,d.cost+bump ((resultant p q 5 4).rootMultiplicity x+bon) k+
   3050000000*(if k=0 then 1 else 0)+1420000000*(if k=1 then 1 else 0)≤
   10000^2*(resultant p q 5 4).rootMultiplicity x+3870250000+3229750000*(if 3≤ k then 1 else 0) ∧
   (k=2→ [y]∈d.keys∧d.wt [y]=70500) ∧
   (k=3→ [y]∈d.keys∧d.wt [y]=100000) ∧
   (k=1→ [y]∈d.keys∧40500≤d.wt [y]) ∧
   ∀P:L[X],q.eval P≠0→ p.eval P=q.eval P*P.derivative→
    (q.eval P).rootMultiplicity x≤ B→
    10000*(q.eval P).rootMultiplicity x+40500*(if P.eval x=y then 1 else 0)+
     9500*(if 3≤ k then 1 else 0)≤ d.reward (taylor x P) ∧
    d.count (taylor x P)+2*(if P.eval x=y then 1 else 0)≤
     (q.eval P).rootMultiplicity x+4*((if k=0 then 1 else 0)+(if k=1 then 1 else 0)):=by
 obtain ⟨d,r,j,j5,j1,h⟩:=s.make n B a.cap a.fp a.fq a.ex check
 have sh:=a.shape
 have ac:=a.cap
 refine ⟨d,rate_cap d _ k n r cap low sh ac,fun v=>j (by omega) (by omega),
  fun v=>j5 (by omega),fun v=>j1 (by omega) (by omega),?_⟩
 intro P qn e b
 obtain ⟨z,u⟩:=h P qn e b
 exact earn_cap _ _ _ k n low sh a.cap _ (fun h=>force h P e) z u
end ProximityPrize.SubmissionBinaryLower.ucD.Jet49
end
end
section
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
namespace LinearJet.Pencil.Reduced
namespace uez
variable (v:p.Reduced)
section
def gap (z y:K):=LinearJet.x q z+LinearJet.x q y
def mix (z y:K):=j.A*(gap (q:=q) z y)^2*v.V^4+
  f.H*p.g*v.t^2*v.V^2*p.r z^2*p.r y^2
theorem gapn (hq:q=1∨q=2) {y z:K} (ne:y≠z):gap (q:=q) y z≠0:=by
 intro e
 have t:=congrArg (fun p:K[X]=>p^2) e
 unfold gap at t
 change (LinearJet.x q y+LinearJet.x q z)^2=0^2 at t
 rw[add_pow_char _ _ 2,zero_pow (by decide:2≠0)] at t
 apply (uoh hq ne).ne_zero
 rw[sub_eq_add_neg,CharTwo.neg_eq]
 exact t
theorem gapd (z y:K):(gap (q:=q) z y).natDegree=0:=
 Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (by simp[LinearJet.x]))
theorem mixlow (hq:q=1∨q=2) {z y:K} (ne:z≠y)
  {d m:ℕ} (a:(p.r z).natDegree=d) (b:(p.r y).natDegree=d)
  (l:(j.Pz z).natDegree≤ m) (r:(j.Pz y).natDegree≤ m):
  (mix v z y).natDegree≤4*d+4*v.t.natDegree+m:=by
 have eq:gap (q:=q) z y^2*mix v z y=
   p.r y^4*v.t^4*j.Pz z+p.r z^4*v.t^4*j.Pz y:=by
  have e:=v.pol z y
  rw[add_assoc] at e
  have u:=(eq_neg_of_add_eq_zero_right e).trans (CharTwo.neg_eq _)
  rw[←u]
  unfold mix LinearJet.Pencil.Reduced.u gap
  ring
 by_cases n:mix v z y=0
 ·rw[n,natDegree_zero];omega
 apply (natDegree_le_of_dvd (dvd_mul_left _ (gap (q:=q) z y^2)) (mul_ne_zero
  (pow_ne_zero 2 (gapn hq ne)) n)).trans
 rw[eq]
 have c (w k:K) (s:(p.r w).natDegree=d) (h:(j.Pz k).natDegree≤ m):
   (p.r w^4*v.t^4*j.Pz k).natDegree≤4*d+4*v.t.natDegree+m:=
  natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (by simp[s,natDegree_pow])) h)
 exact (natDegree_add_le _ _).trans (max_le (c y z b l) (c z y a r))
theorem cancel (z y w:K):
  mix v z y*p.r w^2+mix v z w*p.r y^2=j.A*v.V^4*gap (q:=q) y w^2*p.r z^2:=by
 have eq:gap (q:=q) z y*p.r w+gap (q:=q) z w*p.r y=gap (q:=q) y w*p.r z:=by
  unfold gap LinearJet.Pencil.r
  linear_combination (LinearJet.x q z*p.r₀+LinearJet.x q y*LinearJet.x q w*p.r₁)*
   CharTwo.two_eq_zero (R:=K[X])
 have e:=congrArg (fun q:K[X]=>q^2) eq
 change (_+_)^2=(_*_)^2 at e
 rw[add_pow_char _ _ 2] at e
 unfold mix
 linear_combination j.A*v.V^4*e+
  f.H*p.g*v.t^2*v.V^2*p.r z^2*p.r y^2*p.r w^2*CharTwo.two_eq_zero (R:=K[X])
end
section
theorem triple (hq:q=1∨q=2) {z y x:K}
  (zn:p.Good z) (yn:p.Good y)
  (zy:z≠y) (zx:z≠x) (yx:y≠x) {d m:ℕ}
  (a:(p.r z).natDegree=d) (b:(p.r y).natDegree=d) (c:(p.r x).natDegree=d)
  (l:(j.Pz z).natDegree≤ m) (r:(j.Pz y).natDegree≤ m) (s:(j.Pz x).natDegree≤ m)
  (vn:v.V≠0):
  j.A.natDegree+4*v.V.natDegree≤4*d+4*v.t.natDegree+m ∧
  f.H.natDegree+p.g.natDegree+2*v.V.natDegree≤2*v.t.natDegree+m:=by
 have E:=mixlow v hq zy a b l r
 have F:=mixlow v hq zx a c l s
 have v4n:=pow_ne_zero 4 vn
 have un:=mul_ne_zero j.an v4n
 have R:=(natDegree_add_le _ _).trans (max_le_max
  (natDegree_mul_le.trans (Nat.add_le_add E (le_refl (p.r x^2).natDegree)))
  (natDegree_mul_le.trans (Nat.add_le_add F (le_refl (p.r y^2).natDegree))))
 rw[cancel,natDegree_mul (mul_ne_zero un (pow_ne_zero 2 (gapn hq yx))) (pow_ne_zero 2 zn.rn),
  natDegree_mul un (pow_ne_zero 2 (gapn hq yx)),natDegree_mul j.an v4n] at R
 simp only[natDegree_pow,gapd,a,b,c] at R
 have base:j.A.natDegree+4*v.V.natDegree≤4*d+4*v.t.natDegree+m:=by omega
 have K₁:=natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le
  (p:=j.A) (q:=gap (q:=q) z y^2)) (le_refl (v.V^4).natDegree))
 have L:=(natDegree_sub_le _ _).trans (max_le_max E K₁)
 unfold mix at L
 rw[add_sub_cancel_left] at L
 have n₀:=mul_ne_zero f.hn p.gn
 have n₁:=mul_ne_zero n₀ (pow_ne_zero 2 v.tn)
 have n₂:=mul_ne_zero n₁ (pow_ne_zero 2 vn)
 have n₃:=mul_ne_zero n₂ (pow_ne_zero 2 zn.rn)
 rw[natDegree_mul n₃ (pow_ne_zero 2 yn.rn),natDegree_mul n₂ (pow_ne_zero 2 zn.rn),
  natDegree_mul n₁ (pow_ne_zero 2 vn),natDegree_mul n₀ (pow_ne_zero 2 v.tn),
  natDegree_mul f.hn p.gn] at L
 simp only[natDegree_pow,gapd,a,b] at L
 exact ⟨base,by omega⟩
def excess (v:p.Reduced) (z:K):=v.V.natDegree-((p.r z).natDegree+v.t.natDegree+wY)
def safe (v:p.Reduced) (g:Model u₀ u₁ q) (z:K):Prop:=
 (f.a z).natDegree+4*excess v z≤ g.WF-5242874 ∧
 (f.H*f.b z).natDegree+2*excess v z≤ g.WF-5242874+2*wY
end
section
theorem safe_from (X₀:Pin f w g P Az) (hq:q=1∨q=2) (u:p.FlatFamily) {z y x:K}
  (zn:z∈u.U) (yn:y∈u.U) (xn:x∈u.U)
  (zy:z≠y) (zx:z≠x) (yx:y≠x)
  (hy:(j.h z).natDegree≤(j.h y).natDegree)
  (hx:(j.h z).natDegree≤(j.h x).natDegree):safe v g z:=by
 let k:=g.WF-5242874
 let m:=k+4*wY-(j.h z).natDegree
 have axis (w:K) (h:w∈u.U):(f.a w).natDegree≤ k ∧
   (f.H*f.b w).natDegree≤ k+2*wY∧(f.c w).natDegree≤ k+4*wY:=by
  have mem:=(u.good w h).mem
  have d:=degABC (X₀.d w mem).D
  rw[←X₀.a,←X₀.b,←X₀.c,cost,(X₀.d w mem).weight] at d
  have c:g.WF+1-5*wY=k:=by
   change g.WF.succ-(5242874:ℕ).succ=g.WF-5242874
   exact Nat.succ_sub_succ _ _
  rwa [c] at d
 have low (w:K) (h:w∈u.U) (hh:(j.h z).natDegree≤(j.h w).natDegree):(j.Pz w).natDegree≤ m:=by
  have t:=(axis w h).2.2
  have mem:=(u.good w h).mem
  by_cases zero:j.Pz w=0
  ·simp[zero]
  rw[show f.c w=j.h w*j.Pz w from j.ec w mem,natDegree_mul (j.hn w mem) zero] at t
  unfold m
  omega
 have a:=axis z zn
 unfold safe
 by_cases e:excess v z=0
 ·rw[e];exact ⟨by simpa [k] using a.1,by simpa [k] using a.2.1⟩
 have vn:v.V≠0:=by intro t;simp[excess,t] at e
 have zg:=u.good z zn
 obtain ⟨E,F⟩:=triple v hq zg (u.good y yn) zy zx yx rfl (u.same y yn z zn)
  (u.same x xn z zn) (low z zn le_rfl) (low y yn hy) (low x xn hx) vn
 have h:=j.hn _ zg.mem
 have ad:(f.a z).natDegree=(j.h z).natDegree+j.A.natDegree:=by rw[j.ea _ zg.mem,natDegree_mul h j.an]
 have bd:(f.H*f.b z).natDegree=f.H.natDegree+((j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree):=by
  rw[p.br _ zg.mem,natDegree_mul f.hn
   (mul_ne_zero (mul_ne_zero h p.gn) (pow_ne_zero _ zg.rn)),
   natDegree_mul (mul_ne_zero h p.gn) (pow_ne_zero _ zg.rn),
   natDegree_mul h p.gn,natDegree_pow]
 unfold m at E F
 unfold k at E F a
 unfold excess at e ⊢
 omega
theorem roof (X₀:Pin f w g P Az) (hq:q=1∨q=2) (u:p.FlatFamily):
  ∃U⊆u.U,u.U.card≤ U.card+2∧∀z∈U,safe v g z:=by
 let L:=u.U.filter (fun z=>¬safe v g z)
 have k:L.card≤2:=by
  by_contra! h
  obtain ⟨z,hz,m⟩:=Finset.exists_min_image L (fun x=>(j.h x).natDegree)
   (Finset.card_pos.mp (by omega))
  have l:=Finset.card_erase_add_one hz
  obtain ⟨y,hy⟩:=Finset.card_pos.mp (by omega:0<(L.erase z).card)
  have r:=Finset.card_erase_add_one hy
  obtain ⟨x,hx⟩:=Finset.card_pos.mp (by omega:0<((L.erase z).erase y).card)
  obtain ⟨yx,hx⟩:=Finset.mem_erase.mp hx
  obtain ⟨zx,cx⟩:=Finset.mem_erase.mp hx
  obtain ⟨zy,cy⟩:=Finset.mem_erase.mp hy
  obtain ⟨cz,n⟩:=Finset.mem_filter.mp hz
  exact n (safe_from v X₀ hq u cz (Finset.mem_filter.mp cy).1 (Finset.mem_filter.mp cx).1
   zy.symm zx.symm yx.symm (m y cy) (m x cx))
 refine ⟨u.U.filter (safe v g),Finset.filter_subset _ _,?_,fun _ h=>(Finset.mem_filter.mp h).2⟩
 have:=Finset.card_filter_add_card_filter_not (s:=u.U) (safe v g)
 unfold L at k
 omega
end
end uez
end LinearJet.Pencil.Reduced
namespace unc
theorem swap (L:Finset K) (l:L.Nonempty) (M:ℕ)
  (ok:K→ K→ Prop) [∀z y,Decidable (ok z y)]
  (v:∀y∈L,∃V⊆L,L.card≤ V.card+M∧∀z∈V,ok z y):
  ∃z∈L,∃V⊆L,L.card≤ V.card+M∧∀y∈V,ok z y:=by
 let c:=fun z=> (L.filter (fun y=>ok z y)).card
 let d:=fun y=> (L.filter (fun z=>ok z y)).card
 have eq:(∑z∈L,c z)=∑y∈L,d y:=by
  unfold c d
  simp only[Finset.card_eq_sum_ones,Finset.sum_filter]
  rw[Finset.sum_comm]
 obtain ⟨z,hz,b⟩:=Finset.exists_max_image L c l
 have e:L.card*L.card≤ L.card*(c z+M):=by
  calc
   _ = ∑ _y∈L,L.card:=by simp
   _ ≤ ∑ y∈L,(d y+M):=Finset.sum_le_sum fun y hy=>by
    obtain ⟨V,sub,sz,t⟩:=v y hy
    exact sz.trans (Nat.add_le_add_right
     (Finset.card_le_card (fun x hx=>Finset.mem_filter.mpr ⟨sub hx,t _ hx⟩:V⊆_)) _)
   _ = ∑ a∈L,(c a+M):=by rw[Finset.sum_add_distrib,Finset.sum_add_distrib,eq]
   _ ≤ ∑ _a∈L,(c z+M):=Finset.sum_le_sum fun a ha=>Nat.add_le_add_right (b _ ha) _
   _=_:=by simp
 exact ⟨z,hz,L.filter (fun y=>ok z y),Finset.filter_subset _ _,
  Nat.le_of_mul_le_mul_left e (Finset.card_pos.mpr l),fun _ h=>(Finset.mem_filter.mp h).2⟩
def graph (w:f.Rich) (z:K):=f.a z*(w.P z)^4+f.H*f.b z*(w.P z)^2+f.c z
theorem deg (w:f.Rich) (y:K) (hy:y∈S):(graph w y).natDegree≤4560790:=by
 apply (natDegree_add_le _ _).trans
 refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ((f.cd y hy).trans (by decide))
 ·apply natDegree_mul_le.trans
  have:=f.ad y hy
  rw[natDegree_pow]
  have:=w.pd y hy
  omega
 ·apply natDegree_mul_le.trans
  have:=(natDegree_mul_le (p:=f.H) (q:=f.b y)).trans (Nat.add_le_add f.hu (f.bd y hy))
  rw[natDegree_pow]
  have:=w.pd y hy
  omega
end unc
namespace LinearJet.Pencil.Reduced
variable (v:p.Reduced)
open unc
structure Chosen {v:p.Reduced} {w:f.Rich} (u:v.Equiv w) (g:Model u₀ u₁ q) (B:K→ K[X]):Prop where
 rn:IsCoprime (p.r u.z) Ndom
 rt:IsCoprime (p.r u.z) v.t
 ra:IsCoprime (p.r u.z) j.A
 safe:uez.safe v g u.z
 cover: ∃U⊆u.V,u.V.card≤ U.card+55000000 ∧
  ∀y∈U,IsCoprime (p.r u.z) (p.xh y*graph w y*B y)∧uez.safe v g y
theorem uBdV (w:f.Rich) (wide:f.Wider) (hq:q=1∨q=2) (u:p.FlatFamily)
  (pin:Pin f w g P Az) (pa:udK.ueG S 84 f.a) (B:K→ K[X]) (ok:∀y:K,p.Good y→ B y≠0∧(B y).natDegree≤40000000):
  ∃e:v.Equiv w,Chosen e g B:=by
 have sz:=u.size
 have cost:=u.loss
 obtain ⟨x,hx⟩:=Finset.card_pos.mp (by omega:0< u.U.card)
 have nx:p.xh x≠0:=mul_ne_zero (j.hn x (u.good x hx).mem) (u.good x hx).rn
 obtain ⟨F₀,fsub,fsz,roof⟩:=uez.roof v pin hq u
 obtain ⟨W,subF,szW,cop⟩:=p.clean hq F₀ _ nx
 have sub:=subF.trans fsub
 have:=p.xhd (u.good x hx)
 have nn:Ndom≠0:=by
  intro e
  simpa [e] using udu
 obtain ⟨L,sl,szl,cl⟩:=p.clean hq W _ (mul_ne_zero nn (mul_ne_zero v.tn j.an))
 have td:=v.td wide (u.good x hx)
 have ad:=j.ad
 rw[natDegree_mul nn (mul_ne_zero v.tn j.an),natDegree_mul v.tn j.an,udu] at szl
 have lu:L⊆u.U:=sl.trans sub
 have lo (y:K) (hy:y∈L):
   ∃W⊆L,L.card≤ W.card+(306586+4560790+40000000)∧∀z∈W,IsCoprime (p.r z) (p.xh y*graph w y*B y):=by
  have gh:=u.good y (lu hy)
  have xn:p.xh y≠0:=mul_ne_zero (j.hn y gh.mem) gh.rn
  have fn:graph w y≠0:=w.fn y gh.mem
  obtain ⟨bn,bd⟩:=ok y gh
  obtain ⟨V,st,k,l⟩:=p.clean hq L _ (mul_ne_zero (mul_ne_zero xn fn) bn)
  rw[natDegree_mul (mul_ne_zero xn fn) bn,natDegree_mul xn fn] at k
  have:=p.xhd gh
  have:=unc.deg w y gh.mem
  exact ⟨V,st,by omega,l⟩
 obtain ⟨z,hzL,V,sv,szv,gv⟩:=unc.swap L (Finset.card_pos.mp (by omega)) (306586+4560790+40000000)
  (fun z y=> IsCoprime (p.r z) (p.xh y*graph w y*B y)) lo
 have hz':=sl hzL
 have hz:=sub hz'
 have zg:=u.good z hz
 have reg:=p.regular_of z x (u.flat z hz x hx) (cop z hz')
 obtain ⟨F,fd,fe⟩:=pa (f.a z).natDegree
 have n:(f.a z).coeff (f.a z).natDegree≠0:=leadingCoeff_ne_zero.mpr (f.an z zg.mem)
 have fn:F≠0:=by
  intro e
  exact n ((fe z zg.mem).trans (by rw[e,eval_zero]))
 have fc:F.roots.toFinset.card≤84:=
  (Multiset.toFinset_card_le _).trans ((card_roots' _).trans fd)
 let A0:=u.U \ F.roots.toFinset
 have low(x:K)(hx:x∈A0):(j.h z).natDegree≤(j.h x).natDegree:=by
  obtain ⟨hv,hn⟩:=Finset.mem_sdiff.mp hx
  have mem:=(u.good x hv).mem
  have d:(f.a z).natDegree≤(f.a x).natDegree:=by
   by_contra! h
   apply hn
   rw[Multiset.mem_toFinset,mem_roots fn]
   exact (fe x mem).symm.trans (coeff_eq_zero_of_natDegree_lt h)
  rw[j.ea _ zg.mem,j.ea _ mem,natDegree_mul (j.hn z zg.mem) j.an,natDegree_mul (j.hn x mem) j.an] at d
  lia
 have l:u.U.card≤ A0.card+84:=by
  have e:=Finset.card_sdiff_add_card_inter u.U F.roots.toFinset
  have c:=(Finset.card_le_card (Finset.inter_subset_right (s₁:=u.U) (s₂:=F.roots.toFinset))).trans fc
  unfold A0
  omega
 have pr:A0⊆u.U:=Finset.sdiff_subset
 let strip (y:K) (hy:y∈A0):p.Strip z y:=Classical.choice (u.strip z hz y (pr hy))
 have solve (T:Finset K) (ss:T⊆A0) (sz:48000000≤ T.card) (loss:S.card≤ T.card+510000000)
   (ce:∀y∈T,v.cE w z y=0): ∃e:v.Equiv w,Chosen e g B:=
  have sub:T⊆u.U:=ss.trans pr
  ⟨⟨z,T,sz,loss,zg,reg,fun y hy=> u.good y (sub hy),fun y hy=> u.same z hz y (sub hy),
   fun y hy=> u.flat z hz y (sub hy),fun y hy=>u.strip z hz y (sub hy),ce,fun y hy=> v.azero w wide zg
    (u.good y (sub hy)) (u.same z hz y (sub hy)) (u.flat z hz y (sub hy)) (low y (ss hy)) (strip y (ss hy)) (ce y hy)⟩,
    (cl z hzL).of_mul_right_left,(cl z hzL).of_mul_right_right.of_mul_right_left,
    (cl z hzL).of_mul_right_right.of_mul_right_right,roof _ (subF hz'),T∩V,Finset.inter_subset_left,by
     have le:=Finset.card_le_card (Finset.union_subset sub (sv.trans lu))
     have eq:=Finset.card_union_add_card_inter T V
     change T.card≤(T∩V).card+55000000
     omega,fun y hy=>⟨gv y (Finset.mem_inter.mp hy).2,roof y (subF (sl (sv (Finset.mem_inter.mp hy).2)))⟩⟩
 by_cases all: ∀y∈A0,v.cE w z y=0
 ·exact solve A0 Finset.Subset.rfl (by omega) (by omega) all
 push Not at all
 obtain ⟨t,ht,et⟩:=all
 obtain ⟨a⟩:=v.ratio w zg (u.good t (pr ht)) (u.same z hz t (pr ht)) (u.flat z hz t (pr ht)) (low t ht) (strip t ht)
 obtain ⟨T,st,szT,ct⟩:=p.clean hq A0 _ (a.dn et)
 have:=a.dsmall wide
 apply solve T st (by omega) (by omega)
 intro y hy
 obtain ⟨b⟩:=v.ratio w zg (u.good y (pr (st hy))) (u.same z hz y (pr (st hy))) (u.flat z hz y (pr (st hy))) (low y (st hy)) (strip y (st hy))
 by_contra n
 exact b.not_two a wide reg (ct y hy) n
end LinearJet.Pencil.Reduced
namespace unc
theorem separate (R H:K[X]) (n:H≠0) (k:ℕ) (d:H.natDegree≤ k):
  ∃U V:K[X],H=U*V∧U∣R^k∧IsCoprime R V:=by
 induction k generalizing H with
 | zero=>
  have u:IsUnit H:=(unit47 n).mpr (by omega)
  obtain ⟨b,hb⟩:=isUnit_iff_exists_inv.mp u
  exact ⟨1,H,by simp,one_dvd _,0,b,by rw[zero_mul,zero_add,mul_comm,hb]⟩
 | succ k ih=>
  obtain ⟨g,r,t,gn,c,er,et⟩:=udK.split_pair (A:=R) (B:=H) (Or.inr n)
  by_cases h:g.natDegree=0
  ·obtain ⟨b,hb⟩:=isUnit_iff_exists_inv.mp ((unit47 gn).mpr h)
   have cp:IsCoprime g t:=⟨b,0,by rw[zero_mul,add_zero,mul_comm,hb]⟩
   refine ⟨g,t,et,(show g∣R from ⟨r,er⟩).trans (dvd_pow_self _ (by omega)),?_⟩
   rw[er]
   exact cp.mul_left c
  ·have nt:=right_ne_zero_of_mul (et ▸ n:g*t≠0)
   rw[et,natDegree_mul gn nt] at d
   obtain ⟨U,V,e,a,b⟩:=ih t nt (by omega)
   exact ⟨g*U,V,by rw[et,e,mul_assoc],by rw[pow_succ'];exact mul_dvd_mul ⟨r,er⟩ a,b⟩
end unc
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
open unc
theorem movdivbig (x:Pin f w g P Az) {y:K} (hy:y∈u.V)
  (cop:IsCoprime (p.r u.z) (p.xh y)) {U:K[X]} (hu:U∣j.h u.z) (ur:U∣p.r u.z^98000):
  p.r u.z^20*U^9∣(x.d u.z u.hz.mem).D.ResY:=by
 have d:IsCoprime U (p.xh y):=(show IsCoprime (p.r u.z^98000) (p.xh y) from cop.pow_left).of_isCoprime_of_dvd_left ur
 have ct:IsCoprime (p.r u.z^20*U^9) ((j.h y)^9*(p.r y)^20):=
  ((cop.of_mul_right_left.pow).mul_right cop.of_mul_right_right.pow).mul_left
  ((d.of_mul_right_left.pow).mul_right d.of_mul_right_right.pow)
 apply ct.dvd_of_dvd_mul_left
 rw[←u.resmove x hy,mul_comm (j.h u.z^9)]
 exact dvd_mul_of_dvd_left (mul_dvd_mul dvd_rfl (pow_dvd_pow_of_dvd hu _)) _
theorem formGraph (p:j.Pencil) (w:f.Rich) {y:K} (hy:y∈S):
  graph w y=j.h y*p.form y (w.P y) 1:=by
 rw[graph,j.ea _ hy,p.br _ hy,show f.c y=j.h y*j.Pz y from j.ec y hy,
  LinearJet.Pencil.form]
 ring
theorem hu_four (x:Pin f w g P Az) {y:K} (hy:y∈u.V):
  liftH (x.d u.z u.hz.mem).D (u.numer y) (u.denom y)=
   j.h u.z*((p.r u.z)^4*v.t^4*p.form y (w.P y) 1):=by
 rw[←x.hform p,←v.form_pull y u.z,mul_one,mul_one]
 have e:v.u y u.z=v.u u.z y:=by unfold LinearJet.Pencil.Reduced.u;rw[add_comm]
 rw[e]
 rfl
theorem hprofile (x:Pin f w g P Az) {B:K→ K[X]} (ch:Chosen u g B) {y:K} (hy:y∈u.V)
  (cop:IsCoprime (p.r u.z) (graph w y)) {U l:K[X]} (hu:j.h u.z=U*l) (hc:IsCoprime (p.r u.z) l):
  let b:=liftH (x.d u.z u.hz.mem).D (u.numer y) (u.denom y)
  b≠0∧∃M:K[X],b=p.r u.z^4*U*M∧IsCoprime M (p.r u.z):=by
 have n:=w.fn y (u.good y hy).mem
 change graph w y≠0 at n
 rw[formGraph p w (u.good y hy).mem] at n cop
 dsimp only
 rw[u.hu_four x hy]
 refine ⟨mul_ne_zero (j.hn u.z u.hz.mem) (mul_ne_zero
  (mul_ne_zero (pow_ne_zero 4 u.hz.rn) (pow_ne_zero 4 v.tn)) (right_ne_zero_of_mul n)),
  l*v.t^4*p.form y (w.P y) 1,by rw[hu];ring,?_⟩
 exact ((hc.mul_right ch.rt.pow_right).mul_right cop.of_mul_right_right).symm
end LinearJet.Pencil.Reduced.Equiv
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
open ucb ucZ ucK ubw
open ucD
namespace ubr
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:ubr S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
noncomputable section
namespace LinearJet.Pencil.Reduced
namespace uez
section
theorem uBhN {M₀ M₁ M₂ A B C P₀ Q₀:K[X]} {W d ix w:ℕ}
  (pn:P₀≠0) (qn:Q₀≠0) (pd:P₀.natDegree=d+w+ix) (qd:Q₀.natDegree=d)
  (md:M₀.natDegree≤ W)
  (ad:A.natDegree+4*(w+ix)+w≤ W+1)
  (bd:B.natDegree+2*(w+ix)+w≤ W+1)
  (cd:C.natDegree+w≤ W+1)
  (e:(Q₀^6*M₀+Q₀^4*M₁*P₀^2+Q₀^2*M₂*P₀^4+
   (Q₀*P₀*(A*P₀^4+B*P₀^2*Q₀^2+C*Q₀^4)).derivative).natDegree≤6*d+W):
  (Q₀^2*M₁+P₀^2*M₂).natDegree+2*w+ix≤ W+2*d:=by
 let L:=Q₀^2*M₁+P₀^2*M₂
 let G:=A*P₀^4+B*P₀^2*Q₀^2+C*Q₀^4
 have ga:(A*P₀^4).natDegree+w≤ W+1+4*d:=by
  have:=natDegree_mul_le (p:=A) (q:=P₀^4)
  rw[natDegree_pow] at this
  lia
 have gb:(B*P₀^2*Q₀^2).natDegree+w≤ W+1+4*d:=by
  have k:=natDegree_mul_le (p:=B*P₀^2) (q:=Q₀^2)
  have h:=natDegree_mul_le (p:=B) (q:=P₀^2)
  rw[natDegree_pow] at k h
  lia
 have gc:(C*Q₀^4).natDegree+w≤ W+1+4*d:=by
  have:=natDegree_mul_le (p:=C) (q:=Q₀^4)
  rw[natDegree_pow] at this
  lia
 have gg:G.natDegree+w≤ W+1+4*d:=by
  have h:=(natDegree_add_le (A*P₀^4+B*P₀^2*Q₀^2) (C*Q₀^4)).trans (max_le_max (natDegree_add_le _ _) (le_refl _))
  dsimp[G]
  lia
 have pdg:(Q₀*P₀*G).derivative.natDegree≤ W+6*d+ix:=by
  by_cases h:(Q₀*P₀*G).natDegree=0
  ·simp[derivative_of_natDegree_zero h]
  have:=natDegree_derivative_lt h
  have:=natDegree_mul_le (p:=Q₀*P₀) (q:=G)
  have:=natDegree_mul_le (p:=Q₀) (q:=P₀)
  lia
 have c0:(Q₀^6*M₀).natDegree≤ W+6*d:=by
  have:=natDegree_mul_le (p:=Q₀^6) (q:=M₀)
  rw[natDegree_pow] at this
  lia
 have lp:(Q₀^2*P₀^2*L).natDegree≤6*d+W+ix:=by
  have eq:Q₀^2*P₀^2*L=Q₀^6*M₀+Q₀^4*M₁*P₀^2+Q₀^2*M₂*P₀^4+
    (Q₀*P₀*G).derivative-(Q₀^6*M₀+(Q₀*P₀*G).derivative):=by
   unfold L
   ring
  rw[eq]
  exact (natDegree_sub_le _ _).trans (max_le (e.trans (by lia))
   ((natDegree_add_le _ _).trans (max_le (by lia) (by lia))))
 by_cases ln:L=0
 ·change L.natDegree+_+_≤_
  rw[ln,natDegree_zero]
  lia
 rw[natDegree_mul (mul_ne_zero (pow_ne_zero 2 qn) (pow_ne_zero 2 pn)) ln,
  natDegree_mul (pow_ne_zero 2 qn) (pow_ne_zero 2 pn),natDegree_pow,natDegree_pow] at lp
 change L.natDegree+_+_≤_
 lia
end
section
theorem uDbQ {M₁ M₂ P₁ Q₁ P₂ Q₂:K[X]} {W d ix w:ℕ}
  (b:4*(w+ix)≤ W) (pd₁:P₁.natDegree=d+w+ix) (qd₁:Q₁.natDegree=d)
  (pd₂:P₂.natDegree=d+w+ix) (qd₂:Q₂.natDegree=d)
  (dn:P₁*Q₂+P₂*Q₁≠0) (dd:(P₁*Q₂+P₂*Q₁).natDegree=2*d+w+ix)
  (s₁:(Q₁^2*M₁+P₁^2*M₂).natDegree+2*w+ix≤ W+2*d)
  (s₂:(Q₂^2*M₁+P₂^2*M₂).natDegree+2*w+ix≤ W+2*d):
  M₁.natDegree+2*w+ix≤ W∧M₂.natDegree+4*w+3*ix≤ W:=by
 let L₁:=Q₁^2*M₁+P₁^2*M₂
 let L₂:=Q₂^2*M₁+P₂^2*M₂
 let D:=P₁*Q₂+P₂*Q₁
 have cap (u v:K[X]) (k:ℕ) (u0:u.natDegree=k) (v0:v.natDegree=k):
   (u^2*L₂+v^2*L₁).natDegree+2*w+ix≤ W+2*d+2*k:=by
  have:=(natDegree_add_le (u^2*L₂) (v^2*L₁)).trans (max_le_max natDegree_mul_le natDegree_mul_le)
  rw[natDegree_pow,natDegree_pow] at this
  change L₁.natDegree+2*w+ix≤ W+2*d at s₁
  change L₂.natDegree+2*w+ix≤ W+2*d at s₂
  lia
 constructor
 ·by_cases n:M₁=0
  ·rw[n,natDegree_zero];lia
  have h:=(cap P₁ P₂ _ pd₁ pd₂)
  have e:P₁^2*L₂+P₂^2*L₁=D^2*M₁:=by
   unfold L₁ L₂ D
   rw[add_pow_char _ _ 2]
   linear_combination P₁^2*P₂^2*M₂*CharTwo.two_eq_zero (R:=K[X])
  rw[e,natDegree_mul (pow_ne_zero 2 dn) n,natDegree_pow,dd] at h
  lia
 ·by_cases n:M₂=0
  ·rw[n,natDegree_zero];lia
  have h:=(cap Q₁ Q₂ _ qd₁ qd₂)
  have e:Q₁^2*L₂+Q₂^2*L₁=D^2*M₂:=by
   unfold L₁ L₂ D
   rw[add_pow_char _ _ 2]
   linear_combination Q₁^2*Q₂^2*M₁*CharTwo.two_eq_zero (R:=K[X])
  rw[e,natDegree_mul (pow_ne_zero 2 dn) n,natDegree_pow,dd] at h
  lia
end
section
variable (v:p.Reduced)
theorem uBPb (z y x:K):
  p.r y*v.t*v.u z x+v.u z y*(p.r x*v.t)=p.r z*v.t*v.u y x:=by
 have t:=show gap (q:=q) z y*p.r x+gap (q:=q) z x*p.r y=gap (q:=q) y x*p.r z by
  unfold gap LinearJet.Pencil.r
  linear_combination (LinearJet.x q z*p.r₀+LinearJet.x q y*LinearJet.x q x*p.r₁)*
   CharTwo.two_eq_zero (R:=K[X])
 unfold gap at t
 unfold LinearJet.Pencil.Reduced.u
 linear_combination v.V*v.t*t
variable {v}
theorem uAsP (u:v.Equiv w) {y:K} (hy:y=u.z∨y∈u.V) (x:K):
  (j.h u.z^2*(p.r u.z*v.t)^6)*p.con w y (v.u y x) (p.r x*v.t)=
  (p.xh u.z*v.t^6*p.con w u.z (v.u u.z x) (p.r x*v.t))*(p.xh y*p.r y^4):=by
 rcases hy with rfl|hy
 ·unfold LinearJet.Pencil.xh
  ring
 have h:=u.pull y hy (v.u u.z x) (p.r x*v.t)
 rw[uBPb,p.con_mul] at h
 linear_combination h
theorem uBjW (u:v.Equiv w) {y x:K} (hy:y=u.z∨y∈u.V) (hx:x∈u.V):
  (p.xh x*p.r x^4)*p.con w y (v.u y x) (p.r x*v.t)=
  (p.xh y*p.r y^4)*((p.r x*v.t)^6*w.M0 x):=by
 have q:=(uAsP u hy x)
 have r:=(uAsP u (Or.inr hx) x)
 have xx:v.u x x=0:=by
  unfold LinearJet.Pencil.Reduced.u
  rw[CharTwo.add_self_eq_zero,zero_mul]
 have z:p.con w x (v.u x x) (p.r x*v.t)=(p.r x*v.t)^6*w.M0 x:=by
  simp[xx,LinearJet.Pencil.con]
 rw[z] at r
 apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 (j.hn u.z u.hz.mem))
  (pow_ne_zero 6 (mul_ne_zero u.hz.rn v.tn)))
 linear_combination (p.xh x*p.r x^4)*q-(p.xh y*p.r y^4)*r
theorem uAsk (u:v.Equiv w) {y x:K} (hy:y=u.z∨y∈u.V) (hx:x∈u.V)
  (yn:p.Good y) (sm:(p.r y).natDegree=(p.r x).natDegree)
  (hh:(j.h y).natDegree≤(j.h x).natDegree) (W:ℕ) (d:(w.M0 x).natDegree≤ W):
  (p.con w y (v.u y x) (p.r x*v.t)).natDegree ≤
   6*((p.r x).natDegree+v.t.natDegree)+W:=by
 by_cases n:p.con w y (v.u y x) (p.r x*v.t)=0
 ·simp[n]
 have h:=congrArg natDegree (uBjW u hy hx)
 have rn:=(u.good x hx).rn
 have hn:=j.hn _ (u.good x hx).mem
 have xx:p.xh x≠0:=mul_ne_zero hn rn
 have L:=h.le.trans (natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le natDegree_mul_le))
 rw[natDegree_mul (mul_ne_zero xx (pow_ne_zero 4 rn)) n,natDegree_mul xx (pow_ne_zero 4 rn),
  natDegree_pow,natDegree_pow,natDegree_pow,LinearJet.Pencil.xh,LinearJet.Pencil.xh,
  natDegree_mul hn rn,natDegree_mul (j.hn y yn.mem) yn.rn,natDegree_mul rn v.tn] at L
 lia
end
section
theorem uAuK (u:v.Equiv w) (a:udK.ueG S 84 f.a) {z:K} (hz:z∈S):
  ∃ x∈u.V,∃ y∈u.V,z≠x∧z≠y∧x≠y∧(j.h z).natDegree≤(j.h x).natDegree ∧
    (j.h z).natDegree≤(j.h y).natDegree:=by
 obtain ⟨F,fd,fe⟩:=a (f.a z).natDegree
 have n:(f.a z).coeff (f.a z).natDegree≠0:=leadingCoeff_ne_zero.mpr (f.an z hz)
 have fn:F≠0:=by
  intro e
  exact n ((fe z hz).trans (by rw[e,eval_zero]))
 have fc:F.roots.toFinset.card≤84:=
  (Multiset.toFinset_card_le _).trans ((card_roots' _).trans fd)
 let L:=u.V \ F.roots.toFinset
 have low(x:K)(hx:x∈L):(j.h z).natDegree≤(j.h x).natDegree:=by
  obtain ⟨hv,hn⟩:=Finset.mem_sdiff.mp hx
  have mem:=(u.good x hv).mem
  have d:(f.a z).natDegree≤(f.a x).natDegree:=by
   by_contra! h
   apply hn
   rw[Multiset.mem_toFinset,mem_roots fn]
   exact (fe x mem).symm.trans (coeff_eq_zero_of_natDegree_lt h)
  rw[j.ea _ hz,j.ea _ mem,natDegree_mul (j.hn z hz) j.an,natDegree_mul (j.hn x mem) j.an] at d
  lia
 have l:u.V.card≤ L.card+84:=by
  have e:=Finset.card_sdiff_add_card_inter u.V F.roots.toFinset
  have c:=(Finset.card_le_card (Finset.inter_subset_right (s₁:=u.V) (s₂:=F.roots.toFinset))).trans fc
  unfold L
  lia
 have:=u.size
 have sz:2≤(L.erase z).card:=by
   by_cases h:z∈L
   ·have:=Finset.card_erase_add_one h
    lia
   rw[Finset.erase_eq_of_notMem h]
   lia
 obtain ⟨x,hx⟩:=Finset.card_pos.mp (by lia:0<(L.erase z).card)
 have:=Finset.card_erase_add_one hx
 obtain ⟨y,hy⟩:=Finset.card_pos.mp (by lia:0<((L.erase z).erase x).card)
 obtain ⟨yx,hy⟩:=Finset.mem_erase.mp hy
 obtain ⟨yz,ly⟩:=Finset.mem_erase.mp hy
 obtain ⟨xz,lx⟩:=Finset.mem_erase.mp hx
 exact ⟨x,(Finset.mem_sdiff.mp lx).1,y,(Finset.mem_sdiff.mp ly).1,xz.symm,yz.symm,yx.symm,low x lx,low y ly⟩
theorem uAnB (hq:q=1∨q=2) (vn:v.V≠0) {x y:K} (ne:x≠y):
  v.u x y≠0∧(v.u x y).natDegree=v.V.natDegree:=by
 change gap (q:=q) x y*v.V≠0∧(gap (q:=q) x y*v.V).natDegree=_
 exact ⟨mul_ne_zero (gapn hq ne) vn,by rw[natDegree_mul (gapn hq ne) vn,gapd,zero_add]⟩
end
section
theorem uvy (D:ubN) (i:Fin 3):(Mi D i).natDegree+2*i.val*wY≤ D.W_F:=by
  rw[Mi,ujX]
  have b:=D.ulA i
  have w:=D.hWF_lo
  have g:=i.isLt
  simp only[wY] at *
  lia
theorem form48 {z:K} (hz:z∈S) (P Q:K[X]):
  j.h z*Q*P*p.form z P Q=Q*P*(f.a z*P^4+(f.H*f.b z)*P^2*Q^2+f.c z*Q^4):=by
 rw[j.ea _ hz,p.br _ hz,j.ec _ hz]
 unfold LinearJet.Pencil.form LinearJet.Pz
 ring
theorem uA9C (u:v.Equiv w) (pin:Pin f w g P Az) (hq:q=1∨q=2)
  {z y:K} (h0:z=u.z∨z∈u.V) (hy:y∈u.V) (zy:z≠y)
  (hz:p.Good z) (rr:(p.r z).natDegree=(p.r y).natDegree)
  (hv:v.V≠0) (hh:(j.h z).natDegree≤(j.h y).natDegree)
  (h:safe v g z) {e:ℕ} (de:excess v z=e) (he:0< e):
  ((p.r y*v.t)^2*w.M1 z+(v.u z y)^2*w.M2 z).natDegree+2*wY+e≤
   g.WF+2*((p.r z).natDegree+v.t.natDegree):=by
 have cap₀(x:K)(hx:x∈S):(w.M0 x).natDegree≤ g.WF:=by
  have d:=uvy (pin.d x hx).D 0
  rw[pin.m0 x hx]
  simpa only [Fin.val_zero,mul_zero,zero_mul,add_zero,(pin.d x hx).weight] using d
 have qn:=mul_ne_zero (u.good y hy).rn v.tn
 have qd:(p.r y*v.t).natDegree=(p.r z).natDegree+v.t.natDegree:=by
  rw[natDegree_mul (u.good y hy).rn v.tn,rr]
 obtain ⟨pn,d⟩:=uAnB hq hv zy
 have pd:(v.u z y).natDegree=(p.r z).natDegree+v.t.natDegree+wY+e:=by
  unfold excess at de
  lia
 have cm:=uAsk u h0 hy hz rr hh g.WF (cap₀ y (u.good y hy).mem)
 unfold LinearJet.Pencil.con at cm
 rw[form48 hz.mem,←rr] at cm
 obtain ⟨ad,bd⟩:=h
 have cd:=(degABC (pin.d z hz.mem).D).2.2
 have wf:=(pin.d z hz.mem).D.hWF_lo
 rw[←pin.c,cost,(pin.d z hz.mem).weight] at cd
 rw[(pin.d z hz.mem).weight] at wf
 refine uBhN pn qn pd qd (cap₀ z hz.mem) (A:=f.a z) (B:=f.H*f.b z) (C:=f.c z) ?_ ?_ ?_ cm
 all_goals simp only[wY] at *;lia
end
end uez
end LinearJet.Pencil.Reduced
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
