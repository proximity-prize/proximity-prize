import ProximityPrize.SubmissionBinaryLower.PackOfFourthTVal47
set_option Elab.async false

set_option linter.all false

section
set_option maxHeartbeats 600000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
open Exception47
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
def Check54 (p q:BiPoly L) (x y:L) (n B bon:ℕ):Prop:=
 ∀g:Curve L,g.f=shiftBi x y p→g.h=shiftBi x y q→Curve.Fit54 g n B bon
include s in
theorem choose:
  ∃g:Curve L,g.f=shiftBi x y p∧g.h=shiftBi x y q∧g.a≠0∧g.Prim ∧
   resultant g.f g.h 5 4≠0 ∧
   (resultant g.f g.h 5 4).rootMultiplicity 0=(resultant p q 5 4).rootMultiplicity x:=by
 obtain ⟨g,gf,gh,an⟩:=Curve.from_pair _ _ ((shift_degree p x y).le.trans s.pc)
  ((shift_degree q x y).trans s.qc) s.he s.fe
 have v:resultant g.f g.h 5 4=taylor x (resultant p q 5 4):=by
  rw[gf,gh,shift_res p q x y s.pc s.qc]
 have z (u:BiPoly L) (n:residue (shiftBi x 0 u)≠0):residue (shiftBi x y u)≠0:=by
  rw[shifted_fibre] at n ⊢
  intro w
  have d:u.map (evalRingHom x)=0:=(taylorEquiv y).injective (by simpa using w)
  exact n (by rw[d];simp)
 exact ⟨g,gf,gh,an,by rw[Curve.Prim,gf,gh];exact s.prim.imp (z p) (z q),
  by rw[v];exact fun a=>s.rn ((taylorEquiv x).injective (by simpa using a)),
  by rw[v];exact order_shift s.rn x⟩
theorem shift_sol (g:Curve L) (gf:g.f=shiftBi x y p) (gh:g.h=shiftBi x y q)
  {B:ℕ} (P:L[X]) (h:q.eval P≠0) (e:p.eval P=q.eval P*P.derivative)
  (b:(q.eval P).rootMultiplicity x≤ B):
  ∃t:g.Sect B,t.P=taylor x P-C y∧t.r=(q.eval P).rootMultiplicity x:=by
 let R:=taylor x P-C y
 have eq:g.h.eval R=taylor x (q.eval P):=by rw[gh];exact shifted_eval _ _ _ _
 have un:g.h.eval R≠0:=by
  rw[eq]
  exact fun z=>h ((taylorEquiv x).injective (by simpa using z))
 have sol:g.f.eval R=g.h.eval R*R.derivative:=by
  rw[eq,gf];unfold R
  rw[shifted_eval,e,taylor_mul,taylor_derivative,derivative_sub,derivative_C,sub_zero]
 have r:(g.h.eval R).rootMultiplicity 0=(q.eval P).rootMultiplicity x:=by
  rw[eq];exact order_shift h x
 exact ⟨⟨R,un,sol,r.le.trans b⟩,rfl,r⟩
theorem profit_shift51 (g:Curve L) (gh:g.h=shiftBi x y q) (r:ℕ):
  profit51 x r (q.coeff 4) (q.coeff 2)=profit51 0 r g.a g.b:=by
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
  exact order_shift z x
 have iff0 (P:L[X]):taylor x P=0↔P=0:=
  ⟨fun e=>(taylorEquiv x).injective (by simpa using e),fun e=>by simp[e]⟩
 simp only[profit51,h4,h2,iff0,rot]
include s in
theorem base (B:ℕ) {bon:ℕ} (check:Check54 p q x y 0 B bon):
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
  (ex:¬OrdinaryOrder (shiftBi x y p) (n+1)∨¬OrdinaryOrder (shiftBi x y q) (n+1)) {bon:ℕ} (check:Check54 p q x y n B bon):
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
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end
end
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
local notation (priority := high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
set_option linter.unusedSectionVars false
open Exception47
variable [Infinite L]
namespace Shift
variable {p q:BiPoly L} {x:L} (s:Shift p q x 0)
theorem dshift53 (g:Curve L) (gf:g.f=shiftBi x 0 p) (gh:g.h=shiftBi x 0 q) (r:ℕ):
  creditD53 x r (q.coeff 4) (q.coeff 2) (p.coeff 2)=creditD53 0 r g.a g.b g.v:=by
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
  exact order_shift z x
 have iff0 (P:L[X]):taylor x P=0↔P=0:=
  ⟨fun e=>(taylorEquiv x).injective (by simpa using e),fun e=>by simp[e]⟩
 simp only[creditD53,h4,h2,v2,ne_eq,iff0,rot]
include s in
theorem baseD53 (B:ℕ) (big:25≤(resultant p q 5 4).rootMultiplicity x):
  ∃d:Deck L,d.cost+20000000*creditD53 x ((resultant p q 5 4).rootMultiplicity x)
   (q.coeff 4) (q.coeff 2) (p.coeff 2)≤10000^2*(resultant p q 5 4).rootMultiplicity x ∧
   ∀P:L[X],q.eval P≠0→ p.eval P=q.eval P*P.derivative→
    (q.eval P).rootMultiplicity x≤ B→
    d.reward (taylor x P)=10000*(q.eval P).rootMultiplicity x ∧
    d.count (taylor x P)≤(q.eval P).rootMultiplicity x:=by
 obtain ⟨g,gf,gh,an,hp,rn,h⟩:=s.choose
 obtain ⟨d,v,f⟩:=rawD53 g hp B an rn (by rwa [h])
 refine ⟨d,by rwa [dshift53 g gf gh,←h],?_⟩
 intro P qn e b
 obtain ⟨t,r,u⟩:=shift_sol g gf gh P qn e b
 rw[map_zero,sub_zero] at r
 rw[←r,←u]
 exact f t
end Shift
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end
end
set_option maxHeartbeats 2000000
set_option maxRecDepth 5200
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
open Polynomial B6401ContactKerD B6401KerDOrders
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
  (force:k=3→∀P:L[X],p.eval P=q.eval P*P.derivative→ P.eval x=y) (check:Shift.Check54 p q x y n B bon):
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
