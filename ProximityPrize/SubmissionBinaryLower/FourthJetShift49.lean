import ProximityPrize.SubmissionBinaryLower.FourthJetMint49
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthPencilData47
set_option Elab.async false
set_option autoImplicit false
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
include s in
theorem choose:
    ∃g:Curve L,g.f=shiftBi x y p∧g.h=shiftBi x y q∧g.a≠0∧g.Prim ∧
      resultant g.f g.h 5 4≠0 ∧
      (resultant g.f g.h 5 4).rootMultiplicity 0=(resultant p q 5 4).rootMultiplicity x:=by
  obtain ⟨g,gf,gh,an⟩:=Curve.from_pair _ _ ((shift_degree p x y).le.trans s.pc)
    ((shift_degree q x y).trans s.qc) s.he s.fe
  have v:resultant g.f g.h 5 4=taylor x (resultant p q 5 4):=by
    rw [gf,gh,shift_res p q x y s.pc s.qc]
  have z (u:BiPoly L) (n:residue (shiftBi x 0 u)≠0):residue (shiftBi x y u)≠0:=by
    rw [shifted_fibre] at n ⊢
    intro w
    have d:u.map (evalRingHom x)=0:=(taylorEquiv y).injective (by simpa using w)
    exact n (by rw [d];simp)
  exact ⟨g,gf,gh,an,by rw [Curve.Prim,gf,gh];exact s.prim.imp (z p) (z q),
    by rw [v];exact fun a=>s.rn ((taylorEquiv x).injective (by simpa using a)),
    by rw [v];exact order_shift s.rn x⟩

theorem shift_sol (g:Curve L) (gf:g.f=shiftBi x y p) (gh:g.h=shiftBi x y q)
    {B:ℕ} (P:L[X]) (h:q.eval P≠0) (e:p.eval P=q.eval P*P.derivative)
    (b:(q.eval P).rootMultiplicity x≤ B):
    ∃t:g.Sect B,t.P=taylor x P-C y∧t.r=(q.eval P).rootMultiplicity x:=by
  let R:=taylor x P-C y
  have eq:g.h.eval R=taylor x (q.eval P):=by rw [gh];exact shifted_eval _ _ _ _
  have un:g.h.eval R≠0:=by
    rw [eq]
    exact fun z=>h ((taylorEquiv x).injective (by simpa using z))
  have sol:g.f.eval R=g.h.eval R*R.derivative:=by
    rw [eq,gf];unfold R
    rw [shifted_eval,e,taylor_mul,taylor_derivative,derivative_sub,derivative_C,sub_zero]
  have r:(g.h.eval R).rootMultiplicity 0=(q.eval P).rootMultiplicity x:=by
    rw [eq];exact order_shift h x
  exact ⟨⟨R,un,sol,r.le.trans b⟩,rfl,r⟩

/-- The two even nonconstant coefficients survive the change of centre. -/
theorem profit_shift51 (g:Curve L) (gh:g.h=shiftBi x y q) (r:ℕ):
    profit51 x r (q.coeff 4) (q.coeff 2) = profit51 0 r g.a g.b := by
  have h (j:ℕ):(g.h.comp (X+C (C y))).coeff j=taylor x (q.coeff j):=by
    rw [gh,shiftBi,comp_assoc,add_comp,C_comp,X_comp,←add_assoc,add_right_comm,
      CharTwo.add_self_eq_zero,zero_add,comp_X,coeff_map]
    simp [taylor_apply,add_comm]
  have h4:=h 4
  have h2:=h 2
  have sq0:(X+C (C y))^2=X^2+(C (C y))^2:=CharTwo.add_sq _ _
  have q4:(X+C (C y))^4=X^4+(C (C y))^4:=add_pow_char_pow _ _ 2 2
  simp only [Curve.h,add_comp,mul_comp,pow_comp,C_comp,X_comp,sq0,q4,
    coeff_add,coeff_C_mul,coeff_X_pow,←C_pow,coeff_C] at h4 h2
  norm_num at h4 h2
  have rot (P:L[X]):(taylor x P).rootMultiplicity 0=P.rootMultiplicity x:=by
    by_cases z:P=0
    · simp [z]
    exact order_shift z x
  have iff0 (P:L[X]):taylor x P=0↔P=0:=
    ⟨fun e=>(taylorEquiv x).injective (by simpa using e),fun e=>by simp [e]⟩
  simp only [profit51,h4,h2,iff0,rot]

include s in
theorem base (B:ℕ):
    ∃d:Deck L,5*d.cost+9425^2*profit51 x ((resultant p q 5 4).rootMultiplicity x) (q.coeff 4) (q.coeff 2)≤9425^2*(4*(resultant p q 5 4).rootMultiplicity x+25) ∧
      ∀P:L[X],q.eval P≠0→ p.eval P=q.eval P*P.derivative→
        (q.eval P).rootMultiplicity x≤ B→
        d.reward (taylor x P)=9425*(q.eval P).rootMultiplicity x ∧
        d.count (taylor x P)≤(q.eval P).rootMultiplicity x:=by
  obtain ⟨g,gf,gh,an,hp,rn,h⟩:=s.choose
  obtain ⟨d,v,f⟩:=raw51 g hp B an rn
  obtain ⟨a,c,_,_,m⟩:=translate d y
  refine ⟨a,by rwa [c,profit_shift51 g gh,←h],?_⟩
  intro P qn e b
  obtain ⟨t,r,u⟩:=shift_sol g gf gh P qn e b
  rw [(m _).1,(m _).2,←r,←u]
  exact f t

include s in
theorem make (n B:ℕ) (nn:n≤5)
    (pf:OrdinaryOrder (shiftBi x y p) n) (ph:OrdinaryOrder (shiftBi x y q) n)
    (ex:¬OrdinaryOrder (shiftBi x y p) (n+1)∨¬OrdinaryOrder (shiftBi x y q) (n+1)):
    ∃d:Deck L,Rate d n ((resultant p q 5 4).rootMultiplicity x) (profit51 x ((resultant p q 5 4).rootMultiplicity x) (q.coeff 4) (q.coeff 2)) ∧
      (3≤ n→ n≤4→ [y]∈d.keys∧d.wt [y]=70531) ∧
      ∀P:L[X],q.eval P≠0→ p.eval P=q.eval P*P.derivative→
        (q.eval P).rootMultiplicity x≤ B→
        d.reward (taylor x P)=9425*(q.eval P).rootMultiplicity x+
          (if P.eval x=y then (if n=5 then 52875 else 42256) else 0) ∧
        d.count (taylor x P)+(if P.eval x=y then 2 else 0)≤
          (q.eval P).rootMultiplicity x+(if n≤2 then 4 else 0):=by
  obtain ⟨g,gf,gh,an,hp,rn,h⟩:=s.choose
  have a:g.Core n:=⟨by rw [gf];exact pf,by rw [gh];exact ph,by rw [gf,gh];exact ex,nn⟩
  obtain ⟨d,v,j,f⟩:=g.mint n B a hp an rn
  obtain ⟨a,c,k,w,m⟩:=translate d y
  refine ⟨a,by rw [Rate,c,profit_shift51 g gh,←h];exact v,fun i l=>⟨k (j i l).1,w.trans (j i l).2⟩,?_⟩
  intro P qn e b
  obtain ⟨t,r,u⟩:=shift_sol g gf gh P qn e b
  have y0:t.P.eval 0=0↔P.eval x=y:=by
    simp [r,taylor_apply,eval_comp,sub_eq_zero]
  have z:=f t
  rw [if_congr y0 rfl rfl,if_congr y0 rfl rfl] at z
  rw [(m _).1,(m _).2,←r,←u]
  exact z
end Shift

end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end
