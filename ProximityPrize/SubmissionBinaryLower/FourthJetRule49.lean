import ProximityPrize.SubmissionBinaryLower.FourthJetShift49
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2800000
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
  · exact ⟨4,z.1,z.2,u,Or.inr rfl,by decide⟩
  exact ⟨3,a,b,not_and_or.mp z,Or.inl rfl,by decide⟩

theorem at_three {p q:BiPoly L} (a:OrdinaryOrder q 5) (b:¬OrdinaryOrder q 6)
    (u:OrdinaryOrder (corrected p q) 7):At p q 3 5:=by
  refine ⟨?_,a,Or.inr b,Or.inl rfl,by decide⟩
  intro i j ij
  have t:=u (i+1) j (by omega)
  rw [corrected,coeff_add,coeff_C_mul,coeff_add,coeff_X_mul] at t
  cases j with
  | zero=> simpa using t
  | succ j=>rw [coeff_X_mul,a (i+1) j (by omega),add_zero] at t;exact t

def bump (r k:ℕ):=17766125*(r-(45+31*(if k≤1 then 1 else 0)))
def bonus (r:ℕ):=17766125*(r-25)

theorem rate_cap (d:Deck L) (r k n:ℕ) (rate:Rate d n r) (cap:45+31*(if k≤1 then 1 else 0)≤ r)
    (low:k≤3) (shape:n=2*k-1∨n=2*k) (t:n≤5):
    d.cost+bump r k+3104700318*(if k=0 then 1 else 0)+1414000000*(if k=1 then 1 else 0)≤
      9425^2*r+3997485086+3426426789*(if 3≤ k then 1 else 0):=by
  have a:(n=0)↔k=0:=by omega
  have b:(n=1∨n=2)↔k=1:=by omega
  have v:n=5↔3≤ k:=by omega
  have l:n≤2↔k≤1:=by omega
  simp only [Rate,a,b,v,l] at rate
  unfold bump
  set i:=if k=0 then 1 else 0
  set j:=if k=1 then 1 else 0
  set w:=if 3≤ k then 1 else 0
  set z:=if k≤1 then 1 else 0
  omega

theorem earn_cap (r d c k n:ℕ) (low:k≤3) (shape:n=2*k-1∨n=2*k) (t:n≤5)
    (v:Prop) [Decidable v] (ft:k=3→ v)
    (e:d=9425*r+(if v then (if n=5 then 52875 else 42256) else 0))
    (a:c+(if v then 2 else 0)≤ r+(if n≤2 then 4 else 0)):
    9425*r+42256*(if v then 1 else 0)+10619*(if 3≤ k then 1 else 0)≤ d ∧
    c+2*(if v then 1 else 0)≤ r+4*((if k=0 then 1 else 0)+(if k=1 then 1 else 0)):=by
  by_cases z:v
  · simp only [z,ite_true] at *
    split_ifs at *<;> omega
  have h:k≠3:=mt ft z
  simp only [z,ite_false] at *
  split_ifs at *<;> omega

open Exception47 in
theorem Shift.strong51 [Infinite L] {p q:BiPoly L} {x y:L} (s:Shift p q x y) (B n:ℕ)
    (a:At (shiftBi x y p) (shiftBi x y q) 1 n)
    (cap:76≤(resultant p q 5 4).rootMultiplicity x):
    ∃d:Deck L,d.cost+bump ((resultant p q 5 4).rootMultiplicity x) 1≤
      9425^2*(resultant p q 5 4).rootMultiplicity x+4357525136 ∧
      ∀P:L[X],q.eval P≠0→ p.eval P=q.eval P*P.derivative→
        (q.eval P).rootMultiplicity x≤ B→
        d.reward (taylor x P)=9425*(q.eval P).rootMultiplicity x+(if P.eval x=y then 57256 else 0) ∧
        d.count (taylor x P)+(if P.eval x=y then 2 else 0)≤(q.eval P).rootMultiplicity x+4:=by
  obtain ⟨g,gf,gh,an,hp,rn,h⟩:=s.choose
  have core:g.Core n:=⟨by rw [gf];exact a.fp,by rw [gh];exact a.fq,by rw [gf,gh];exact a.ex,a.cap⟩
  obtain ⟨d,v,f⟩:=Curve.ink51 core a.shape hp B an rn
  obtain ⟨b,c,_,_,m⟩:=translate d y
  refine ⟨b,?_,?_⟩
  · rw [c,←h]
    norm_num [bump]
    omega
  intro P qn e z
  obtain ⟨t,r,u⟩:=Shift.shift_sol g gf gh P qn e z
  have y0:t.P.eval 0=0↔P.eval x=y:=by simp [r,taylor_apply,eval_comp,sub_eq_zero]
  have z':=f t
  rw [if_congr y0 rfl rfl,if_congr y0 rfl rfl] at z'
  rw [(m _).1,(m _).2,←r,←u]
  exact z'

theorem Shift.strong [Infinite L] {p q:BiPoly L} {x y:L} (s:Shift p q x y) (B k n:ℕ)
    (a:At (shiftBi x y p) (shiftBi x y q) k n) (low:k≤3)
    (cap:45+31*(if k≤1 then 1 else 0)≤(resultant p q 5 4).rootMultiplicity x)
    (force:k=3→∀P:L[X],p.eval P=q.eval P*P.derivative→ P.eval x=y):
    ∃d:Deck L,d.cost+bump ((resultant p q 5 4).rootMultiplicity x) k+
      3104700318*(if k=0 then 1 else 0)+1414000000*(if k=1 then 1 else 0)≤
      9425^2*(resultant p q 5 4).rootMultiplicity x+3997485086+3426426789*(if 3≤ k then 1 else 0) ∧
      (k=2→ [y]∈d.keys∧d.wt [y]=70531) ∧
      ∀P:L[X],q.eval P≠0→ p.eval P=q.eval P*P.derivative→
        (q.eval P).rootMultiplicity x≤ B→
        9425*(q.eval P).rootMultiplicity x+42256*(if P.eval x=y then 1 else 0)+
          10619*(if 3≤ k then 1 else 0)≤ d.reward (taylor x P) ∧
        d.count (taylor x P)+2*(if P.eval x=y then 1 else 0)≤
          (q.eval P).rootMultiplicity x+4*((if k=0 then 1 else 0)+(if k=1 then 1 else 0)):=by
  obtain ⟨d,r,j,h⟩:=s.make n B a.cap a.fp a.fq a.ex
  have sh:=a.shape
  refine ⟨d,rate_cap d _ k n r cap low sh a.cap,fun v=>j (by omega) (by omega),?_⟩
  intro P qn e b
  obtain ⟨z,u⟩:=h P qn e b
  exact earn_cap _ _ _ k n low sh a.cap _ (fun h=>force h P e) z u

end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Jet49
end
