import ProximityPrize.SubmissionBinaryLower.BetaLocal0Step63
set_option Elab.async false
set_option linter.all false
section ProofsBetaMarkedRate70
namespace ProximityPrize.SubmissionBinaryLower.ufn.Nq
def aSs(p:KP)(r:tK)(h:ℤ)(l:ℕ):Prop:=
 ∀ {k:ℕ}{a H ρ τ y t φ i m:ℤ},Site k l a H ρ τ y t φ i m->h∣τ->aa8 l a ρ τ y t φ ->
 r.den*(a%2)+r.Qi k a<=
 p.eval (8*a+20*ρ-8*τ) H a y τ (BG h τ) φ+r.node k+(r.i*i+r.m*m)
def unn:tK:=⟨8952820,4475430,4446075,448826,119848,0,366176⟩
def un9:tK:=⟨8952820,4475430,4446075,448826,239696,0,366176⟩
def upR:tK:=⟨8952820,4475430,4446075,448826,0,0,366176⟩
def a9z(W n0 n1 v den E i m:ℤ):Prop:=
 ∀ z:ℤ,i<=2*z->(i<=z\/55000<=z) ->
 tK.paid un9 4344041 W n0 n1 v den E z m
theorem a9z.single{W n0 n1 v den E i m:ℤ}
 (p:tK.paid unn 4344041 W n0 n1 v den E i m):a9z W n0 n1 v den E i m:=by
 intro z h _
 simp only[tK.paid,unn,un9] at p ⊢
 omega
theorem a9z.pair{W n0 n1 v den E i m:ℤ}
 (p:tK.paid un9 4344041 W n0 n1 v den E i m)
 (q:tK.paid upR 4293751 W n0 n1 v den E i m):a9z W n0 n1 v den E i m:=by
 intro z _ hz
 simp only[tK.paid,upR,un9] at p q ⊢
 rcases hz with h|h<;>omega
end ProximityPrize.SubmissionBinaryLower.ufn.Nq
end ProofsBetaMarkedRate70
section ProofsBeta9bCosts69
namespace ProximityPrize.SubmissionBinaryLower.ufn.Nq
open ubQ.ajb
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000
theorem u2z{l k:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site k l a H ρ τ y t φ i m)(j:1<=l/\l<=2)
 (dy:8*a+20*ρ-8*τ>=0)(h:0<=H)(lo:0<=y)(hi:y<=1)
 (pl:-1<=φ)(EV:8<=τ) :
 2*τ-a-y-ρ-t-4<=4*φ:=by
 have ha:=s.ha
 have tt:=s.intt
 have nt:0<=t:=by omega
 have law:=s.aoP (by omega) EV
 have bp:0<=Sk a ρ τ y t:=by
  unfold Sk
  clear*-ha dy tt EV h lo hi
  omega
 by_cases neg:a+y+ρ-2*τ<0
 ·rcases(show l=1\/l=2 by omega) with ll|ll
  ·have kO:=law.one ll neg
   clear*-kO nt bp pl
   omega
  ·have kO:=law.two ll
   unfold afN XB at kO
   clear*-kO nt bp pl
   omega
 clear*-pl neg nt
 omega
theorem b94{k l:ℕ}{a H ρ τ y t φ i m:ℤ}
 (s:Site k l a H ρ τ y t φ i m)(lev:l=1)
 (lo:-12<=8*a+20*ρ-8*τ)(mh:-1<=H)(yl:0<=y)(yh:y<=1)(pl:-1<=φ)
 (high:8<=τ):2*τ-a-y-ρ-t-1<=φ:=by
 have ha:=s.ha
 have tt:=s.intt
 have bp:0<=Sk a ρ τ y t:=by
  unfold Sk
  clear*-ha lo high tt mh yl yh
  omega
 by_cases hn:a+y+ρ-2*τ<0
 ·have kO:=(s.aoP (by omega) high).one lev hn
  clear*-kO bp tt mh ha yl
  omega
 clear*-pl tt mh ha yl hn
 omega
end ProximityPrize.SubmissionBinaryLower.ufn.Nq
end ProofsBeta9bCosts69
section ProofsBetaUniformCore69
section UnitBetaHigh65
namespace ProximityPrize.SubmissionBinaryLower.ufn.Nq
open ubQ.ajb
set_option maxRecDepth 7000
set_option maxHeartbeats 6000000
def aAa(a H ρ τ:ℤ):Prop:=
 cel a ρ τ /\ (12*(-ρ)<=4*a+9\/20*(-ρ)+3*H<=7*a+16*τ+10)
def u9R(p:KP)(r:tK)(h:ℤ)(l:ℕ):Prop:=
 ∀ {k:ℕ}{a H ρ τ y t φ i m:ℤ},Site k l a H ρ τ y t φ i m->h∣τ ->
 aAa a H ρ τ ->
 r.den*(a%2)+r.Qi k a<=
 p.eval (8*a+20*ρ-8*τ) H a y τ (BG h τ) φ+r.node k+(r.i*i+r.m*m)
theorem a2t{k l:ℕ}{a H ρ τ y t φ i m D:ℤ}
 (s:Site k l a H ρ τ y t φ i m)(jl:3<=l/\l<=4)(EV:32<=τ)
 (de:D=8*a+20*ρ-8*τ)(y0:0<=y)(y1:y<=1)
 (Bk:a<=D\/4*a<=D+4*H+16)
 (OY:aAa a H ρ τ)(lo:-12<=D) :
 (a<=D\/4*a<=D+12*y\/4*a<=2*H+D+14*y+4 \/
   (14*a<=10*H+3*D+40*y+20-16*τ /\ 4*a<=3*D+24*τ+45)\/(492<=D/\2*a<=5*D+100)):=by
 have hh:=i5T s jl EV de y0 y1 Bk OY.1
 have avK:=OY.2
 clear*-hh avK lo y1 de EV
 rcases hh with h|h|h|h|h
 ·exact Or.inl h
 ·exact Or.inr (Or.inl h)
 ·exact Or.inr (Or.inr (Or.inl h))
 ·exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1,by omega⟩)))
 ·exact Or.inr (Or.inr (Or.inr (Or.inr h)))
def uka:tK:=⟨7335158,3646831,3960105,771695,154509,38998,942506⟩
end ProximityPrize.SubmissionBinaryLower.ufn.Nq
end UnitBetaHigh65
end ProofsBetaUniformCore69
