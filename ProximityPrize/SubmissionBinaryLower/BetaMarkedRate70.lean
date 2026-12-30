import ProximityPrize.SubmissionBinaryLower.BetaLocal0Step63
set_option Elab.async false
set_option linter.all false
section ProofsBetaMarkedRate70
namespace ProximityPrize.SubmissionBinaryLower.ufn.vA
def CPR (p:lK) (r:SK) (h:ℤ) (l:ℕ):Prop:=
 ∀ {k:ℕ} {a H ρ τ y t φ i m:ℤ},YC k l a H ρ τ y t φ i m ->h∣τ ->AJC l a ρ τ y t φ ->
 r.den*(a%2)+r.pen k a<=
 p.eval (8*a+20*ρ-8*τ) H a y τ (W5 h τ) φ+r.node k+(r.i*i+r.m*m)
def unn:SK:=⟨8990289,4494195,4447079,441041,121443,0,359824⟩
def un9:SK:=⟨8990289,4494195,4447079,441041,242886,0,359824⟩
def upR:SK:=⟨8990289,4494195,4447079,441041,0,0,359824⟩
def C6t (W n0 n1 v den E i m:ℤ):Prop:=
 ∀ z:ℤ,i<=2*z ->(i<=z \/45000<=z) ->
 SK.RA un9 4330437 W n0 n1 v den E z m
theorem C6t.single {W n0 n1 v den E i m:ℤ}
 (p:SK.RA unn 4330437 W n0 n1 v den E i m):C6t W n0 n1 v den E i m:=by
 intro z h _
 simp only[SK.RA,unn,un9] at p ⊢
 omega
theorem C6t.pair {W n0 n1 v den E i m:ℤ}
 (p:SK.RA un9 4330437 W n0 n1 v den E i m)
 (q:SK.RA upR 4288743 W n0 n1 v den E i m):C6t W n0 n1 v den E i m:=by
 intro z _ hz
 simp only[SK.RA,upR,un9] at p q ⊢
 rcases hz with h|h<;>omega
end ProximityPrize.SubmissionBinaryLower.ufn.vA
end ProofsBetaMarkedRate70
section ProofsBeta9bCosts69
namespace ProximityPrize.SubmissionBinaryLower.ufn.vA
open ubQ.Jet60
set_option maxRecDepth 6500
set_option maxHeartbeats 3800000
theorem u2z {l k:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC k l a H ρ τ y t φ i m) (j:1<=l/\l<=2)
 (dy:8*a+20*ρ-8*τ>=0) (h:0<=H) (lo:0<=y) (hi:y<=1)
 (pl:-1<=φ) (Qm:8<=τ):
 2*τ-a-y-ρ-t-4<=4*φ:=by
 have ha:=s.ha
 have tt:=s.ADk
 have nt:0<=t:=by omega
 have ZI:=s.A9G (by omega) Qm
 have bp:0<=ufA a ρ τ y t:=by
  unfold ufA
  clear * - ha dy tt Qm h lo hi
  omega
 by_cases neg:a+y+ρ-2*τ<0
 .rcases (show l=1\/l=2 by omega) with ll|ll
  .have MO:=ZI.one ll neg
   clear * - MO nt bp pl
   omega
  .have MO:=ZI.two ll
   unfold AT2 AIO at MO
   clear * - MO nt bp pl
   omega
 clear * - pl neg nt
 omega
theorem E12 {k l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:YC k l a H ρ τ y t φ i m) (OA:l=1)
 (lo:-12<=8*a+20*ρ-8*τ) (mh:-1<=H) (yl:0<=y) (yh:y<=1) (pl:-1<=φ)
 (high:8<=τ):2*τ-a-y-ρ-t-1<=φ:=by
 have ha:=s.ha
 have tt:=s.ADk
 have bp:0<=ufA a ρ τ y t:=by
  unfold ufA
  clear * - ha lo high tt mh yl yh
  omega
 by_cases hn:a+y+ρ-2*τ<0
 .have MO:=(s.A9G (by omega) high).one OA hn
  clear * - MO bp tt mh ha yl
  omega
 clear * - pl tt mh ha yl hn
 omega
end ProximityPrize.SubmissionBinaryLower.ufn.vA
end ProofsBeta9bCosts69
section ProofsBetaUniformCore69
section UnitBetaHigh65
namespace ProximityPrize.SubmissionBinaryLower.ufn.vA
open ubQ.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 6000000
def Bum (a H ρ τ:ℤ):Prop:=
 EX9 a ρ τ/\ (12*(-ρ)<=4*a+9 \/20*(-ρ)+3*H<=7*a+16*τ+10)
def u9R (p:lK) (r:SK) (h:ℤ) (l:ℕ):Prop:=
 ∀ {k:ℕ} {a H ρ τ y t φ i m:ℤ},YC k l a H ρ τ y t φ i m ->h∣τ ->
 Bum a H ρ τ ->
 r.den*(a%2)+r.pen k a<=
 p.eval (8*a+20*ρ-8*τ) H a y τ (W5 h τ) φ+r.node k+(r.i*i+r.m*m)
theorem CqB {k l:ℕ} {a H ρ τ y t φ i m D:ℤ}
 (s:YC k l a H ρ τ y t φ i m) (jl:3<=l/\l<=4) (Qm:32<=τ)
 (de:D=8*a+20*ρ-8*τ) (y0:0<=y) (y1:y<=1)
 (OJ:a<=D\/4*a<=D+4*H+16)
 (Qw:Bum a H ρ τ) (lo:-12<=D):
 (a<=D \/4*a<=D+12*y \/4*a<=2*H+D+14*y+4 \/
   (14*a<=10*H+3*D+40*y+20-16*τ/\ 4*a<=3*D+24*τ+45) \/(492<=D/\2*a<=5*D+100)):=by
 have hh:=Oyh s jl Qm de y0 y1 OJ Qw.1
 have AA0:=Qw.2
 clear * - hh AA0 lo y1 de Qm
 rcases hh with h|h|h|h|h
 . exact Or.inl h
 . exact Or.inr (Or.inl h)
 . exact Or.inr (Or.inr (Or.inl h))
 . exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1,by omega⟩)))
 . exact Or.inr (Or.inr (Or.inr (Or.inr h)))
def uka:SK:=⟨7322290,3640208,3965147,771437,155522,39378,942187⟩
end ProximityPrize.SubmissionBinaryLower.ufn.vA
end UnitBetaHigh65
end ProofsBetaUniformCore69
