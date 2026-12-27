import ProximityPrize.SubmissionBinaryLower.StrongExtraG72
set_option linter.all false
set_option maxHeartbeats 4200000
set_option maxRecDepth 6300
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
open B6407NativePlace

variable {H G t z L xT yT yW yV a r w i : ℤ}
variable {mode : FifthJet.Branch} {sel : FifthJet.Trial}

def firstTrial72 : FifthJet.Trial → ℤ
 | .psi => -3
 | _ => -6

def minusTrial72 : FifthJet.Trial → ℤ
 | .psi => -2
 | _ => -6

private theorem trialZero72 (hh:0<H) (u:Zero (TSpec62 sel) H t z L xT yW):
 (t=0 → (TSpec62 sel).zero*H≤yW) ∧ (4*t=H → firstTrial72 sel*H≤yW) ∧
 (2*H≤4*t → -6*H≤yW) ∧ (4*t= -H → minusTrial72 sel*H≤yW) ∧
 (4*t≤ -2*H → -6*H+(TSpec62 sel).penalty*(4*t)≤yW):=by
 cases sel <;> simp only[Zero,TSpec62,psiSpec,auxSpec,skipSpec,firstTrial72,minusTrial72,
  zero_mul,one_mul,add_zero] at u ⊢ <;> omega

private theorem derivativeZero72 (hh:0<H) (v:Zero (jetSpec72 mode) H t z L xT yV):
 (t=0 → 0≤yV) ∧ (4*t=H → (jetSpec72 mode).one*H≤yV) ∧
 (2*H≤4*t → (jetSpec72 mode).low*H≤yV) ∧ (4*t= -H → (jetSpec72 mode).minus*H≤yV) ∧
 (4*t≤ -2*H → (jetSpec72 mode).low*H≤yV):=by
 cases mode <;> simp only[Zero,jetSpec72,skipSpec,zero_mul,add_zero] at v ⊢ <;> omega

theorem triZero72 (hh:0<H) (cost:Mode53.g.zero H t z L xT yT)
 (u:Zero (TSpec62 sel) H t z L xT yW) (v:Zero (jetSpec72 mode) H t z L xT yV) :
 (t=0∧0≤L∧0≤xT∧0≤yT∧(TSpec62 sel).zero*H≤yW∧0≤yV) ∨
 (4*t=H∧ -4*H≤yT∧firstTrial72 sel*H≤yW∧(jetSpec72 mode).one*H≤yV) ∨
 (4*t=2*H∧ -8*H≤yT∧ -6*H≤yW∧(jetSpec72 mode).low*H≤yV) ∨
 (3*H≤4*t∧ -12*H≤yT∧ -6*H≤yW∧(jetSpec72 mode).low*H≤yV) ∨
 (4*t= -H∧ -3*H≤yT∧minusTrial72 sel*H≤yW∧(jetSpec72 mode).minus*H≤yV) ∨
 (4*t≤ -2*H∧3*(4*t)≤yT∧ -6*H+(TSpec62 sel).penalty*(4*t)≤yW∧(jetSpec72 mode).low*H≤yV):=by
 obtain ⟨u0,u1,u2,um,un⟩:=trialZero72 hh u
 obtain ⟨v0,v1,v2,vm,vn⟩:=derivativeZero72 hh v
 rcases cost with ⟨h,l,x,y⟩|⟨h,y⟩|⟨h,y⟩|⟨h,y⟩|⟨h,y⟩
 ·exact .inl ⟨h,l,x,y,u0 h,v0 h⟩
 ·exact .inr (.inl ⟨h,y,u1 h,v1 h⟩)
 ·exact .inr (.inr (.inl ⟨h,y,u2 h.ge,v2 h.ge⟩))
 ·have q:2*H≤4*t:=by omega
  exact .inr (.inr (.inr (.inl ⟨h,y,u2 q,v2 q⟩)))
 ·right;right;right;right
  have two:4*t= -H ∨ 4*t≤ -2*H:=by unfold Zero at u;clear * - u h hh;omega
  rcases two with q|q
  ·exact .inl ⟨q,by omega,um q,vm q⟩
  ·exact .inr ⟨q,y,un q,vn q⟩

private theorem nearSteps72 {d:Spec} (hh:0<H)
 (order:d.near1*H≤d.near2*H∧d.near2*H≤d.near3*H∧d.near3*H≤d.near4*H)
 (cost:Near d G H a r w i L xT yT):
 ∃ M:ℤ,(4*(a+2*G-w-r)≤M∨4*G-2*(r+i)≤M) ∧
 M-H≤L∧M-2*H≤xT∧(4*G-H<M → 4*G≤L∧4*G≤M)∧(G≠H → d.rest*H+d.multi*M≤yT) ∧
 (G=H → d.near1*H≤yT ∧ (H<M → 2*H≤L ∧ 0≤xT ∧ d.near2*H≤yT) ∧
 (2*H<M → 2*H≤L ∧ H≤xT ∧ d.near3*H≤yT) ∧ (3*H<M → 4*H≤L ∧ 3*H≤xT ∧ d.near4*H≤yT)):=by
 obtain ⟨M,k,l,x,c,q,b⟩:=cost
 refine ⟨M,k,l,x,c,q,fun h => ?_⟩
 have hb:=b h
 clear * - hb order hh
 omega

theorem triNear72 (hh:0<H) (step:G=H∨2*H≤G)
 (cost:Near Mode53.g.spec G H a r w i L xT yT)
 (u:Near (TSpec62 sel) G H a r w i L xT yW) (v:Near (jetSpec72 mode) G H a r w i L xT yV):
 ∃ M:ℤ,(4*(a+2*G-w-r)≤M∨4*G-2*(r+i)≤M) ∧
 M-H≤L∧M-2*H≤xT∧(M≤4*G-H∨4*G≤L∧4*G≤M)∧
 (G=H∨ -3*H+3*M≤yT∧(TSpec62 sel).rest*H+(TSpec62 sel).multi*M≤yW∧(jetSpec72 mode).rest*H≤yV) ∧
 (2*H≤G∨
 (M≤H∧ -5*H≤yT∧(jetSpec72 mode).near1*H≤yV∧(TSpec62 sel).near1*H≤yW)∨
 (M≤2*H∧2*H≤L∧0≤xT∧2*H≤yT∧(jetSpec72 mode).near2*H≤yV∧(TSpec62 sel).near2*H≤yW)∨
 (M≤3*H∧2*H≤L∧H≤xT∧9*H≤yT∧(jetSpec72 mode).near3*H≤yV∧(TSpec62 sel).near3*H≤yW)∨
 (4*H≤L∧3*H≤xT∧9*H≤yT∧(jetSpec72 mode).near4*H≤yV∧(TSpec62 sel).near4*H≤yW)):=by
 obtain ⟨M,km,lm,xm,cm,qm,bm⟩:=nearSteps72 hh (by simp only[Mode53.spec,gSpec45];omega) cost
 obtain ⟨N,kn,ln,xn,cn,qn,bn⟩:=nearSteps72 hh
  (by cases sel <;> simp only[TSpec62,psiSpec,auxSpec,skipSpec] <;> omega) u
 obtain ⟨Q,kq,lq,xq,cq,qq,bq⟩:=nearSteps72 hh
  (by cases mode <;> simp only[jetSpec72,skipSpec] <;> omega) v
 let J:=min M (min N Q)
 have jm:J≤M:=min_le_left _ _
 have jn:J≤N:=le_trans (min_le_right _ _) (min_le_left _ _)
 have jq:J≤Q:=le_trans (min_le_right _ _) (min_le_right _ _)
 refine ⟨J,?_,by omega,by omega,?_,?_,?_⟩
 ·unfold J;clear * - km kn kq;omega
 ·by_cases eq:J≤4*G-H
  ·exact .inl eq
  have um:=cm (by omega)
  have un:=cn (by omega)
  have uq:=cq (by omega)
  exact .inr ⟨um.1,le_min um.2 (le_min un.2 uq.2)⟩
 ·by_cases eq:G=H
  ·exact .inl eq
  have q: -3*H+3*M≤yT:=qm eq
  have qu:0≤(TSpec62 sel).multi:=by cases sel <;> decide
  have qv:(jetSpec72 mode).multi=0:=by cases mode <;> rfl
  refine .inr ⟨by omega,(add_le_add_right (mul_le_mul_of_nonneg_left jn qu) _).trans (qn eq),?_⟩
  simpa only[qv,zero_mul,add_zero] using qq eq
 ·rcases step with s|s
  ·right
   obtain ⟨m0,m1,m2,m3⟩:=bm s
   obtain ⟨n0,n1,n2,n3⟩:=bn s
   obtain ⟨q0,q1,q2,q3⟩:=bq s
   by_cases e:J≤H
   ·exact .inl ⟨e,m0,q0,n0⟩
   by_cases f:J≤2*H
   ·obtain ⟨l,x,y⟩:=m1 (by omega)
    exact .inr (.inl ⟨f,l,x,y,(q1 (by omega)).2.2,(n1 (by omega)).2.2⟩)
   by_cases g:J≤3*H
   ·obtain ⟨l,x,y⟩:=m2 (by omega)
    exact .inr (.inr (.inl ⟨g,l,x,y,(q2 (by omega)).2.2,(n2 (by omega)).2.2⟩))
   obtain ⟨l,x,y⟩:=m3 (by omega)
   exact .inr (.inr (.inr ⟨l,x,y,(q3 (by omega)).2.2,(n3 (by omega)).2.2⟩))
  ·exact .inl s

private theorem mainSteps72 {d:Spec} (hh:0<H) (m:Main d H t L xT yT) :
 (4*t=0*H → d.main0*H≤yT) ∧
 (4*t=1*H → d.main1*H≤yT) ∧
 (4*t=2*H → d.main2*H≤yT) ∧
 (4*t=3*H → d.main3*H≤yT) ∧
 (4*t=4*H → d.main4*H≤yT) ∧
 (4*t=5*H → d.main5*H≤yT) ∧
 (4*t=6*H → d.main6*H≤yT) ∧
 (7*H≤4*t → d.main7*H≤yT):=by
 unfold Main at m
 omega

def threeTrial72 (mode:FifthJet.Branch) (sel:FifthJet.Trial) : ℤ :=
 match sel,mode with
 | .psi,.d => -3
 | _,_ => (TSpec62 sel).main3

theorem triMain72 (hh:0<H) (step:G=H∨2*H≤G)
 (cost:Mode53.g.main H t G L xT yT)
 (ru:2*H≤G → (TSpec62 sel).rest*H≤yW) (mu:G=H → Main (TSpec62 sel) H t L xT yW)
 (rv:2*H≤G → (jetSpec72 mode).rest*H≤yV) (mv:G=H → Main (jetSpec72 mode) H t L xT yV)
 (three:mode=.d → sel=.psi → G=H → 4*t=3*H → -3*H≤yW) :
 (2*H≤G∧ -3*H≤yT∧(TSpec62 sel).rest*H≤yW∧(jetSpec72 mode).rest*H≤yV) ∨
 (G=H∧4*t=0*H∧0≤L∧ -H≤xT∧ -12*H≤yT∧(jetSpec72 mode).main0*H≤yV∧(TSpec62 sel).main0*H≤yW) ∨
 (G=H∧4*t=1*H∧0≤xT∧ -12*H≤yT∧(jetSpec72 mode).main1*H≤yV∧(TSpec62 sel).main1*H≤yW) ∨
 (G=H∧4*t=2*H∧0≤L∧ -9*H≤yT∧(jetSpec72 mode).main2*H≤yV∧(TSpec62 sel).main2*H≤yW) ∨
 (G=H∧4*t=3*H∧ -6*H≤yT∧(jetSpec72 mode).main3*H≤yV∧threeTrial72 mode sel*H≤yW) ∨
 (G=H∧4*t=4*H∧0≤L∧ -H≤xT∧ -3*H≤yT∧(jetSpec72 mode).main4*H≤yV∧(TSpec62 sel).main4*H≤yW) ∨
 (G=H∧4*t=5*H∧0≤xT∧0*H≤yT∧(jetSpec72 mode).main5*H≤yV∧(TSpec62 sel).main5*H≤yW) ∨
 (G=H∧4*t=6*H∧0≤L∧ -4*H≤yT∧(jetSpec72 mode).main6*H≤yV∧(TSpec62 sel).main6*H≤yW) ∨
 (G=H∧4*t=7*H∧ -8*H≤yT∧(jetSpec72 mode).main7*H≤yV∧(TSpec62 sel).main7*H≤yW) ∨
 (G=H∧8*H≤4*t∧ -12*H≤yT∧(jetSpec72 mode).main7*H≤yV∧(TSpec62 sel).main7*H≤yW):=by
 obtain ⟨rest,_,_,one,se⟩:=cost
 rcases step with eq|mult
 ·right
  obtain ⟨u0,u1,u2,u3,u4,u5,u6,u7⟩:=mainSteps72 hh (mu eq)
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7⟩:=mainSteps72 hh (mv eq)
  have ut (q:4*t=3*H):threeTrial72 mode sel*H≤yW:=by
   cases mode <;> cases sel <;> first | exact u3 q | exact three rfl rfl eq q
  rcases one eq with ⟨q,l,x,y⟩|⟨q,x,y⟩|⟨q,l,y⟩|⟨q,y⟩|⟨q,l,x,y⟩|⟨q,x,y⟩|⟨q,l,y,_⟩|⟨q,y⟩
  ·exact .inl ⟨eq,q,l,x,y,v0 q,u0 q⟩
  ·right;exact .inl ⟨eq,q,x,y,v1 q,u1 q⟩
  ·right;right;exact .inl ⟨eq,q,l,y,v2 q,u2 q⟩
  ·right;right;right;exact .inl ⟨eq,q,y,v3 q,ut q⟩
  ·right;right;right;right;exact .inl ⟨eq,q,l,x,y,v4 q,u4 q⟩
  ·right;right;right;right;right;exact .inl ⟨eq,q,x,y,v5 q,u5 q⟩
  ·right;right;right;right;right;right;exact .inl ⟨eq,q,l,y,v6 q,u6 q⟩
  ·right;right;right;right;right;right;right
   rcases se eq q with ⟨e,z⟩|e
   ·exact .inl ⟨eq,e,z,v7 q,u7 q⟩
   ·exact .inr ⟨eq,e,y,v7 q,u7 q⟩
 ·exact .inl ⟨mult,rest mult,ru mult,rv mult⟩

theorem TriEligible72.toMix {P C:ℤ} {d:Line53} (pr:TriEligible72 .e sel P d C 0):
 MixEligible62 sel P d C:=by
 obtain ⟨pn,pp,pl,valid⟩:=pr
 refine ⟨pn,pp,pl,?_⟩
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev div zero cost wu
  have hh:=h.q.hH
  have wv:Zero (jetSpec72 .e) H (k-r+w) z L xT (4*H):=by
   unfold Zero at wu
   simp only[Zero,jetSpec72]
   clear * - wu hh
   omega
  simpa only[zero_mul,add_zero] using valid.zero h lev div zero cost wu wv
 ·intro k r e w a H g c b v i p T u z L xT yT yW h lev div gh isrc we ff fx cost wu
  have hh:=h.q.hH
  simpa only[zero_mul,add_zero] using valid.far (yV:=4*H) h lev div gh isrc we ff fx cost wu
   (by simp only[jetSpec72,zero_mul,add_zero];omega)
 ·intro k r e w a H g c b v i p T u z L xT yT yW h lev gh isrc nk nw nr nl nx cost wu
  have hh:=h.q.hH
  have wv:Near (jetSpec72 .e) g H a r w i L xT (4*H):=by
   obtain ⟨M,km,lm,xm,cm,_,bm⟩:=cost
   refine ⟨M,km,lm,xm,cm,?_,?_⟩
   ·intro _
    simp only[jetSpec72,zero_mul,add_zero]
    omega
   ·intro eq
    have q:=bm eq
    simp only[jetSpec72]
    clear * - q hh
    omega
  simpa only[zero_mul,add_zero] using valid.near h lev gh isrc nk nw nr nl nx cost wu wv
   (by intro eq;cases eq)
 ·intro k r e w a H g c b v i p T u z L xT yT yW h lev div high cost ru wu
  have hh:=h.q.hH
  have wv:g=H → Main (jetSpec72 .e) H (k-r+w) L xT (4*H):=by
   intro eq
   have q:=cost.2.2.2.1 eq
   unfold Main at q
   simp only[Main,jetSpec72,and_true]
   clear * - q hh
   omega
  simpa only[zero_mul,add_zero] using valid.main h lev div high cost ru wu
   (by intro _;simp only[jetSpec72];omega) wv (by intro eq;cases eq) (by intro eq;cases eq)

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
