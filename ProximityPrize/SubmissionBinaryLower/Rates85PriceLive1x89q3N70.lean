import Mathlib.Tactic.Linarith
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85AlignCore85
import ProximityPrize.SubmissionBinaryLower.Rates85CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
import ProximityPrize.SubmissionBinaryLower.Rates85TMoveShape69
set_option Elab.async false
set_option linter.all false
noncomputable section
open ProximityPrize.SubmissionBinaryLower.uiD
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem uBh3:MixRules62 .psi 32 ⟨1612758065,1132327567,-1587228403,374834672,919831687,1294650360,-285366441,0,89087572,5000,28983862,41669583,-512144064,100,60867585,0,17707771⟩ 18218297:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d3:=h.q.he.1
  have d4:=h.q.hc
  have d5:=h.bi
  have d6:=h.q.hL
  have d7:=h.q.hr
  have d8:=h.cz
  have d9:=h.q.hv.2
  have e0:=h.q.hv.1
  have e1:=h.pay.pole.1
  have e2:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨J,Q,b7,c7⟩|⟨J,Q⟩|⟨J,Q⟩|⟨J,Q⟩|⟨J,Q⟩
  ·rcases uqn (mix) J (by decide) with ⟨O,K,B,a7⟩|⟨O,K,B,a7,c1⟩;linarith only[d4,d3,h.q.hi,d7,d5,d8,e2,e1,uk,ezr,erz,kwz,Q,c7,a7];linarith only[d4,d3,h.q.hi,d7,d5,e2,e1,uk,ezr,erz,kwz,Q,c7,a7,c1]
  ·rcases uhz (mix) J (by decide) with ⟨O,K⟩|⟨O,K,B⟩
   ·rcases h.noGPay with F|⟨F,s⟩|F
    ·rcases h.ucJ with ⟨D,N⟩|⟨D,N⟩|⟨D,N,l,V⟩|⟨D,N,l,V⟩|⟨D,N,l,V⟩|⟨D,N,l,V⟩|⟨D,N,l,V⟩
     ·rcases h.cash67 with I|⟨I,a0⟩;linarith only[D,I];linarith only[d4,d6,d3,e0,d7,h.q.ha,d5,d8,e2,ezr,erz,J,Q,K,F,a0]
     ·linarith only[d4,d6,d3,e0,d9,h.so,d8,h.limit,e2,ut,J,Q,K,F,D,N]
     ·rcases h.ucM with I|I|I|I|⟨I,a0⟩|I|I|I;linarith only[D,I];linarith only[N,I];linarith only[d4,d6,d3,e0,d7,d5,d8,ut,erz,J,Q,K,D,l,V,I];linarith only[d4,d6,d3,e0,d9,d7,d5,d8,h.limit,ut,erz,J,Q,K,D,I];linarith only[d4,d6,d3,d9,d7,d5,d8,h.limit,ut,erz,J,Q,K,D,I,a0];linarith only[d4,d6,d3,e0,d9,d7,d5,d8,ut,erz,J,Q,K,D,l,I];linarith only[d4,d6,d3,e0,d9,d7,d5,d8,h.limit,ut,erz,J,Q,K,D,I];linarith only[d4,d6,d3,e0,d9,d7,d5,d8,h.limit,ut,erz,J,Q,K,D,I]
     ·rcases h.ucM with I|I|I|I|⟨I,a0⟩|I|I|I;linarith only[D,I];linarith only[N,I];linarith only[d4,d6,d3,d7,d5,d8,e1,un,ezr,erz,J,Q,K,F,V,I];linarith only[d4,d6,d3,e0,d9,d7,d5,d8,h.limit,ut,erz,J,Q,K,D,I];linarith only[d4,d6,d3,e0,d9,d7,d5,d8,h.limit,ut,erz,J,Q,K,D,a0];linarith only[d4,d6,d3,e0,d9,d7,d5,d8,ut,erz,J,Q,K,D,V,I];linarith only[d4,d6,d3,e0,d9,d7,d5,d8,h.limit,ut,erz,J,Q,K,D,I];linarith only[d4,d6,d3,e0,d9,d7,d5,d8,h.limit,ut,erz,J,Q,K,D,I]
     ·linarith only[d4,d6,d3,e0,d9,d7,d5,d8,ut,erz,J,Q,K,D,l,V]
     ·rcases h.ufO D N with ⟨I,alignedPay⟩|⟨⟨I,a0⟩,alignedPay⟩|⟨I,alignedPay⟩|⟨I,alignedPay⟩|⟨I,alignedPay⟩;rcases alignedPay with S|S;linarith only[d4,d6,d3,d7,d5,d8,e1,un,ezr,J,Q,K,F,V,I,S];linarith only[d4,d6,d3,e0,d9,d7,d5,d8,h.limit,ut,erz,J,Q,K,D,S];rcases alignedPay with S|⟨S,a3⟩;linarith only[d4,d6,d3,d7,d5,d8,e1,un,ezr,J,Q,K,F,V,I,S];linarith only[d4,d6,d3,e0,d9,d7,d5,d8,h.limit,ut,erz,J,Q,K,D,a3];linarith only[d4,d6,d3,e0,d9,d7,d5,d8,ut,erz,J,Q,K,D,V,I];rcases alignedPay with S|S;linarith only[d4,d6,d3,d7,d5,d8,e1,un,ezr,J,Q,K,F,V,I,S];linarith only[d4,d6,d3,e0,d9,d7,d5,d8,h.limit,ut,erz,J,Q,K,D,S];rcases alignedPay with S|S;linarith only[d4,d6,d3,d7,d5,d8,e1,un,ezr,J,Q,K,F,V,I,S];linarith only[d4,d6,d3,e0,d9,d7,d5,d8,h.limit,ut,erz,J,Q,K,D,S]
     ·rcases h.vCases with I|⟨I,a0,a4,c3,c4,c9⟩
      ·rcases h.ufO D N with ⟨S,alignedPay⟩|⟨⟨S,a3⟩,alignedPay⟩|⟨S,alignedPay⟩|⟨S,alignedPay⟩|⟨S,alignedPay⟩;rcases alignedPay with j|j;linarith only[d4,d6,d3,d7,d5,d8,ut,erz,J,Q,K,F,D,V,I,j];linarith only[d4,d6,d3,e0,d9,d7,d5,d8,h.limit,ut,erz,J,Q,K,D,j];rcases alignedPay with j|⟨j,a9⟩;linarith only[d4,d6,d3,d7,d5,d8,ut,erz,J,Q,K,F,D,V,I,j];linarith only[d4,d6,d3,e0,d9,d7,d5,d8,h.limit,ut,erz,J,Q,K,D,a9];linarith only[d4,d6,d3,e0,d9,d7,d5,d8,ut,erz,J,Q,K,D,V,S];rcases alignedPay with j|j;linarith only[d4,d6,d3,d7,d5,d8,ut,erz,J,Q,K,F,D,V,I,j];linarith only[d4,d6,d3,e0,d9,d7,d5,d8,h.limit,ut,erz,J,Q,K,D,j];rcases alignedPay with j|j;linarith only[d4,d6,d3,d7,d5,d8,ut,erz,J,Q,K,F,D,V,I,j];linarith only[d4,d6,d3,e0,d9,d7,d5,d8,h.limit,ut,erz,J,Q,K,D,j]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv I
       linarith only[d3,d9,J,F,l,I,vr,vw]
    ·rcases h.cash67 with D|⟨D,N⟩;linarith only[F,D];linarith only[d4,d6,d3,e0,d7,d5,d8,e2,h.pay.floor,av,ezr,erz,J,Q,K,N]
    ·rcases h.ucJ with ⟨D,N⟩|⟨D,N⟩|⟨D,N,l,V⟩|⟨D,N,l,V⟩|⟨D,N,l,V⟩|⟨D,N,l,V⟩|⟨D,N,l,V⟩
     ·rcases h.cash67 with I|⟨I,a0⟩;linarith only[D,I];linarith only[d4,d6,d3,e0,d9,h.q.ha,d5,d8,ezr,erz,az,J,Q,K,F,a0]
     ·linarith only[d4,d6,d3,d9,d5,d8,h.limit,e1,un,uv,ezr,J,Q,K,F,N]
     ·rcases h.ucM with I|I|I|I|⟨I,a0⟩|I|I|I;linarith only[D,I];linarith only[N,I];linarith only[d4,d6,d3,e0,d7,d5,d8,ut,erz,J,Q,K,D,l,V,I];linarith only[d4,d6,d3,e0,d9,d7,d5,d8,h.limit,ut,erz,J,Q,K,D,I];linarith only[d4,d6,d3,d9,d7,d5,d8,h.limit,e1,ut,ezr,erz,J,Q,K,I];linarith only[d4,d6,d3,e0,d9,d7,d5,d8,ut,erz,J,Q,K,D,l,I];linarith only[d4,d6,d3,e0,d9,d7,d5,d8,h.limit,ut,erz,J,Q,K,D,I];linarith only[d4,d6,d3,e0,d9,d7,d5,d8,h.limit,ut,erz,J,Q,K,D,I]
     ·rcases h.ucM with I|I|I|I|⟨I,a0⟩|I|I|I;linarith only[D,I];linarith only[N,I];linarith only[d4,d6,d3,h.q.hi,d7,d5,d8,e1,un,ezr,erz,J,Q,K,V,I];linarith only[d4,d6,d3,e0,d9,d7,d5,d8,h.limit,ut,erz,J,Q,K,D,I];linarith only[d4,d6,d3,e0,d9,d7,d5,d8,h.limit,ut,erz,J,Q,K,D,a0];linarith only[d4,d6,d3,e0,d9,d7,d5,d8,ut,erz,J,Q,K,D,V,I];linarith only[d4,d6,d3,e0,d9,d7,d5,d8,h.limit,ut,erz,J,Q,K,D,I];linarith only[d4,d6,d3,e0,d9,d7,d5,d8,h.limit,ut,erz,J,Q,K,D,I]
     ·linarith only[d4,d6,d3,e0,d9,d7,d5,d8,ut,erz,J,Q,K,D,l,V]
     ·rcases h.vCases with I|⟨I,a0,a4,c3,c4,c9⟩
      ·rcases h.ufO D N with ⟨S,alignedPay⟩|⟨⟨S,a3⟩,alignedPay⟩|⟨S,alignedPay⟩|⟨S,alignedPay⟩|⟨S,alignedPay⟩;rcases alignedPay with j|j;linarith only[d4,d6,d3,e0,d7,d5,d8,ut,erz,J,Q,K,D,V,S,j];linarith only[d4,d6,d3,e0,d9,d7,d5,d8,h.limit,ut,erz,J,Q,K,D,j];rcases alignedPay with j|⟨j,a9⟩;linarith only[d4,d6,d3,d7,d5,d8,ut,erz,J,Q,K,D,I,S,a3,j];linarith only[d4,d6,d3,e0,d9,d7,d5,d8,h.limit,ut,erz,J,Q,K,D,a9];linarith only[d4,d6,d3,e0,d9,d7,d5,d8,ut,erz,J,Q,K,D,V,S];rcases alignedPay with j|j;linarith only[d4,d6,d3,d7,d5,d8,ut,erz,J,Q,K,D,V,I,S,j];linarith only[d4,d6,d3,e0,d9,d7,d5,d8,h.limit,ut,erz,J,Q,K,D,j];rcases alignedPay with j|j;linarith only[d4,d6,d3,d7,d5,d8,ut,erz,J,Q,K,D,V,I,S,j];linarith only[d4,d6,d3,e0,d9,d7,d5,d8,h.limit,ut,erz,J,Q,K,D,j]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv I
       linarith only[d4,d6,d3,h.q.hi,d5,d8,e1,J,Q,K,F,V,I,a0,c9,vr]
     ·rcases h.vCases with I|⟨I,a0,a4,c3,c4,c9⟩
      ·rcases h.ufO D N with ⟨S,alignedPay⟩|⟨⟨S,a3⟩,alignedPay⟩|⟨S,alignedPay⟩|⟨S,alignedPay⟩|⟨S,alignedPay⟩;rcases alignedPay with j|j;linarith only[d4,d6,d3,d7,d5,d8,ut,erz,J,Q,K,D,V,I,S,j];linarith only[d4,d6,d3,e0,d9,d7,d5,d8,h.limit,ut,erz,J,Q,K,D,j];rcases alignedPay with j|⟨j,a9⟩;linarith only[d4,d6,d3,d7,d5,d8,ut,erz,J,Q,K,D,V,I,a3,j];linarith only[d4,d6,d3,e0,d9,d7,d5,d8,h.limit,ut,erz,J,Q,K,D,a9];linarith only[d4,d6,d3,e0,d9,d7,d5,d8,ut,erz,J,Q,K,D,V,S];rcases alignedPay with j|j;linarith only[d4,d6,d3,d7,d5,d8,ut,erz,J,Q,K,D,V,I,S,j];linarith only[d4,d6,d3,e0,d9,d7,d5,d8,h.limit,ut,erz,J,Q,K,D,j];rcases alignedPay with j|j;linarith only[d4,d6,d3,d7,d5,d8,ut,erz,J,Q,K,D,V,I,S,j];linarith only[d4,d6,d3,e0,d9,d7,d5,d8,h.limit,ut,erz,J,Q,K,D,j]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv I
       linarith only[d4,d6,d3,h.q.hi,d5,d8,e1,J,Q,K,V,I,a0,c9,vr,vw]
   ·rcases h.noGPay with F|⟨F,s⟩|F;rcases h.ucJ with ⟨D,N⟩|⟨D,N⟩|⟨D,N,l,V⟩|⟨D,N,l,V⟩|⟨D,N,l,V⟩|⟨D,N,l,V⟩|⟨D,N,l,V⟩;rcases h.cash67 with I|⟨I,a0⟩;linarith only[D,I];linarith only[d4,d6,d3,e0,d7,h.q.ha,d5,e2,ezr,erz,J,Q,K,B,F,a0];linarith only[d4,d6,d3,e0,d9,h.so,h.limit,e2,ut,J,Q,K,B,F,D,N];linarith only[d4,d6,d3,e0,d9,d7,d5,h.limit,ut,erz,J,Q,K,B,D,V];linarith only[d4,d6,d3,d9,d7,d5,h.limit,e1,ut,ezr,erz,J,Q,K,B,V];linarith only[d4,d6,d3,e0,d9,d7,d5,ut,erz,J,Q,K,B,D,l,V];linarith only[d4,d6,d3,d9,d7,d5,h.limit,ut,ezr,J,Q,K,B,F,D,V];linarith only[d4,d6,d3,d9,d5,h.limit,e1,un,ezr,erz,J,Q,K,B,F,V];rcases h.cash67 with D|⟨D,N⟩;linarith only[F,D];linarith only[d4,d6,d3,e0,d7,d5,e2,h.pay.floor,av,ezr,erz,J,Q,K,B,N];rcases h.ucJ with ⟨D,N⟩|⟨D,N⟩|⟨D,N,l,V⟩|⟨D,N,l,V⟩|⟨D,N,l,V⟩|⟨D,N,l,V⟩|⟨D,N,l,V⟩;linarith only[d4,d6,d3,e0,d9,d5,av,ezr,erz,az,J,Q,K,B,F,N];linarith only[d4,d6,d3,d9,d5,h.limit,e1,un,uv,ezr,J,Q,K,B,F,N];linarith only[d4,d6,d3,e0,d9,d7,d5,h.limit,ut,erz,J,Q,K,B,D,V];linarith only[d4,d6,d3,d9,d7,d5,h.limit,e1,ut,ezr,erz,J,Q,K,B,V];linarith only[d4,d6,d3,e0,d9,d7,d5,ut,erz,J,Q,K,B,D,l,V];linarith only[d4,d6,d3,d9,d5,h.limit,e1,un,ezr,erz,J,Q,K,B,F,V];linarith only[d4,d6,d3,d9,d5,h.limit,e1,un,ezr,erz,J,Q,K,B,F,V]
  ·obtain ⟨O,K⟩:=ugc (mix) J (by decide)
   rcases h.fix with F|⟨F,s,a6⟩;rcases h.noGPay with D|⟨D,N⟩|D;linarith only[d4,d6,d3,e0,d9,d5,d8,e2,ut,erz,az,J,Q,K,F,D];linarith only[F,D];linarith only[d4,d6,d3,e0,d9,d7,h.q.ha,d5,d8,ut,erz,J,Q,K,F,D];rcases h.cash67 with D|⟨D,N⟩;linarith only[F,D];linarith only[d4,d6,d3,e0,d9,d7,h.q.ha,d5,d8,h.pay.floor,ezr,erz,J,Q,K,N]
  ·rcases h.fix with O|⟨O,K,B⟩
   ·obtain ⟨F,s⟩:=ugT (mix) J (by decide)
    linarith only[d4,d6,d3,e0,d9,d7,d5,d8,ut,rb,erz,J,Q,O,s]
   ·rcases h.cash67 with F|⟨F,s⟩
    ·linarith only[O,F]
    ·obtain ⟨D,N⟩:=ugT (mix) J (by decide)
     linarith only[d4,d6,d3,e0,d9,d7,h.q.ha,d5,d8,h.pay.floor,ezr,erz,J,Q,s,N]
  ·rcases uqo (mix) J (by decide) with ⟨O,K,B⟩|⟨O,K,B⟩|⟨O,K⟩;linarith only[d4,d6,d3,d9,d5,d8,e2,ut,uv,uk,kz,kwz,J,Q,B];linarith only[d4,d6,d3,d9,d5,e2,ut,uv,uk,kz,kwz,J,Q,K,B];linarith only[d4,d6,d3,d9,d5,d8,e2,ut,uv,uk,kz,kwz,Q,O,K]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d3:=h.q.hi
  have d4:=h.bi
  have d5:=h.cz
  have d6:=h.q.hL
  have d7:=h.so
  have d8:=h.pay.pos
  have d9:=h.q.he.1
  have e0:=h.pay.pole.1
  have e1:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨J,Q⟩|⟨J,Q⟩|⟨J,Q,b7⟩|⟨J,Q,b7⟩|⟨J,Q⟩
  ·rcases hf with O|O;rcases ulh (ucN mix hp) J (by decide) with ⟨F,s⟩|⟨F,s,a6⟩;linarith only[d6,d3,h.q.hv.2,h.q.hK,d4,d7,d5,d8,e0,uk,cm,hg,ie,Q,O,s];linarith only[d6,d9,d3,d4,d7,d5,d8,um,ut,cm,hg,ie,Q,O,F,a6];rcases ulh (ucN mix hp) J (by decide) with ⟨F,s⟩|⟨F,s,a6⟩;linarith only[d6,d9,d3,e1,h.q.ha,d4,d7,d5,d8,e0,av,cm,hg,J,Q,O,s];linarith only[d6,d9,d3,e1,h.q.ha,d4,d7,d5,d8,e0,av,cm,hg,J,Q,O,a6]
  ·rcases h.far1 hg more J with O|O
   ·obtain ⟨F,s,a6⟩:=uet (ucN mix hp) J (by decide)
    rcases hf with D|D;linarith only[d6,d9,d3,d4,d7,d5,d8,um,ut,cm,hg,ie,J,Q,a6,D];linarith only[d6,d9,d3,e1,h.q.ha,d4,d7,d5,d8,e0,av,cm,hg,J,Q,a6,D]
   ·rcases hf with F|F
    ·rcases h.bucket hg with D|⟨D,N⟩|⟨D,N⟩|⟨D,N⟩
     ·linarith only[O,D]
     ·obtain ⟨I,a0,a4⟩:=uet (ucN mix hp) J (by decide)
      linarith only[d6,d9,d3,d4,d7,d5,d8,um,ut,ie,J,Q,O,F,N,a4]
     ·obtain ⟨I,a0,a4⟩:=uet (ucN mix hp) J (by decide)
      linarith only[d6,d9,d3,d4,d7,d5,d8,um,ut,ie,J,Q,F,D,N,a4]
     ·obtain ⟨I,a0,a4⟩:=uet (ucN mix hp) J (by decide)
      linarith only[d6,d9,d3,d4,d7,d5,d8,um,ut,ie,J,Q,F,D,N,a4]
    ·rcases h.bucket hg with D|⟨D,N⟩|⟨D,N⟩|⟨D,N⟩
     ·linarith only[O,D]
     ·obtain ⟨I,a0,a4⟩:=uet (ucN mix hp) J (by decide)
      linarith only[d6,d9,d3,e1,h.q.ha,d4,d7,d5,d8,e0,av,J,Q,O,F,N,a4]
     ·obtain ⟨I,a0,a4⟩:=uet (ucN mix hp) J (by decide)
      linarith only[d6,d9,d3,e1,h.q.ha,d4,d7,d5,d8,e0,av,J,Q,F,D,N,a4]
     ·obtain ⟨I,a0,a4⟩:=uet (ucN mix hp) J (by decide)
      linarith only[d6,d9,d3,e1,h.q.ha,d4,d7,d5,d8,e0,av,J,Q,F,D,N,a4]
  ·rcases umh (ucN mix hp) J (by decide) with ⟨O,K,B⟩|⟨O,K⟩;linarith only[d9,d3,d4,d7,d5,d8,um,ut,cm,hg,ie,gr,J,b7,K,B];linarith only[d6,d3,d4,d5,h.pay.floor,um,ut,uv,av,cm,hg,ie,gr,hw,b7,O,K]
  ·obtain ⟨O,K⟩:=uqh (ucN mix hp) J (by decide)
   linarith only[d6,d3,d4,d5,h.pay.floor,um,ut,uv,av,cm,ie,gr,her,hw,J,b7,K]
  ·obtain ⟨O,K⟩:=uqi (ucN mix hp) J (by decide)
   linarith only[d6,d3,d4,d5,h.pay.floor,um,ut,uv,av,cm,ie,gr,her,hw,J,Q,K]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d3:=h.q.he.1
  have d4:=h.q.hi
  have d5:=h.bi
  have d6:=h.so
  have d7:=h.cz
  have d8:=h.pay.pos
  have d9:=h.q.hc
  have e0:=h.pay.pole.1
  have e1:=h.q.ha
  have e2:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain W|W:=h.step hg
  ·specialize eqn2 W
   simp only[ubq,psiSpec] at eqn2
   specialize eqn W
   simp only[Mode53.spec,ubL,ubM] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases uz3 eqn eqn2 um67 ur67 (by decide) with ⟨⟨U,o⟩,eqn2⟩|⟨⟨U,o,a1,b3⟩,eqn2⟩|⟨⟨U,o,a1,b3⟩,eqn2⟩|⟨⟨U,o,a1⟩,eqn2⟩
   ·obtain O|O:=nu2
    ·rcases nu with F|F
     ·obtain ⟨D,N⟩:=eqn2
      linarith only[d9,d3,d4,e2,e1,d5,d6,d7,d8,e0,av,hg,hs,hL,o,O,D,N]
     ·obtain ⟨D,N⟩:=eqn2
      linarith only[d9,d3,d4,d5,d6,d7,d8,um,ut,hg,ie,hs,hL,U,o,F,N]
    ·rcases nu with F|F
     ·obtain ⟨D,N⟩:=eqn2
      linarith only[d9,d3,d4,d5,d6,d7,d8,um,ut,hg,ie,hs,hL,o,O,D,N]
     ·obtain ⟨D,N⟩:=eqn2
      linarith only[d9,d3,d4,d5,d6,d7,d8,um,ut,hg,ie,hs,hL,o,O,D,N]
   ·obtain O|O:=nu2
    ·rcases nu with F|F
     ·obtain ⟨D,N,l,V⟩:=eqn2
      linarith only[d9,d3,d4,e2,e1,d5,d6,d7,d8,e0,av,hg,hs,o,b3,O,D,V]
     ·obtain ⟨D,N,l,V⟩:=eqn2
      linarith only[d9,d3,d4,d5,d6,d7,d8,um,ut,hg,ie,hs,U,o,b3,F,V]
    ·rcases nu with F|F
     ·obtain ⟨D,N,l,V⟩:=eqn2
      linarith only[d9,d3,d4,d5,d6,d7,d8,um,ut,hg,ie,hs,o,b3,O,D,V]
     ·obtain ⟨D,N,l,V⟩:=eqn2
      linarith only[d9,d3,d4,d5,d6,d7,d8,um,ut,hg,ie,hs,o,b3,O,D,V]
   ·obtain O|O:=nu2
    ·rcases nu with F|F
     ·obtain ⟨D,N,l,V⟩:=eqn2
      linarith only[d9,d3,d4,e2,e1,d5,d6,d7,d8,e0,av,hg,hs,o,b3,O,D,V]
     ·obtain ⟨D,N,l,V⟩:=eqn2
      linarith only[d9,d3,d4,e2,e1,d5,d6,d7,d8,e0,av,hg,hs,o,b3,O,D,V]
    ·rcases nu with F|F
     ·obtain ⟨D,N,l,V⟩:=eqn2
      linarith only[d9,d3,d4,e2,e1,d5,d6,d7,d8,e0,av,hg,hs,U,o,b3,F,V]
     ·obtain ⟨D,N,l,V⟩:=eqn2
      linarith only[d9,d3,d4,d5,d6,d7,d8,um,ut,hg,ie,hs,o,b3,O,D,V]
   ·obtain O|O:=nu2
    ·rcases nu with F|F
     ·obtain ⟨D,N,l⟩:=eqn2
      linarith only[d9,d3,d4,e1,d5,d6,d7,d8,e0,un,ur,ie,hs,lmu2,W,a1,O,l]
     ·obtain ⟨D,N,l⟩:=eqn2
      linarith only[d9,d3,d4,e1,d5,d6,d7,d8,e0,un,ur,ie,hs,lmu2,W,a1,O,l]
    ·rcases nu with F|F
     ·obtain ⟨D,N,l⟩:=eqn2
      linarith only[d9,d3,d4,e1,d5,d6,d7,d8,e0,un,ur,ie,hs,lmu,W,a1,F,l]
     ·obtain ⟨D,N,l⟩:=eqn2
      linarith only[d9,d3,d4,d5,d6,d7,d8,e0,un,ur,ie,hs,W,U,a1,l]
  ·have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain O|O:=nu2;rcases nu with F|F;linarith only[d3,d4,e2,e1,d5,d6,d7,d8,e0,av,cm,hs,hL,lmu2,W,y2,y,O,F];linarith only[d3,d4,e1,d5,d6,d7,d8,e0,av,ur,cm,ie,hs,lmu2,W,y2,y,O,F];rcases nu with F|F;linarith only[d3,d4,e2,e1,d5,d6,d7,d8,e0,av,uk,cm,hs,lmu,W,y2,y,O,F];linarith only[d3,d4,d5,d6,d7,d8,e0,ur,cm,ie,hs,rv,lmu2,W,y2,y,O,F]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d3:=h.cz
  have d4:=h.bi
  have d5:=h.q.hc
  have d6:=h.q.he.1
  have d7:=h.q.hv.1
  have d8:=h.q.hL
  have d9:=h.q.hi
  have e0:=h.pay.pos
  have e1:=h.so
  have e2:=h.b0
  have e3:=h.pay.pole.1
  have e4:=h.q.ha
  have e5:=h.q.hv.2
  have e6:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with W|⟨W,b2⟩|⟨W,b2⟩|⟨W,b2⟩
  ·have extra:=mainY W
   simp only[Main,ubq,psiSpec] at extra
   specialize one W
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨U,o,a1,b3⟩|⟨U,o,a1⟩|⟨U,o,a1⟩|⟨U,o⟩|⟨U,o,a1,b3⟩|⟨U,o,a1⟩|⟨U,o,a1,_⟩|⟨U,o⟩
   ·linarith only[d7,e5,e4,e2,e1,hg,hw,high.eq,U]
   ·linarith only[d7,e5,e4,e2,e1,hg,hw,high.eq,U]
   ·obtain ⟨O,K,B⟩:=uqj (extra) U (by decide)
    linarith only[d5,d7,e2,e1,d3,e0,e3,av,hg,ie,la,hw,high.eq,U,o,a1,B]
   ·obtain ⟨O,K⟩:=uqk (extra) U (by decide)
    obtain F|F:=h.byR74 14;obtain D|D:=step53 r 28;linarith only[d7,e5,e4,e2,e1,hg,high.eq,U,D];linarith only[d5,d8,d7,e2,e1,d3,e0,ut,av,hg,la,high.eq,U,o,K,F,D];rcases h.uCases with D|⟨D,N,l,V,b8⟩;linarith only[d5,d8,d6,d9,d4,e1,d3,e0,e3,ie,W,U,o,K,F,D];obtain I|I:=step53 r 30;linarith only[d7,e2,e1,hg,ie,high.eq,U,F,l,I];linarith only[d5,d8,d6,d9,d4,e1,d3,e0,uv,W,U,o,K,D,N,I]
   ·obtain ⟨O,K,B,a7⟩:=uql (extra) U (by decide)
    linarith only[d5,d6,d9,d7,e2,e1,d3,e0,e3,av,hg,la,high.eq,U,o,b3,a7]
   ·obtain ⟨O,K,B⟩:=uqm (extra) U (by decide)
    obtain F|F:=step53 r 22;obtain D|D:=h.byR74 10;linarith only[e6,d7,e5,e4,e2,e1,hg,high.eq,U,D];linarith only[d7,e4,e2,e1,hg,ie,high.eq,U,F,D];rcases h.uCases with D|⟨D,N,l,V,b8⟩;obtain I|I:=h.byR74 11;rcases h.vCases with S|⟨S,a3,b4,b6,c8,d0⟩;linarith only[d5,d8,d9,e2,d3,e0,e3,hg,la,high.eq,U,a1,B,F,D,I,S];linarith only[e6,hg,high.eq,U,I,a3,b6];obtain S|S:=step53 w 42;linarith only[d5,d8,d6,d9,d4,d3,e0,e3,ie,W,U,a1,B,D,I,S];obtain j|j:=step53 k 21;linarith only[d5,d8,d7,e2,e1,d3,e0,e3,ie,W,U,a1,B,D,I,j];linarith only[d5,d8,d9,d4,e1,d3,e0,e3,ie,W,U,a1,B,D,S,j];obtain I|I:=step53 k 21;obtain S|S:=step53 e 0;linarith only[d7,e2,e1,hg,ie,high.eq,U,l,I,S];linarith only[d5,d8,d7,e2,e1,d3,e0,um,hg,high.eq,U,a1,B,N,l,I,S];rcases h.fix with S|⟨S,a3,b4⟩;linarith only[N,S];rcases h.cash67 with j|⟨j,a9⟩;linarith only[N,j];obtain a2|a2:=step53 r 24;linarith only[hg,high.eq,U,l,I,a2];linarith only[d5,d8,d6,d9,d4,d3,e0,um,high.eq,W,U,a1,B,I,a3,a9,a2]
   ·obtain ⟨O,K,B,_⟩:=uiO (extra) U (by decide)
    rcases h.ubv high with ⟨F,s⟩|⟨F,s,a6,a5⟩|⟨F,s,a6,a5⟩|⟨F,s,a6,a5,b9⟩|⟨F,s,a6,a5,b9⟩;rcases h.cash67 with D|⟨D,N⟩;linarith only[F,D];obtain I|I:=h.byR74 10;linarith only[d5,e6,d7,e4,d4,d3,e0,av,lm,high.w2,W,U,o,a1,B,N,I];rcases h.uCases with S|⟨S,a3,b4,b6,c8⟩;obtain j|j:=h.byT74 10;obtain a2|a2:=step53 p 18;obtain a8|a8:=step53 a 1;linarith only[d6,d9,un,high.eq,W,U,N,I,j,a2,a8];obtain b1|b1:=ubS (ubj a) (by decide) 0;linarith only[ay,a8,b1];obtain b5|b5:=step53 k 26;linarith only[d7,un,ie,lm,high.eq,high.w5,W,U,N,j,a2,b5];linarith only[d5,d6,d9,d4,d3,ie,high.eq,W,U,o,a1,B,N,S,j,a2,b5];obtain a8|a8:=step53 k 26;linarith only[d5,d7,d4,d3,ie,high.eq,high.w5,W,U,o,a1,B,N,I,S,j,a8];linarith only[d5,d6,d9,d4,d3,ie,high.eq,W,U,o,a1,B,N,I,S,j,a8];obtain a2|a2:=step53 k 26;linarith only[d5,d7,d4,d3,e0,ie,high.eq,high.w5,W,U,o,a1,B,N,I,S,a2];obtain a8|a8:=step53 T 46;obtain b1|b1:=h.byT74 11;linarith only[d5,d6,d9,d4,d3,ie,high.eq,W,U,o,a1,B,N,I,S,a2,b1];linarith only[un,a8,b1];obtain b1|b1:=h.byT74 11;linarith only[S,a8,b1];linarith only[d5,d6,d9,d4,d3,h.pay.floor,ie,high.eq,W,U,o,a1,B,I,S,a2,b1];obtain j|j:=h.byR74 11;linarith only[d5,d4,d3,e0,uv,ie,lm,high.eq,W,U,o,a1,B,N,S,b4,j];linarith only[d5,d6,d4,d3,h.pay.floor,uv,ie,high.eq,high.w5,W,U,o,a1,B,N,S,j];obtain D|D:=h.byR74 10;linarith only[d5,e6,d7,d4,d3,ut,ie,high.eq,high.w2,W,U,o,a1,B,F,a5,D];obtain I|I:=step53 p 79;rcases h.vCases with S|⟨S,a3,b4,b6,c8,d0⟩;linarith only[d5,d4,d3,ut,ie,high.eq,W,U,o,a1,B,F,s,a5,D,I,S];linarith only[e5,ie,high.eq,W,U,a5,D,I,S,a3];linarith only[d5,d6,d9,d4,d3,ut,ie,high.eq,W,U,o,a1,B,F,s,D,I];rcases h.vCases with D|⟨D,N,l,V,b8,c5⟩;linarith only[d5,d9,e4,d4,d3,ut,lm,high.eq,W,U,o,a1,B,F,s,a5,D];linarith only[e6,d9,high.w2,a6,D,N];linarith only[d5,d6,d7,d4,d3,ut,ie,lm,high.eq,W,U,o,a1,B,F,s,a5];linarith only[d5,d6,d7,d4,d3,ut,ie,lm,high.eq,W,U,o,a1,B,F,s,a5]
   ·rcases se W U with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨O,K⟩:=ued (extra) U (by decide)
     rcases h.ubv high with ⟨F,s⟩|⟨F,s,a6,a5⟩|⟨F,s,a6,a5⟩|⟨F,s,a6,a5,b9⟩|⟨F,s,a6,a5,b9⟩;rcases h.cash67 with D|⟨D,N⟩;linarith only[F,D];linarith only[d5,d8,d6,d9,d4,d3,h.pay.floor,av,ie,lm,high.eq,high.w2,W,U,y7,K,N];linarith only[d5,d8,d6,d7,d4,d3,ut,ie,high.eq,high.w2,W,U,y7,K,F,s,a5];linarith only[d5,d8,d9,d4,d3,ut,ie,lm,high.w2,high.w5,W,U,y7,K,F,s,a5];linarith only[d5,d8,d6,d7,d4,d3,ut,ie,lm,high.eq,W,U,y7,K,F,s,a5];linarith only[d5,d8,d6,d7,d4,d3,ut,ie,lm,high.eq,W,U,y7,K,F,s,a5]
    ·rcases h.ubv high with ⟨O,K⟩|⟨O,K,B,a7⟩|⟨O,K,B,a7⟩|⟨O,K,B,a7,c1⟩|⟨O,K,B,a7,c1⟩
     ·rcases h.cash67 with F|⟨F,s⟩
      ·linarith only[O,F]
      ·obtain ⟨D,N⟩:=ued (extra) U (by decide)
       linarith only[d5,d8,d6,d9,d4,d3,h.pay.floor,av,ie,lm,high.eq,high.w2,W,o,ge8,s,N]
     ·obtain ⟨F,s⟩:=ued (extra) U (by decide)
      linarith only[d5,d8,d6,d7,d4,d3,ut,ie,high.eq,high.w2,W,o,ge8,O,K,a7,s]
     ·obtain ⟨F,s⟩:=ued (extra) U (by decide)
      linarith only[d5,d8,d9,d4,d3,ut,ie,lm,high.w2,high.w5,W,o,ge8,O,K,a7,s]
     ·obtain ⟨F,s⟩:=ued (extra) U (by decide)
      linarith only[d5,d8,d6,d7,d4,d3,ut,ie,lm,high.eq,W,o,ge8,O,K,a7,s]
     ·obtain ⟨F,s⟩:=ued (extra) U (by decide)
      linarith only[d5,d8,d6,d7,d4,d3,ut,ie,lm,high.eq,W,o,ge8,O,K,a7,s]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb2 W with O|⟨O,K⟩|O;linarith only[d8,d6,d9,d7,e2,e1,d3,e0,e3,av,la,high.eq,W,b2,y,y2,O];linarith only[d6,d9,d7,e2,e1,d3,e0,e3,av,la,high.eq,W,b2,y,y2,O,K];rcases h.ubv high with ⟨F,s⟩|⟨F,s,a6,a5⟩|⟨F,s,a6,a5⟩|⟨F,s,a6,a5,b9⟩|⟨F,s,a6,a5,b9⟩;linarith only[d8,d6,d9,d4,d3,e0,av,ie,lm,high.eq,high.w2,W,b2,y,y2,O,s];linarith only[d8,d6,d7,d4,d3,ut,ie,high.eq,high.w2,W,b2,y,y2,O,F,s,a5];linarith only[d8,d9,d4,d3,e0,ut,lm,high.eq,high.w2,W,b2,y,y2,O,F,s,a5];linarith only[d8,d6,d7,d4,d3,ut,ie,lm,high.eq,W,b2,y,y2,O,F,s,a5];linarith only[d8,d6,d7,d4,d3,ut,ie,lm,high.eq,W,b2,y,y2,O,F,s,a5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb3 W with O|⟨O,K,B⟩|O;linarith only[d8,d6,d9,d7,e2,e1,d3,e0,e3,av,la,high.eq,W,b2,y,y2,O];linarith only[d6,d9,d4,e1,d3,e0,e3,av,lm,la,high.eq,high.w2,W,b2,y,y2,K];linarith only[d8,d6,d4,d3,e3,h.pay.floor,un,av,ie,lm,high.eq,high.w2,W,b2,y,y2,O]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   linarith only[d8,d6,d9,d4,e1,d3,e0,e3,av,cm,lm,la,high.eq,high.w2,b2,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem uBh2:MixRules62 .aux 32 ⟨1836495974,1832705402,-1721865895,610809257,811668088,-1422461345,-154159784,0,198745090,1657170724,25879235,36625397,-697391661,115735026,53242838,45320648,6569672⟩ 19289154:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d3:=h.q.hc
  have d4:=h.q.hL
  have d5:=h.cz
  have d6:=h.bi
  have d7:=h.q.hX
  have d8:=h.q.hv.1
  have d9:=h.q.hi
  have e0:=h.q.hr
  have e1:=h.q.he.1
  have e2:=h.pay.pos
  have e3:=h.pay.pole.1
  have e4:=h.q.he.2
  have e7:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨J,Q,b7,c7⟩|⟨J,Q⟩|⟨J,Q⟩|⟨J,Q⟩|⟨J,Q⟩
  ·rcases uqn (mix) J (by decide) with ⟨O,K,B,a7⟩|⟨O,K,B,a7,c1⟩;linarith only[d3,d9,d6,d5,e2,e3,un,ue,ezr,erz,kz,J,Q,b7,c7,a7];linarith only[d3,d9,d6,e2,e3,un,ue,ezr,erz,kz,J,Q,b7,c7,a7,c1]
  ·rcases uhz (mix) J (by decide) with ⟨O,K⟩|⟨O,K,B⟩
   ·rcases h.noGPay with F|⟨F,s⟩|F
    ·rcases h.ucJ with ⟨D,N⟩|⟨D,N⟩|⟨D,N,l,V⟩|⟨D,N,l,V⟩|⟨D,N,l,V⟩|⟨D,N,l,V⟩|⟨D,N,l,V⟩
     ·rcases h.cash67 with I|⟨I,a0⟩;linarith only[D,I];linarith only[d3,d4,d7,e1,d8,e0,d6,d5,e2,av,ezr,erz,J,Q,K,F,a0]
     ·linarith only[d3,d4,d7,d8,e7,h.so,d5,h.limit,e2,ut,ez,J,Q,K,F,D,N]
     ·linarith only[d3,d4,d7,e1,d8,e0,d6,d5,h.limit,ut,erz,J,Q,K,F,D,V]
     ·linarith only[d3,d4,d7,d8,d6,d5,h.limit,e3,un,ez,ezr,erz,J,Q,K,F,V]
     ·linarith only[d3,d4,d7,d8,e0,d6,d5,ut,ezr,erz,J,Q,K,F,D,l,V]
     ·rcases h.zero66 with I|I|I|I
      ·linarith only[D,I]
      ·linarith only[N,I]
      ·rcases h.vCases with S|⟨S,a3,b4,b6,c8,d0⟩
       ·rcases h.zero67 with j|j|j|⟨j,a9⟩|j|j|j;linarith only[D,j];linarith only[N,j];linarith only[d3,d4,d7,e1,d8,e0,d6,d5,h.limit,ut,erz,J,Q,K,F,D,j];linarith only[d3,d4,d7,e1,d8,e0,d6,d5,h.limit,ut,erz,J,Q,K,F,D,a9];linarith only[d3,d4,d7,e1,d8,e0,d6,d5,ut,erz,J,Q,K,F,D,V,j];linarith only[d3,d4,d7,e1,d8,e0,d6,d5,h.limit,ut,erz,J,Q,K,F,D,j];linarith only[d3,d4,d7,e1,d8,e0,d6,d5,h.limit,ut,erz,J,Q,K,F,D,j]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv S
        linarith only[e1,e7,J,F,l,S,vr,vw]
      ·linarith only[d3,d4,d7,e7,d6,d5,ut,ez,erz,J,Q,K,F,D,l,V,I]
     ·rcases h.zero66 with I|I|I|I
      ·linarith only[D,I]
      ·linarith only[N,I]
      ·rcases h.vCases with S|⟨S,a3,b4,b6,c8,d0⟩
       ·rcases h.zero67 with j|j|j|⟨j,a9⟩|j|j|j;linarith only[D,j];linarith only[N,j];linarith only[d3,d4,d7,e1,d8,e0,d6,d5,h.limit,ut,erz,J,Q,K,F,D,j];linarith only[d3,d4,d7,e1,d8,e0,d6,d5,h.limit,ut,erz,J,Q,K,F,D,a9];linarith only[d3,d4,d7,e1,d8,e0,d6,d5,ut,erz,J,Q,K,F,D,V,j];linarith only[d3,d4,d7,e1,d8,e0,d6,d5,h.limit,ut,erz,J,Q,K,F,D,j];linarith only[d3,d4,d7,e1,d8,e0,d6,d5,h.limit,ut,erz,J,Q,K,F,D,j]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv S
        linarith only[e1,e7,J,F,l,S,vr,vw]
      ·linarith only[d3,d4,d7,e7,d6,d5,ut,ez,erz,J,Q,K,F,D,l,V,I]
    ·rcases h.cash67 with D|⟨D,N⟩;linarith only[F,D];linarith only[d3,d4,d7,e1,d9,d8,e0,d6,d5,h.pay.floor,av,ezr,erz,J,Q,K,N]
    ·rcases h.ucJ with ⟨D,N⟩|⟨D,N⟩|⟨D,N,l,V⟩|⟨D,N,l,V⟩|⟨D,N,l,V⟩|⟨D,N,l,V⟩|⟨D,N,l,V⟩;rcases h.cash67 with I|⟨I,a0⟩;linarith only[D,I];linarith only[d3,d4,d7,e1,d9,d8,e0,d6,d5,av,ezr,erz,J,Q,K,F,a0];linarith only[d3,d4,d7,e4,d9,d6,d5,h.limit,e3,un,ez,ezr,J,Q,K,F,N];linarith only[d3,d4,d7,e1,d9,d8,e0,d6,d5,h.limit,ut,erz,J,Q,K,D,V];rcases h.zero66 with I|I|I|I;linarith only[D,I];linarith only[N,I];rcases h.zero67 with S|S|S|⟨S,a3⟩|S|S|S;linarith only[D,S];linarith only[N,S];linarith only[d3,d4,d7,e1,d9,d8,e0,d6,d5,h.limit,ut,erz,J,Q,K,D,S];linarith only[d3,d4,d7,d9,d8,e0,d6,d5,h.limit,ut,erz,J,Q,K,D,I,a3];linarith only[d3,d4,d7,e1,d9,d8,e0,d6,d5,ut,erz,J,Q,K,D,l,S];linarith only[d3,d4,d7,e1,d9,d8,e0,d6,d5,h.limit,ut,erz,J,Q,K,D,S];linarith only[d3,d4,d7,e1,d9,d8,e0,d6,d5,h.limit,ut,erz,J,Q,K,D,S];rcases h.zero67 with S|S|S|⟨S,a3⟩|S|S|S;linarith only[D,S];linarith only[N,S];linarith only[d3,d4,d7,d9,d8,d6,d5,e3,un,ezr,erz,J,Q,K,V,I,S];linarith only[d3,d4,d7,d9,d8,e0,d6,d5,re,ut,erz,J,Q,K,D,I,a3];linarith only[d3,d4,d7,e1,d8,e0,h.q.ha,d6,d5,ut,erz,J,Q,K,D,V,S];linarith only[d3,d4,d7,e1,d9,d8,e0,d6,d5,ut,erz,J,Q,K,D,I,S];linarith only[d3,d4,d7,e1,d9,d8,e0,d6,d5,ut,erz,J,Q,K,D,I,S];linarith only[d3,d4,d7,d8,h.q.ha,d6,d5,ut,ue,ezr,erz,J,Q,K,D,l,V];rcases h.zero67 with I|I|I|⟨I,a0⟩|I|I|I;linarith only[D,I];linarith only[N,I];linarith only[d3,d4,d7,e1,d9,d8,e0,d6,d5,h.limit,ut,erz,J,Q,K,D,I];linarith only[d3,d4,d7,d9,d8,e0,d6,d5,h.limit,re,ut,erz,J,Q,K,D,a0];linarith only[d3,d4,d7,e1,d9,d8,e0,d6,d5,ut,erz,J,Q,K,D,V,I];linarith only[d3,d4,d7,e1,d9,d8,e0,d6,d5,h.limit,ut,erz,J,Q,K,D,I];linarith only[d3,d4,d7,e1,d9,d8,e0,d6,d5,h.limit,ut,erz,J,Q,K,D,I];rcases h.zero67 with I|I|I|⟨I,a0⟩|I|I|I;linarith only[D,I];linarith only[N,I];linarith only[d3,d4,d7,e1,d9,d8,e0,d6,d5,h.limit,ut,erz,J,Q,K,D,I];linarith only[d3,d4,d7,d9,d8,e0,d6,d5,h.limit,re,ut,erz,J,Q,K,D,a0];linarith only[d3,d4,d7,e1,d9,d8,e0,d6,d5,ut,erz,J,Q,K,D,V,I];linarith only[d3,d4,d7,e1,d9,d8,e0,d6,d5,h.limit,ut,erz,J,Q,K,D,I];linarith only[d3,d4,d7,e1,d9,d8,e0,d6,d5,h.limit,ut,erz,J,Q,K,D,I]
   ·linarith only[d3,d4,d7,d8,h.q.ha,d6,e2,e3,h.pay.floor,un,ezr,erz,hz.hw,J,Q,K,B]
  ·obtain ⟨O,K⟩:=ugc (mix) J (by decide)
   linarith only[d3,d4,d7,e1,d8,e0,d6,d5,h.pay.floor,av,rb,ez,ezr,erz,J,Q,K]
  ·rcases h.fix with O|⟨O,K,B⟩
   ·obtain ⟨F,s⟩:=ugT (mix) J (by decide)
    linarith only[d3,d4,d7,e1,d8,e0,d6,d5,ut,rb,ez,erz,J,Q,O,s]
   ·rcases h.cash67 with F|⟨F,s⟩
    ·linarith only[O,F]
    ·obtain ⟨D,N⟩:=ugT (mix) J (by decide)
     linarith only[d3,d4,d7,e1,d8,e0,h.q.ha,d6,d5,h.pay.floor,ur,ezr,erz,J,Q,s,N]
  ·rcases uqo (mix) J (by decide) with ⟨O,K,B⟩|⟨O,K,B⟩|⟨O,K⟩
   ·obtain F|F:=h.byR74 3
    ·linarith only[d8,ez,kwz,J,F]
    ·rcases h.vCases with D|⟨D,N,l,V,b8,c5⟩
     ·rcases h.uCases with I|⟨I,a0,a4,c3,c4⟩;rcases h.ucJ with ⟨S,a3⟩|⟨S,a3⟩|⟨S,a3,b4,b6⟩|⟨S,a3,b4,b6⟩|⟨S,a3,b4,b6⟩|⟨S,a3,b4,b6⟩|⟨S,a3,b4,b6⟩;obtain j|j:=h.byT74 0;linarith only[I,S,j];obtain a2|a2:=step53 w 0;linarith only[d3,d4,d9,d6,d5,e2,kwz,Q,O,K,B,F,D,I,j,a2];linarith only[d3,d4,e4,d8,h.b0,h.so,d5,e2,ez,J,Q,K,B,I,j,a2];obtain j|j:=ubS (ubj a) (by decide) 0;obtain a2|a2:=step53 r 8;linarith only[d3,d4,d9,h.q.hK,d6,d5,e2,e3,J,Q,K,B,F,D,I,a2];linarith only[d3,d4,e4,d9,d6,d5,e2,e3,ay,Q,O,K,B,D,I,a3,j,a2];obtain a2|a2:=step53 w 0;linarith only[d3,d4,d9,d6,d5,e2,e3,kwz,Q,O,K,B,F,D,I,a2];linarith only[d3,d4,e4,d8,h.b0,h.so,d5,e2,e3,ez,J,Q,K,B,I,a2];linarith only[d3,d4,e4,d9,h.b0,h.so,d5,e2,e3,J,Q,K,B,D,I,a3,b4];linarith only[d3,d4,e4,d9,h.b0,h.so,d5,e2,e3,J,Q,K,B,D,I,a3,b4];linarith only[d3,d4,e4,d9,h.b0,h.so,d5,e2,e3,J,Q,K,B,D,I,a3,b4];linarith only[d3,d4,e4,d9,h.b0,h.so,d5,e3,J,Q,K,B,D,I,a3,b4,b6];linarith only[d3,d4,e4,d9,h.b0,h.so,d5,e3,J,Q,K,B,D,I,a3,b4,b6];rcases h.fix with S|⟨S,a3,b4⟩;linarith only[a0,S];rcases h.cash67 with j|⟨j,a9⟩;linarith only[a0,j];obtain a2|a2:=step53 T 10;linarith only[d3,d4,e4,d9,d6,d5,uk,J,Q,K,B,F,D,I,a4,a9,a2];obtain a8|a8:=h.byT74 2;linarith only[um,a2,a8];linarith only[d3,d4,e4,d9,d6,d5,e2,uk,J,Q,K,B,F,D,I,a8]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv D
      linarith only[d3,d4,d9,d6,d5,e2,e3,kz,J,Q,K,B,F,D,c5,ve]
   ·obtain F|F:=h.byR74 3;linarith only[d8,ez,kwz,J,F];linarith only[d3,d4,d7,d9,d6,e2,ut,uv,uk,ez,kz,J,Q,K,B,F]
   ·linarith only[d3,d4,d7,e4,d9,d6,d5,e2,ut,uk,ez,kz,kwz,Q,O,K]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d3:=h.q.hi
  have d4:=h.cz
  have d5:=h.q.hL
  have d6:=h.q.hX
  have d7:=h.b0
  have d8:=h.pay.pos
  have d9:=h.so
  have e0:=h.q.he.1
  have e1:=h.pay.pole.1
  have e2:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨J,Q⟩|⟨J,Q⟩|⟨J,Q,b7⟩|⟨J,Q,b7⟩|⟨J,Q⟩
  ·rcases hf with O|O;rcases ulh (ucN mix hp) J (by decide) with ⟨F,s⟩|⟨F,s,a6⟩;linarith only[d5,d6,d3,d7,d9,d4,d8,e1,un,uv,uk,cm,hg,ie,Q,O,s];linarith only[d5,d6,e0,d3,d7,d9,d4,d8,ut,uv,cm,hg,ie,Q,O,F,a6];rcases ulh (ucN mix hp) J (by decide) with ⟨F,s⟩|⟨F,s,a6⟩;linarith only[d5,d6,e0,d3,e2,h.q.ha,d7,d9,d4,d8,e1,av,cm,hg,J,Q,O,s];linarith only[d5,d6,e0,d3,e2,d7,d9,d4,d8,e1,un,av,cm,hg,J,Q,O,a6]
  ·rcases h.far1 hg more J with O|O
   ·obtain ⟨F,s,a6⟩:=uet (ucN mix hp) J (by decide)
    rcases hf with D|D;linarith only[d5,e0,d3,d7,d9,d4,d8,ut,uv,cm,hg,ie,J,Q,O,a6,D];linarith only[d5,e0,d3,e2,d7,d9,d4,d8,e1,un,av,cm,hg,J,Q,O,a6,D]
   ·rcases hf with F|F
    ·rcases h.bucket hg with D|⟨D,N⟩|⟨D,N⟩|⟨D,N⟩
     ·linarith only[O,D]
     ·obtain ⟨I,a0,a4⟩:=uet (ucN mix hp) J (by decide)
      linarith only[d5,d6,e0,d3,d7,d9,d4,d8,ut,uv,ie,J,Q,O,F,N,a4]
     ·obtain ⟨I,a0,a4⟩:=uet (ucN mix hp) J (by decide)
      linarith only[d5,d6,e0,d3,d7,d9,d4,d8,ut,uv,ie,J,Q,F,D,N,a4]
     ·obtain ⟨I,a0,a4⟩:=uet (ucN mix hp) J (by decide)
      linarith only[d5,d6,e0,d3,d7,d9,d4,d8,ut,uv,ie,J,Q,F,D,N,a4]
    ·rcases h.bucket hg with D|⟨D,N⟩|⟨D,N⟩|⟨D,N⟩
     ·linarith only[O,D]
     ·obtain ⟨I,a0,a4⟩:=uet (ucN mix hp) J (by decide)
      linarith only[d5,d6,e0,d3,e2,h.q.ha,d7,d9,d4,d8,e1,av,J,Q,O,F,N,a4]
     ·obtain ⟨I,a0,a4⟩:=uet (ucN mix hp) J (by decide)
      linarith only[d5,d6,e0,d3,e2,h.q.ha,d7,d9,d4,d8,e1,av,J,Q,F,D,N,a4]
     ·obtain ⟨I,a0,a4⟩:=uet (ucN mix hp) J (by decide)
      linarith only[d5,d6,e0,d3,e2,h.q.ha,d7,d9,d4,d8,e1,av,J,Q,F,D,N,a4]
  ·rcases umh (ucN mix hp) J (by decide) with ⟨O,K,B⟩|⟨O,K⟩;rcases hf with F|F;linarith only[d6,e0,d3,d7,d9,d4,d8,ut,uv,cm,hg,ie,J,b7,K,B,F];linarith only[d6,e0,d3,h.q.ha,d7,d4,d8,e1,un,av,cm,hg,ef,J,b7,K,B,F];linarith only[d5,d6,d3,h.q.hv.2,h.bi,d4,e1,h.pay.floor,uv,av,cm,ie,gr,her,hw,b7,O,K]
  ·obtain ⟨O,K⟩:=uqh (ucN mix hp) J (by decide)
   linarith only[d5,d6,d3,h.q.hv.2,h.bi,d4,e1,h.pay.floor,uv,av,cm,ie,gr,her,hw,J,b7,K]
  ·obtain ⟨O,K⟩:=uqi (ucN mix hp) J (by decide)
   linarith only[d5,d6,d3,h.q.hv.2,h.bi,d4,e1,h.pay.floor,uv,av,cm,ie,gr,her,hw,J,Q,K]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d3:=h.q.he.1
  have d4:=h.q.hi
  have d5:=h.bi
  have d6:=h.cz
  have d7:=h.pay.pos
  have d8:=h.q.hc
  have d9:=h.q.ha
  have e0:=h.pay.pole.1
  have e1:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain W|W:=h.step hg
  ·specialize eqn2 W
   simp only[ubq,auxSpec] at eqn2
   specialize eqn W
   simp only[Mode53.spec,ubL,ubM] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases u1e eqn eqn2 um67 ur67 (by decide) with ⟨⟨U,o⟩,eqn2⟩|⟨⟨U,o,a1,b3⟩,eqn2⟩|⟨⟨U,o,a1,b3⟩,eqn2⟩|⟨⟨U,o,a1⟩,eqn2⟩
   ·obtain O|O:=nu2
    ·rcases nu with F|F
     ·obtain ⟨D,N⟩:=eqn2
      linarith only[d8,d3,d4,e1,d9,d5,d6,d7,e0,av,hg,hk,hs,hL,hX,o,O,D,N]
     ·obtain ⟨D,N⟩:=eqn2
      linarith only[d8,d3,d4,d5,d6,d7,ut,uv,hg,ie,hk,hs,hL,hX,U,o,F,N]
    ·rcases nu with F|F
     ·obtain ⟨D,N⟩:=eqn2
      linarith only[d8,d3,d4,d5,d6,d7,ut,uv,hg,ie,hk,hs,hL,hX,o,O,D,N]
     ·obtain ⟨D,N⟩:=eqn2
      linarith only[d8,d3,d4,d5,d6,d7,ut,uv,hg,ie,hk,hs,hL,hX,o,O,D,N]
   ·obtain O|O:=nu2
    ·rcases nu with F|F
     ·obtain ⟨D,N,l,V⟩:=eqn2
      linarith only[d8,d3,d4,e1,d9,d5,d6,d7,e0,av,hg,hk,hs,o,a1,b3,O,D,V]
     ·obtain ⟨D,N,l,V⟩:=eqn2
      linarith only[d8,d3,d4,d5,d6,d7,ut,uv,hg,ie,hk,hs,U,o,a1,b3,F,V]
    ·rcases nu with F|F
     ·obtain ⟨D,N,l,V⟩:=eqn2
      linarith only[d8,d3,d4,d5,d6,d7,ut,uv,hg,ie,hk,hs,o,a1,b3,O,D,V]
     ·obtain ⟨D,N,l,V⟩:=eqn2
      linarith only[d8,d3,d4,d5,d6,d7,ut,uv,hg,ie,hk,hs,o,a1,b3,O,D,V]
   ·obtain O|O:=nu2
    ·rcases nu with F|F
     ·obtain ⟨D,N,l,V⟩:=eqn2
      linarith only[d8,d3,d4,e1,d9,d5,d6,d7,e0,av,hg,hk,hs,o,a1,b3,O,D,V]
     ·obtain ⟨D,N,l,V⟩:=eqn2
      linarith only[d8,d3,d4,e1,d9,d5,d6,d7,e0,av,hg,hk,hs,o,a1,b3,O,D,V]
    ·rcases nu with F|F
     ·obtain ⟨D,N,l,V⟩:=eqn2
      linarith only[d8,d3,d4,e1,d9,d5,d6,d7,e0,av,hg,hk,hs,U,o,a1,b3,F,V]
     ·obtain ⟨D,N,l,V⟩:=eqn2
      linarith only[d8,d3,d4,d5,d6,d7,ut,uv,hg,ie,hk,hs,o,a1,b3,O,D,V]
   ·obtain O|O:=nu2
    ·rcases nu with F|F
     ·obtain ⟨D,N,l⟩:=eqn2
      linarith only[d8,d3,d4,d9,h.q.hs,d5,d6,d7,e0,av,hg,hk,hs,rv,lmu2,xmu2,a1,O,l]
     ·obtain ⟨D,N,l⟩:=eqn2
      linarith only[d8,d3,d4,d9,h.q.hs,d5,d6,d7,e0,av,hg,hk,hs,rv,lmu2,xmu2,a1,O,l]
    ·rcases nu with F|F
     ·obtain ⟨D,N,l⟩:=eqn2
      linarith only[d8,d3,d4,d9,h.q.hs,d5,d6,d7,e0,av,hg,hk,hs,rv,lmu,xmu,a1,F,l]
     ·obtain ⟨D,N,l⟩:=eqn2
      linarith only[d8,d3,d4,d5,d6,d7,ut,uk,ur,hk,hs,rv,W,U,o,a1,l]
  ·have y2:=rest2 (by omega)
   simp only[ubq,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain O|O:=nu2;rcases nu with F|F;linarith only[d3,d4,e1,d9,d5,d6,d7,e0,av,cm,hk,hs,hX,lmu2,xmu2,W,y2,y,O,F];linarith only[d3,d4,e1,d9,d5,d6,d7,e0,av,cm,hk,hs,lmu2,xmu2,xmu,W,y2,y,O,F];rcases nu with F|F;linarith only[d3,d4,d9,h.q.hs,d5,d6,d7,e0,un,av,cm,hk,hs,lmu,xmu,W,y2,y,O,F];rcases h.bucket hg with D|⟨D,N⟩|⟨D,N⟩|⟨D,N⟩;linarith only[W,D];linarith only[d3,d4,d5,d6,d7,ut,ur,ie,hk,hs,rv,lmu2,xmu2,W,y2,y,O,F,N];rcases uca nuq2 with I|⟨I,a0⟩;linarith only[d3,d4,d5,d6,d7,ut,uv,ie,hk,hs,lmu2,xmu2,y2,y,O,F,D,N,I];linarith only[d3,d4,d5,d6,d7,ut,uk,ur,hk,hs,rv,xmu2,y2,y,F,D,N,I,a0];linarith only[d3,d4,d5,d6,d7,ut,ur,cm,ie,hk,hs,rv,lmu2,xmu2,y2,y,O,F,N]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have d3:=h.cz
  have d4:=h.q.hc
  have d5:=h.q.hi
  have d6:=h.q.hX
  have d7:=h.bi
  have d8:=h.q.he.1
  have d9:=h.q.hv.1
  have e0:=h.q.ha
  have e1:=h.b0
  have e2:=h.q.hL
  have e3:=h.so
  have e4:=h.pay.pos
  have e5:=h.pay.pole.1
  have e6:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with W|⟨W,b2⟩|⟨W,b2⟩|⟨W,b2⟩
  ·have extra:=mainY W
   simp only[Main,ubq,auxSpec] at extra
   specialize one W
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨U,o,a1,b3⟩|⟨U,o,a1⟩|⟨U,o,a1⟩|⟨U,o⟩|⟨U,o,a1,b3⟩|⟨U,o,a1⟩|⟨U,o,a1,_⟩|⟨U,o⟩
   ·linarith only[d9,h.q.hv.2,e0,e1,e3,hg,hw,high.eq,U]
   ·linarith only[d9,h.q.hv.2,e0,e1,e3,hg,hw,high.eq,U]
   ·obtain ⟨O,K,B⟩:=uqj (extra) U (by decide)
    linarith only[d4,d6,d9,e0,e1,e3,d3,e4,e5,av,hg,ie,hw,high.eq,U,o,a1,B]
   ·obtain ⟨O,K⟩:=uqk (extra) U (by decide)
    linarith only[d4,e2,d6,d8,d5,d9,e0,e1,e3,d3,e4,e5,av,hg,high.eq,U,o,K]
   ·obtain ⟨O,K,B,a7⟩:=uql (extra) U (by decide)
    linarith only[d4,d8,d5,d9,e0,e1,e3,d3,e4,e5,av,hg,high.eq,U,o,a1,b3,a7]
   ·obtain ⟨O,K,B⟩:=uqm (extra) U (by decide)
    obtain F|F:=step53 r 22;obtain D|D:=h.byR74 10;linarith only[e6,d9,h.q.hv.2,e0,e1,e3,hg,high.eq,U,D];linarith only[d9,e0,e1,e3,hg,ie,high.eq,U,F,D];rcases h.vCases with D|⟨D,N,l,V,b8,c5⟩;rcases h.uCases with I|⟨I,a0,a4,c3,c4⟩;obtain S|S:=h.byR74 11;linarith only[d4,e2,d5,e1,d3,e4,e5,hg,la,high.eq,U,o,a1,B,F,D,I,S];linarith only[d4,e2,d8,d5,e1,e3,d3,e4,e5,W,U,o,a1,B,D,I,S];linarith only[d4,e2,d8,d5,d9,e1,e3,d3,e4,um,hg,high.eq,U,o,a1,B,a0,a4];linarith only[d4,e2,d5,e1,e3,d3,e4,e5,hg,ie,high.eq,U,o,a1,B,D,N,c5]
   ·obtain ⟨O,K,B,_⟩:=uiO (extra) U (by decide)
    rcases h.vCases with F|⟨F,s,a6,a5,b9,d1⟩;rcases h.ubv high with ⟨D,N⟩|⟨D,N,l,V⟩|⟨D,N,l,V⟩|⟨D,N,l,V,b8⟩|⟨D,N,l,V,b8⟩;rcases h.cash67 with I|⟨I,a0⟩;linarith only[D,I];obtain S|S:=h.byR74 10;linarith only[d4,d6,e6,e0,d7,d3,e4,av,lm,high.eq,W,U,o,a1,B,F,a0,S];rcases h.uCases with j|⟨j,a9,c0,c2,d2⟩;obtain a2|a2:=h.byT74 10;obtain a8|a8:=step53 p 18;obtain b1|b1:=step53 a 1;linarith only[d8,d5,un,high.eq,W,U,a0,S,a2,a8,b1];obtain b5|b5:=ubS (ubj a) (by decide) 0;linarith only[ay,b1,b5];obtain c6|c6:=step53 k 26;linarith only[d9,un,ie,lm,high.eq,high.w5,W,U,a0,a2,a8,c6];linarith only[d4,d6,d8,d5,d7,d3,high.eq,W,U,o,a1,B,F,a0,j,a2,a8,c6];obtain b1|b1:=step53 k 26;linarith only[d4,d6,d9,d7,d3,ie,high.eq,high.w5,W,U,o,a1,B,a0,S,j,a2,b1];linarith only[d4,d6,d8,d5,d7,d3,high.eq,W,U,o,a1,B,F,a0,S,j,a2,b1];obtain a8|a8:=step53 k 26;linarith only[d4,d6,d9,d7,d3,e4,ie,high.eq,high.w5,W,U,o,a1,B,a0,S,j,a8];obtain b1|b1:=step53 T 46;obtain b5|b5:=h.byT74 11;linarith only[d4,d6,d8,d5,d7,d3,high.eq,W,U,o,a1,B,F,a0,S,j,a8,b5];linarith only[un,b1,b5];obtain b5|b5:=h.byT74 11;linarith only[j,b1,b5];linarith only[d4,d6,d8,d5,d7,d3,h.pay.floor,high.eq,W,U,o,a1,B,F,S,j,a8,b5];obtain a2|a2:=h.byR74 11;linarith only[d4,d6,d7,d3,e4,h.pay.floor,um,lm,high.eq,W,U,o,a1,B,F,a0,c0,a2];linarith only[d4,d6,d8,d5,d7,d3,h.pay.floor,um,high.eq,high.w5,W,U,o,a1,B,F,a0,a2];obtain I|I:=h.byR74 10;obtain S|S:=step53 p 53;linarith only[e6,d9,h.q.hv.2,high.eq,W,U,N,V,I,S];linarith only[d4,d6,e6,e0,d7,d3,ut,hg,lm,high.eq,U,o,a1,B,F,D,I,S];linarith only[d4,d6,d8,d5,d7,d3,ut,high.eq,W,U,o,a1,B,F,D,N,V,I];obtain I|I:=h.byR74 10;linarith only[e6,e0,hg,lm,F,N,I];rcases h.ueM high with ⟨S,a3⟩|S|⟨S,a3,b4,b6⟩|⟨S,a3,b4,b6⟩;linarith only[D,S];linarith only[d5,high.eq,W,F,N,l,I,S];linarith only[d4,d6,d5,d7,d3,ut,high.eq,W,U,o,a1,B,F,D,N,a3,b4,b6];linarith only[d4,d6,d5,d7,d3,ut,lm,high.eq,W,U,o,a1,B,F,D,N,I,b6];linarith only[d4,d6,d8,d7,d3,ut,ie,lm,high.eq,W,U,o,a1,B,F,D,N,V];linarith only[d4,d6,d8,d7,d3,ut,ie,lm,high.eq,W,U,o,a1,B,F,D,N,V];rcases h.ubv high with ⟨D,N⟩|⟨D,N,l,V⟩|⟨D,N,l,V⟩|⟨D,N,l,V,b8⟩|⟨D,N,l,V,b8⟩;linarith only[b9,D];linarith only[d4,d6,d5,d7,d3,e5,ie,high.eq,high.w2,W,U,o,a1,B,F,s,d1,V];linarith only[e6,d5,high.w2,F,s,l];linarith only[ie,high.w2,F,s,N];linarith only[ie,high.w2,F,s,N]
   ·rcases se W U with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨O,K⟩:=ued (extra) U (by decide)
     linarith only[d4,e2,d6,d5,d7,d3,h.pay.floor,ut,uv,av,ie,lm,high.eq,high.w2,W,U,y7,K]
    ·rcases h.ubv high with ⟨O,K⟩|⟨O,K,B,a7⟩|⟨O,K,B,a7⟩|⟨O,K,B,a7,c1⟩|⟨O,K,B,a7,c1⟩
     ·rcases h.cash67 with F|⟨F,s⟩
      ·linarith only[O,F]
      ·obtain ⟨D,N⟩:=ued (extra) U (by decide)
       linarith only[d4,e2,d6,d5,d7,d3,h.pay.floor,uv,av,ie,lm,high.eq,high.w2,W,o,ge8,s,N]
     ·obtain ⟨F,s⟩:=ued (extra) U (by decide)
      linarith only[d4,e2,d6,d5,d9,d7,d3,ut,lm,high.eq,high.w2,W,o,ge8,O,K,a7,s]
     ·rcases h.vCases with F|⟨F,s,a6,a5,b9,d1⟩
      ·obtain ⟨D,N⟩:=ued (extra) U (by decide)
       linarith only[d4,e2,d6,d5,e0,d7,d3,ut,lm,high.eq,W,o,ge8,O,K,a7,F,N]
      ·linarith only[e6,d5,high.w2,B,F,s]
     ·obtain ⟨F,s⟩:=ued (extra) U (by decide)
      linarith only[d4,e2,d6,d8,d5,d7,d3,ut,ie,lm,high.eq,W,o,ge8,O,K,a7,s]
     ·obtain ⟨F,s⟩:=ued (extra) U (by decide)
      linarith only[d4,e2,d6,d8,d5,d7,d3,ut,ie,lm,high.eq,W,o,ge8,O,K,a7,s]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[e2,d6,d8,d5,d9,e0,e1,e3,d3,e4,e5,av,high.eq,high.w2,W,b2,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[e2,d6,d8,d5,d9,e0,e1,e3,d3,e4,e5,av,high.eq,high.w2,W,b2,y,y2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,auxSpec] at y2
   linarith only[e2,d6,d8,d5,d9,e0,e1,e3,d3,e4,e5,av,high.eq,high.w2,W,b2,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
