import Mathlib.Tactic.Linarith
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85AlignCore85
import ProximityPrize.SubmissionBinaryLower.Rates85CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.Rates85EdgePrice70
import ProximityPrize.SubmissionBinaryLower.Rates85LocalPay72PriceProofG25663x236
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
set_option Elab.async false
set_option linter.all false
noncomputable section
private theorem LB {a b : Int} (h : a < b → False) : b ≤ a := Int.not_lt.mp h
open ProximityPrize.SubmissionBinaryLower.LPR

section ProofsPay69PriceProofG12863N2
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem uBXz:MixRules62 .aux 128 ⟨357945516,250958409,-349669381,113748945,173231113,-286964057,-16909369,0,43125070,349677381,5837613,14469952,-154311517,25242349,11779058,10471212,1409114⟩ 4207041:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hc
  have n:=h.q.hL
  have y:=h.q.hX
  have u1:=h.q.hv.1
  have u3:=h.q.hr
  have u4:=h.q.hv.2
  have u5:=h.limit
  have u8:=h.pay.pole.1
  have v1:=h.q.hi
  have v4:=h.q.he.1
  have v5:=h.q.he.2
  have v8:=h.pay.pos
  have y2:=hz.hw
  have y4:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  refine LB fun ζ=>?_
  rcases cost with ⟨j,l,y7,y8⟩|⟨j,l⟩|⟨j,l⟩|⟨j,l⟩|⟨j,l⟩
  ·rcases uqn (mix) j (by decide) with ⟨s,u7,v0,y5⟩|⟨s,u7,v0,y5,w0⟩;linarith only[ζ,m,v1,h.bi,h.so,h.cz,v8,u8,un,ue,ezr,erz,j,l,y7,y8,y5];linarith only[ζ,m,v1,h.bi,h.so,v8,u8,un,ue,ezr,erz,j,l,y7,y8,y5,w0]
  ·rcases h.fix with s|⟨s,u7,v0⟩;rcases uhz (mix) j (by decide) with ⟨u0,t⟩|⟨u0,t,v7⟩;rcases h.ucJ with ⟨u2,o⟩|⟨u2,o⟩|⟨u2,o,y1,v2⟩|⟨u2,o,y1,v2⟩|⟨u2,o,y1,v2⟩|⟨u2,o,y1,v2⟩|⟨u2,o,y1,v2⟩;exact FQ.f1 Yd 0 s u2;linarith only[ζ,m,n,y,u1,u4,h.bi,h.cz,u5,ut,rb,ez,ezr,j,l,s,t,o];rcases h.ucM with x|x|x|x|⟨x,v9⟩|x|x|x;exact FQ.f1 Yd 0 s x;exact FQ.f3 Y14 0 o x;linarith only[ζ,m,n,y,u1,h.bi,h.cz,u8,un,ezr,erz,y2,j,l,t,y1,v2,x];linarith only[ζ,m,n,y,v4,u1,u3,h.bi,h.cz,u5,ut,ez,erz,j,l,s,t,x];linarith only[ζ,m,n,y,u1,u4,h.bi,h.cz,u5,u8,un,ezr,erz,y2,j,l,t,v9];linarith only[ζ,m,n,y,v4,u1,u4,u3,h.bi,h.cz,ut,erz,j,l,s,t,y1,x];linarith only[ζ,m,n,y,u1,u4,u3,h.bi,h.cz,u5,ut,ezr,erz,j,l,s,t,x];linarith only[ζ,m,n,y,v4,u1,u4,u3,h.bi,h.cz,u5,ut,erz,j,l,s,t,x];rcases h.zero66 with x|x|x|x;exact FQ.f1 Yd 0 s x;exact FQ.f3 Y14 0 o x;rcases h.ucM with d|d|d|d|⟨d,v3⟩|d|d|d;exact FQ.f1 Yd 0 s d;exact FQ.f3 Y14 0 o d;linarith only[ζ,m,n,y,v1,u3,h.bi,h.cz,u8,un,ezr,erz,j,l,t,v2,x,d];linarith only[ζ,m,n,y,v4,u1,u4,u3,h.bi,h.cz,u5,ut,erz,j,l,s,t,d];linarith only[ζ,m,n,y,u1,u4,u3,h.bi,h.cz,u5,ut,erz,j,l,s,t,x,v3];linarith only[ζ,m,n,y,u1,u4,u3,h.bi,h.cz,ut,erz,j,l,s,t,v2,x,d];linarith only[ζ,m,n,y,u1,u4,u3,h.bi,h.cz,u5,ut,erz,j,l,s,t,x,d];linarith only[ζ,m,n,y,v4,u1,u4,u3,h.bi,h.cz,u5,ut,erz,j,l,s,t,d];linarith only[ζ,m,n,y,v5,v1,u1,h.bi,h.cz,u8,un,ezr,erz,j,l,t,v2,x];linarith only[ζ,m,n,y,u1,u4,u3,h.bi,h.cz,ut,ez,erz,j,l,s,t,y1,v2];rcases h.noGPay with x|⟨x,v9⟩|x;exact FQ.f8 Y17 0 v4 u1 u4 h.b0 h.so az y2 j x;exact FQ.f1 Yd 0 s x;rcases h.ufO u2 o with ⟨d,alignedPay⟩|⟨⟨d,v3⟩,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩;rcases alignedPay with u6|u6;linarith only[ζ,m,n,y,v4,u1,u3,h.bi,h.cz,ut,erz,j,l,s,t,v2,d,u6];linarith only[ζ,m,n,y,v4,u1,u3,h.bi,h.cz,u5,ut,ez,erz,j,l,s,t,u6];rcases alignedPay with u6|⟨u6,y6⟩;linarith only[ζ,m,n,y,u3,h.bi,h.cz,re,ut,ezr,erz,j,l,s,t,v2,v3,u6];linarith only[ζ,m,n,y,u1,u4,u3,h.bi,h.cz,u5,ut,ez,erz,j,l,s,t,y6];linarith only[ζ,m,n,y,v4,u1,u4,u3,h.bi,h.cz,ut,erz,j,l,s,t,v2,d];rcases alignedPay with u6|u6;linarith only[ζ,m,n,y,u3,h.bi,h.cz,re,ut,ezr,erz,j,l,s,t,v2,d,u6];linarith only[ζ,m,n,y,u1,u4,u3,h.bi,h.cz,u5,ut,ez,erz,j,l,s,t,u6];rcases alignedPay with u6|u6;linarith only[ζ,m,n,y,u1,u3,h.bi,h.cz,u8,un,ezr,erz,j,l,t,v2,d,u6];linarith only[ζ,m,n,y,v4,u1,u4,u3,h.bi,h.cz,u5,ut,erz,j,l,s,t,u6];rcases h.ufO u2 o with ⟨x,alignedPay⟩|⟨⟨x,v9⟩,alignedPay⟩|⟨x,alignedPay⟩|⟨x,alignedPay⟩|⟨x,alignedPay⟩;rcases alignedPay with d|d;linarith only[ζ,m,n,y,v4,u1,u3,h.bi,h.cz,ut,erz,j,l,s,t,v2,x,d];linarith only[ζ,m,n,y,v4,u1,u4,u3,h.bi,h.cz,u5,ut,erz,j,l,s,t,d];rcases alignedPay with d|⟨d,v3⟩;linarith only[ζ,m,n,y,u3,h.bi,h.cz,re,ut,ezr,erz,j,l,s,t,v2,v9,d];linarith only[ζ,m,n,y,u1,u4,u3,h.bi,h.cz,u5,ut,ez,erz,j,l,s,t,v3];linarith only[ζ,m,n,y,v4,u1,u4,u3,h.bi,h.cz,ut,erz,j,l,s,t,v2,x];rcases alignedPay with d|d;linarith only[ζ,m,n,y,u3,h.bi,h.cz,re,ut,ezr,erz,j,l,s,t,v2,x,d];linarith only[ζ,m,n,y,u1,u4,u3,h.bi,h.cz,u5,ut,ez,erz,j,l,s,t,d];rcases alignedPay with d|d;linarith only[ζ,m,n,y,u3,h.bi,h.cz,re,ut,ezr,erz,j,l,s,t,v2,x,d];linarith only[ζ,m,n,y,v4,u1,u4,u3,h.bi,h.cz,u5,ut,erz,j,l,s,t,d];linarith only[ζ,m,n,y,u1,u4,u3,h.bi,ut,rb,ez,erz,j,l,s,t,v7];rcases h.cash67 with u0|⟨u0,t⟩;exact FQ.f1 Yd 1 s u0;rcases uhz (mix) j (by decide) with ⟨u2,o⟩|⟨u2,o,y1⟩;linarith only[ζ,m,n,y,v4,u1,u4,u3,h.bi,h.cz,y4,av,ezr,erz,j,l,t,o];linarith only[ζ,m,n,y,v4,u1,u4,u3,h.bi,y4,av,ezr,erz,j,l,t,o,y1]
  ·rcases h.noGPay with s|⟨s,u7⟩|s
   ·exact FQ.f8 Y17 1 v4 u1 u4 h.b0 h.so az y2 j s
   ·rcases h.cash67 with u0|⟨u0,t⟩
    ·exact FQ.f1 Yd 1 s u0
    ·obtain ⟨u2,o⟩:=ugc (mix) j (by decide)
     linarith only[ζ,m,n,y,u1,u4,u3,h.bi,h.cz,y4,ezr,erz,az,y2,j,l,t,o]
   ·rcases h.ucJ with ⟨u0,t⟩|⟨u0,t⟩|⟨u0,t,v7,u9⟩|⟨u0,t,v7,u9⟩|⟨u0,t,v7,u9⟩|⟨u0,t,v7,u9⟩|⟨u0,t,v7,u9⟩
    ·rcases h.cash67 with u2|⟨u2,o⟩
     ·exact FQ.f1 Yd 1 u0 u2
     ·obtain ⟨x,v9⟩:=ugc (mix) j (by decide)
      linarith only[ζ,m,n,y,u1,u4,u3,h.bi,h.cz,ezr,erz,az,y2,j,l,s,o,v9]
    ·obtain ⟨u2,o⟩:=ugc (mix) j (by decide)
     linarith only[ζ,m,n,y,v5,v1,h.bi,h.cz,u5,u8,un,ez,ezr,j,l,s,t,o]
    ·obtain ⟨u2,o⟩:=ugc (mix) j (by decide)
     linarith only[ζ,m,n,y,v4,u1,u4,u3,h.bi,h.cz,u5,ut,erz,j,l,u0,u9,o]
    ·obtain ⟨u2,o⟩:=ugc (mix) j (by decide)
     linarith only[ζ,m,n,y,v5,u1,h.bi,h.cz,u5,u8,un,ez,ezr,erz,j,l,u9,o]
    ·obtain ⟨u2,o⟩:=ugc (mix) j (by decide)
     linarith only[ζ,m,n,y,u1,u4,u3,h.bi,h.cz,ut,ez,erz,j,l,u0,v7,u9,o]
    ·obtain ⟨u2,o⟩:=ugc (mix) j (by decide)
     linarith only[ζ,m,n,y,v5,v1,h.bi,h.cz,u5,u8,un,ez,ezr,j,l,s,u9,o]
    ·obtain ⟨u2,o⟩:=ugc (mix) j (by decide)
     linarith only[ζ,m,n,y,v5,v1,h.bi,h.cz,u5,u8,un,ez,ezr,erz,j,l,u9,o]
  ·rcases h.noGPay with s|⟨s,u7⟩|s
   ·exact FQ.f8 Y17 2 v4 u1 u4 h.b0 h.so az y2 j s
   ·rcases h.cash67 with u0|⟨u0,t⟩
    ·exact FQ.f1 Yd 1 s u0
    ·obtain ⟨u2,o⟩:=ugT (mix) j (by decide)
     linarith only[ζ,m,n,y,u1,u4,u3,h.bi,h.cz,y4,ezr,erz,az,y2,j,l,t,o]
   ·rcases h.ucJ with ⟨u0,t⟩|⟨u0,t⟩|⟨u0,t,v7,u9⟩|⟨u0,t,v7,u9⟩|⟨u0,t,v7,u9⟩|⟨u0,t,v7,u9⟩|⟨u0,t,v7,u9⟩
    ·rcases h.cash67 with u2|⟨u2,o⟩
     ·exact FQ.f1 Yd 1 u0 u2
     ·obtain ⟨x,v9⟩:=ugT (mix) j (by decide)
      linarith only[ζ,m,n,y,u1,u4,u3,h.bi,h.cz,ezr,erz,az,y2,j,l,s,o,v9]
    ·obtain ⟨u2,o⟩:=ugT (mix) j (by decide)
     linarith only[ζ,m,n,y,v5,v1,h.bi,h.cz,u5,u8,un,ez,ezr,j,l,s,t,o]
    ·obtain ⟨u2,o⟩:=ugT (mix) j (by decide)
     linarith only[ζ,m,n,y,v4,u1,u4,u3,h.bi,h.cz,u5,ut,erz,j,l,u0,u9,o]
    ·obtain ⟨u2,o⟩:=ugT (mix) j (by decide)
     linarith only[ζ,m,n,y,v5,u1,h.bi,h.cz,u5,u8,un,ez,ezr,erz,j,l,u9,o]
    ·obtain ⟨u2,o⟩:=ugT (mix) j (by decide)
     linarith only[ζ,m,n,y,u1,u4,u3,h.bi,h.cz,ut,ez,erz,j,l,u0,v7,u9,o]
    ·obtain ⟨u2,o⟩:=ugT (mix) j (by decide)
     linarith only[ζ,m,n,y,v5,v1,h.bi,h.cz,u5,u8,un,ez,ezr,j,l,s,u9,o]
    ·obtain ⟨u2,o⟩:=ugT (mix) j (by decide)
     linarith only[ζ,m,n,y,v5,v1,h.bi,h.cz,u5,u8,un,ez,ezr,erz,j,l,u9,o]
  ·rcases uqo (mix) j (by decide) with ⟨s,u7,v0⟩|⟨s,u7,v0⟩|⟨s,u7⟩
   ·rcases h.vCases with u0|⟨u0,t,v7,u9,w2,y9⟩
    ·obtain u2|u2:=h.byR74 15;exact FQ.f6 Yq 0 u1 ez kwz j u2;rcases h.uCases with x|⟨x,v9,w1,w3,w4⟩;rcases h.ucJ with ⟨d,v3⟩|⟨d,v3⟩|⟨d,v3,y0,y3⟩|⟨d,v3,y0,y3⟩|⟨d,v3,y0,y3⟩|⟨d,v3,y0,y3⟩|⟨d,v3,y0,y3⟩;obtain u6|u6:=h.byT74 0;linarith only[x,d,u6];obtain v6|v6:=step53 w 0;linarith only[ζ,m,n,v1,h.q.hK,h.bi,h.cz,v8,l,s,u7,v0,u0,u2,x,u6,v6];linarith only[ζ,m,n,v5,u1,h.b0,h.so,h.cz,v8,ez,j,l,u7,v0,x,u6,v6];obtain u6|u6:=ubS (ubj a) (by decide) 0;obtain v6|v6:=step53 w 0;linarith only[ζ,m,n,v1,h.q.hK,h.bi,h.cz,v8,u8,l,s,u7,v0,u0,u2,x,v6];linarith only[ζ,m,n,u1,h.b0,h.so,h.cz,v8,u8,ay,ez,l,u7,v0,u2,x,v3,u6,v6];obtain v6|v6:=step53 w 0;linarith only[ζ,m,n,v1,h.q.hK,h.bi,h.cz,v8,u8,l,s,u7,v0,u0,u2,x,v6];linarith only[ζ,m,n,v5,u1,h.b0,h.so,h.cz,v8,u8,ez,j,l,u7,v0,x,v6];linarith only[ζ,m,n,v5,h.bi,h.so,h.cz,u8,y4,ez,j,l,u7,v0,u0,x,v3,y0];linarith only[ζ,m,n,v5,v1,h.bi,h.so,h.cz,u8,j,l,u7,v0,u0,x,v3,y0,y3];linarith only[ζ,m,n,v5,h.bi,h.so,h.cz,u8,y4,ez,j,l,u7,v0,u0,x,v3,y0];linarith only[ζ,m,n,v5,v1,h.bi,h.so,h.cz,u8,j,l,u7,v0,u0,x,v3,y0,y3];linarith only[ζ,m,n,v5,h.bi,h.so,h.cz,u8,ez,j,l,u7,v0,u0,x,v3,y0,y3];rcases h.fix with d|⟨d,v3,y0⟩;exact FQ.f1 Yd 1 v9 d;rcases h.cash67 with u6|⟨u6,y6⟩;exact FQ.f1 Yd 1 v9 u6;obtain v6|v6:=step53 T 10;linarith only[ζ,m,n,v5,v1,h.bi,h.cz,uk,j,l,u7,v0,u0,u2,x,w1,y6,v6];linarith only[ζ,m,n,v5,v1,h.bi,h.cz,v8,um,uk,j,l,u7,v0,u0,u2,v6]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv u0
     rcases h.neg hz with u2|⟨u2,o⟩;linarith only[ζ,m,n,v1,h.bi,h.cz,v8,u8,j,l,u7,v0,u0,u9,y9,ve,u2];linarith only[ζ,m,n,v1,h.bi,h.cz,v8,u8,kz,j,l,u7,v0,u0,y9,ve,o]
   ·linarith only[ζ,m,n,y,v1,h.bi,v8,ut,uv,uk,ez,kz,kwz,j,l,u7,v0]
   ·linarith only[ζ,m,n,y,v1,h.bi,h.cz,v8,ut,uv,uk,ez,kz,kwz,l,s,u7]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t:=h.q.hi
  have x:=h.q.hL
  have y:=h.q.hX
  have d:=h.pay.pos
  have u7:=h.pay.pole.1
  have u8:=h.q.hv.1
  have v0:=h.q.hv.2
  have v1:=h.q.he.1
  have v2:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  refine LB fun ζ=>?_
  rcases cost with ⟨j,s⟩|⟨j,s⟩|⟨j,s,u4⟩|⟨j,s,u4⟩|⟨j,s⟩
  ·rcases hf with l|l;rcases ulh (ucN mix hp) j (by decide) with ⟨m,u1⟩|⟨m,u1,u2⟩;linarith only[ζ,x,y,t,v0,h.bi,h.so,h.cz,d,u7,uv,uk,cm,hg,ie,s,l,u1];linarith only[ζ,x,y,v1,t,h.bi,h.so,h.cz,d,ut,uv,cm,hg,ie,s,l,m,u2];rcases ulh (ucN mix hp) j (by decide) with ⟨m,u1⟩|⟨m,u1,u2⟩;linarith only[ζ,x,y,t,u8,h.q.ha,h.bi,h.so,h.cz,d,u7,av,cm,hg,ie,j,s,l,u1];linarith only[ζ,x,y,t,u8,h.bi,h.so,h.cz,d,ut,av,yn,ya,cm,hg,ie,j,s,l,u2]
  ·rcases hf with l|l
   ·rcases h.far1 hg more j with m|m
    ·obtain ⟨n,o,u9⟩:=uet (ucN mix hp) j (by decide)
     linarith only[ζ,x,t,h.bi,h.so,h.cz,d,um,ut,uv,cm,hg,ie,j,s,l,m,u9]
    ·rcases h.bucket hg with n|⟨n,o⟩|⟨n,o⟩|⟨n,o⟩
     ·exact FQ.f1 Yd 2 m n
     ·obtain ⟨u5,u6,u0⟩:=uet (ucN mix hp) j (by decide)
      linarith only[ζ,x,y,t,h.bi,h.so,h.cz,d,um,ut,uv,ie,j,s,l,m,o,u0]
     ·obtain ⟨u5,u6,u0⟩:=uet (ucN mix hp) j (by decide)
      linarith only[ζ,x,y,t,h.bi,h.so,h.cz,d,um,ut,uv,ie,j,s,l,n,o,u0]
     ·obtain ⟨u5,u6,u0⟩:=uet (ucN mix hp) j (by decide)
      linarith only[ζ,x,y,t,h.bi,h.so,h.cz,d,um,ut,uv,ie,j,s,l,n,o,u0]
   ·rcases h.far1 hg more j with m|m
    ·obtain ⟨n,o,u9⟩:=uet (ucN mix hp) j (by decide)
     linarith only[ζ,x,t,u8,h.q.ha,h.bi,h.so,h.cz,d,u7,av,cm,hg,ie,j,s,l,m,u9]
    ·rcases h.bucket hg with n|⟨n,o⟩|⟨n,o⟩|⟨n,o⟩
     ·exact FQ.f1 Yd 2 m n
     ·obtain ⟨u5,u6,u0⟩:=uet (ucN mix hp) j (by decide)
      linarith only[ζ,x,y,v1,t,u8,h.q.ha,h.bi,h.so,h.cz,d,u7,av,j,s,l,m,o,u0]
     ·obtain ⟨u5,u6,u0⟩:=uet (ucN mix hp) j (by decide)
      linarith only[ζ,x,y,v1,t,u8,h.q.ha,h.bi,h.so,h.cz,d,u7,av,j,s,l,n,o,u0]
     ·obtain ⟨u5,u6,u0⟩:=uet (ucN mix hp) j (by decide)
      linarith only[ζ,x,y,t,u8,h.q.ha,h.bi,h.so,h.cz,d,u7,av,ie,j,s,l,n,o,u0]
  ·rcases id hp with l|⟨l,u3⟩|l;exact FQ.f3 Y14 1 j l;rcases umh (ucN mix hp) j (by decide) with ⟨m,u1,u2⟩|⟨m,u1⟩;rcases hf with n|n;linarith only[ζ,y,v1,t,h.bi,h.so,h.cz,d,ut,uv,cm,hg,ie,j,u4,u3,u2,n];linarith only[ζ,y,t,h.bi,h.cz,d,ut,av,cm,hg,ie,ef,gr,her,j,u4,u3,u2,n];exact FQ.f3 Y14 2 l m;rcases umh (ucN mix hp) j (by decide) with ⟨m,u1,u2⟩|⟨m,u1⟩;exact FQ.f3 Y14 3 l m;linarith only[ζ,x,y,t,v0,h.bi,h.cz,v2,ut,uv,av,cm,ie,gr,her,hw,u4,l,u1]
  ·obtain ⟨l,u3⟩:=uqh (ucN mix hp) j (by decide)
   linarith only[ζ,x,y,t,v0,h.bi,h.cz,v2,ut,uv,av,cm,ie,gr,her,hw,j,u4,u3]
  ·obtain ⟨l,u3⟩:=uqi (ucN mix hp) j (by decide)
   linarith only[ζ,x,y,t,v0,h.bi,h.cz,v2,ut,uv,av,cm,ie,gr,her,hw,j,s,u3]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hi
  have x:=h.pay.pos
  have d:=h.q.he.1
  have u0:=h.q.hc
  have u1:=h.pay.pole.1
  have u5:=h.q.ha
  have u8:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn2 g0x0
   simp only[ubq,auxSpec] at eqn2
   specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases u1e eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·obtain n|n:=nu2
    ·rcases nu with l|l
     ·obtain ⟨j,u3⟩:=eqn2
      linarith only[ζ,u0,d,s,u8,u5,h.bi,h.so,h.cz,x,u1,av,hg,hk,hL,hX,wax1,n,j,u3]
     ·obtain ⟨j,u3⟩:=eqn2
      linarith only[ζ,u0,s,h.bi,h.so,h.cz,x,um,ut,uv,hg,ie,hk,hL,hX,wax0,wax1,l,u3]
    ·rcases uca nuq2 with l|⟨l,u4⟩
     ·rcases nu with j|j
      ·obtain ⟨m,o⟩:=eqn2
       linarith only[ζ,u0,s,h.bi,h.so,h.cz,x,um,ut,uv,hg,ie,hk,hL,hX,wax1,n,m,o]
      ·obtain ⟨m,o⟩:=eqn2
       linarith only[ζ,u0,s,h.bi,h.so,h.cz,x,um,ut,uv,hg,ie,hk,hL,hX,wax1,n,m,o]
     ·rcases nu with j|j
      ·obtain ⟨m,o⟩:=eqn2
       linarith only[hg,u4,m]
      ·obtain ⟨m,o⟩:=eqn2
       linarith only[hg,u4,m]
   ·obtain n|n:=nu2
    ·rcases nu with l|l
     ·obtain ⟨j,u3,u6,u9⟩:=eqn2
      linarith only[ζ,u0,d,s,u8,u5,h.bi,h.so,h.cz,x,u1,av,hg,hk,wax1,wax2,wax3,n,j,u9]
     ·obtain ⟨j,u3,u6,u9⟩:=eqn2
      linarith only[ζ,u0,d,s,h.bi,h.so,h.cz,x,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,l,u9]
    ·rcases uca nuq2 with l|⟨l,u4⟩
     ·rcases nu with j|j
      ·obtain ⟨m,o,u7,u2⟩:=eqn2
       linarith only[ζ,u0,d,s,h.bi,h.so,h.cz,x,ut,uv,hg,ie,hk,wax1,wax2,wax3,n,m,u2]
      ·obtain ⟨m,o,u7,u2⟩:=eqn2
       linarith only[ζ,u0,d,s,h.bi,h.so,h.cz,x,ut,uv,hg,ie,hk,wax1,wax2,wax3,n,m,u2]
     ·rcases nu with j|j
      ·obtain ⟨m,o,u7,u2⟩:=eqn2
       linarith only[hg,u4,m]
      ·obtain ⟨m,o,u7,u2⟩:=eqn2
       linarith only[hg,u4,m]
   ·obtain n|n:=nu2
    ·rcases nu with l|l
     ·obtain ⟨j,u3,u6,u9⟩:=eqn2
      linarith only[ζ,u0,d,s,u8,u5,h.bi,h.so,h.cz,x,u1,av,hg,hk,wax1,wax2,wax3,n,j,u9]
     ·rcases uca nuq2 with j|⟨j,u3⟩
      ·obtain ⟨m,o,u7,u2⟩:=eqn2
       linarith only[ζ,u0,d,s,u8,u5,h.bi,h.so,h.cz,x,u1,av,hk,g0x0,wax1,wax2,wax3,n,j,u2]
      ·obtain ⟨m,o,u7,u2⟩:=eqn2
       linarith only[hg,u3,m]
    ·rcases uca nuq2 with l|⟨l,u4⟩
     ·rcases nu with j|j
      ·obtain ⟨m,o,u7,u2⟩:=eqn2
       linarith only[ζ,u0,d,s,u8,u5,h.bi,h.so,h.cz,x,u1,av,hg,hk,wax0,wax1,wax2,wax3,j,u2]
      ·obtain ⟨m,o,u7,u2⟩:=eqn2
       linarith only[ζ,u0,d,s,h.bi,h.so,h.cz,x,ut,uv,ie,hk,g0x0,wax1,wax2,wax3,n,l,u2]
     ·rcases nu with j|j
      ·obtain ⟨m,o,u7,u2⟩:=eqn2
       linarith only[hg,u4,m]
      ·obtain ⟨m,o,u7,u2⟩:=eqn2
       linarith only[hg,u4,m]
   ·obtain n|n:=nu2
    ·rcases nu with l|l
     ·obtain ⟨j,u3,u6⟩:=eqn2
      linarith only[ζ,u0,d,s,u5,h.bi,h.so,h.cz,x,u1,av,ur,hg,ie,hk,lmu2,xmu2,wax2,n,u6]
     ·obtain ⟨j,u3,u6⟩:=eqn2
      linarith only[ζ,u0,d,s,u5,h.bi,h.so,h.cz,x,u1,av,ur,hg,ie,hk,lmu2,xmu2,wax2,n,u6]
    ·rcases nu with l|l
     ·obtain ⟨j,u3,u6⟩:=eqn2
      linarith only[ζ,u0,d,s,u5,h.bi,h.so,h.cz,x,u1,av,ur,hg,ie,hk,lmu,xmu,wax2,l,u6]
     ·obtain ⟨j,u3,u6⟩:=eqn2
      linarith only[ζ,u0,d,s,h.q.hr,h.bi,h.so,h.cz,x,u1,ur,hk,rv,g0x0,wax0,wax1,wax2,u6]
  ·have y2:=rest2 (by clear ζ;omega)
   simp only[ubq,auxSpec] at y2
   have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain n|n:=nu2;rcases nu with l|l;linarith only[ζ,d,s,u8,u5,h.bi,h.so,h.cz,x,u1,av,cm,hk,hL,lmu2,xmu2,g0x0,y2,y,n,l];linarith only[ζ,d,s,u8,u5,h.bi,h.so,h.cz,x,u1,av,cm,hk,lmu2,xmu2,xmu,g0x0,y2,y,n,l];rcases uca nuq2 with l|⟨l,u4⟩;rcases nu with j|j;linarith only[ζ,d,s,u8,u5,h.bi,h.so,h.cz,x,u1,av,cm,hk,lmu,xmu,g0x0,y2,y,n,l,j];linarith only[ζ,d,s,h.bi,h.so,h.cz,x,ut,uv,cm,ie,hk,lmu2,xmu2,g0x0,y2,y,n,l,j];rcases nu with j|j;linarith only[ζ,d,s,u5,h.bi,h.so,h.cz,x,u1,av,uk,ur,cm,hk,lmu,xmu,g0x0,y2,y,n,j];rcases h.bucket hg with m|⟨m,o⟩|⟨m,o⟩|⟨m,o⟩;exact FQ.f1 Yd 2 g0x0 m;linarith only[ζ,d,s,h.q.hr,h.bi,h.so,h.cz,x,u1,ur,hk,rv,xmu2,g0x0,y2,y,l,u4,j,o];linarith only[ζ,d,s,h.q.hr,h.bi,h.so,h.cz,x,u1,ur,hk,rv,xmu2,y2,y,l,u4,j,m,o];linarith only[ζ,d,s,h.bi,h.so,h.cz,x,u1,ur,cm,ie,hk,rv,xmu,y2,y,n,l,j,o]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have o:=h.q.hc
  have d:=h.q.hX
  have u0:=h.q.hL
  have u1:=h.q.he.1
  have u3:=h.q.hv.1
  have u4:=h.q.hi
  have u5:=h.pay.pos
  have u6:=high.w2
  have u7:=h.pay.pole.1
  have v1:=h.q.ha
  have v6:=h.q.he.2
  have y3:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  refine LB fun ζ=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have extra:=mainY g0x0
   simp only[Main,ubq,auxSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact FQ.f8 Y17 3 u3 h.q.hv.2 v1 h.b0 h.so hg hw m wax0
   ·exact FQ.f8 Y17 4 u3 h.q.hv.2 v1 h.b0 h.so hg hw m wax0
   ·obtain ⟨j,l,x⟩:=uqj (extra) wax0 (by decide)
    linarith only[ζ,o,d,u3,v1,h.b0,h.so,h.cz,u5,u7,av,hg,ie,hw,m,wax0,wax1,wax2,x]
   ·obtain ⟨j,l⟩:=uqk (extra) wax0 (by decide)
    linarith only[ζ,o,u0,d,u1,u4,u3,v1,h.bi,h.so,h.cz,u5,u7,av,hg,m,wax0,wax1,l]
   ·obtain ⟨j,l,x,n⟩:=uql (extra) wax0 (by decide)
    linarith only[ζ,o,u1,u4,u3,v1,h.bi,h.so,h.cz,u5,u7,av,hg,m,wax0,wax1,wax2,wax3,n]
   ·obtain ⟨j,l,x⟩:=uqm (extra) wax0 (by decide)
    obtain s|s:=step53 r 89;linarith only[ζ,o,u0,u3,v1,h.b0,h.so,h.cz,u5,u7,av,hg,ie,m,wax0,wax1,wax2,x,s];rcases h.vCases with u2|⟨u2,u8,v3,v8,v9,v7⟩;rcases h.uCases with u9|⟨u9,y0,y1,y4,y5⟩;obtain v4|v4:=step53 a 0;linarith only[ζ,o,u0,u1,u4,h.bi,h.cz,u5,u7,m,g0x0,wax0,wax1,wax2,x,s,u2,u9,v4];obtain v5|v5:=step53 k 83;linarith only[ζ,o,u0,u3,h.b0,h.so,h.cz,u5,u7,ie,g0x0,wax0,wax1,wax2,x,s,u9,v5];linarith only[ζ,o,u0,u1,u4,h.bi,h.cz,u5,u7,hg,m,wax0,wax1,wax2,x,u2,u9,v4,v5];linarith only[ζ,o,u0,u1,u4,h.bi,h.so,h.cz,u5,um,hg,m,wax0,wax1,wax2,x,u2,y0,y1];linarith only[ζ,o,u0,u4,h.bi,h.so,h.cz,u5,u7,hg,ie,m,wax0,wax1,wax2,x,u2,u8,v7]
   ·rcases h.ubv high with ⟨j,l⟩|⟨j,l,x,n⟩|⟨j,l,x,n⟩|⟨j,l,x,n,v2⟩|⟨j,l,x,n,v2⟩
    ·rcases h.cash67 with s|⟨s,t⟩
     ·exact FQ.f1 Yd 1 j s
     ·obtain ⟨u2,u8,v3,_⟩:=uiO (extra) wax0 (by decide)
      linarith only[ζ,o,d,u1,u4,h.bi,h.cz,y3,av,ie,lm,m,u6,g0x0,wax0,wax1,wax2,t,v3]
    ·obtain ⟨s,t,v0,_⟩:=uiO (extra) wax0 (by decide)
     obtain u2|u2:=h.byR74 42;obtain u9|u9:=step53 p 373;exact FQ.f9 Yr 0 v6 u3 h.q.hv.2 m g0x0 wax0 l n u2 u9;linarith only[ζ,o,d,u3,v1,h.bi,h.cz,ut,lm,u6,g0x0,wax0,wax1,wax2,j,x,v0,u2,u9];linarith only[ζ,o,d,u4,h.bi,h.cz,ut,ie,m,g0x0,wax0,wax1,wax2,j,l,x,n,v0,u2]
    ·obtain ⟨s,t,v0,_⟩:=uiO (extra) wax0 (by decide)
     rcases h.vCases with u2|⟨u2,u8,v3,v8,v9,v7⟩;linarith only[ζ,o,d,v6,v1,h.bi,h.cz,ut,lm,m,g0x0,wax0,wax1,wax2,j,l,n,v0,u2];exact FQ.f6 Yq 1 v6 u4 u6 x u2 u8
    ·obtain ⟨s,t,v0,_⟩:=uiO (extra) wax0 (by decide)
     linarith only[ζ,o,d,u1,u3,h.bi,h.cz,ut,ie,lm,m,g0x0,wax0,wax1,wax2,j,l,n,v0]
    ·obtain ⟨s,t,v0,_⟩:=uiO (extra) wax0 (by decide)
     linarith only[ζ,o,d,u1,u3,h.bi,h.cz,ut,ie,lm,m,g0x0,wax0,wax1,wax2,j,l,n,v0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨j,l⟩|⟨j,l,x,n⟩|⟨j,l,x,n⟩|⟨j,l,x,n,v2⟩|⟨j,l,x,n,v2⟩
     ·rcases h.cash67 with s|⟨s,t⟩
      ·exact FQ.f1 Yd 1 j s
      ·obtain ⟨u2,u8⟩:=ued (extra) wax0 (by decide)
       linarith only[ζ,o,u0,d,u1,u4,h.bi,h.cz,y3,av,ie,lm,m,u6,g0x0,wax0,y7,t,u8]
     ·obtain ⟨s,t⟩:=ued (extra) wax0 (by decide)
      linarith only[ζ,o,u0,d,u1,u3,h.bi,h.cz,ut,ie,m,u6,g0x0,wax0,y7,j,l,n,t]
     ·obtain ⟨s,t⟩:=ued (extra) wax0 (by decide)
      linarith only[ζ,o,u0,d,v6,h.bi,h.cz,ut,ie,lm,m,u6,high.w5,g0x0,wax0,y7,j,n,t]
     ·obtain ⟨s,t⟩:=ued (extra) wax0 (by decide)
      linarith only[ζ,o,u0,d,u1,u3,h.bi,h.cz,ut,ie,lm,m,g0x0,wax0,y7,j,l,n,t]
     ·obtain ⟨s,t⟩:=ued (extra) wax0 (by decide)
      linarith only[ζ,o,u0,d,u1,u3,h.bi,h.cz,ut,ie,lm,m,g0x0,wax0,y7,j,l,n,t]
    ·rcases h.ubv high with ⟨j,l⟩|⟨j,l,x,n⟩|⟨j,l,x,n⟩|⟨j,l,x,n,v2⟩|⟨j,l,x,n,v2⟩
     ·rcases h.cash67 with s|⟨s,t⟩
      ·exact FQ.f1 Yd 1 j s
      ·obtain ⟨u2,u8⟩:=ued (extra) wax0 (by decide)
       linarith only[ζ,o,u0,d,u1,u4,h.bi,h.cz,y3,av,ie,lm,m,u6,g0x0,wax1,ge8,t,u8]
     ·obtain ⟨s,t⟩:=ued (extra) wax0 (by decide)
      linarith only[ζ,o,u0,d,u1,u3,h.bi,h.cz,ut,ie,m,u6,g0x0,wax1,ge8,j,l,n,t]
     ·obtain ⟨s,t⟩:=ued (extra) wax0 (by decide)
      linarith only[ζ,o,u0,d,v6,h.bi,h.cz,ut,ie,lm,m,u6,high.w5,g0x0,wax1,ge8,j,n,t]
     ·obtain ⟨s,t⟩:=ued (extra) wax0 (by decide)
      linarith only[ζ,o,u0,d,u1,u3,h.bi,h.cz,ut,ie,lm,m,g0x0,wax1,ge8,j,l,n,t]
     ·obtain ⟨s,t⟩:=ued (extra) wax0 (by decide)
      linarith only[ζ,o,u0,d,u1,u3,h.bi,h.cz,ut,ie,lm,m,g0x0,wax1,ge8,j,l,n,t]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear ζ;omega)
   simp only[ubq,auxSpec] at y2
   linarith only[ζ,u0,d,u1,u4,h.bi,h.so,h.cz,u5,u7,un,av,lm,m,u6,g0x0,g0x1,y,y2]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear ζ;omega)
   simp only[ubq,auxSpec] at y2
   linarith only[ζ,u0,d,u1,u4,h.bi,h.so,h.cz,u5,u7,un,av,lm,m,u6,g0x0,g0x1,y,y2]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear ζ;omega)
   simp only[ubq,auxSpec] at y2
   linarith only[ζ,u0,d,u1,u4,u3,v1,h.bi,h.so,h.cz,u5,u7,av,m,u6,g0x0,g0x1,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsPay69PriceProofG12863N2
