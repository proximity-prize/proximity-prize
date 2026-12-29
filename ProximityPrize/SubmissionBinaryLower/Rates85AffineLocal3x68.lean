import Mathlib.Tactic.Linarith
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.Rates85EdgePrice70
import ProximityPrize.SubmissionBinaryLower.Rates85Ledger65_s4_joint_01
import ProximityPrize.SubmissionBinaryLower.Rates85LongDueShort70
import ProximityPrize.SubmissionBinaryLower.Rates85MoreEdge72row1_72315
import ProximityPrize.SubmissionBinaryLower.Rates85MoreEdge72row2_72046
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
import ProximityPrize.SubmissionBinaryLower.Rates85TZThree66
set_option Elab.async false
set_option linter.all false
noncomputable section
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower
open AP73
@[reducible] private noncomputable def c7:List FQ.C:=[pc73 [jEw,D1,Cd,A7,A4,AX,Uu,Cc,jwa] [1,-6,2,2,8,6,12,6,10],pc73 [jEw,D1,Cd,AH,A7,A4,AX,Uu,xsh] [1,-6,2,6,2,14,6,12,10],pc73 [xsj,Up,jQT,xsk,jQU,xLJ] [1,-6,-6,12,2,10],pc73 [jwg,KI,CE,A7,AJ,jwK,Ci] [-4,1,3,3,3,6,5],pc73 [Ke,jwi,Rf,CE,Jc,A7,jcU,xy4] [12,8,4,8,4,12,3,12],pc73 [jwg,KI,CE,A7,WC,jQV,Ci] [-4,1,3,3,3,6,5],pc73 [Ke,jwi,Rf,SW,jcU,Cc,C2,xsm] [36,24,12,4,9,28,4,36],pc73 [jEw,D1,Cd,AH,A7,A4,AX,Uu,jcQ] [-1,-4,8,24,8,56,4,8,20],pc73 [jwb,GJ,xyn,A7,A4,A0,jcR,xyo,Cc,AY] [1,-6,2,4,8,4,12,10,8,8],pc73 [xyp,jD5,xtD,CE,jjh,A7,jVx,xyq,JL,xyr] [-10,25,50,42,15,42,1,5,20,2]]
private theorem k7:FQ.allOk 11 c7=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
end
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
open FQ
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBXy:MixRules62 .psi 128 ⟨1652568929,1202857080,-1729251902,359443572,1010838356,-1370265928,-250794897,0,23862469,5000,27849232,40594046,-552072147,100,55782106,0,5249180⟩ 46951184:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have A:=h.q.hv.1
  have B:=h.q.hc
  have C:=h.q.hL
  have D:=h.q.hr
  have G:=h.q.hv.2
  have M:=h.limit
  have R:=h.q.he.1
  have S:=h.bi
  have U:=h.cz
  have f:=h.pay.pole.1
  have n:=h.q.he.2
  have o:=h.q.hi
  have A1:=h.pay.floor
  have A4:=h.pay.pos
  have A5:=hz.hw
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,ubq,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨E,J,A9,A7⟩|⟨E,J⟩|⟨E,J⟩|⟨E,J⟩|⟨E,J⟩
  ·rcases uqn (mix) E (by decide) with ⟨F,x,A3,A6⟩|⟨F,x,A3,A6,A8⟩;linarith only[E,ezr,erz,ue,kwz,o,f,U,J,A7,A6,un,B,A4,S,ζ];linarith only[E,ezr,erz,ue,kwz,o,f,J,A7,un,B,A4,A6,A8,S,ζ]
  ·rcases h.fix with F|⟨F,x,A3⟩
   ·rcases uhz (mix) E (by decide) with ⟨g,P⟩|⟨g,P,s⟩
    ·rcases h.ucJ with ⟨l,W⟩|⟨l,W⟩|⟨l,W,y,j⟩|⟨l,W,y,j⟩|⟨l,W,y,j⟩|⟨l,W,y,j⟩|⟨l,W,y,j⟩
     ·linarith only[l,F]
     ·linarith only[E,ezr,ez,G,C,U,A,B,P,J,ut,rb,S,F,M,W,ζ]
     ·rcases h.ucM with d|d|d|d|⟨d,A2⟩|d|d|d;linarith only[d,F];linarith only[W,d];linarith only[E,ez,y,erz,C,U,A,D,B,P,J,ut,j,S,F,d,ζ];linarith only[E,ez,erz,C,d,U,A,D,R,B,P,J,ut,S,F,M,ζ];linarith only[E,G,erz,C,A2,U,A,D,B,P,J,ut,S,F,M,re,ζ];linarith only[E,G,y,erz,C,d,U,A,D,R,B,P,J,ut,S,F,ζ];linarith only[E,G,erz,C,d,U,A,D,B,P,J,ut,S,F,M,re,ζ];linarith only[E,G,erz,C,d,U,A,D,R,B,P,J,ut,S,F,M,ζ]
     ·rcases h.zero66 with d|d|d|d;linarith only[d,F];linarith only[W,d];rcases h.ucM with Q|Q|Q|Q|⟨Q,t⟩|Q|Q|Q;linarith only[Q,F];linarith only[W,Q];rcases h.zero67 with V|V|V|⟨V,A0⟩|V|V|V;linarith only[V,F];linarith only[W,V];linarith only[E,ezr,erz,C,V,U,D,B,P,J,ut,j,S,F,Q,d,ζ];linarith only[E,ezr,erz,C,A0,U,D,B,P,J,ut,j,S,F,Q,d,ζ];linarith only[E,ezr,erz,C,V,U,D,B,P,J,ut,j,S,F,Q,d,ζ];linarith only[E,ezr,erz,C,V,U,D,B,P,J,ut,j,S,F,Q,d,ζ];linarith only[E,ezr,erz,C,V,U,D,B,P,J,ut,j,S,F,Q,d,ζ];linarith only[E,G,erz,C,Q,U,A,D,R,B,P,J,ut,S,F,M,ζ];linarith only[E,G,erz,C,t,Q,U,D,B,P,J,ut,S,F,M,d,ζ];linarith only[E,G,erz,C,Q,U,A,D,B,P,J,ut,j,S,F,d,ζ];linarith only[E,G,erz,C,Q,U,A,D,B,P,J,ut,S,F,M,d,ζ];linarith only[E,G,erz,C,Q,U,A,D,R,B,P,J,ut,S,F,M,ζ];linarith only[E,ezr,erz,C,o,f,U,A,un,B,P,J,j,S,d,n,ζ]
     ·linarith only[E,ez,G,y,erz,C,U,A,D,B,P,J,ut,j,S,F,ζ]
     ·rcases h.noGPay with d|⟨d,A2⟩|d;linarith only[E,d,h.so,G,h.b0,A,R,az,A5];linarith only[d,F];rcases h.zero67 with Q|Q|Q|⟨Q,t⟩|Q|Q|Q;linarith only[Q,F];linarith only[W,Q];rcases h.ucM with V|V|V|V|⟨V,A0⟩|V|V|V;linarith only[V,F];linarith only[W,V];linarith only[E,erz,C,Q,U,A,D,R,B,P,J,ut,j,S,F,V,ζ];linarith only[E,ez,erz,C,V,U,A,D,R,B,P,J,ut,S,F,M,ζ];linarith only[E,ez,erz,C,A0,U,A,D,R,B,P,J,ut,S,F,M,ζ];linarith only[E,ez,erz,C,V,U,A,D,R,B,P,J,ut,j,S,F,ζ];linarith only[E,ez,erz,C,V,U,A,D,R,B,P,J,ut,S,F,M,ζ];linarith only[E,ez,erz,C,V,U,A,D,R,B,P,J,ut,S,F,M,ζ];rcases h.ucM with V|V|V|V|⟨V,A0⟩|V|V|V;linarith only[V,F];linarith only[W,V];linarith only[E,ezr,erz,C,t,Q,U,D,B,P,J,ut,S,F,V,re,ζ];linarith only[E,ez,erz,C,V,U,A,D,R,B,P,J,ut,S,F,M,ζ];linarith only[E,ez,G,erz,C,A0,U,A,D,B,P,J,ut,S,F,M,ζ];linarith only[E,G,erz,C,V,U,A,D,R,B,P,J,ut,j,S,F,ζ];linarith only[E,ez,G,erz,C,V,U,A,D,B,P,J,ut,S,F,M,ζ];linarith only[E,G,erz,C,V,U,A,D,R,B,P,J,ut,S,F,M,ζ];linarith only[E,G,erz,C,Q,U,A,D,B,P,J,ut,j,S,F,A5,ζ];rcases h.ucM with V|V|V|V|⟨V,A0⟩|V|V|V;linarith only[V,F];linarith only[W,V];linarith only[E,ezr,erz,C,Q,U,D,B,P,J,ut,j,S,F,V,re,ζ];linarith only[E,ez,erz,C,V,U,A,D,R,B,P,J,ut,S,F,M,ζ];linarith only[E,ez,G,erz,C,A0,U,A,D,B,P,J,ut,S,F,M,ζ];linarith only[E,G,erz,C,V,U,A,D,B,P,J,ut,j,S,F,A5,ζ];linarith only[E,ez,G,erz,C,V,U,A,D,B,P,J,ut,S,F,M,ζ];linarith only[E,G,erz,C,V,U,A,D,R,B,P,J,ut,S,F,M,ζ];rcases h.ucM with V|V|V|V|⟨V,A0⟩|V|V|V;linarith only[V,F];linarith only[W,V];linarith only[E,ezr,erz,C,Q,U,D,B,P,J,ut,j,S,F,V,re,ζ];linarith only[E,ez,erz,C,V,U,A,D,R,B,P,J,ut,S,F,M,ζ];linarith only[E,ez,G,erz,C,A0,U,A,D,B,P,J,ut,S,F,M,ζ];linarith only[E,G,erz,C,V,U,A,D,R,B,P,J,ut,j,S,F,ζ];linarith only[E,ez,G,erz,C,V,U,A,D,B,P,J,ut,S,F,M,ζ];linarith only[E,G,erz,C,V,U,A,D,R,B,P,J,ut,S,F,M,ζ]
     ·rcases h.zero67 with d|d|d|⟨d,A2⟩|d|d|d;linarith only[d,F];linarith only[W,d];rcases h.ucM with Q|Q|Q|Q|⟨Q,t⟩|Q|Q|Q;linarith only[Q,F];linarith only[W,Q];linarith only[E,erz,C,d,U,A,D,R,B,P,J,ut,j,S,F,Q,ζ];linarith only[E,ez,erz,C,Q,U,A,D,R,B,P,J,ut,S,F,M,ζ];linarith only[E,G,erz,C,t,U,A,D,B,P,J,ut,S,F,M,re,ζ];linarith only[E,ez,erz,C,Q,U,A,D,R,B,P,J,ut,j,S,F,ζ];linarith only[E,ez,erz,C,Q,U,A,D,R,B,P,J,ut,S,F,M,ζ];linarith only[E,ez,erz,C,Q,U,A,D,R,B,P,J,ut,S,F,M,ζ];rcases h.ucM with Q|Q|Q|Q|⟨Q,t⟩|Q|Q|Q;linarith only[Q,F];linarith only[W,Q];linarith only[E,ezr,erz,C,A2,f,U,A,D,un,B,P,J,j,S,Q,ζ];linarith only[E,G,erz,C,Q,U,A,D,R,B,P,J,ut,S,F,M,ζ];linarith only[E,ez,G,erz,C,t,U,A,D,B,P,J,ut,S,F,M,ζ];linarith only[E,G,erz,C,Q,U,A,D,R,B,P,J,ut,j,S,F,ζ];linarith only[E,ez,G,erz,C,Q,U,A,D,B,P,J,ut,S,F,M,ζ];linarith only[E,G,erz,C,Q,U,A,D,R,B,P,J,ut,S,F,M,ζ];linarith only[E,G,erz,C,d,U,A,D,R,B,P,J,ut,j,S,F,ζ];rcases h.ucM with Q|Q|Q|Q|⟨Q,t⟩|Q|Q|Q;linarith only[Q,F];linarith only[W,Q];linarith only[E,ezr,erz,C,d,U,D,B,P,J,ut,j,S,F,Q,re,ζ];linarith only[E,ez,erz,C,Q,U,A,D,R,B,P,J,ut,S,F,M,ζ];linarith only[E,ez,G,erz,C,t,U,A,D,B,P,J,ut,S,F,M,ζ];linarith only[E,G,erz,C,Q,U,A,D,R,B,P,J,ut,j,S,F,ζ];linarith only[E,ez,G,erz,C,Q,U,A,D,B,P,J,ut,S,F,M,ζ];linarith only[E,G,erz,C,Q,U,A,D,R,B,P,J,ut,S,F,M,ζ];rcases h.ucM with Q|Q|Q|Q|⟨Q,t⟩|Q|Q|Q;linarith only[Q,F];linarith only[W,Q];linarith only[E,ezr,erz,C,d,U,D,B,P,J,ut,j,S,F,Q,re,ζ];linarith only[E,ez,erz,C,Q,U,A,D,R,B,P,J,ut,S,F,M,ζ];linarith only[E,ez,G,erz,C,t,U,A,D,B,P,J,ut,S,F,M,ζ];linarith only[E,G,erz,C,Q,U,A,D,R,B,P,J,ut,j,S,F,ζ];linarith only[E,ez,G,erz,C,Q,U,A,D,B,P,J,ut,S,F,M,ζ];linarith only[E,G,erz,C,Q,U,A,D,R,B,P,J,ut,S,F,M,ζ]
    ·linarith only[E,ez,G,erz,C,A,D,B,P,J,s,ut,rb,S,F,ζ]
   ·rcases h.cash67 with g|⟨g,P⟩;linarith only[F,g];rcases uhz (mix) E (by decide) with ⟨l,W⟩|⟨l,W,y⟩;obtain d|d:=h.byT74 66;linarith only[E,A1,ezr,av,erz,C,U,A,D,R,B,W,J,P,d,S,ζ];linarith only[E,A1,ezr,G,erz,C,U,h.q.ha,A,D,un,B,W,J,d,S,ζ];linarith only[E,A1,ezr,G,av,erz,C,A,D,R,B,W,J,y,P,S,ζ]
  ·rcases h.noGPay with F|⟨F,x⟩|F
   ·linarith only[E,F,h.so,G,h.b0,A,R,az,A5]
   ·rcases h.cash67 with g|⟨g,P⟩
    ·linarith only[F,g]
    ·obtain ⟨l,W⟩:=ugc (mix) E (by decide)
     linarith only[E,A1,ezr,ez,av,erz,C,U,A,D,R,B,W,J,P,S,ζ]
   ·rcases h.ucJ with ⟨g,P⟩|⟨g,P⟩|⟨g,P,s,m⟩|⟨g,P,s,m⟩|⟨g,P,s,m⟩|⟨g,P,s,m⟩|⟨g,P,s,m⟩
    ·rcases h.cash67 with l|⟨l,W⟩
     ·linarith only[g,l]
     ·obtain ⟨d,A2⟩:=ugc (mix) E (by decide)
      linarith only[E,ezr,ez,erz,C,U,A,D,B,A2,J,W,F,az,S,A5,ζ]
    ·obtain ⟨l,W⟩:=ugc (mix) E (by decide)
     linarith only[E,ezr,ez,C,o,f,U,un,B,W,J,F,S,M,P,n,ζ]
    ·obtain ⟨l,W⟩:=ugc (mix) E (by decide)
     linarith only[E,G,erz,C,U,A,D,R,B,W,J,ut,m,S,g,M,ζ]
    ·obtain ⟨l,W⟩:=ugc (mix) E (by decide)
     linarith only[E,ezr,ez,erz,C,f,U,A,un,B,W,J,m,S,M,n,ζ]
    ·obtain ⟨l,W⟩:=ugc (mix) E (by decide)
     linarith only[E,ez,G,s,erz,C,U,A,D,B,W,J,ut,m,S,g,ζ]
    ·obtain ⟨l,W⟩:=ugc (mix) E (by decide)
     linarith only[E,ezr,ez,C,o,f,U,un,B,W,J,F,m,S,M,n,ζ]
    ·obtain ⟨l,W⟩:=ugc (mix) E (by decide)
     linarith only[E,ezr,ez,erz,C,o,f,U,un,B,W,J,m,S,M,n,ζ]
  ·rcases h.noGPay with F|⟨F,x⟩|F
   ·linarith only[F,h.so,G,h.b0,A,R,E,az,A5]
   ·rcases h.cash67 with g|⟨g,P⟩
    ·linarith only[F,g]
    ·obtain ⟨l,W⟩:=ugT (mix) E (by decide)
     linarith only[A1,ezr,ez,erz,C,U,h.q.ha,A,D,B,J,W,E,P,S,A5,ζ]
   ·rcases h.ucJ with ⟨g,P⟩|⟨g,P⟩|⟨g,P,s,m⟩|⟨g,P,s,m⟩|⟨g,P,s,m⟩|⟨g,P,s,m⟩|⟨g,P,s,m⟩
    ·rcases h.cash67 with l|⟨l,W⟩
     ·linarith only[g,l]
     ·obtain ⟨d,A2⟩:=ugT (mix) E (by decide)
      linarith only[ezr,ez,erz,C,U,A,D,B,J,A2,E,W,F,az,S,A5,ζ]
    ·obtain ⟨l,W⟩:=ugT (mix) E (by decide)
     linarith only[ezr,ez,C,o,f,U,un,B,J,W,E,F,S,M,P,n,ζ]
    ·obtain ⟨l,W⟩:=ugT (mix) E (by decide)
     linarith only[G,erz,C,U,A,D,R,B,J,W,ut,E,m,S,g,M,ζ]
    ·obtain ⟨l,W⟩:=ugT (mix) E (by decide)
     linarith only[ezr,ez,erz,C,f,U,A,un,B,J,W,E,m,S,M,n,ζ]
    ·obtain ⟨l,W⟩:=ugT (mix) E (by decide)
     linarith only[ez,G,s,erz,C,U,A,D,B,J,W,ut,E,m,S,g,ζ]
    ·obtain ⟨l,W⟩:=ugT (mix) E (by decide)
     linarith only[ezr,ez,C,o,f,U,un,B,J,W,E,F,m,S,M,n,ζ]
    ·obtain ⟨l,W⟩:=ugT (mix) E (by decide)
     linarith only[ezr,ez,erz,C,o,f,U,un,B,J,W,E,m,S,M,n,ζ]
  ·rcases uqo (mix) E (by decide) with ⟨F,x,A3⟩|⟨F,x,A3⟩|⟨F,x⟩;linarith only[ez,uv,C,kwz,o,U,B,A4,A3,kz,ut,J,E,S,uk,ζ];linarith only[ez,uv,C,kwz,o,B,A4,x,A3,kz,ut,J,E,S,uk,ζ];linarith only[ez,x,uv,C,kwz,o,U,B,A4,kz,ut,J,F,S,uk,ζ]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have A:=h.pay.pole.1
  have C:=h.q.he.2
  have D:=h.pay.pos
  have F:=h.q.hL
  have Q:=h.q.hv.2
  have V:=h.q.hi
  have W:=h.cz
  have d:=h.bi
  have f:=h.so
  have g:=h.q.hv.1
  have s:=h.q.ha
  have x:=h.pay.floor
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨B,M⟩|⟨B,M⟩|⟨B,M,o⟩|⟨B,M,o⟩|⟨B,M⟩
  ·rcases hf with E|E;rcases ulh (ucN mix hp) B (by decide) with ⟨J,U⟩|⟨J,U,j⟩;linarith only[M,U,f,Q,uv,F,V,A,W,D,hg,E,cm,d,uk,C,ζ];linarith only[M,f,Q,uv,F,J,A,W,D,hg,j,ut,E,cm,d,C,ζ];rcases ulh (ucN mix hp) B (by decide) with ⟨J,U⟩|⟨J,U,j⟩;linarith only[M,U,E,f,av,F,V,A,W,s,g,D,hg,B,cm,d,C,ζ];linarith only[M,E,f,av,F,V,A,W,s,g,D,hg,j,B,cm,d,C,ζ]
  ·rcases hf with E|E
   ·rcases h.far1 hg more B with J|J
    ·obtain ⟨P,R,t⟩:=uet (ucN mix hp) B (by decide)
     linarith only[B,f,Q,uv,F,A,W,D,hg,M,t,ut,E,cm,d,C,ζ]
    ·rcases h.bucket hg with P|⟨P,R⟩|⟨P,R⟩|⟨P,R⟩
     ·linarith only[P,J]
     ·obtain ⟨l,m,S⟩:=uet (ucN mix hp) B (by decide)
      linarith only[B,R,f,Q,uv,F,A,W,D,M,S,J,ut,E,d,C,ζ]
     ·obtain ⟨l,m,S⟩:=uet (ucN mix hp) B (by decide)
      linarith only[B,P,f,Q,uv,F,A,W,D,M,S,R,ut,E,d,C,ζ]
     ·obtain ⟨l,m,S⟩:=uet (ucN mix hp) B (by decide)
      linarith only[B,f,ie,uv,F,A,W,D,M,S,ut,P,R,E,d,C,ζ]
   ·rcases h.far1 hg more B with J|J
    ·obtain ⟨P,R,t⟩:=uet (ucN mix hp) B (by decide)
     linarith only[B,E,f,av,F,V,A,W,s,g,D,hg,M,t,cm,d,C,ζ]
    ·rcases h.bucket hg with P|⟨P,R⟩|⟨P,R⟩|⟨P,R⟩
     ·linarith only[P,J]
     ·obtain ⟨l,m,S⟩:=uet (ucN mix hp) B (by decide)
      linarith only[B,R,E,f,av,F,V,A,W,s,g,D,M,S,J,d,C,ζ]
     ·obtain ⟨l,m,S⟩:=uet (ucN mix hp) B (by decide)
      linarith only[B,P,E,f,av,F,V,A,W,s,g,D,M,S,R,d,C,ζ]
     ·obtain ⟨l,m,S⟩:=uet (ucN mix hp) B (by decide)
      linarith only[B,E,f,av,F,V,A,W,s,g,D,M,S,P,R,d,C,ζ]
  ·rcases id hp with E|⟨E,n⟩|E;linarith only[B,E];rcases umh (ucN mix hp) B (by decide) with ⟨J,U,j⟩|⟨J,U⟩;linarith only[her,f,Q,uv,V,A,W,n,D,j,B,o,cm,d,gr,C,ζ];linarith only[E,J];rcases umh (ucN mix hp) B (by decide) with ⟨J,U,j⟩|⟨J,U⟩;linarith only[J,E];linarith only[x,her,Q,av,uv,F,V,A,W,U,E,o,cm,d,gr,C,hw,ζ]
  ·obtain ⟨E,n⟩:=uqh (ucN mix hp) B (by decide)
   linarith only[x,her,Q,av,uv,F,V,A,W,o,n,B,cm,d,gr,C,hw,ζ]
  ·obtain ⟨E,n⟩:=uqi (ucN mix hp) B (by decide)
   linarith only[x,her,Q,av,uv,F,h.b0,A,W,M,n,B,cm,d,gr,C,hw,ζ]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have A:=h.pay.pos
  have B:=h.pay.pole.1
  have C:=h.q.he.2
  have J:=h.q.hi
  have Q:=h.q.hc
  have U:=h.cz
  have V:=h.bi
  have W:=h.so
  have o:=h.q.hv.1
  have A6:=h.q.ha
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain F|F:=h.step hg
  ·specialize eqn2 F
   simp only[ubq,psiSpec] at eqn2
   specialize eqn F
   simp only[Mode53.spec,ubL,ubM] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=uq7 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases uz3 eqn eqn2 um67 ur67 (by decide) with ⟨⟨f,g⟩,eqn2⟩|⟨⟨f,g,j,A1⟩,eqn2⟩|⟨⟨f,g,j,A1⟩,eqn2⟩|⟨⟨f,g,j⟩,eqn2⟩
   ·obtain D|D:=nu2
    ·obtain ⟨P,A2⟩:=eqn2
     linarith only[W,av,J,B,U,hL,A6,o,Q,A,hg,A2,g,hs,D,V,P,C,ζ]
    ·rcases uca nuq2 with S|⟨S,l⟩
     ·obtain ⟨E,n⟩:=eqn2
      linarith only[W,ie,uv,J,U,hL,Q,A,hg,n,g,ut,hs,D,V,E,C,ζ]
     ·obtain ⟨E,n⟩:=eqn2
      linarith only[hg,l,E]
   ·obtain D|D:=nu2
    ·obtain ⟨P,A2,d,A4⟩:=eqn2
     linarith only[W,av,J,B,U,A6,o,Q,A,hg,A4,g,A1,hs,D,V,P,C,ζ]
    ·rcases uca nuq2 with S|⟨S,l⟩
     ·obtain ⟨E,n,A3,s⟩:=eqn2
      linarith only[W,ie,uv,J,U,Q,A,hg,s,g,A1,ut,hs,D,V,E,C,ζ]
     ·obtain ⟨E,n,A3,s⟩:=eqn2
      linarith only[hg,l,E]
   ·obtain D|D:=nu2
    ·obtain ⟨P,A2,d,A4⟩:=eqn2
     linarith only[W,av,J,B,U,A6,o,Q,A,hg,A4,g,hs,D,A1,V,P,C,ζ]
    ·rcases uca nuq2 with S|⟨S,l⟩
     ·obtain ⟨E,n,A3,s⟩:=eqn2
      linarith only[F,W,ie,uv,J,U,Q,A,s,g,ut,hs,A1,D,V,S,C,ζ]
     ·obtain ⟨E,n,A3,s⟩:=eqn2
      linarith only[hg,l,E]
   ·obtain D|D:=nu2
    ·obtain ⟨P,A2,d⟩:=eqn2
     linarith only[F,W,av,ue,J,B,U,un,Q,A,rv,hs,D,d,j,lmu2,V,C,ζ]
    ·obtain ⟨P,A2,d⟩:=eqn2
     rcases h.vCases with E|⟨E,n,A3,s,B0,A5⟩
     ·obtain x|x:=step53 w 0;linarith only[F,hk,ue,J,B,U,Q,A,f,d,j,V,E,uk,re,x,ζ];rcases h.uCases with m|⟨m,A7,A8,B1,B2⟩;obtain A0|A0:=step53 i 0;linarith only[F,x,W,B,U,o,Q,A,hs,f,d,j,A0,V,m,C,ζ];linarith only[F,hk,A0,W,B,U,Q,A,f,d,j,V,E,m,C,re,ζ];rcases h.cash67 with A0|⟨A0,A9⟩;linarith only[A7,A0];linarith only[F,hk,h.q.hv.2,ue,U,Q,A,m,A8,f,d,j,A9,V,E,uk,C,ζ]
     ·have vr:=hv E
      rcases uca nuq2 with x|⟨x,B3⟩;linarith only[F,E,W,h.q.hv.2,B,U,Q,A,hs,f,d,j,D,V,x,A5,C,ζ];obtain m|m:=h.byR74 0;linarith only[vr,m,C];linarith only[F,E,W,J,B,U,Q,A,m,hs,f,d,j,V,A5,C,ζ]
  ·have y2:=rest2 (by clear * - F;omega)
   simp only[ubq,psiSpec] at y2
   have y:=rest (by clear * - F;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain D|D:=nu2;rcases nu with S|S;linarith only[y2,y,W,av,J,B,U,hL,A6,o,A,F,hs,D,S,cm,lmu2,V,C,ζ];linarith only[y2,y,W,av,J,B,U,A6,o,A,F,hs,D,S,cm,lmu2,lmu,V,C,ζ];rcases uca nuq2 with S|⟨S,l⟩;rcases nu with P|P;linarith only[y2,y,W,ie,av,J,B,U,un,A,F,hs,P,D,cm,lmu,V,S,C,ζ];linarith only[y2,y,W,ie,uv,B,U,A,F,ut,hs,D,P,cm,lmu2,V,S,C,ζ];rcases nu with P|P;linarith only[y2,y,W,av,ue,J,B,U,un,A,F,rv,hs,P,l,cm,lmu,V,C,ζ];linarith only[y2,y,W,uv,ue,J,U,A,F,rv,ut,hs,S,l,P,cm,V,C,ζ]

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have A:=h.q.he.2
  have B:=high.eq
  have D:=h.q.hv.1
  have E:=h.q.hL
  have M:=h.q.hv.2
  have Q:=h.cz
  have R:=h.q.hc
  have W:=h.pay.pos
  have f:=h.bi
  have j:=h.pay.floor
  have n:=h.pay.pole.1
  have t:=h.q.hi
  have x:=high.w2
  have A4:=h.so
  have A5:=h.q.ha
  have B0:=h.b0
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with F|⟨F,s⟩|⟨F,s⟩|⟨F,s⟩
  ·have extra:=mainY F
   simp only[Main,ubq,psiSpec] at extra
   specialize one F
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨J,l,A2,C1⟩|⟨J,l,A2⟩|⟨J,l,A2⟩|⟨J,l⟩|⟨J,l,A2,C1⟩|⟨J,l,A2⟩|⟨J,l,A2,_⟩|⟨J,l⟩
   ·linarith only[J,B,A4,M,hw,B0,D,A5,hg]
   ·linarith only[J,B,A4,M,hw,B0,D,A5,hg]
   ·obtain ⟨C,U,o⟩:=uqj (extra) J (by decide)
    linarith only[J,B,A4,av,hw,la,B0,Q,l,D,R,W,hg,o,A2,ut,A,ζ]
   ·obtain ⟨C,U⟩:=uqk (extra) J (by decide)
    rcases h.uCases with P|⟨P,S,A1,A6,B8⟩;obtain d|d:=step53 r 115;obtain g|g:=step53 i 0;exact f11 (x8:=0) (x9:=0) (x10:=0) k7 0 J B A4 B0 D A5 hg g d;obtain V|V:=step53 r 114;exact f11 (x8:=0) (x9:=0) (x10:=0) k7 1 J B A4 M B0 D A5 hg V;obtain A0|A0:=step53 k 69;linarith only[J,V,A4,M,B0,D,A0];linarith only[C,F,g,V,A0,M,E,n,Q,R,W,U,l,f,P,A,ζ];rcases h.vCases with g|⟨g,B2,B9,B5,B3,B6⟩;rcases h.ueM high with ⟨V,C0⟩|V|⟨V,C0,C2,C3⟩|⟨V,C0,C2,C3⟩;linarith only[J,F,d,A4,E,t,Q,R,W,V,U,l,f,g,P,A,ζ];linarith only[J,F,B,d,E,t,n,Q,R,W,U,l,f,V,g,P,A,ζ];linarith only[J,B,A4,E,t,n,Q,R,W,hg,C0,U,l,f,g,P,A,ζ];linarith only[J,B,A4,M,hw,B0,D,hg,C2,A];obtain V|V:=step53 r 116;exact f11 (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) k7 2 J B B2 hg B5 V;linarith only[J,F,B2,g,B,V,E,t,n,Q,R,W,U,l,f,P,A,ζ];linarith only[J,B,A4,uv,E,t,Q,R,W,hg,S,A1,U,l,f,um,A,ζ]
   ·obtain ⟨C,U,o,m⟩:=uql (extra) J (by decide)
    linarith only[J,B,A4,av,la,t,B0,Q,l,D,R,W,hg,m,C1,ut,A,ζ]
   ·obtain ⟨C,U,o⟩:=uqm (extra) J (by decide)
    rcases h.uCases with P|⟨P,S,A1,A6,B8⟩;obtain d|d:=h.byR74 44;linarith only[J,B,av,la,E,B0,n,Q,A5,R,W,hg,A2,o,d,P,A,ζ];linarith only[J,F,B,A4,uv,la,E,t,n,Q,R,W,A2,o,d,P,A,ζ];linarith only[J,B,A4,uv,E,t,Q,R,W,hg,S,A1,A2,o,f,um,A,ζ]
   ·rcases h.ubv high with ⟨C,U⟩|⟨C,U,o,m⟩|⟨C,U,o,m⟩|⟨C,U,o,m,B4⟩|⟨C,U,o,m,B4⟩
    ·rcases h.cash67 with P|⟨P,S⟩
     ·linarith only[C,P]
     ·obtain ⟨d,A3,B7,_⟩:=uiO (extra) J (by decide)
      rcases h.vCases with g|⟨g,B2,B9,B5,B3,B6⟩;obtain V|V:=h.byT74 46;linarith only[J,F,B,lm,j,av,Q,l,A5,R,B7,A2,S,V,f,g,A,ζ];linarith only[J,F,B,lm,j,M,av,Q,l,D,R,B7,A2,V,f,A,x,ζ];linarith only[C,B3]
    ·obtain ⟨P,S,A1,_⟩:=uiO (extra) J (by decide)
     obtain d|d:=step53 p 373;linarith only[J,F,B,M,U,Q,l,D,R,A1,A2,ut,o,m,f,C,d,ζ];linarith only[J,F,B,d,av,n,Q,l,un,R,A1,A2,o,m,f,A,x,ζ]
    ·obtain ⟨P,S,A1,_⟩:=uiO (extra) J (by decide)
     rcases h.vCases with d|⟨d,A3,B7,C4,C5,C6⟩;linarith only[J,F,B,lm,Q,l,A5,R,U,A1,A2,ut,m,f,C,d,A,ζ];linarith only[d,A3,t,o,A,x]
    ·obtain ⟨P,S,A1,_⟩:=uiO (extra) J (by decide)
     linarith only[J,F,B,lm,ie,Q,l,D,R,A1,A2,ut,U,m,f,C,A,ζ]
    ·obtain ⟨P,S,A1,_⟩:=uiO (extra) J (by decide)
     linarith only[J,F,B,lm,M,ie,Q,l,D,R,A1,A2,ut,U,m,f,C,ζ]
   ·rcases se F J with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨C,U⟩|⟨C,U,o,m⟩|⟨C,U,o,m⟩|⟨C,U,o,m,B4⟩|⟨C,U,o,m,B4⟩
     ·rcases h.cash67 with P|⟨P,S⟩
      ·linarith only[C,P]
      ·obtain ⟨d,A3⟩:=ued (extra) J (by decide)
       linarith only[F,B,lm,j,M,av,uv,E,Q,R,A3,y7,J,S,f,A,x,ζ]
     ·obtain ⟨P,S⟩:=ued (extra) J (by decide)
      linarith only[F,B,M,E,Q,D,R,S,y7,ut,J,o,m,f,C,A,x,ζ]
     ·obtain ⟨P,S⟩:=ued (extra) J (by decide)
      linarith only[F,B,lm,ie,E,Q,R,S,y7,ut,high.w5,J,m,f,C,A,x,ζ]
     ·obtain ⟨P,S⟩:=ued (extra) J (by decide)
      linarith only[F,B,lm,M,ie,E,Q,D,R,S,y7,ut,J,U,m,f,C,ζ]
     ·obtain ⟨P,S⟩:=ued (extra) J (by decide)
      linarith only[F,B,lm,ie,E,Q,D,R,S,y7,ut,J,U,m,f,C,A,ζ]
    ·rcases h.ubv high with ⟨C,U⟩|⟨C,U,o,m⟩|⟨C,U,o,m⟩|⟨C,U,o,m,B4⟩|⟨C,U,o,m,B4⟩
     ·rcases h.cash67 with P|⟨P,S⟩
      ·linarith only[C,P]
      ·obtain ⟨d,A3⟩:=ued (extra) J (by decide)
       linarith only[F,B,lm,j,M,av,uv,E,Q,R,l,A3,ge8,S,f,A,x,ζ]
     ·obtain ⟨P,S⟩:=ued (extra) J (by decide)
      linarith only[F,B,M,E,Q,D,R,l,S,ut,ge8,o,m,f,C,A,x,ζ]
     ·obtain ⟨P,S⟩:=ued (extra) J (by decide)
      linarith only[F,B,lm,ie,E,Q,R,l,S,ut,high.w5,ge8,m,f,C,A,x,ζ]
     ·obtain ⟨P,S⟩:=ued (extra) J (by decide)
      linarith only[F,B,lm,ie,E,Q,D,R,l,S,ut,ge8,U,m,f,C,A,ζ]
     ·obtain ⟨P,S⟩:=ued (extra) J (by decide)
      linarith only[F,B,lm,ie,E,Q,D,R,l,S,ut,ge8,U,m,f,C,A,ζ]
  ·have y:=rest (by clear * - F;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear * - F;omega)
   simp only[ubq,psiSpec] at y2
   rcases hb2 F with C|⟨C,U⟩|C;linarith only[F,B,s,A4,av,la,E,t,B0,Q,D,W,y2,y,ut,C,A,ζ];linarith only[C,F,B,s,A4,av,la,t,B0,Q,U,D,W,y2,y,ut,A,ζ];rcases h.ubv high with ⟨P,S⟩|⟨P,S,A1,A6⟩|⟨P,S,A1,A6⟩|⟨P,S,A1,A6,B8⟩|⟨P,S,A1,A6,B8⟩;rcases h.cash67 with d|⟨d,A3⟩;linarith only[P,d];rcases h.vCases with g|⟨g,B2,B9,B5,B3,B6⟩;obtain V|V:=h.byR74 84;exact f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) k7 3 F lm M D A5 V A;rcases h.uCases with A0|⟨A0,C8,C7,C9,D0⟩;obtain A9|A9:=step53 T 99;obtain A8|A8:=h.byT74 24;obtain B1|B1:=step53 p 30;obtain A7|A7:=step53 b 0;linarith only[F,B,s,lm,j,E,Q,y2,y,C,V,A3,A8,A7,g,A0,B1,ζ];linarith only[F,B,s,lm,A7,E,Q,y2,y,C,V,A3,A8,f,g,A0,A,ζ];obtain A7|A7:=step53 b 0;linarith only[F,B,s,lm,j,E,t,Q,y2,y,C,V,A3,A7,g,A0,A,ζ];linarith only[F,B,s,lm,A7,B1,E,Q,y2,y,C,V,A3,f,g,A0,A,ζ];linarith only[un,A8,A9];obtain A8|A8:=step53 k 180;exact f11 (x8:=0) (x9:=0) (x10:=0) k7 4 B F lm M ie D C A8;obtain B1|B1:=step53 p 27;obtain A7|A7:=step53 b 0;linarith only[F,B,s,lm,j,A8,A9,E,Q,y2,y,V,A7,g,A0,A,B1,ζ];linarith only[F,B,s,lm,j,A7,A8,E,Q,y2,y,V,A3,f,g,A0,A,ζ];linarith only[F,B,s,lm,j,B1,A9,E,Q,y2,y,C,V,f,g,A0,A,ζ];obtain A9|A9:=h.byR74 85;exact f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) k7 5 F lm M D C7 A9 A;linarith only[F,B,s,j,M,ie,E,Q,y2,y,C,A9,high.w5,A3,f,g,um,ζ];linarith only[P,B3];obtain d|d:=h.byR74 84;exact f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) k7 3 F lm M D A5 d A;rcases h.vCases with g|⟨g,B2,B9,B5,B3,B6⟩;obtain V|V:=step53 a 0;linarith only[F,B,s,lm,E,Q,y2,y,C,d,ut,A6,f,P,V,g,x,ζ];obtain A0|A0:=step53 p 158;linarith only[F,B,s,M,E,S,Q,D,y2,y,C,ut,A6,f,P,A,A0,ζ];linarith only[F,B,s,V,A0,M,E,Q,y2,y,C,ut,A1,f,P,g,A,ζ];linarith only[F,B2,g,B,s,M,E,n,Q,y2,y,C,A6,f,B6,A,x,ζ];rcases h.vCases with d|⟨d,A3,B7,C4,C5,C6⟩;obtain g|g:=step53 b 0;obtain V|V:=step53 i 0;obtain A0|A0:=step53 k 181;exact f11 (x8:=0) (x9:=0) (x10:=0) k7 6 B F lm S C V d A0;linarith only[F,B,s,lm,A0,E,t,Q,A5,y2,y,ut,A6,g,P,d,A,ζ];linarith only[V,S,d,A];linarith only[g,S,f,d,A];linarith only[d,A3,t,A1,A,x];linarith only[F,B,s,lm,ie,E,Q,D,y2,y,C,ut,S,A6,f,P,A,ζ];linarith only[F,B,s,lm,M,ie,E,Q,D,y2,y,C,ut,S,A6,f,P,ζ]
  ·have y:=rest (by clear * - F;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear * - F;omega)
   simp only[ubq,psiSpec] at y2
   rcases hb3 F with C|⟨C,U,o⟩|C;linarith only[F,B,A4,av,la,E,t,B0,Q,D,W,y2,y,s,ut,C,A,ζ];linarith only[C,F,B,lm,A4,av,la,t,B0,Q,U,W,y2,y,s,ut,A,ζ];linarith only[F,B,lm,j,M,av,E,n,Q,A5,y2,y,C,s,f,A,x,ζ]
  ·have y:=rest (by clear * - F;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear * - F;omega)
   simp only[ubq,psiSpec] at y2
   linarith only[B,lm,A4,av,la,E,t,Q,W,y2,y,ut,F,s,f,A,x,ζ]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
