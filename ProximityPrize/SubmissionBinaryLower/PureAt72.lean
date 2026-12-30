import ProximityPrize.SubmissionBinaryLower.ShiftM172
import ProximityPrize.SubmissionBinaryLower.Round71
import ProximityPrize.SubmissionBinaryLower.TMiddle69
import ProximityPrize.SubmissionBinaryLower.TZH4New66
local notation "OD" a:arg b:arg c:arg => (by clear * - a b c;omega)
local notation "OB" a:arg => (by clear * - a;omega)
local notation "OC" a:arg b:arg => (by clear * - a b;omega)
local notation "OE" a:arg b:arg c:arg d:arg => (by clear * - a b c d;omega)
set_option Elab.async false
set_option linter.all false
section ProofsPureAt72
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
noncomputable section
open ube ufC BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] LY
set_option maxHeartbeats 1600000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:Mt} {s:Ra D} {p q r:K[X]} {R T:E}
variable {A:Ym s p q R T}
variable {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q}
open ucn in
private theorem L9 (D:Mt) (x:K):
  (D.f0.map (evalRingHom x)).coeff 3=(D.gj 1).derivative.eval x/\
  (D.f0.map (evalRingHom x)).coeff 5=(D.gj 2).derivative.eval x:=by
 have a3:D.f0.coeff 3=(D.gj 1).derivative:=(D.uqE 1).trans (ucP.ulj D 1).symm
 have a5:D.f0.coeff 5=(D.gj 2).derivative:=(D.uqE 2).trans (ucP.ulj D 2).symm
 rw[coeff_map,coeff_map,a3,a5]
 exact ⟨rfl,rfl⟩
private theorem LI (v:K[X]) (x:K) (n:v≠0) (h:2<=v.rootMultiplicity x):
  v.eval x=0/\v.derivative.eval x=0:=by
 refine ⟨(rootMultiplicity_pos n).mp (by omega),?_⟩
 by_cases z:v.derivative=0
 .rw[z,eval_zero]
 have r:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero v x z
 exact (rootMultiplicity_pos z).mp (by omega)
noncomputable def GAR (D:Mt):Finset L:=
 (uo7 D).map
  ⟨fun i=>(algebraMap K L) (BinaryIRSProfile.domain i),fun _ _ h=>
   BinaryIRSProfile.domain.injective ((algebraMap K L).injective h)⟩
noncomputable def C6u (D:Mt) (x:L):ℤ:=
 if x∈GAR D then 1 else 0
theorem M8Y (S:Finset L):
  ((∑ x∈S,C6u D x:ℤ):ℚ)<=SV A B r 24:=by
 unfold C6u
 rw[<-Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 have sub:S.filter (·∈GAR D)⊆GAR D:=
  fun _ h=>(Finset.mem_filter.mp h).2
 have le:=Finset.card_le_card sub
 have eq:(GAR D).card=(uo7 D).card:=by
  rw[GAR,Finset.card_map]
 rw[eq] at le
 change _<=((uo7 D).card:ℚ)
 exact_mod_cast le
private theorem LL {m q d g h f t c:EL}
 (loc:m*d^4=c^4*t+g^4) (fact:q=f^2*t*h^2)
 (qn:q≠0) (dn:d≠0):
 m/q=(c^2/(d^2*f*h))^2+g^4/(d^4*q):=by
 have fh:=qn
 rw[fact] at fh
 have hn:h≠0:=fun z=>fh (by rw[z,zero_pow (by decide),mul_zero])
 have fn:f≠0:=fun z=>fh (by rw[z,zero_pow (by decide),zero_mul,zero_mul])
 field_simp
 linear_combination f^2*h^2*loc -c^4*fact
private theorem LP (x:L) {F c h:EL}
 (r:F+c^2+h=0\/2<=ord x (F+c^2+h)) (hn:h≠0) (ho:2<=ord x h):
 Ou F=0 \/2<=ord x (Ou F):=by
 have u:F+c^2=0\/2<=ord x (F+c^2):=by
  by_cases ne:F+c^2=0
  .exact .inl ne
  right
  have eq:F+c^2+h+h=F+c^2:=by rw[add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have z:=uhn x (eq.symm ▸ ne:F+c^2+h+h≠0) r (.inr ho)
  rwa[eq,min_self] at z
 have ds:Ou (F+c^2)=Ou F:=by
  rw[ufR,uhJ,add_zero]
 rw[<-ds]
 by_cases dn:Ou (F+c^2)=0
 .exact .inl dn
 have fn:F+c^2≠0:=fun z=>dn (by rw[z,umm])
 exact .inr (usS x fn dn 2 (u.resolve_left fn))
private theorem Lg (data:A.AFC B r) (input:AaX A r)
 (i:BinaryIRSProfile.Index) (two:D.k i=2) (x:L) (BTm:x=(algebraMap K L) (BinaryIRSProfile.domain i))
 (ha:ord x (ext (KT (D.gj 2)))=3)
 (hb:1<=ord x (ext (KT (D.gj 1))))
 (hq:ord x (ext (KT q))=7)
 (hk:ord x (ext A.AY2)=7)
 (hg:ord x (ext (KT (A.WT B)))=8)
 (hd:ord x (ext (KT B.den))=0)
 (hr:ord x (ext R)= -4):
 let a:=ext (KT (D.gj 2))
 let V:=ext (iV s+KT (C (D.y i)))
 Ou (a*V)=0 \/2<=ord x (Ou (a*V)):=by
 intro a V
 let M:=ext (KT LY)
 let d:=ext (KT B.den)
 let Q:=ext (KT q)
 let g:=ext (KT (A.WT B))
 let h:=ext (KT A.G)
 let f:=ext B.next
 let t:=ext (KT (ACN (C A.eta) B.num B.den))
 let c:=ext (KT (C A.gamma))
 let R0:=ext R
 have nz (v:K[X]) (vn:v≠0):ext (KT v)≠0:=by
  apply (_root_.map_ne_zero _).mpr
  exact fun e=>vn ((IsFractionRing.injective K[X] E) (by simpa [KT] using e))
 have qn:Q≠0:=nz _ input.qn
 have dn:d≠0:=nz _ B.ASI
 have gn:g≠0:=nz _ data.Ba0
 have an:a≠0:=nz _ D.ucc
 have cn:c≠0:=nz _ (C_ne_zero.mpr A.AoP)
 have rn:R0≠0:=by intro he;change ord x R0= -4 at hr;rw[he,uli] at hr;omega
 have fact:Q=f^2*t*h^2:=by
  have wf:KT q=A.Ow.next*(KT A.G)^2:=A.Ow.tX
  rw[B.factor] at wf
  simpa only [Q,f,t,h,map_mul,map_pow] using congrArg ext wf
 have loc:M*d^4=c^4*t+g^4:=by
  have lo:LY*B.den^4=(C A.gamma)^4*ACN (C A.eta) B.num B.den+(A.WT B)^4:=B.A1h
  simpa only [M,d,c,t,g,map_mul,map_pow,map_add] using congrArg (fun v:K[X]=>ext (KT v)) lo
 have rem:=SlA data input i two x BTm ha hb hq hk
 change a*V+M/Q*(c*a*R0)^2=0 \/2<=ord x (a*V+M/Q*(c*a*R0)^2) at rem
 rw[LL loc fact qn dn,add_mul,<-mul_pow,<-add_assoc] at rem
 have n1:=pow_ne_zero 4 gn
 have n2:=mul_ne_zero (pow_ne_zero 4 dn) qn
 have n3:=mul_ne_zero cn an
 have n4:=mul_ne_zero n3 rn
 have co:ord x c=0:=uiZ x _
 apply LP x rem (mul_ne_zero (div_ne_zero n1 n2) (pow_ne_zero 2 n4))
 rw[Tp x (div_ne_zero n1 n2) (pow_ne_zero 2 n4),AOi x n1 n2,Vj x gn,
  Tp x (pow_ne_zero 4 dn) qn,Vj x dn,Vj x n4,Tp x n3 rn,Tp x cn an,co]
 change ord x a=3 at ha
 change ord x d=0 at hd
 change ord x Q=7 at hq
 change ord x g=8 at hg
 change ord x R0= -4 at hr
 rw[ha,hd,hq,hg,hr]
 norm_num
open ucn ubi ucP ujA
local notation (priority:=high) "X" => Polynomial.X
private theorem u1D {F:Type*} [Field F] (f:Nd F) (x y:F) (j:ℕ):
  ((taylor (C y) f).coeff j).comp (C x+X)=(VZ x y f).coeff j:=by
 let BPm:=compRingHom (C x+X)
 have inside:(X+C (C y):Nd F).map BPm=C (C y)+X:=by
  rw[Polynomial.map_add,Polynomial.map_X,Polynomial.map_C]
  change X+C ((C y).comp (C x+X))=C (C y)+X
  rw[C_comp,add_comm]
 have e:(taylor (C y) f).map BPm=VZ x y f:=by
  rw[taylor_apply,Polynomial.map_comp,inside]
  rfl
 have h:=congrArg (fun p:Nd F=>p.coeff j) e
 rw[coeff_map] at h
 exact h
private theorem u5W (D:Mt) (y:K):
  (taylor (C y) D.f0).coeff 2=(D.Pj 1).comp (X^2)+(D.gj 1).derivative*C y/\
  (taylor (C y) D.f0).coeff 4=(D.Pj 2).comp (X^2)+(D.gj 2).derivative*C y:=by
 have noShift (j:ℕ):(taylor (C y) D.f0).coeff j=(VZ 0 y D.f0).coeff j:=by
  have e:=u1D D.f0 0 y j
  simpa only [map_zero,zero_add,comp_X] using e
 rw[noShift 2,noShift 4,D.uwD,Fin.sum_univ_three]
 constructor<;>
  simp only[Fin.val_zero,Fin.val_one,Fin.val_two,coeff_add,coeff_C_mul_X_pow]<;>
  norm_num[ulj,Mt.AlS,Mt.Bsh,add_comp,mul_comp,C_comp]<;>ring
private theorem LR (s:Ra D) (x:L) (i:BinaryIRSProfile.Index)
 (BTm:x=(algebraMap K L) (BinaryIRSProfile.domain i))
 (d:Ou (ext (KT (D.gj 2))*ext (iV s+KT (C (D.y i))))=0 \/
  2<=ord x (Ou (ext (KT (D.gj 2))*ext (iV s+KT (C (D.y i)))))):
 (taylor (D.y i) (D.f0.map (evalRingHom (BinaryIRSProfile.domain i)))).coeff 4=0:=by
 let u:=(taylor (C (D.y i)) D.f0).coeff 4
 have eq:Ou (ext (KT (D.gj 2))*ext (iV s+KT (C (D.y i))))=ext (KT u):=by
  rw[<-map_mul,uh8,mul_add,ufR,us8,
   <-map_mul,ufU,derivative_mul,derivative_C,mul_zero,add_zero,<-map_add]
  unfold u;rw[(u5W D (D.y i)).2]
 rw[eq] at d
 have L8:(taylor (C (D.y i)) D.f0).map (evalRingHom (BinaryIRSProfile.domain i))=
   taylor (D.y i) (D.f0.map (evalRingHom (BinaryIRSProfile.domain i))):=by rw[map_taylor];simp
 rw[<-L8,coeff_map]
 change u.eval (BinaryIRSProfile.domain i)=0
 by_cases un:u=0
 .rw[un,eval_zero]
 have up:ext (KT u)≠0:=by
  apply (_root_.map_ne_zero _).mpr
  exact fun e=>un ((IsFractionRing.injective K[X] E) (by simpa [KT] using e))
 have od:=d.resolve_left up
 rw[BTm,ucj,<-eq_rootMultiplicity_map (algebraMap K L).injective] at od
 exact (rootMultiplicity_pos un).mp (by omega)
private theorem Ln {n:lI} (p:AIk .exception n)
 (hr:2*n.Xq+n.RE=7) (he:n.RE=1)
 (hg:n.Np=8):n.kU=0/\n.AI5=7/\0<=n.middle:=by
 have cn:=p.A3N
 have c:0<=n.AVK:=by simpa [ZR.lowAllowance] using p.uiX
 have d:=p.AmH
 have e:=p.Zd
 have f:=p.tX
 have s:=p.AmB
 have a:=p.DZf
 have b:=p.DO0
 have m:0<=n.middle:=by simpa [ZR.lowAllowance] using p.Avg
 omega
theorem GBK (data:A.AFC B r) (input:AaX A r) (x:L)
  (hk:ord x (ext A.AY2)=7)
  (hr:2*ord x (ext (A.AZE B))+ord x (ext (A.AHp B))=7)
  (he:ord x (ext (A.AHp B))=1)
  (hw:ord x (ext (KT (A.WT B)))-ord x (ext R)=12)
  (hg:ord x (ext (KT (A.WT B)))=8)
  (ha:ord x (ext (KT (D.gj 2)))=3)
  (hi:oM D x=0) (hv:udQ D x=0):1<=C6u D x:=by
 obtain ⟨kind,AGx⟩:=ujT D input.Kw x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.Kw input.ADn x AGx
 obtain ⟨me,ai,av⟩:=AGx.site_values
 rw[ai] at hi
 rw[av] at hv
 cases AGx with
 | Apr away=>
  have no:ord x (ext (A.AHp B))=0:=pr.EV3 rfl (by change 0<ord x (ext (KT (A.WT B)));omega)
  exact False.elim (zero_ne_one (no.symm.trans he))
 | high i BTm two reg=>
  have no:ord x (ext (KT (D.gj 2)))=0:=pr.FkX rfl
  omega
 | exception i BTm ex=>
  obtain ⟨hd,hq,hb⟩:=Ln pr hr he hg
  change ord x (ext (KT LY))=1 at me
  change 0<=ord x (ext (KT (D.gj 1)))-ord x (ext (KT LY)) at hb
  have native:i∈ujU D:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,ex⟩
  rw[urY] at native
  obtain ⟨two,KG⟩:=(Finset.mem_filter.mp native).2
  have d:=Lg data input i two x BTm ha (by omega) hq hk hg hd (by omega)
  have z:=LR s x i BTm d
  have ADK:2<=(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i):=by
   rw[BTm,ucj,<-eq_rootMultiplicity_map (algebraMap K L).injective] at ha
   omega
  have cond:i∈uo7 D:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,two,KG,
    Or.inr ((L9 D _).2.trans (LI _ _ D.ucc ADK).2),z⟩
  have mem:x∈GAR D:=Finset.mem_map.mpr ⟨i,cond,BTm.symm⟩
  simp only[C6u,if_pos mem,le_refl]
 | one i BTm one=>exact False.elim (one_ne_zero (show (1:ℤ)=0 from hi))
 | zero i BTm zero=>exact False.elim (one_ne_zero (show (1:ℤ)=0 from hi))
 | three i BTm three=>exact False.elim (one_ne_zero (show (1:ℤ)=0 from hv))
end
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsPureAt72
section ProofsLightExact72
namespace ProximityPrize.SubmissionBinaryLower.T60
set_option maxHeartbeats 3800000
set_option maxRecDepth 9000
variable {i b v k r e w g a z u n D y:ℤ}
theorem SOB (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%4<=1) (zr:(e+u)%2=0 \/(e+u-1)%8=0)
 (yl: -((e+u)%8)<=y)
 (ny:u=0 ->0<n ->0<g ->n-n%2<=D/\ D+e-4<=y/\ (g-e<=y \/2*D-g+3*e<=y))
 (no:0<g ->i<=e)
 (mid:AZh i v k r e w g a):
 0<=24*k+18*r-8*e-3*w-23*g+72*i-36*v+10*D+14*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 have shift:=mid.shift
 have three:=mid.three
 have small:=mid.small
 have K2:-4<=y:=OD tw zr yl
 have dl:-1<=D:=OB lo
 have LC:24*k+18*r-8*e-3*w-23*g+72*i-36*v+10*D+14*y<0 ->False:=by
  intro hx
  have KG:24*k+18*r-8*e-3*w-23*g+72*i-36*v+10*D+14*y<=-1:=OB hx
  rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,cs⟩
  .have p5:r-e=2*((r-e)/2):=OB er
   have p8:4*v-3*i<=2*k-w:=OC so bn
   have Ox:0<=w \/ -w<=k:=OB zero
   have Oa:v=0 \/(2<=r/\ w<=0):=OE vn iv ii z3
   have yS : v=0 \/ k=1-2*w \/ 2+r-2*w<=2*k := by clear * - vn iv ii g0 three;omega
   have kJ:r<=0 \/2<=r \/w<=0 \/2<=w:=by by_contra! h;exact small g0 (by omega) (by omega)
   have tI : (k-r+w+e-8*((k-r+w+e)/8))<=4 := by clear * - tw zr yl ord zd en eu lo;omega
   have ZK : -(k-r+w+e-8*((k-r+w+e)/8))<=y := by clear * - tw zr yl ord zd en eu lo;omega
   have Xl : ((k-r+w+e-8*((k-r+w+e)/8))=0 /\ -e<=D) \/ ((k-r+w+e-8*((k-r+w+e)/8))=1 /\ e-1<=D) \/ ((k-r+w+e-8*((k-r+w+e)/8))=4 /\ -e<=D) := by clear * - tw zr yl ord zd en eu lo;omega
   rcases Xl with ⟨u0p0,u0p1⟩|⟨u0p0,u0p1⟩|⟨u0p0,u0p1⟩
   .rcases zl with u1p0|u1p0
    .rcases Oa with u2p0|⟨u2p0,u2p1⟩
     .have K7 : e<=0 \/ 1<=e := by clear * - i v k r w D e a g n y;omega
      rcases K7 with u3p0|u3p0
      .clear*-ii rn p8 KG g0 wi ZK u0p0 u1p0 u2p0 u3p0;lia
      .have K5 : i<=0 \/ 1<= i := by clear * - i v k r w D e a g n y;omega
       rcases K5 with u4p0|u4p0
       .obtain u5p0|u5p0|u5p0|u5p0:=kJ
        .have K3 : ((r-e)/2)<=-1 \/ 0<=((r-e)/2) := by clear * - i v k r w D e a g n y;omega
         rcases K3 with u6p0|u6p0
         .clear*-eu p5 rn u3p0 u6p0;lia
         .clear*-ii p5 rn p8 KG g0 wi ZK u0p0 u1p0 u2p0 u3p0 u6p0;lia
        .clear*-ii eu p8 KG g0 wi ZK u0p0 u1p0 u2p0 u3p0 u5p0;lia
        .have K3 : ((r-e)/2)<=-1 \/ 0<=((r-e)/2) := by clear * - i v k r w D e a g n y;omega
         rcases K3 with u6p0|u6p0
         .clear*-eu p5 rn u3p0 u6p0;lia
         .clear*-ii p5 rn p8 KG g0 wi ZK u0p0 u1p0 u2p0 u3p0 u6p0;lia
        .clear*-ii eu p8 KG g0 wi ZK u0p0 u1p0 u2p0 u3p0 u5p0;lia
       .clear*-eu rn p8 KG g0 wi ZK u0p0 u1p0 u2p0 u3p0 u4p0;lia
     .clear*-ii eu p8 KG g0 ZK u0p0 u0p1 u1p0 u2p0;lia
    .obtain u2p0|u2p0:=Ox
     .have K7 : e<=0 \/ 1<=e := by clear * - i v k r w D e a g n y;omega
      rcases K7 with u3p0|u3p0
      .clear*-ii rn ki p8 KG g0 ZK u0p0 u1p0 u2p0 u3p0;lia
      .rcases Oa with u4p0|⟨u4p0,u4p1⟩
       .have K4 : i<=0 \/ 1<= i := by clear * - i v k r w D e a g n y;omega
        rcases K4 with u5p0|u5p0
        .obtain u6p0|u6p0|u6p0|u6p0:=kJ
         .have K6 : ((r-e)/2)<=-1 \/ 0<=((r-e)/2) := by clear * - i v k r w D e a g n y;omega
          rcases K6 with u7p0|u7p0
          .clear*-eu p5 rn u3p0 u7p0;lia
          .clear*-ii p5 ki p8 KG g0 ZK u0p0 u1p0 u2p0 u3p0 u6p0 u7p0;lia
         .clear*-ii eu ki p8 KG g0 ZK u0p0 u1p0 u2p0 u3p0 u6p0;lia
         .have K6 : ((r-e)/2)<=-1 \/ 0<=((r-e)/2) := by clear * - i v k r w D e a g n y;omega
          rcases K6 with u7p0|u7p0
          .clear*-eu p5 rn u3p0 u7p0;lia
          .clear*-ii eu p5 ki p8 KG g0 ZK u0p0 u1p0 u2p0 u3p0 u7p0;lia
         .clear*-ii vn eu p8 KG g0 wi ZK u0p0 u1p0 u3p0 u6p0;lia
        .clear*-eu rn ki KG g0 ZK u0p0 u1p0 u2p0 u3p0 u4p0 u5p0;lia
       .clear*-ii eu ki p8 KG g0 ZK u0p0 u1p0 u2p0 u3p0 u4p0;lia
     .have K7 : e<=0 \/ 1<=e := by clear * - i v k r w D e a g n y;omega
      rcases K7 with u3p0|u3p0
      .clear*-ii rn p8 KG g0 ZK u0p0 u1p0 u2p0 u3p0;lia
      .have K5 : i<=0 \/ 1<= i := by clear * - i v k r w D e a g n y;omega
       rcases K5 with u4p0|u4p0
       .obtain u5p0|u5p0|u5p0|u5p0:=kJ
        .rcases Oa with u6p0|⟨u6p0,u6p1⟩
         .have K6 : ((r-e)/2)<=-1 \/ 0<=((r-e)/2) := by clear * - i v k r w D e a g n y;omega
          rcases K6 with u7p0|u7p0
          .clear*-eu p5 rn u3p0 u7p0;lia
          .clear*-ii p5 p8 KG g0 ZK u0p0 u1p0 u2p0 u3p0 u5p0 u7p0;lia
         .clear*-eu u3p0 u5p0 u6p0;lia
        .clear*-ii eu p8 KG g0 ZK u0p0 u1p0 u2p0 u3p0 u5p0;lia
        .rcases Oa with u6p0|⟨u6p0,u6p1⟩
         .have K6 : ((r-e)/2)<=-1 \/ 0<=((r-e)/2) := by clear * - i v k r w D e a g n y;omega
          rcases K6 with u7p0|u7p0
          .clear*-eu p5 rn u3p0 u7p0;lia
          .clear*-ii eu p5 p8 KG g0 ZK u0p0 u1p0 u2p0 u3p0 u7p0;lia
         .clear*-ii eu p8 KG g0 ZK u0p0 u1p0 u2p0 u3p0 u6p0;lia
        .clear*-ii vn eu p8 KG g0 wi ZK u0p0 u1p0 u3p0 u5p0;lia
       .clear*-eu rn p8 KG g0 ZK u0p0 u1p0 u2p0 u3p0 u4p0;lia
   .rcases Oa with u1p0|⟨u1p0,u1p1⟩
    .have K9 : i<=0 \/ 1<= i := by clear * - i v k r w D e a g n y;omega
     rcases K9 with u2p0|u2p0
     .have K7 : ((k-r+w+e)/8)<=-1 \/ 0<=((k-r+w+e)/8) := by clear * - i v k r w D e a g n y;omega
      rcases K7 with u3p0|u3p0
      .obtain u4p0|u4p0:=Ox
       .clear*-ii en ki dl KG g0 ZK u0p0 u1p0 u3p0 u4p0;lia
       .clear*-ii en ki dl KG g0 ZK u0p0 u1p0 u3p0 u4p0;lia
      .obtain u4p0|u4p0|u4p0|u4p0:=kJ
       .have K4 : e<=0 \/ 1<=e := by clear * - i v k r w D e a g n y;omega
        rcases K4 with u5p0|u5p0
        .clear*-ii rn dl KG g0 wi ZK u0p0 u1p0 u3p0 u5p0;lia
        .have K3 : ((r-e)/2)<=-1 \/ 0<=((r-e)/2) := by clear * - i v k r w D e a g n y;omega
         rcases K3 with u6p0|u6p0
         .clear*-eu p5 rn u0p0 u5p0 u6p0;lia
         .clear*-ii p5 dl KG g0 wi ZK u0p0 u1p0 u3p0 u4p0 u5p0 u6p0;lia
       .clear*-ii eu p8 KG g0 ZK u0p0 u0p1 u3p0 u4p0;lia
       .have K4 : e<=0 \/ 1<=e := by clear * - i v k r w D e a g n y;omega
        rcases K4 with u5p0|u5p0
        .clear*-ii rn dl KG g0 wi ZK u0p0 u1p0 u3p0 u5p0;lia
        .have K3 : ((r-e)/2)<=-1 \/ 0<=((r-e)/2) := by clear * - i v k r w D e a g n y;omega
         rcases K3 with u6p0|u6p0
         .clear*-eu p5 rn u0p0 u5p0 u6p0;lia
         .clear*-ii en p5 KG g0 ZK u0p0 u0p1 u1p0 u3p0 u4p0 u5p0 u6p0;lia
       .clear*-ii vn p8 KG g0 wi ZK u0p0 u0p1 u3p0 u4p0;lia
     .clear*-rn ki p8 dl KG g0 ZK u0p0 u0p1 u1p0 u2p0;lia
    .obtain u2p0|u2p0:=Ox
     .clear*-ii ki p8 dl KG g0 ZK u0p0 u0p1 u1p0 u2p0;lia
     .clear*-ii p8 dl KG g0 ZK u0p0 u0p1 u1p0 u2p0;lia
   .rcases Oa with u1p0|⟨u1p0,u1p1⟩
    .have K9 : ((k-r+w+e)/8)<=-1 \/ 0<=((k-r+w+e)/8) := by clear * - i v k r w D e a g n y;omega
     rcases K9 with u2p0|u2p0
     .obtain u3p0|u3p0:=Ox
      .clear*-ii ki K2 KG g0 tI u0p0 u0p1 u1p0 u2p0 u3p0;lia
      .clear*-ii ki K2 KG g0 tI u0p0 u0p1 u1p0 u2p0 u3p0;lia
     .have K7 : ((r-e)/2)<=-1 \/ 0<=((r-e)/2) := by clear * - i v k r w D e a g n y;omega
      rcases K7 with u3p0|u3p0
      .clear*-eu p5 rn tI u0p0 u3p0;lia
      .clear*-ii eu p5 KG g0 wi ZK u0p0 u0p1 u1p0 u2p0 u3p0;lia
    .obtain u2p0|u2p0|u2p0:=yS
     .have K7 : i<=0 \/ 1<= i := by clear * - i v k r w D e a g n y;omega
      rcases K7 with u3p0|u3p0
      .have K5 : ((k-r+w+e)/8)<=-1 \/ 0<=((k-r+w+e)/8) := by clear * - i v k r w D e a g n y;omega
       rcases K5 with u4p0|u4p0
       .obtain u5p0|u5p0:=Ox
        .clear*-ii ki K2 KG g0 tI u0p0 u0p1 u2p0 u4p0 u5p0;lia
        .clear*-ii ki K2 KG g0 tI u0p0 u0p1 u2p0 u4p0 u5p0;lia
       .clear*-ii eu dl K2 KG g0 tI u0p0 u1p0 u1p1 u2p0 u4p0;lia
      .clear*-eu ki K2 KG g0 tI u0p0 u0p1 u1p0 u1p1 u2p0 u3p0;lia
     .have K7 : i<=0 \/ 1<= i := by clear * - i v k r w D e a g n y;omega
      rcases K7 with u3p0|u3p0
      .have K5 : v<=0 \/ 1<=v := by clear * - i v k r w D e a g n y;omega
       rcases K5 with u4p0|u4p0
       .have K4 : e<=0 \/ 1<=e := by clear * - i v k r w D e a g n y;omega
        rcases K4 with u5p0|u5p0
        .clear*-ii K2 KG g0 tI u0p0 u0p1 u1p0 u1p1 u2p0 u4p0 u5p0;lia
        .have K3 : ((r-e)/2)<=0 \/ 1<=((r-e)/2) := by clear * - i v k r w D e a g n y;omega
         rcases K3 with u6p0|u6p0
         .clear*-eu p5 tI u0p0 u1p0 u2p0 u5p0 u6p0;lia
         .clear*-ii eu p5 dl K2 KG g0 tI u0p0 u1p1 u2p0 u4p0 u5p0 u6p0;lia
       .have K4 : ((r-e)/2)<=1 \/ 2<=((r-e)/2) := by clear * - i v k r w D e a g n y;omega
        rcases K4 with u5p0|u5p0
        .have K3 : ((k-r+w+e)/8)<=-1 \/ 0<=((k-r+w+e)/8) := by clear * - i v k r w D e a g n y;omega
         rcases K3 with u6p0|u6p0
         .clear*-ii iv p5 p8 tI u0p0 u2p0 u4p0 u5p0 u6p0;lia
         .clear*-ii iv eu rn dl KG g0 ZK u0p0 u1p0 u2p0 u4p0 u6p0;lia
        .clear*-ii iv p5 p8 K2 KG g0 tI u0p0 u0p1 u2p0 u4p0 u5p0;lia
      .clear*-iv eu K2 KG g0 tI u0p0 u0p1 u1p0 u1p1 u2p0 u3p0;lia
     .have K7 : i<=0 \/ 1<= i := by clear * - i v k r w D e a g n y;omega
      rcases K7 with u3p0|u3p0
      .have K5 : v<=0 \/ 1<=v := by clear * - i v k r w D e a g n y;omega
       rcases K5 with u4p0|u4p0
       .clear*-ii eu K2 KG g0 tI u0p0 u0p1 u1p0 u1p1 u2p0 u4p0;lia
       .have K4 : ((r-e)/2)<=1 \/ 2<=((r-e)/2) := by clear * - i v k r w D e a g n y;omega
        rcases K4 with u5p0|u5p0
        .have K3 : ((k-r+w+e)/8)<=-1 \/ 0<=((k-r+w+e)/8) := by clear * - i v k r w D e a g n y;omega
         rcases K3 with u6p0|u6p0
         .clear*-ii iv p5 tI u0p0 u1p0 u2p0 u4p0 u5p0 u6p0;lia
         .clear*-ii iv eu dl K2 KG g0 tI u0p0 u1p0 u1p1 u4p0 u6p0;lia
        .clear*-ii iv en p5 K2 KG g0 tI u0p0 u0p1 u1p1 u2p0 u4p0 u5p0;lia
      .clear*-iv eu K2 KG g0 tI u0p0 u0p1 u1p0 u1p1 u2p0 u3p0;lia
  have gp:32<=g:=OC gd ge
  specialize no (by omega)
  rcases cs with ⟨gr,g1,g2,g3,g4⟩|⟨kr,gd1,vr,hu,hn,alt⟩|⟨wr,wl,ww,va⟩
  .have p8:4*v-3*i<=2*k-w:=OC so bn
   have Ox:v=0 \/e=1:=OE ve vn iv ii
   have oZ:2*g<=w+r \/2*g-i<=r:=OB g1
   obtain u0p0|u0p0:=Ox
   .obtain u1p0|u1p0:=oZ
    .clear*-ii vn eu p8 dl K2 KG gp gr u1p0;lia
    .clear*-ii eu ki p8 dl K2 KG gp u0p0 u1p0;lia
   .obtain u1p0|u1p0:=oZ
    .clear*-ii vn eu p8 dl K2 KG gp gr u0p0 u1p0;lia
    .clear*-ii iv eu ki p8 dl K2 KG gp u0p0 u1p0;lia
  .obtain ⟨nd,ne,ng⟩:=ny hu hn (by omega)
   have p8:4*v-3*i<=2*k-w:=OC so bn
   have Ox:v=0 \/e=1:=OE ve vn iv ii
   have yS:v=0 \/2<=r:=OE vr vn iv ii
   have X5:a+2*g-w-r<=n \/2*g-r-i<=2*n:=OB alt
   have ZK:n-2*(n/2)<=1:=OB hn
   have Xl:2*(n/2)<=D:=OB nd
   have p27: -e<=y:=OE yl hu en eu
   obtain u0p0|u0p0:=Ox
   .obtain u1p0|u1p0:=X5
    .clear*-ii vn eu p8 an KG gp kr ZK Xl ne p27 u1p0;lia
    .rcases ng with u2p0|u2p0
     .clear*-ii eu rn p8 KG gp kr gd1 u2p0;lia
     .clear*-ii en p8 KG gp kr gd1 ZK Xl u1p0 u2p0;lia
   .obtain u1p0|u1p0:=X5
    .clear*-ii vn eu p8 an KG gp kr ZK Xl ne p27 u0p0 u1p0;lia
    .obtain u2p0|u2p0:=yS
     .rcases ng with u3p0|u3p0
      .clear*-ii eu rn ki p8 KG gp gd1 u0p0 u2p0 u3p0;lia
      .clear*-ii en p8 KG gp kr gd1 ZK Xl u0p0 u1p0 u3p0;lia
     .rcases ng with u3p0|u3p0
      .clear*-ii eu rn p8 KG gp kr gd1 u0p0 u2p0 u3p0;lia
      .clear*-ii p8 KG no gp kr gd1 ZK Xl u0p0 u1p0 u3p0;lia
  .have p5:r-e=2*((r-e)/2):=OB er
   have p8:4*v-3*i<=2*k-w:=OC so bn
   have Nh:g=32*(g/32):=OB gd
   have Ox:v=0 \/e=1:=OE ve vn iv ii
   have kJ:v=0 \/a=1:=OE va vn iv ii
   have tI : (k-r+w+e-8*((k-r+w+e)/8))<=4 := by clear * - tw zr yl ord zd en eu lo;omega
   have ZK : -(k-r+w+e-8*((k-r+w+e)/8))<=y := by clear * - tw zr yl ord zd en eu lo;omega
   have Xl : ((k-r+w+e-8*((k-r+w+e)/8))=0 /\ -e<=D) \/ ((k-r+w+e-8*((k-r+w+e)/8))=1 /\ e-1<=D) \/ ((k-r+w+e-8*((k-r+w+e)/8))=4 /\ -e<=D) := by clear * - tw zr yl ord zd en eu lo;omega
   have Lo : ((r-e)/2)<=11 \/ 12<=((r-e)/2) := by clear * - i v k r w D e a g n y;omega
   rcases Lo with u0p0|u0p0
   .have Lq : i<=0 \/ 1<= i := by clear * - i v k r w D e a g n y;omega
    rcases Lq with u1p0|u1p0
    .rcases Xl with ⟨u2p0,u2p1⟩|⟨u2p0,u2p1⟩|⟨u2p0,u2p1⟩
     .clear*-ii vn eu p8 an KG gp wr wl ZK u2p0 u2p1;lia
     .clear*-ii vn p8 an dl KG gp wr wl ZK u2p0 u2p1;lia
     .obtain u3p0|u3p0:=Ox
      .have K5 : ((r-e)/2)<=10 \/ 11<=((r-e)/2) := by clear * - i v k r w D e a g n y;omega
       rcases K5 with u4p0|u4p0
       .clear*-vn eu p5 an gp wr wl tI u1p0 u2p0 u4p0;lia
       .have K4 : ((k-r+w+e)/8)<=4 \/ 5<=((k-r+w+e)/8) := by clear * - i v k r w D e a g n y;omega
        rcases K4 with u5p0|u5p0
        .clear*-vn eu p5 p8 an gp wr tI u0p0 u1p0 u2p0 u4p0 u5p0;lia
        .have K3 : e<=0 \/ 1<=e := by clear * - i v k r w D e a g n y;omega
         rcases K3 with u6p0|u6p0
         .have K6 : (g/32)<=1 \/ 2<=(g/32) := by clear * - i v k r w D e a g n y;omega
          rcases K6 with u7p0|u7p0
          .clear*-ii p5 Nh K2 KG gp ww tI u0p0 u2p0 u2p1 u3p0 u4p0 u5p0 u6p0 u7p0;lia
          .clear*-vn p5 an Nh wr wl tI u0p0 u1p0 u2p0 u4p0 u6p0 u7p0;lia
         .have K6 : (g/32)<=1 \/ 2<=(g/32) := by clear * - i v k r w D e a g n y;omega
          rcases K6 with u7p0|u7p0
          .clear*-ii eu p5 p8 Nh dl K2 KG gp tI u2p0 u4p0 u5p0 u6p0 u7p0;lia
          .clear*-eu p5 an Nh wr ww tI u0p0 u1p0 u2p0 u4p0 u6p0 u7p0;lia
      .obtain u4p0|u4p0:=kJ
       .have K4 : ((r-e)/2)<=10 \/ 11<=((r-e)/2) := by clear * - i v k r w D e a g n y;omega
        rcases K4 with u5p0|u5p0
        .clear*-vn eu p5 an gp wr wl tI u1p0 u2p0 u3p0 u5p0;lia
        .have K3 : (g/32)<=1 \/ 2<=(g/32) := by clear * - i v k r w D e a g n y;omega
         rcases K3 with u6p0|u6p0
         .have K6 : ((k-r+w+e)/8)<=4 \/ 5<=((k-r+w+e)/8) := by clear * - i v k r w D e a g n y;omega
          rcases K6 with u7p0|u7p0
          .clear*-vn eu p5 p8 an gp wr tI u0p0 u1p0 u2p0 u3p0 u5p0 u7p0;lia
          .clear*-ii eu p5 p8 Nh dl K2 KG gp tI u2p0 u3p0 u5p0 u6p0 u7p0;lia
         .clear*-eu p5 an Nh wr ww tI u0p0 u1p0 u2p0 u3p0 u5p0 u6p0;lia
       .have K4 : v<=0 \/ 1<=v := by clear * - i v k r w D e a g n y;omega
        rcases K4 with u5p0|u5p0
        .have K3 : ((r-e)/2)<=10 \/ 11<=((r-e)/2) := by clear * - i v k r w D e a g n y;omega
         rcases K3 with u6p0|u6p0
         .clear*-eu p5 gp wr ww tI u1p0 u2p0 u3p0 u4p0 u6p0;lia
         .have K6 : (g/32)<=1 \/ 2<=(g/32) := by clear * - i v k r w D e a g n y;omega
          rcases K6 with u7p0|u7p0
          .have Kj : ((k-r+w+e)/8)<=4 \/ 5<=((k-r+w+e)/8) := by clear * - i v k r w D e a g n y;omega
           rcases Kj with u8p0|u8p0
           .clear*-vn eu p5 p8 gp wr tI u0p0 u1p0 u2p0 u3p0 u4p0 u6p0 u8p0;lia
           .clear*-ii eu p5 Nh dl K2 KG gp wr tI u0p0 u2p0 u3p0 u4p0 u5p0 u6p0 u7p0 u8p0;lia
          .clear*-eu p5 Nh wr ww tI u0p0 u1p0 u2p0 u3p0 u4p0 u6p0 u7p0;lia
        .have K3 : ((k-r+w+e)/8)<=4 \/ 5<=((k-r+w+e)/8) := by clear * - i v k r w D e a g n y;omega
         rcases K3 with u6p0|u6p0
         .clear*-ii eu p5 p8 dl K2 KG gp wr tI u0p0 u2p0 u3p0 u4p0 u5p0 u6p0;lia
         .clear*-ii iv eu p5 dl K2 KG wr wl tI u0p0 u2p0 u3p0 u4p0 u5p0 u6p0;lia
    .have K9 : ((k-r+w+e)/8)<=4 \/ 5<=((k-r+w+e)/8) := by clear * - i v k r w D e a g n y;omega
     rcases K9 with u2p0|u2p0
     .clear*-vn eu p5 p8 an dl K2 KG gp wr tI u0p0 u1p0 u2p0;lia
     .have K7 : ((r-e)/2)<=10 \/ 11<=((r-e)/2) := by clear * - i v k r w D e a g n y;omega
      rcases K7 with u3p0|u3p0
      .clear*-vn iv eu p5 p8 an dl KG gp wr wl ZK u1p0 u2p0 u3p0;lia
      .have K5 : (g/32)<=1 \/ 2<=(g/32) := by clear * - i v k r w D e a g n y;omega
       rcases K5 with u4p0|u4p0
       .clear*-p5 p8 Nh dl K2 KG no gp wl ww ZK u0p0 u1p0 u2p0 u3p0 u4p0;lia
       .clear*-vn iv eu p5 an Nh wr wl u0p0 u1p0 u3p0 u4p0;lia
   .rcases Xl with ⟨u1p0,u1p1⟩|⟨u1p0,u1p1⟩|⟨u1p0,u1p1⟩
    .clear*-ii vn eu p5 p8 an KG gp wr wl ZK u0p0 u1p0 u1p1;lia
    .clear*-ii vn p5 p8 an dl KG gp wr wl ZK u0p0 u1p0 u1p1;lia
    .obtain u2p0|u2p0:=Ox
     .have K7 : (g/32)<=1 \/ 2<=(g/32) := by clear * - i v k r w D e a g n y;omega
      rcases K7 with u3p0|u3p0
      .have K5 : e<=0 \/ 1<=e := by clear * - i v k r w D e a g n y;omega
       rcases K5 with u4p0|u4p0
       .clear*-ii vn p5 p8 an Nh K2 KG gp wr tI u0p0 u1p0 u1p1 u3p0 u4p0;lia
       .have K4 : ((k-r+w+e)/8)<=3 \/ 4<=((k-r+w+e)/8) := by clear * - i v k r w D e a g n y;omega
        rcases K4 with u5p0|u5p0
        .clear*-ii vn eu p5 p8 an K2 KG gp wr tI u0p0 u1p0 u1p1 u4p0 u5p0;lia
        .clear*-ii eu p5 p8 Nh dl K2 KG gp tI u0p0 u1p0 u3p0 u4p0 u5p0;lia
      .have K5 : ((r-e)/2)<=20 \/ 21<=((r-e)/2) := by clear * - i v k r w D e a g n y;omega
       rcases K5 with u4p0|u4p0
       .clear*-vn eu p5 p8 an Nh dl K2 KG wr wl tI u1p0 u3p0 u4p0;lia
       .have K4 : i<=0 \/ 1<= i := by clear * - i v k r w D e a g n y;omega
        rcases K4 with u5p0|u5p0
        .have K3 : ((r-e)/2)<=21 \/ 22<=((r-e)/2) := by clear * - i v k r w D e a g n y;omega
         rcases K3 with u6p0|u6p0
         .have K6 : ((k-r+w+e)/8)<=10 \/ 11<=((k-r+w+e)/8) := by clear * - i v k r w D e a g n y;omega
          rcases K6 with u7p0|u7p0
          .clear*-vn eu p5 p8 an Nh wr tI u1p0 u3p0 u4p0 u5p0 u6p0 u7p0;lia
          .clear*-ii vn eu p5 an K2 KG wr wl tI u1p0 u1p1 u4p0 u6p0 u7p0;lia
         .have K6 : (g/32)<=2 \/ 3<=(g/32) := by clear * - i v k r w D e a g n y;omega
          rcases K6 with u7p0|u7p0
          .clear*-ii vn eu p5 p8 an Nh K2 KG wr tI u1p0 u1p1 u3p0 u6p0 u7p0;lia
          .clear*-ii vn eu p8 an Nh K2 KG wr wl tI u1p0 u1p1 u7p0;lia
        .clear*-vn eu p5 p8 an K2 KG wr wl tI u1p0 u1p1 u4p0 u5p0;lia
     .obtain u3p0|u3p0:=kJ
      .have K5 : i<=0 \/ 1<= i := by clear * - i v k r w D e a g n y;omega
       rcases K5 with u4p0|u4p0
       .have K4 : (g/32)<=1 \/ 2<=(g/32) := by clear * - i v k r w D e a g n y;omega
        rcases K4 with u5p0|u5p0
        .have K3 : ((k-r+w+e)/8)<=3 \/ 4<=((k-r+w+e)/8) := by clear * - i v k r w D e a g n y;omega
         rcases K3 with u6p0|u6p0
         .clear*-ii vn eu p5 p8 an K2 KG gp wr tI u0p0 u1p0 u1p1 u2p0 u6p0;lia
         .clear*-ii eu p5 p8 Nh dl K2 KG gp tI u0p0 u1p0 u2p0 u5p0 u6p0;lia
        .have K3 : ((r-e)/2)<=20 \/ 21<=((r-e)/2) := by clear * - i v k r w D e a g n y;omega
         rcases K3 with u6p0|u6p0
         .clear*-eu p5 an Nh wr ww tI u1p0 u2p0 u4p0 u5p0 u6p0;lia
         .have K6 : (g/32)<=2 \/ 3<=(g/32) := by clear * - i v k r w D e a g n y;omega
          rcases K6 with u7p0|u7p0
          .have Kj : ((k-r+w+e)/8)<=10 \/ 11<=((k-r+w+e)/8) := by clear * - i v k r w D e a g n y;omega
           rcases Kj with u8p0|u8p0
           .have Ls : ((r-e)/2)<=21 \/ 22<=((r-e)/2) := by clear * - i v k r w D e a g n y;omega
            rcases Ls with u9p0|u9p0
            .clear*-vn eu p5 p8 an Nh wr tI u1p0 u2p0 u4p0 u5p0 u6p0 u8p0 u9p0;lia
            .clear*-ii vn eu p5 p8 an Nh K2 KG wr tI u1p0 u1p1 u2p0 u5p0 u7p0 u9p0;lia
           .clear*-ii eu p5 Nh dl K2 KG ww tI u1p0 u2p0 u3p0 u5p0 u6p0 u7p0 u8p0;lia
          .clear*-ii vn eu p8 an Nh dl K2 KG wr wl tI u1p0 u2p0 u7p0;lia
       .have K4 : (g/32)<=1 \/ 2<=(g/32) := by clear * - i v k r w D e a g n y;omega
        rcases K4 with u5p0|u5p0
        .clear*-vn eu p5 p8 an Nh dl K2 KG gp wr tI u0p0 u1p0 u2p0 u4p0 u5p0;lia
        .clear*-vn eu p8 an Nh dl K2 KG wr wl tI u1p0 u2p0 u4p0 u5p0;lia
      .have K5 : i<=0 \/ 1<= i := by clear * - i v k r w D e a g n y;omega
       rcases K5 with u4p0|u4p0
       .have K4 : v<=0 \/ 1<=v := by clear * - i v k r w D e a g n y;omega
        rcases K4 with u5p0|u5p0
        .have K3 : (g/32)<=1 \/ 2<=(g/32) := by clear * - i v k r w D e a g n y;omega
         rcases K3 with u6p0|u6p0
         .clear*-ii vn eu p5 p8 Nh dl K2 KG gp wr tI u0p0 u1p0 u2p0 u3p0 u6p0;lia
         .clear*-ii vn eu p8 Nh dl K2 KG wr ww tI u1p0 u2p0 u3p0 u6p0;lia
        .have K3 : (g/32)<=1 \/ 2<=(g/32) := by clear * - i v k r w D e a g n y;omega
         rcases K3 with u6p0|u6p0
         .clear*-ii iv eu p5 p8 Nh dl K2 KG gp wr tI u0p0 u1p0 u2p0 u3p0 u5p0 u6p0;lia
         .clear*-ii iv eu p8 Nh dl K2 KG wr wl tI u1p0 u2p0 u3p0 u5p0 u6p0;lia
       .clear*-vn eu p5 p8 dl K2 KG wr ww tI u0p0 u1p0 u2p0 u3p0 u4p0;lia
 exact le_of_not_gt LC
theorem Osz (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%4<=1) (zr:(e+u)%2=0 \/(e+u-1)%8=0)
 (yl: -((e+u)%8)<=y)
 (ny:u=0 ->0<n ->0<g ->n-n%2<=D/\ D+e-4<=y/\ (g-e<=y \/2*D-g+3*e<=y))
 (no:0<g ->i<=e)
 (sn:u=0 ->0<n ->0<g ->(e+n)%2=0 \/(e+n-1)%8=0)
 (mid:AZh i v k r e w g a):
 0<=3*k+2*r-e-3*g+3*i-5*v+D+2*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 have K8:-4<=y:=OD tw zr yl
 have dl:-1<=D:=OB lo
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,cs⟩
 .have ep:z%8=0:=OB zd
  have shift:=mid.shift
  have gg:=mid.three g0
  have sm:=mid.small g0
  have L7:v=0∨v=1:=OD ii vn iv
  by_cases hr:14<=r
  .clear * - g0 dl K8 hr ki iv ii eu;omega
  have low: -w<=k+i:=OD zero ki ii
  have L5:v=0∨(2<=r∧w<=0∧(0<=w∨1-w<=k)):=by
   rcases L7 with h|h
   .exact .inl h
   obtain ⟨h1,h2,h3⟩:=z3 h
   exact .inr ⟨h1,h2,OB h3⟩
  have tr:v=0∨k=1-2*w∨2+r-2*w<=2*k:=L7.imp_right gg
  have re:(e+k-r+w)%8=(e+u)%8:=OC ep ord
  have up:(e+k-r+w)%8=0∨(e+k-r+w)%8=1∨(e+k-r+w)%8=4:=OD tw zr re
  have kr:4*v-3*i<=2*k-w:=OC so bn
  have fact:v=0∨k=1-2*w∨2+r-2*w<=2*k:=tr
  by_cases high:9<=3*k+2*r-e+3*i-5*v
  .exact OE high dl K8 g0
  have ld:-7<=e+k-r+w∧e+k-r+w<=5:=by
   clear * - ii iv vn en eu rn ki low L5 kr wi high
   omega
  have L6:e+k-r+w= -7∨e+k-r+w= -4∨e+k-r+w=0∨e+k-r+w=1∨e+k-r+w=4:=OC ld up
  have pe:(e+k-r+w)%2=0→ -e≤D:=by
   clear * - ep ord en eu lo;omega
  rw [←re] at yl
  clear * - ii iv vn en eu er rn ki kr dl g0 yl wi low L5 fact sm zl high L6 pe
  rcases L6 with h|h|h|h|h<;>rw[h] at yl<;>norm_num at yl<;>lia
 have gl:32<=g:=OC gd ge
 have ie:=no (by omega)
 rcases cs with cs|⟨hk,hu,hv,uz,nt,nu⟩|⟨hw,w2,w5,_⟩
 .obtain ⟨gr,h,_⟩:=cs
  clear * - ii iv vn eu so bn ki K8 dl gl gr h
  omega
 .obtain ⟨hd,hy,hg⟩:=ny uz nt (by omega)
  have ss:=sn uz nt (by omega)
  have gm:g%8=0:=OB gd
  have wk:3*w<=2*r+3*i-4*v:=OD hk so bn
  have nx:g-D<=r+i:=OB hu
  have y0:-e<=y:=OE yl en eu uz
  by_cases Qm:11<=r
  .clear * - ii iv vn en eu wk gl hk hd hy y0 Qm an nu nx
   omega
  have f1:i=0∨i=1:=OD ii iv vn
  have f2:v=0∨v=1:=OD ii iv vn
  have f3:e=0∨e=1:=OC en eu
  have q:2*g-r-i<=2*n:=by clear * - Qm wk nu an ii iv vn gl;omega
  have Q:g-5<=n:=by clear * - q Qm ii iv vn;omega
  rcases ss with sn|sn
  .have E:n%2=e:=OD sn en eu
   rw[E] at hd
   clear * - ii iv vn en eu wk hk hd hg q ie ve hv er rn f1 f2 f3 gl nx E gm
   lia
  .have ne:g+1-e<=n:=by clear * - Q gm sn en eu;omega
   have E:n%2=1-e:=OD sn en eu
   rw[E] at hd
   clear * - ii iv vn en eu wk hk hd hg ne ie ve hv er rn f1 f2 f3 gl nx E gm
   lia
 .by_cases b1:22<=r
  .clear * - ii iv vn eu rn hw w2 an so bn K8 dl gl b1
   lia
  have E:g=32 ∧ w=43 ∧ r=21 ∧ v=0 ∧ i=1:=by clear * - ii iv vn rn hw w2 an so bn gl b1;omega
  clear * - E er en eu so bn K8 dl tw ord zz
  omega
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsLightExact72
section ProofsTLocalLong64
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 13000000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D d:ℤ} {j l:ℕ}
theorem SFh (ft:Frame j l i b v k r e w g a z u n D) (hj:4<=j) (hl:1<=l) (lj:l+3<=j) (h:l=1):
  0<=7*k+8*r-4*e-2*w-7*g+20*i-1*b-19*v+7*((2:ℤ)^l*D):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have AGd:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have z4:4∣z:=dvd_trans (show (2:ℤ)^2∣2^j from pow_dvd_pow _ (by omega)) zd
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st;subst l;norm_num at ord cs ⊢;clear hj hl lj gd zd;rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 have h0:0<=i:=by omega
 have h1:0<=i-b:=by omega
 have h2:0<=b:=by omega
 have h4:0<=1-i-v:=by omega
 have h6:0<=1-e:=by omega
 have h7:0<=r:=by omega
 have h8:0<=k+i:=by omega
 have h9:0<=2*k-w-4*v+3*i-b:=by omega
 have Qr:0<=r-e-2*((r-e)/2)/\ 0<= -(r-e-2*((r-e)/2)):=by omega
 have Vd:0<=D+1:=by omega
 have Qe:0<=g/\ 0<= -(g):=by omega
 have Wr:0<=r+i-w:=by omega
 have W3:0<=w \/0<=w+k:=by omega
 have Pb:0<= -v \/0<=r-2/\ 0<= -w:=by omega
 have YH:0<= -v \/0<=w \/0<=k+w-1:=by omega
 have h23:0<=2*D+k-r+w \/0<=2*D-k+r-w:=by omega
 have h24:0<=k-r+w-1 \/0<= -1-k+r-w \/0<=D:=by omega
 have h25:0<=k-r+w-2 \/0<= -2-k+r-w \/0<=D:=by omega
 by_contra! bad64
 have KG:0<= -1-((7)*k+(8)*r+(-4)*e+(-2)*w+(-7)*g+(20)*i+(-1)*b+(-19)*v+(7)*(2*D)):=by omega
 obtain mZ|mZ:=lt_or_ge ((r-e)/2) 0;clear*-Qr h6 h7 mZ;lia;obtain h23|h23:=h23;obtain Pb|Pb:=Pb;clear*-KG h0 h1 Qr Qe Wr Pb h23 h7 mZ;lia;clear*-KG h0 h1 Qe Pb h23 h4 h6;lia;obtain Vw|Vw:=lt_or_ge i 1;obtain W3|W3:=W3;obtain hh6|hh6:=lt_or_ge e 1;clear*-KG h0 Qe Wr h2 W3 h23 h8 h9 hh6;lia;obtain h24|h24|h24:=h24;clear*-KG h0 Qr Qe h2 W3 h23 h24 h9 mZ hh6;lia;obtain hh8|hh8:=lt_or_ge r 3;obtain h25|h25|h25:=h25;clear*-h24 h25;lia;obtain vB|vB:=lt_or_ge ((r-e)/2) 1;clear*-Qr W3 h25 h6 h8 vB Vw;lia;clear*-Qr vB hh6 hh8;lia;clear*-KG h0 Qr Qe h2 W3 h24 h25 h8 h9 mZ;lia;clear*-KG h0 Vd Qe h2 W3 h23 h6 h9 hh8;lia;clear*-KG h0 Qr Qe h2 W3 h23 h24 h9 mZ hh6;lia;obtain h25|h25|h25:=h25;clear*-KG h0 Qr Qe h2 h23 h25 h4 h7 h9 mZ;lia;obtain hh7|hh7:=lt_or_ge ((r-e)/2) 1;clear*-Qr W3 h25 h6 hh7;lia;obtain YH|YH|YH:=YH;clear*-KG h0 Qr Vd Qe h2 W3 YH h23 h9 hh7;lia;clear*-KG h0 Qr Vd Qe h2 W3 YH h23 h9 hh7;lia;clear*-KG h0 Qe h2 YH h23 h25 h4 h6 h9;lia;obtain Pb|Pb:=Pb;clear*-KG h0 Qr Qe h2 W3 Pb h23 h25 h9 mZ;lia;clear*-KG h0 Qe h2 W3 Pb h25 h4 h6 h9;lia;clear*-KG h1 Qr Vd Qe h23 h4 h7 h8 mZ Vw;lia
 rcases ht with ⟨gr,X4,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 have h0:0<=i:=by omega
 have h2:0<=b:=by omega
 have h4:0<=1-i-v:=by omega
 have h6:0<=1-e:=by omega
 have h8:0<=k+i:=by omega
 have h9:0<=2*k-w-4*v+3*i-b:=by omega
 have Wr:0<=D+1:=by omega
 have W3:0<=g-16:=by omega
 have h23:0<=r-g:=by omega
 have h24:0<=w+r-2*g \/0<=r+i-2*g:=by omega
 by_contra! bad64
 have KG:0<= -1-((7)*k+(8)*r+(-4)*e+(-2)*w+(-7)*g+(20)*i+(-1)*b+(-19)*v+(7)*(2*D)):=by omega
 obtain h24|h24:=h24;clear*-KG h0 Wr h2 W3 h23 h24 h4 h6 h9;lia;clear*-KG h0 Wr h2 W3 h24 h4 h6 h8 h9;lia
 have h0:0<=i:=by omega
 have h2:0<=b:=by omega
 have h4:0<=1-i-v:=by omega
 have h6:0<=1-e:=by omega
 have h7:0<=r:=by omega
 have h9:0<=2*k-w-4*v+3*i-b:=by omega
 have UJ:0<=r-e-2*((r-e)/2)/\ 0<= -(r-e-2*((r-e)/2)):=by omega
 have YH:0<= -v \/0<=e-1:=by omega
 have h26:0<= -v \/0<=r-2:=by omega
 have h28:0<=r+i-g+2*D:=by omega
 have h30:0<=i-e \/0<=r+i-g+2*D-1:=by omega
 have h31:0<=3*k-r+3*i-b-4*v:=by omega
 by_contra! bad64
 have KG:0<= -1-((7)*k+(8)*r+(-4)*e+(-2)*w+(-7)*g+(20)*i+(-1)*b+(-19)*v+(7)*(2*D)):=by omega
 obtain Tj|Tj:=lt_or_ge ((r-e)/2) 0;clear*-UJ h6 h7 Tj;lia;obtain h30|h30:=h30;obtain YH|YH:=YH;clear*-KG h2 YH h28 h30 h31 h7 h9;lia;clear*-KG UJ h2 YH h28 h30 h31 h4 h9 Tj;lia;obtain h26|h26:=h26;clear*-KG h0 UJ h2 h26 h30 h31 h6 h9 Tj;lia;clear*-KG h0 h2 h26 h30 h31 h4 h6 h9;lia
 have h0:0<=i:=by omega
 have h1:0<=i-b:=by omega
 have h2:0<=b:=by omega
 have h3:0<=v:=by omega
 have h4:0<=1-i-v:=by omega
 have h5:0<=e:=by omega
 have h6:0<=1-e:=by omega
 have h9:0<=2*k-w-4*v+3*i-b:=by omega
 have TD:0<=a:=by omega
 have Qr:0<=z:=by omega
 have UJ:0<=r-e-2*((r-e)/2)/\ 0<= -(r-e-2*((r-e)/2)):=by omega
 have yR:0<=g-16*(g/16)/\ 0<= -(g-16*(g/16)):=by omega
 have Zl:0<=a-2*(a/2)/\ 0<=1+2*(a/2)-a:=by omega
 have YF:0<=2*u-z-k+r-w/\ 0<= -(2*u-z-k+r-w):=by omega
 have Vd:0<=D+u-2*(u/2):=by omega
 have Qe:0<=u-2*(u/2)/\ 0<=1-u+2*(u/2):=by omega
 have Wr:0<=D+1:=by omega
 have W3:0<=g-16:=by omega
 have Pb:0<=z/\ 0<= -(z):=by omega
 have YH:0<= -v \/0<=e-1:=by omega
 have h23:0<=w-2*g-a+r/\ 0<= -(w-2*g-a+r):=by omega
 have h24:0<=2*r+i-4*v-w:=by omega
 have h25:0<=4*g+4*r-2*e+5*i+2-5*w:=by omega
 have h26:0<= -v \/0<=a-1/\ 0<=1-a:=by omega
 by_contra! bad64
 have KG:0<= -1-((7)*k+(8)*r+(-4)*e+(-2)*w+(-7)*g+(20)*i+(-1)*b+(-19)*v+(7)*(2*D)):=by omega
 obtain Tj|Tj:=lt_or_ge r 11;clear*-TD W3 h23 h24 h3 h4 Tj;lia;obtain mZ|mZ:=lt_or_ge ((r-e)/2) 6;obtain hh2|hh2:=lt_or_ge (u/2) 5;clear*-KG TD Qr UJ YF Qe Wr h2 W3 h23 h3 h6 h9 mZ hh2;lia;obtain Vw|Vw:=lt_or_ge (g/16) 2;obtain SX|SX:=lt_or_ge (a/2) 1;obtain hh5|hh5:=lt_or_ge k 12;obtain hh6|hh6:=lt_or_ge D 0;obtain hh7|hh7:=lt_or_ge i 1;clear*-UJ yR YF Vd Pb h25 Tj mZ hh2 Vw hh5 hh6 hh7;lia;clear*-KG yR Zl YF Vd Wr Pb h23 h4 h6 h9 Tj hh2 Vw SX hh7;lia;clear*-KG h0 TD h2 h23 h24 h25 h6 h9 Tj hh6;lia;obtain h26|h26:=h26;obtain hh7|hh7:=lt_or_ge w 22;clear*-KG h0 h1 TD Wr h23 h26 h6 Tj hh5 hh7;lia;clear*-KG h1 UJ yR Wr h25 h26 h6 mZ Vw hh5 hh7;lia;clear*-KG h1 UJ Wr W3 h23 h24 h25 h26 h6 mZ hh5;lia;clear*-KG UJ Zl YF Vd Wr W3 Pb h23 h24 h25 h6 h9 mZ hh2 SX;lia;clear*-TD UJ yR h23 h25 h3 h4 h6 mZ Vw;lia;obtain hh2|hh2:=lt_or_ge k 11;clear*-KG h0 TD UJ Wr h2 h23 h3 h5 h9 mZ hh2;lia;obtain Vw|Vw:=lt_or_ge w 22;obtain YH|YH:=YH;clear*-KG h0 h1 TD UJ Wr YH h23 h5 mZ hh2 Vw;lia;obtain h26|h26:=h26;clear*-KG h0 h1 TD UJ Wr YH h23 h26 mZ hh2 Vw;lia;obtain hh6|hh6:=lt_or_ge (u/2) 5;clear*-KG h0 Qr UJ YF Qe Wr h2 W3 h23 h26 h6 h9 mZ hh6;lia
 clear*-KG h0 h1 UJ YF Vd Pb YH h23 h26 h4 mZ Vw hh6;lia;obtain SX|SX:=lt_or_ge (g/16) 2;clear*-KG h0 UJ yR Wr h2 h24 h5 h9 mZ Vw SX;lia;obtain hh5|hh5:=lt_or_ge k 21;clear*-KG TD yR Wr h2 h23 h24 h3 h6 h9 SX hh5;lia;obtain hh6|hh6:=lt_or_ge i 1;obtain hh7|hh7:=lt_or_ge r 22;clear*-TD yR h23 h24 h3 SX hh6 hh7;lia;obtain hh8|hh8:=lt_or_ge ((r-e)/2) 11;clear*-UJ h6 hh7 hh8;lia;obtain hh9|hh9:=lt_or_ge k 22;clear*-KG h0 TD UJ Wr h2 h23 h3 h9 hh7 hh8 hh9;lia;obtain vB|vB:=lt_or_ge (u/2) 11;obtain h26|h26:=h26;clear*-KG h0 TD Qr YF Qe Wr h23 h26 h6 h9 vB hh9;lia;clear*-KG h0 Qr UJ YF Qe Wr h2 h23 h24 h26 h6 h9 vB hh8;lia;obtain hh12|hh12:=lt_or_ge w 46;clear*-KG h0 h1 TD UJ YF Vd Pb h23 h24 h6 vB hh12 hh8;lia;obtain hh13|hh13:=lt_or_ge g 35;clear*-KG h0 Wr h2 h24 h25 h6 h9 hh12 hh13;lia;obtain hh14|hh14:=lt_or_ge (g/16) 3;clear*-yR hh13 hh14;lia;obtain hh15|hh15:=lt_or_ge ((r-e)/2) 16;clear*-TD UJ yR h23 h25 h6 hh14 hh15 hh6;lia;obtain hh16|hh16:=lt_or_ge w 66;clear*-KG h0 TD UJ Wr h2 h23 h24 h6 h9 hh15 hh16;lia;obtain hh17|hh17:=lt_or_ge (g/16) 4;clear*-KG h0 yR Wr h2 h24 h25 h6 h9 hh16 hh17;lia;clear*-KG h0 TD yR Wr h2 h23 h24 h25 h6 h9 hh17;lia
 clear*-KG TD Wr h2 h23 h24 h3 h6 h9 hh5 hh6;lia
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTLocalLong64
