import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionCuts6430
import ProximityPrize.SubmissionBinaryLower.GroupOfGradedShearDecompose6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionWitness6430
local notation "OB" a:arg => (by clear * - a;omega)
local notation "OD" a:arg b:arg c:arg => (by clear * - a b c;omega)
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial ubl ubY ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 400000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
private theorem uy1 (a:K[X]) (h:a≠0):KT a≠0:=
 fun z=>h ((IsFractionRing.injective K[X] E) (by simpa using z))
namespace Ym
variable {D:Mt} {s:Ra D} {p q:K[X]} {R T:E}
theorem u1t (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  (Bfg:A.P=0):
  ∃ k:K,k≠0/\B.den=C k*A.Ow.den/\B.num=C k*A.Ow.num/\
   A.WT B=C k*A.G/\
   ACN (C A.eta) B.num B.den=(C k)^4*A.Y/\
   A.Akq B=KT (C k)*A.phi:=by
 have zero:A.AFX B=0:=by
  have mz:KT (A.AFX B)=0:=
   sq_eq_zero_iff.mp ((mul_eq_zero.mp ((A.B07 B).symm.trans Bfg)).resolve_left B.next_ne)
  exact (IsFractionRing.injective K[X] E) (by simpa using mz)
 have AFX:A.Ow.num*B.den=B.num*A.Ow.den:=
  (eq_neg_of_add_eq_zero_left zero).trans (CharTwo.neg_eq _)
 have AHl:A.Ow.den∣B.den:=by
  apply A.Ow.coprime.symm.dvd_of_dvd_mul_right
  rw[mul_comm,AFX,mul_comm]
  exact dvd_mul_right _ _
 have AHT:B.den∣A.Ow.den:=by
  apply B.coprime.symm.dvd_of_dvd_mul_right
  rw[mul_comm,<-AFX,mul_comm]
  exact dvd_mul_right _ _
 have deg:B.den.natDegree<=A.Ow.den.natDegree:=natDegree_le_of_dvd AHT A.Ow.ASI
 obtain ⟨g,hg⟩:=AHl
 have gn:g≠0:=fun z=>B.ASI (by rw[hg,z,mul_zero])
 have gd:g.natDegree=0:=by
  rw[hg,natDegree_mul A.Ow.ASI gn] at deg
  exact OB deg
 let k:=g.coeff 0
 have gc:g=C k:=eq_C_of_natDegree_eq_zero gd
 have kn:k≠0:=fun z=>gn (by rw[gc,z,map_zero])
 have sd:B.den=C k*A.Ow.den:=by rw[hg,gc,mul_comm]
 have sn:B.num=C k*A.Ow.num:=by
  apply mul_right_cancel₀ A.Ow.ASI
  rw[<-AFX,sd]
  ring
 refine ⟨k,kn,sd,sn,?_,?_,?_⟩
 .unfold WT G Brl
  rw[sd,sn]
  ring
 .unfold Ym.Y ACN
  rw[sd,sn]
  ring
 .unfold Akq phi WT G Brl
  rw[sd,sn]
  simp only[map_add,map_mul]
  ring
theorem Jrc (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  (Bfg:A.P=0) (K2:A.Akq B≠0):
  B.den.natDegree=A.Ow.den.natDegree/\A.phi≠0/\
   Mb (A.Akq B)=Mb A.phi/\
   Mb (ABB A.Ow.next)=Mb B.next+2*(A.Ow.den.natDegree:ℤ):=by
 obtain ⟨k,kn,hd,_,_,_,hp⟩:=A.u1t B Bfg
 have kd:=C_ne_zero.mpr kn
 have deg:B.den.natDegree=A.Ow.den.natDegree:=by
  rw[hd,natDegree_mul kd A.Ow.ASI,natDegree_C,zero_add]
 have ph:A.phi≠0:=fun z=>K2 (by rw[hp,z,mul_zero])
 have pd:Mb (A.Akq B)=Mb A.phi:=by
  rw[hp,uc8 (uy1 _ kd) ph,AAJ,natDegree_C,Nat.cast_zero,zero_add]
 have u:=congrArg Mb B.odd_eq
 have bn:=uy1 _ B.ASI
 rw[uc8 B.next_ne (pow_ne_zero 2 bn),udA bn,AAJ,deg] at u
 refine ⟨deg,ph,pd,?_⟩
 omega
theorem Skp (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  (Bfg:A.P=0) (K2:A.Akq B≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (r:K[X]) (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (width:D.Mg+1-5*wY+2*(D.n0+D.n1)<531403)
  (normal:(D.f1.map KT).eval (iV s)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4):
  -2*Mb (A.Akq B)=
   2*(524288+Mb A.Ow.next+A.Ow.den.natDegree)-
    Mb (KT q*ud5 s q r):=by
 obtain ⟨_,yn,yd,_⟩:=A.Jrc B Bfg K2
 have qe:KT q=A.Ow.next*(KT A.G)^2:=A.Ow.tX
 have gn:KT A.G≠0:=fun z=>uy1 q qn
  (by rw[qe,z,zero_pow (by decide),mul_zero])
 have eq:KT q*ud5 s q r=(A.Ow.next*KT A.G*A.phi)^2:=by
  rw[A.Dzf r p2 q2 r2 normal]
  linear_combination (A.Ow.next*A.phi^2)*qe
 rw[eq,udA (mul_ne_zero (mul_ne_zero A.Ow.next_ne gn) yn),
  uc8 (mul_ne_zero A.Ow.next_ne gn) yn,uc8 A.Ow.next_ne gn,
  AAJ,A.Fli bn qn q2 width,yd]
 push_cast
 ring
end Ym
end
section
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 1700000
set_option maxRecDepth 4200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
attribute [local irreducible] LY
private theorem nz (p:K[X]) (pn:p≠0):KT p≠0:=
 fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [KT] using z))
private theorem Mn:LY≠0:=fun z=>by
 have h:=udu
 rw[z,natDegree_zero] at h
 omega
private theorem u41 (x:L) (γ:K) (γn:γ≠0) (d source BSN:K[X])
  (sep:source.Separable) (Gn:BSN≠0)
  (loc:LY*d^4=(C γ)^4*source+BSN^4) (node:ord x (ext (KT LY))=1):
  ord x (ext (KT source))=(if 0<ord x (ext (KT BSN)) then 1 else 0):=by
 let μ:=jK γ
 let yy:=(source.map jK).eval x
 let gg:=(BSN.map jK).eval x
 have μn:μ≠0:=(_root_.map_ne_zero jK).mpr γn
 have Mp:(LY.map jK).rootMultiplicity x=1:=by
  rw[ucj] at node
  exact_mod_cast node
 have CXL:(LY.map jK).eval x=0:=
  (rootMultiplicity_pos ((Polynomial.map_ne_zero_iff (jK).injective).mpr Mn)).mp (by omega)
 have h:=congrArg (fun p:K[X]=>(p.map jK).eval x) loc
 simp only[Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_C,
  eval_mul,eval_add,eval_pow,eval_C,CXL,zero_mul] at h
 change 0=μ^4*yy+gg^4 at h
 have Yhi:=rootMultiplicity_le_one_of_separable (sep.map (f:=jK)) x
 have YN:=(sep.map (f:=jK)).ne_zero
 have GgX:=(Polynomial.map_ne_zero_iff (jK).injective).mpr Gn
 rw[ucj,ucj]
 by_cases z:gg=0
 .have yp:yy=0:=(mul_eq_zero.mp (by simpa only [z,zero_pow (by decide:(4:ℕ)≠0),add_zero] using h.symm)).resolve_left
   (pow_ne_zero _ μn)
  have M9f:=(rootMultiplicity_pos YN).mpr yp
  have Gpk:=(rootMultiplicity_pos GgX).mpr z
  rw[if_pos (by exact_mod_cast Gpk)]
  omega
 .have yp:yy≠0:=fun e=>pow_ne_zero 4 z (by rw[e,mul_zero,zero_add] at h;exact h.symm)
  rw[rootMultiplicity_eq_zero yp,rootMultiplicity_eq_zero z,Nat.cast_zero,if_neg (by decide)]
private theorem u8r {D:Mt} (s:Ra D) (y:K):
  let v:=iV s+KT (C y)
  (D.f1.map KT).eval (iV s)=KT (D.gj 2)*v^4+
   KT (D.gj 1)*v^2+KT (D.f1.eval (C y)):=by
 rw[(unF s).1,uuk]
 simp only[Uu,eval_add,eval_mul,eval_pow,eval_X,eval_C,map_add,map_mul,map_pow]
 exact (u5G _ _ _ _ _).symm
private theorem JrE (x:L) {a b c V H M R T:G} {m j:ℤ}
  (an:a≠0) (bn:b≠0) (Mn:M≠0) (Rn:R≠0) (Vn:V≠0)
  (nm:H/a=M^3*R^4+M^4*T^4) (line:H=a*V^4+b*V^2+c)
  (oa:ord x a=1) (ob:ord x b=1+4*j) (om:ord x M=1)
  (ov:ord x V=1-m) (oc:c=0\/3<=ord x c) (hm:2*j<m) (ev:(2-m)%2=0):False:=by
 have low:ord x (b*V^2)=1+4*j+2*(1-m):=by
  rw[Tp x bn (pow_ne_zero _ Vn),Vj x Vn,ob,ov]<;>
  rfl
 have left:ord x (b*V^2+c)=1+4*j+2*(1-m):=by
  by_cases cn:c=0
  .rw[cn,add_zero,low]
  have high:=oc.resolve_left cn
  exact (uiJ x (mul_ne_zero bn (pow_ne_zero _ Vn)) cn
   (OD high low hm)).2.trans low
 have eq:b*V^2+c=a*(M^3*R^4)+a*(M*T+V)^4:=by
  have hh:H=(M^3*R^4+M^4*T^4)*a:=(div_eq_iff an).mp nm
  calc
   b*V^2+c=H+a*V^4:=by
    rw[line,add_assoc (a*V^4) (b*V^2) c,add_comm (a*V^4) (b*V^2+c),add_assoc,CharTwo.add_self_eq_zero,add_zero]
   _=_:=by
    rw[hh,show (M*T+V)^4=(M*T)^4+V^4 from add_pow_char_pow _ _ 2 2,mul_pow]
    ring
 rw[eq] at left
 have fn:=mul_ne_zero an (mul_ne_zero (pow_ne_zero 3 Mn) (pow_ne_zero 4 Rn))
 have first:ord x (a*(M^3*R^4))=4+4*ord x R:=by
  rw[Tp x an (mul_ne_zero (pow_ne_zero _ Mn) (pow_ne_zero _ Rn)),
   Tp x (pow_ne_zero _ Mn) (pow_ne_zero _ Rn),Vj x Mn,Vj x Rn,oa,om]
  norm_num<;>ring
 by_cases zero:M*T+V=0
 .rw[zero,zero_pow (by decide:(4:ℕ)≠0),mul_zero,add_zero,first] at left
  clear * - left ev;omega
 have sn:=mul_ne_zero an (pow_ne_zero 4 zero)
 have second:ord x (a*(M*T+V)^4)=1+4*ord x (M*T+V):=by
  rw[Tp x an (pow_ne_zero _ zero),Vj x zero,oa]<;>
  rfl
 obtain lt|ge:=lt_or_ge (ord x (a*(M^3*R^4))) (ord x (a*(M*T+V)^4))
 .rw[(uiJ x fn sn lt).2,first] at left
  clear * - left ev;omega
 have lt:ord x (a*(M*T+V)^4)<ord x (a*(M^3*R^4)):=by
  exact OD ge first second
 rw[add_comm (a*(M^3*R^4)),(uiJ x sn fn lt).2,second] at left
 clear * - left ev;omega
private theorem JqF (x:L) {a b c V H M R T:G} {m j α h:ℤ}
  (an:a≠0) (bn:b≠0) (Mn:M≠0) (Rn:R≠0) (Vn:V≠0)
  (nm:H/a=M^3*R^4+M^4*T^4) (line:H=a*V^4+b*V^2+c)
  (oa:ord x a=α) (ob:ord x b=1+h) (om:ord x M=1)
  (ov:ord x V=1-m) (oc:c=0\/3<=ord x c) (hm:h<2*m)
  (ev:(α+1-m)%2=0) (pair:α+h=4*j\/α+h=4*j+1):False:=by
 have low:ord x (b*V^2)=1+h+2*(1-m):=by
  rw[Tp x bn (pow_ne_zero _ Vn),Vj x Vn,ob,ov]<;>
  rfl
 have left:ord x (b*V^2+c)=1+h+2*(1-m):=by
  by_cases cn:c=0
  .rw[cn,add_zero,low]
  have high:=oc.resolve_left cn
  exact (uiJ x (mul_ne_zero bn (pow_ne_zero _ Vn)) cn
   (OD high low hm)).2.trans low
 have eq:b*V^2+c=a*(M^3*R^4)+a*(M*T+V)^4:=by
  have hh:H=(M^3*R^4+M^4*T^4)*a:=(div_eq_iff an).mp nm
  calc
   b*V^2+c=H+a*V^4:=by
    rw[line,add_assoc (a*V^4) (b*V^2) c,add_comm (a*V^4) (b*V^2+c),add_assoc,CharTwo.add_self_eq_zero,add_zero]
   _=_:=by
    rw[hh,show (M*T+V)^4=(M*T)^4+V^4 from add_pow_char_pow _ _ 2 2,mul_pow]
    ring
 rw[eq] at left
 have fn:=mul_ne_zero an (mul_ne_zero (pow_ne_zero 3 Mn) (pow_ne_zero 4 Rn))
 have first:ord x (a*(M^3*R^4))=α+3+4*ord x R:=by
  rw[Tp x an (mul_ne_zero (pow_ne_zero _ Mn) (pow_ne_zero _ Rn)),
   Tp x (pow_ne_zero _ Mn) (pow_ne_zero _ Rn),Vj x Mn,Vj x Rn,oa,om]
  norm_num<;>ring
 by_cases zero:M*T+V=0
 .rw[zero,zero_pow (by decide:(4:ℕ)≠0),mul_zero,add_zero,first] at left
  exact OD left ev pair
 have sn:=mul_ne_zero an (pow_ne_zero 4 zero)
 have second:ord x (a*(M*T+V)^4)=α+4*ord x (M*T+V):=by
  rw[Tp x an (pow_ne_zero _ zero),Vj x zero,oa]<;>
  rfl
 obtain lt|ge:=lt_or_ge (ord x (a*(M^3*R^4))) (ord x (a*(M*T+V)^4))
 .rw[(uiJ x fn sn lt).2,first] at left
  exact OD left ev pair
 have lt:ord x (a*(M*T+V)^4)<ord x (a*(M^3*R^4)):=by
  exact OD ge first second
 rw[add_comm (a*(M^3*R^4)),(uiJ x sn fn lt).2,second] at left
 exact OD left ev pair
theorem Mr2 {D:Mt} {s:Ra D}
  {p q:K[X]} {R T:E} (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0) (Tn:T≠0) (Φn:A.Akq B≠0)
  (norm:(D.f1.map KT).eval (iV s)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  (width:D.Mg+1-5*wY+2*(D.n0+D.n1)<531403)
  (Kw:∀ i,D.k i<=3)
  (ADn:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L):
  ∃ (e m A2Q:ℤ),
   let a:=ord x (ext (KT (D.gj 2)))
   let h:=ord x (ext (KT (D.gj 1)))-e
   let g:=ord x (ext (KT A.G))
   let KI:=ord x (ext (KT (A.WT B)))
   let z:=ord x (ext (KT (ACN (C A.eta) B.num B.den)))
   let y:=ord x (ext (KT A.Y))
   let i:=oM D x
   let θ:=ord x (ext (KT q))
   let ρ:=ord x (ext R)
   let k:=ord x (ext (udG p q r))-4*udQ D x
   let Qw:=max 0 (-ord x (ext (A.Akq B)))
   BL7 (ord x (ext A.Ow.next)) g a h y m k (ord x (ext A.Q))
    (-ord x (ext (ud5 s q r))) ρ (ord x (ext T)) θ KI z
    (ord x (ext B.next)) Qw A2Q (ord x (ext (KT B.den))) i e/\
   ord x (ext A.Ow.next)+g-a-ρ-(max 0 (θ-(m+1)/2-a-e+i)+1)/2<=ord x (ext A.Q)/\
   (-A2Q-1+e<=4*ρ)/\
   (0<g→m+i-e<=a+2*ord x (ext A.Q))/\
   ord x (ext (KT LY))=e/\
   (A.P≠0→g-i-ρ-(max 0 (θ-(m+1)/2-h-i)+1)/2<=ord x (ext A.P))/\
   (e=1->y=(if 0<g then 1 else 0)/\z=(if 0<KI then 1 else 0))/\
   (e=1→i=0→a=1->∀ j:ℤ,h=4*j->2*j<m→m<=1)/\
   (e=1→i=0->∀ j:ℤ,ord x (ext A.Ow.next)=2*j→m<=a\/2*m<=h)/\
   (uem D x=1->(a=0\/0<m)→m+1<=k+2*i):=by
 let a:=ext (KT (D.gj 2))
 let b:=ext (KT (D.gj 1))
 let AL8:=ext (KT q)
 let M:=ext (KT LY)
 let H:=ext ((D.f1.map KT).eval (iV s))
 let g:=ext (KT A.G)
 let BbK:=ext (KT (A.WT B))
 let yf:=ext (KT A.Y)
 let ARw:=ext (KT (ACN (C A.eta) B.num B.den))
 let f₁:=ext A.Ow.next
 let f₂:=ext B.next
 let α:=ord x a
 let i:=oM D x
 let c:=udQ D x
 let γ:=ext (KT (C A.gamma))
 let AIv:=ext R
 let tP:=ext T
 let W:=AIv^4+M*tP^4
 let zd:=ext (KT B.den)
 let Φ:=ext (A.Akq B)
 have aN:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.ucc)
 have bN:b≠0:=(_root_.map_ne_zero ext).mpr (nz _ bn)
 have MN:M≠0:=(_root_.map_ne_zero ext).mpr (nz _ Mn)
 have CXD:AL8≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have fN:f₁≠0:=(_root_.map_ne_zero ext).mpr A.Ow.next_ne
 have DQO:f₂≠0:=(_root_.map_ne_zero ext).mpr B.next_ne
 have γN:γ≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr A.AoP))
 have γ0:ord x γ=0:=uiZ x _
 have Rne:AIv≠0:=(_root_.map_ne_zero ext).mpr Rn
 have Tne:tP≠0:=(_root_.map_ne_zero ext).mpr Tn
 have JuJ:Φ≠0:=(_root_.map_ne_zero ext).mpr Φn
 have zdN:zd≠0:=(_root_.map_ne_zero ext).mpr (nz _ B.ASI)
 have Etq:=(A.uln B bn width).1
 have EIV:BbK≠0:=(_root_.map_ne_zero ext).mpr (nz _ Etq)
 have Qn:ext A.Q≠0:=(_root_.map_ne_zero ext).mpr (A.FWo bn width).1
 have yp:A.Y.Separable:=uic A.Ow.coprime
 have y1p:(ACN (C A.eta) B.num B.den).Separable:=uic B.coprime
 have yn:yf≠0:=(_root_.map_ne_zero ext).mpr (nz _ yp.ne_zero)
 have y1n:ARw≠0:=(_root_.map_ne_zero ext).mpr (nz _ y1p.ne_zero)
 have qR:AL8=f₁*g^2:=by
  have h:KT q=A.Ow.next*(KT A.G)^2:=A.Ow.tX
  simpa only [AL8,f₁,g,map_mul,map_pow] using congrArg ext h
 have gn:g≠0:=fun z=>CXD (by rw[qR,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
 have CE7:=congrArg (ord x) qR
 rw[Tp x fN (pow_ne_zero _ gn),Vj x gn] at CE7
 change ord x AL8=ord x f₁+2*ord x g at CE7
 have GeU:ext A.Q=f₂*BbK^2:=by
  have h:A.Q=B.next*(KT (A.WT B))^2:=B.tX
  simpa only [f₂,BbK,map_mul,map_pow] using congrArg ext h
 have D1W:=congrArg (ord x) GeU
 rw[Tp x DQO (pow_ne_zero _ EIV),Vj x EIV] at D1W
 change ord x (ext A.Q)=ord x f₂+2*ord x BbK at D1W
 have FJ5:f₁=f₂^2*ARw:=by
  have h:=B.factor
  simpa only [f₁,f₂,ARw,map_mul,map_pow] using congrArg ext h
 have Cxk:=congrArg (ord x) FJ5
 rw[Tp x (pow_ne_zero _ DQO) y1n,Vj x DQO] at Cxk
 change ord x f₁=2*ord x f₂+ord x ARw at Cxk
 have ab:a*b=M*(f₁^2*yf):=by
  have aa:KT (D.gj 2)*KT (D.gj 1)=KT LY*udN D:=by
   unfold udN
   rw[mul_comm (KT LY),div_mul_cancel₀ _ (nz _ Mn),map_mul]
  rw[A.Ow.factor] at aa
  have h:KT (D.gj 2)*KT (D.gj 1)=KT LY*(A.Ow.next^2*KT A.Y):=aa
  simpa only [a,b,M,f₁,yf,map_mul,map_pow] using congrArg ext h
 have abO:=congrArg (ord x) ab
 rw[Tp x aN bN,Tp x MN (mul_ne_zero (pow_ne_zero _ fN) yn),
  Tp x (pow_ne_zero _ fN) yn,Vj x fN] at abO
 change ord x a+ord x b=ord x M+(2*ord x f₁+ord x yf) at abO
 have md:Ou M=ext (KT (C (LY.coeff 1))):=by
  dsimp only[M]
  rw[uh8,ufU,ue4.1]
 have Md:Ou M≠0:=md.symm ▸
  (_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr ue4.2.1))
 have Md0:ord x (Ou M)=0:=by rw[md,uiZ]
 have CqP:H/a=M^3*AIv^4+M^4*tP^4:=by
  simpa only [H,a,M,AIv,tP,map_div₀,map_add,map_mul,map_pow] using congrArg ext norm
 have Izf:Φ=zd*AIv+BbK*tP:=by
  simp only[Φ,zd,AIv,BbK,tP,Ym.Akq,map_add,map_mul]
 have Inm:Φ^4+γ^4*ARw*tP^4=zd^4*W:=by
  have h:(A.Akq B)^4+(KT (C A.gamma))^4*KT (ACN (C A.eta) B.num B.den)*T^4=
    (KT B.den)^4*(R^4+KT LY*T^4):=Jit B.A1h R T
  simpa only [Φ,γ,ARw,tP,zd,W,AIv,M,map_add,map_mul,map_pow] using congrArg ext h
 have FVx:ord x (γ^4)=0:=by rw[Vj x γN,γ0,mul_zero]
 have z0 (p:K[X]):0<=ord x (ext (KT p)):=by rw[ucj];positivity
 have a0:0<=ord x a:=z0 _
 have bo (P:K[X]) (sep:P.Separable):
   ord x (ext (KT P))=0\/ord x (ext (KT P))=1:=by
  rw[ucj]
  have h:=rootMultiplicity_le_one_of_separable (sep.map (f:=jK)) x
  exact OB h
 obtain ⟨y,e,m,site,me,bh,m0,mθ,kC,uC,vO,pO,positive,aD,bD,cO⟩:=
  Jpf s p0 bn p q r qn p2 q2 r2 Kw ADn x
 let V:=ext (iV s+KT (C y))
 let P:=ext (KT (p+q*C y))
 let cY:=ext (KT (D.f1.eval (C y)))
 let h:=ord x b-e
 let A2Q:=max (α+3*i) (max (4*m+4*i-e) (2*m+α+2*i-h))
 have A3S:H=a*V^4+b*V^2+cY:=by
  simpa only [H,a,V,b,cY,map_add,map_mul,map_pow] using congrArg ext (u8r s y)
 obtain ⟨Wn,Wl,To⟩:=IAG (a:=a) (b:=b) (c:=cY) (V:=V) (H:=H)
  (M:=M) (R:=AIv) (T:=tP) x aN bN MN Tne Md Md0 CqP A3S e i m me vO cO
 have cb:=Ms1 (R:=AIv) (T:=tP) (W:=W) (d:=zd) (num:=BbK)
  (source:=ARw) (lam:=γ^4) (Φ:=Φ) x Rne Tne Wn zdN EIV y1n (pow_ne_zero 4 γN) JuJ
  Izf Inm FVx A2Q Wl
 obtain ⟨l₀,AVr,XY⟩:=A.shifted_odd_plane_equations qn y
 have line:AL8*V+P=M*a*(γ*AIv)^2:=by
  simpa only [AL8,V,P,M,a,γ,AIv,map_add,map_mul,map_pow] using congrArg ext l₀
 have pO':P=0\/(m+1)/2+(e-i)<=ord x P:=by simpa only [add_sub_assoc] using pO
 have polar:=Jiv (a:=a) (p:=P) (q:=AL8) (v:=V) (M:=M) (gamma:=γ) (R:=AIv)
  x aN CXD MN γN Rne γ0 line e i m me m0 (z0 q) vO pO' positive
 have sh:i<=e:=by
  change (e=0/\i=0)\/(e=1/\i=0)\/(e=1/\i=1) at site
  rcases site with h|h|h
  .rw[h.1,h.2]<;>decide
  .rw[h.1,h.2]<;>decide
  .rw[h.1,h.2]<;>decide
 have ad:ABB (a*V)=ABB (a*P/AL8)+γ*a*AIv/(f₁*g)*ext A.Q:=by
  have e:=congrArg ext XY
  simp only[map_mul,map_add,map_div₀,<-uts] at e
  rw[mul_div_assoc a P AL8]
  simpa only [a,V,P,AL8,γ,AIv,f₁,g,map_add,map_mul,map_div₀] using e
 have bd:ABB (b*V)=ABB (b*P/AL8)+γ*M*AIv/g*ext A.P:=by
  have e:=congrArg ext AVr
  simp only[map_mul,map_add,map_div₀,<-uts] at e
  rw[mul_div_assoc b P AL8]
  simpa only [b,V,P,AL8,γ,M,AIv,g,map_add,map_mul,map_div₀] using e
 have KX:=G1V x aN CXD gn γN fN Rne Qn γ0 ad e i m sh pO' aD
 have AJO:=G1V x aN CXD gn γN fN Rne Qn γ0 ad i i (m+2*(e-i))
   le_rfl (pO'.imp_right (by intro hp;clear * - hp;omega)) aD
 rw[show (m+2*(e-i)+1)/2=(m+1)/2+(e-i) by clear * - m e i; omega,
   show ord x AL8-((m+1)/2+(e-i))-ord x a=ord x AL8-(m+1)/2-ord x a-e+i by ring] at AJO
 have payB (Pn:A.P≠0):=
  IAF x bN CXD MN gn γN Rne ((_root_.map_ne_zero ext).mpr Pn) γ0 bd e i m me
   pO' bD
 have factor:α+h=2*ord x f₁+ord x yf:=by
  rw[me] at abO
  unfold α h
  linarith only[abO]
 change 2*((m+1)/2)-2*i+4*udQ D x<=ord x (ext (udG p q r)) at kC
 have ALS:0<m->α+e-i<m->(α+e-i-m)%2=0:=by
  intro pos low
  obtain ⟨vn,vo⟩:=positive pos
  change V≠0 at vn
  change ord x V=e-i-m at vo
  change Ou (a*V)=0\/0<=ord x (Ou (a*V)) at aD
  have eq:ord x (a*V)=α+e-i-m:=by rw[Tp x aN vn,vo];unfold α;ring
  by_contra KG
  have odd:(α+e-i-m)%2=1:=OB KG
  have v:=uq2 x (mul_ne_zero aN vn) (by rw[eq];exact odd)
  rcases aD with h|h
  .exact v.1 h
  .rw[v.2,eq] at h
   clear * - low h
   omega
 have Bjx:e=1→i=0->α=1->∀ j:ℤ,h=4*j->2*j<m→m<=1:=by
  intro en iz ao j ho jm
  by_contra! ZU
  have hn:ord x b=1+4*j:=by unfold h at ho;clear * - en ho;omega
  obtain ⟨vn,vo⟩:=positive (OB ZU)
  change V≠0 at vn
  change ord x V=e-i-m at vo
  have even:(2-m)%2=0:=by
   by_cases mx:m=2
   .rw[mx];decide
   have hh:=ALS (OB ZU) (by clear * - en iz ao mx ZU;omega)
   clear * - en iz ao hh;omega
  refine JrE x (m:=m) (j:=j) aN bN MN Rne vn CqP A3S ao hn
   (me.trans en) (OD en iz vo) ?_ jm even
  rcases cO with cz|cg
  .exact .inl cz
  .right
   change 3*(e-i)<=ord x cY at cg
   exact OD en iz cg
 have FH9:e=1→i=0->∀ j:ℤ,ord x f₁=2*j→m<=α\/2*m<=h:=by
  intro en iz j oj
  by_contra! KG
  have pos:0<m:=by change 0<=α at a0;clear * - KG a0;omega
  obtain ⟨vn,vo⟩:=positive pos
  change V≠0 at vn
  change ord x V=e-i-m at vo
  have hn:ord x b=1+h:=by unfold h;clear * - en;omega
  have even:(α+1-m)%2=0:=by
   by_cases stop:α+1=m
   .rw[stop,sub_self];decide
   have pa:=ALS pos (by clear * - en iz KG stop;omega)
   exact OD en iz pa
  have pair:α+h=4*j\/α+h=4*j+1:=by
   have bo2:ord x yf=0\/ord x yf=1:=bo _ yp
   exact OD factor oj bo2
  refine JqF x (m:=m) (j:=j) (α:=α) (h:=h) aN bN MN Rne vn CqP A3S rfl hn
   (me.trans en) (OD en iz vo) ?_ KG.2 even pair
  rcases cO with cz|cg
  .exact .inl cz
  .right
   change 3*(e-i)<=ord x cY at cg
   exact OD en iz cg
 have D1X:=M4V x M AIv tP MN Rne Tne e A2Q me
  (OB site) Wn Wl To
 have Fnd:0<ord x g→m+i-e<=α+2*ord x (ext A.Q):=by
  intro gp
  let d:=ext (KT A.Ow.den)
  have dn:d≠0:=(_root_.map_ne_zero ext).mpr (nz _ A.Ow.ASI)
  have loc:M*d^4=γ^4*yf+g^4:=by
   have l:LY*A.Ow.den^4=(C A.gamma)^4*A.Y+A.G^4:=A.Ow.A1h
   simpa only [M,d,γ,yf,g,map_mul,map_add,map_pow] using congrArg (fun w=>ext (KT w)) l
  have d0:=z0 A.Ow.den
  have Bk7:=z0 LY
  have unit:ord x d=0:=M2L x M γ yf d g MN γN yn dn gn loc Bk7 γ0 d0 (bo _ yp) gp
  have dq:Ou (M*f₁)=(ext A.Q)^2:=by
   dsimp only[M,f₁,Ym.Q]
   rw[<-map_mul,uh8,<-map_pow]
   rfl
  have mf0:0<=ord x M+ord x f₁:=by
   have hy:ord x yf=0\/ord x yf=1:=bo _ yp
   have hb:0<=ord x b:=z0 _
   have hm:0<=ord x M:=Bk7
   change 0<=ord x a at a0
   clear * - abO hy hb hm a0
   omega
  by_cases mp:0<m
  .obtain ⟨vn,vo⟩:=positive mp
   change V≠0 at vn
   change ord x V=e-i-m at vo
   have da:0<=ord x (Ou (a*V)):=by
    rcases aD with h|h
    .change Ou (a*V)=0 at h
     rw[h,uli]
    exact h
   rw[A3S] at CqP
   have h:=M2M x a b cY M γ AIv tP AL8 P V g yf d f₁ (ext A.Q)
    aN MN fN dn Qn ab loc qR CqP line dq a0 Bk7 γ0.ge (z0 _) (z0 _) d0 mf0 da vn
   rw[unit,vo] at h
   unfold α
   clear * - h
   omega
  .have hq:0<=2*ord x (ext A.Q):=by
    have h:0<=ord x (Ou (M*f₁)):=by
     by_cases h:Ou (M*f₁)=0
     .rw[h,uli]
     have low:=ugV x (mul_ne_zero MN fN) h
     rw[Tp _ MN fN] at low
     clear * - low mf0
     omega
    rw[dq,Vj _ Qn] at h
    exact h
   clear * - mp sh a0 hq
   omega
 refine ⟨e,m,A2Q,⟨site,ALS,a0,bh,factor,CE7,m0,mθ,?_,uC,bo _ yp,bo _ y1p,z0 _,Cxk,D1W,
  polar.2,polar.1,KX,rfl,To,cb⟩,AJO,D1X,Fnd,me,payB,?_,Bjx,FH9,?_⟩
 .linarith only[kC]
 .intro en
  have order:ord x M=1:=me.trans en
  have GYs:LY*A.Ow.den^4=(C A.gamma)^4*A.Y+A.G^4:=A.Ow.A1h
  have GYt:LY*B.den^4=(C A.gamma)^4*ACN (C A.eta) B.num B.den+(A.WT B)^4:=B.A1h
  exact ⟨u41 x A.gamma A.AoP A.Ow.den A.Y A.G yp
   (fun z=>gn (by dsimp only[g];rw[z,map_zero,map_zero])) GYs order,
   u41 x A.gamma A.AoP B.den _ _ y1p Etq GYt order⟩
 .exact IEe s p q r qn p2 q2 r2 R T norm x y e m me m0 mθ positive
theorem Jpe {D:Mt} {s:Ra D}
  {p q:K[X]} {R T:E} (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0) (Tn:T≠0) (Φn:A.Akq B≠0)
  (norm:(D.f1.map KT).eval (iV s)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  (width:D.Mg+1-5*wY+2*(D.n0+D.n1)<531403)
  (Kw:∀ i,D.k i<=3)
  (ADn:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L):
  ∃ (e m A2Q:ℤ),
   let a:=ord x (ext (KT (D.gj 2)))
   let h:=ord x (ext (KT (D.gj 1)))-e
   let g:=ord x (ext (KT A.G))
   let KI:=ord x (ext (KT (A.WT B)))
   let z:=ord x (ext (KT (ACN (C A.eta) B.num B.den)))
   let y:=ord x (ext (KT A.Y))
   let i:=oM D x
   let θ:=ord x (ext (KT q))
   let ρ:=ord x (ext R)
   let k:=ord x (ext (udG p q r))-4*udQ D x
   let Qw:=max 0 (-ord x (ext (A.Akq B)))
   BL7 (ord x (ext A.Ow.next)) g a h y m k (ord x (ext A.Q))
    (-ord x (ext (ud5 s q r))) ρ (ord x (ext T)) θ KI z
    (ord x (ext B.next)) Qw A2Q (ord x (ext (KT B.den))) i e/\
   ord x (ext A.Ow.next)+g-a-ρ-(max 0 (θ-(m+1)/2-a-e+i)+1)/2<=ord x (ext A.Q)/\
   (-A2Q-1+e<=4*ρ)/\
   (0<g→m+i-e<=a+2*ord x (ext A.Q))/\
   ord x (ext (KT LY))=e/\
   (A.P≠0→g-i-ρ-(max 0 (θ-(m+1)/2-h-i)+1)/2<=ord x (ext A.P))/\
   (e=1->y=(if 0<g then 1 else 0)/\z=(if 0<KI then 1 else 0))/\
   (uem D x=1->(a=0\/0<m)→m+1<=k+2*i):=by
 obtain ⟨e,m,A2Q,data,WW,D1X,AIl,me,KX,node,_,_,Ov⟩:=
  Mr2 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width Kw ADn x
 exact ⟨e,m,A2Q,data,WW,D1X,AIl,me,KX,node,Ov⟩
theorem SSA {D:Mt} {s:Ra D}
  {p q:K[X]} {R T:E} (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0) (Tn:T≠0) (Φn:A.Akq B≠0)
  (norm:(D.f1.map KT).eval (iV s)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  (width:D.Mg+1-5*wY+2*(D.n0+D.n1)<531403)
  (Kw:∀ i,D.k i<=3)
  (ADn:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L):
  ∃ (e m A2Q:ℤ),
   let a:=ord x (ext (KT (D.gj 2)))
   let h:=ord x (ext (KT (D.gj 1)))-e
   let g:=ord x (ext (KT A.G))
   let KI:=ord x (ext (KT (A.WT B)))
   let z:=ord x (ext (KT (ACN (C A.eta) B.num B.den)))
   let y:=ord x (ext (KT A.Y))
   let i:=oM D x
   let θ:=ord x (ext (KT q))
   let ρ:=ord x (ext R)
   let k:=ord x (ext (udG p q r))-4*udQ D x
   let Qw:=max 0 (-ord x (ext (A.Akq B)))
   BL7 (ord x (ext A.Ow.next)) g a h y m k (ord x (ext A.Q))
    (-ord x (ext (ud5 s q r))) ρ (ord x (ext T)) θ KI z
    (ord x (ext B.next)) Qw A2Q (ord x (ext (KT B.den))) i e/\
   ord x (ext (KT LY))=e/\
   (A.P≠0→g-i-ρ-(max 0 (θ-(m+1)/2-h-i)+1)/2<=ord x (ext A.P))/\
   (e=1->y=(if 0<g then 1 else 0)/\z=(if 0<KI then 1 else 0))/\
   (uem D x=1→a=0→m+1<=k+2*i):=by
 obtain ⟨e,m,A2Q,rows,_,_,_,me,KX,node,Ov⟩:=Jpe A B p0 bn qn r
  p2 q2 r2 Rn Tn Φn norm width Kw ADn x
 exact ⟨e,m,A2Q,rows,me,KX,node,fun b z=>Ov b (.inl z)⟩
theorem IEC {D:Mt} (s:Ra D)
  (p0:s.P0≠0) (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (R T:E) (Rn:R≠0) (norm:(D.f1.map KT).eval (iV s)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  (ADn:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L)
  (a:ord x (ext (KT (D.gj 2)))=3)
  (th:2<=ord x (ext (KT q)))
  (uo:0<=ord x (ext (ud5 s q r)))
  (ro:0<=3+2*ord x (ext R)):
  2<=ord x (ext (udG p q r))-4*udQ D x:=by
 have cc:udQ D x=0:=by
  unfold udQ
  apply if_neg
  intro h
  obtain ⟨j,hj,hx⟩:=Finset.mem_map.mp h
  have ix:x=jK (BinaryIRSProfile.domain j):=hx.symm
  have three:D.k j=3:=(Finset.mem_filter.mp hj).2
  have ADK:=(ujA.u2c j three (ADn j)).2.2.2
  rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective,ADK] at a
  exact OB a
 have kn:=(_root_.map_ne_zero ext).mpr (ukF s p q r p2 q2 r2)
 have un:=(_root_.map_ne_zero ext).mpr (ukT s p0 q r q2 r2)
 have zn:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr ue4.2.1))
 have an:=(_root_.map_ne_zero ext).mpr (nz _ D.ucc)
 have rn:=(_root_.map_ne_zero ext).mpr Rn
 have qn':=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have eq:=congrArg ext (utn s p q r p2 q2 r2 R T norm)
 simp only[map_add,map_mul,map_pow] at eq
 have h:=(u44 x kn
  (mul_ne_zero (mul_ne_zero zn (pow_ne_zero 2 an)) (pow_ne_zero 4 rn))
  (mul_ne_zero qn' un) eq.symm).2.2
 rw[Tp x qn' un,Tp x (mul_ne_zero zn (pow_ne_zero 2 an)) (pow_ne_zero 4 rn),
  Tp x zn (pow_ne_zero 2 an),Vj x an,Vj x rn,uiZ] at h
 omega
theorem SSD {D:Mt} {s:Ra D}
  {p q:K[X]} {R T:E} (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0) (Tn:T≠0) (Φn:A.Akq B≠0)
  (norm:(D.f1.map KT).eval (iV s)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  (width:D.Mg+1-5*wY+2*(D.n0+D.n1)<531403)
  (Kw:∀ i,D.k i<=3)
  (ADn:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L):
  let k:=ord x (ext (udG p q r))
  let u:=ord x (ext (ud5 s q r))
  let Qw:=max 0 (-ord x (ext (A.Akq B)))
  let i:=oM D x
  let c:=udQ D x
  (A.P≠0 -> -2*u+2*Qw<=4*k+ord x (ext A.P)+ord x (ext B.next)+14*i-16*c)/\
  (let a:=ord x (ext (KT (D.gj 2)));
   -u+2*Qw+ord x (ext A.Ow.next)-2*ord x (ext B.next)<=3*k+10*i-12*c+a-a%2)/\
  (A.P=0 ->
   let a:=ord x (ext (KT (D.gj 2)))
   let b:=uem D x;
   -3*u+18*Qw+max (4*b) (b+3*(a%2))<=18*k+4*a+6*ord x (ext B.next)+60*i-72*c):=by
 obtain ⟨e,m,A2Q,data,_,KX,node,Ov⟩:=SSA A B p0 bn qn r p2 q2 r2
  Rn Tn Φn norm width Kw ADn x
 have Cmi:=(_root_.map_ne_zero ext).mpr (A.EYc r p0 p2 q2 r2 norm)
 have ueq:=congrArg ext (A.Dzf r p2 q2 r2 norm)
 rw[map_mul,map_pow] at ueq
 have A6w:=congrArg (ord x) ueq
 rw[Tp x ((_root_.map_ne_zero ext).mpr A.Ow.next_ne) (pow_ne_zero 2 Cmi),Vj x Cmi] at A6w
 refine ⟨?_,?_,?_⟩
 .intro Pn
  have AFX:=A.B07 B
  have Wn:ext (KT (A.AFX B))≠0:=by
   intro z
   have aux:=congrArg ext AFX
   simp only[map_mul,map_pow,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero] at aux
   exact (_root_.map_ne_zero ext).mpr Pn aux
  have order:ord x (ext A.P)=ord x (ext B.next)+2*ord x (ext (KT (A.AFX B))):=by
   have h:=congrArg ext AFX
   simp only[map_mul,map_pow] at h
   rw[h,Tp x ((_root_.map_ne_zero ext).mpr B.next_ne) (pow_ne_zero _ Wn),Vj x Wn]
   rfl
  have pos:0<=ord x (ext (KT (A.AFX B))):=by rw[ucj];positivity
  have h:=data.STe _ _ pos order (KX Pn)
  try dsimp only
  linarith only[h]
 .have fact:=data.Zd
  have src:=data.ABq
  have h:=data.Mri (OD fact src A6w)
  try dsimp only
  linarith only[fact,h]
 .intro Bfg
  obtain ⟨u,un,_,_,Gprop,Yprop,phiProp⟩:=A.u1t B Bfg
  have uN:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr un))
  have u0:ord x (ext (KT (C u)))=0:=uiZ x u
  have Gn:ext (KT A.G)≠0:=(_root_.map_ne_zero ext).mpr (nz _
   (fun z=>qn ((IsFractionRing.injective K[X] E) (by
    have h:KT q=A.Ow.next*(KT A.G)^2:=A.Ow.tX
    rw[h,z,map_zero,zero_pow (by decide:(2:ℕ)≠0),mul_zero]))))
  have Yn:ext (KT A.Y)≠0:=(_root_.map_ne_zero ext).mpr (nz _ (uic A.Ow.coprime).ne_zero)
  have gEq:ord x (ext (KT A.G))=ord x (ext (KT (A.WT B))):=by
   rw[Gprop,map_mul,map_mul,Tp x uN Gn,u0,zero_add]
  have yEq:ord x (ext (KT A.Y))=ord x (ext (KT (ACN (C A.eta) B.num B.den))):=by
   rw[Yprop,map_mul,map_mul,map_pow,map_pow,Tp x (pow_ne_zero _ uN) Yn,Vj x uN,u0,mul_zero,zero_add]
  have Dou:ord x (ext (A.Akq B))=ord x (ext A.phi):=by
   rw[phiProp,map_mul,Tp x uN Cmi,u0,zero_add]
  have rel: -ord x (ext (ud5 s q r))<=
    2*max 0 (-ord x (ext (A.Akq B)))-ord x (ext A.Ow.next):=by clear * - A6w Dou; omega
  have g0:0<=ord x (ext (KT A.G)):=by rw[ucj];positivity
  have h:=data.SfI (uem D x) (u0v D x) g0 gEq yEq node rel Ov
   (by
    intro i0 m0 a3 h1 z1
    have f:=data.factor
    have so:=data.source
    have wr:=data.tX
    have OJ:=data.AEc
    apply IEC s p0 p q r qn p2 q2 r2 R T Rn norm ADn x a3<;>(clear * - f so wr OJ i0 m0 a3 h1 z1 yEq gEq g0 A6w Dou; omega))
  try dsimp only
  linarith only[h]
