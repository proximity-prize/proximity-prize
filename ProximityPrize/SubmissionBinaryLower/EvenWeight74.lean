import ProximityPrize.SubmissionBinaryLower.ContactLog72
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
open ube ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] LY
set_option maxHeartbeats 2300000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:Mt} {s:Ra D} {p q r:K[X]} {R T:E}
variable {A:Ym s p q R T}
variable {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q}
local notation "∂" => Ou
noncomputable def ur9 (A:Ym s p q R T):EL:=
 ∂ (ext (KT A.G)*ext (KT A.Ow.den))
private theorem K2 (x:L) {v:EL} (vn:v≠0) (dv:∂ v=0):ord x v%2=0:=by
 by_contra n
 exact (uq2 x vn (by omega)).1 dv
private theorem K4 (A:Ym s p q R T) (x:L):
 0<ord x (ext (KT A.G)) ->ord x (ext (KT A.Ow.den))=0:=by
  intro ha
  let jK:=algebraMap K L
  have cp:IsCoprime A.G A.Ow.den:=by
   obtain ⟨u,v,h⟩:=A.Ow.coprime
   let iv:=C A.gamma⁻¹
   have unit:iv*C A.gamma=1:=by rw[show iv=C A.gamma⁻¹ from rfl,<-C_mul,inv_mul_cancel₀ A.AoP,map_one]
   refine ⟨u*iv,v-u*iv*A.nu,?_⟩
   unfold Ym.G Brl
   calc
    _=u*(iv*C A.gamma)*A.Ow.num+v*A.Ow.den:=by ring
    _=_:=by rw[unit,mul_one,h]
  rw[ucj] at ha ⊢
  have gm:(A.G.map jK).eval x=0:=by
   by_contra nx
   rw[rootMultiplicity_eq_zero nx,Nat.cast_zero] at ha
   exact lt_irrefl _ ha
  have dm:(A.Ow.den.map jK).eval x≠0:=by
   intro en
   obtain ⟨u,v,h⟩:=cp.map (Polynomial.mapRingHom jK)
   have H:=congrArg (eval x) h
   change (u*A.G.map jK+v*A.Ow.den.map jK).eval x=(1:L[X]).eval x at H
   simp only[eval_add,eval_mul,eval_one,gm,en,mul_zero,add_zero] at H
   exact zero_ne_one H
  rw[rootMultiplicity_eq_zero dm,Nat.cast_zero]
theorem Jse (data:A.AFC B r) (J e:K[X])
 (lB:A.WT B=J^(2^5)) (Zm:B.den=e^(2^5)):
 ∂ (ext (A.BGx B)*ext (KT A.Ow.den))=ext (KT B.den)*ur9 A:=by
 have dg:∂ (ext (KT (A.WT B)))=0:=by
  rw[lB,show (2:ℕ)^5=16*2 by decide,pow_mul,map_pow,map_pow,uhJ]
 have dd:∂ (ext (KT B.den))=0:=by
  rw[Zm,show (2:ℕ)^5=16*2 by decide,pow_mul,map_pow,map_pow,uhJ]
 have eq:ext (A.BGx B)*ext (KT A.Ow.den)=
   ext (KT B.den)*(ext (KT A.G)*ext (KT A.Ow.den))+
    ext (KT (A.WT B))*(ext (KT A.Ow.den))^2:=by
  rw[data.B07,map_add,map_mul,map_mul];ring
 rw[eq,ufR,ugO,dd,zero_mul,zero_add,
  ugO (ext (KT (A.WT B))),dg,uhJ,zero_mul,mul_zero,
  zero_add,add_zero]
 rfl
theorem Sef (data:A.AFC B r) (J e:K[X])
 (lB:A.WT B=J^(2^5)) (Zm:B.den=e^(2^5)) (dr:∂ (rho data)=0):
 ∂ (ext (A6U data))=ext (KT (A.WT B))*
    (ext (KT B.den)*ur9 A)/(ext (A.BGx B))^2:=by
 have dg:∂ (ext (KT (A.WT B)))=0:=by
  rw[lB,show (2:ℕ)^5=16*2 by decide,pow_mul,map_pow,map_pow,uhJ]
 have eq:=congrArg Ou (uwA data)
 rw[ufR,dr,<-map_one (algebraMap L[X] EL),ufU,derivative_one,
    map_zero,zero_add,ufR] at eq
 have val:∂ (ext (A6U data))=∂ (ext (B04 A B)):=
   (eq_neg_of_add_eq_zero_left eq.symm).trans (CharTwo.neg_eq _)
 rw[val,B04,map_div₀,map_mul,uv7 _ _ (AWI data.terminalCross_ne),
    ugO,dg,zero_mul,zero_add,<-Jse data J e lB Zm,ugO]
 ring
theorem M8V (data:A.AFC B r) (qn:q≠0) (J e:K[X])
 (lB:A.WT B=J^(2^5)) (Zm:B.den=e^(2^5)) (dr:∂ (rho data)=0) (x:L)
 {kind:ZR} {m:ℤ} (pr:AIk kind (data.pointNumbers x m)):
 let n:=data.pointNumbers x m
 let a:=n.leading
 let w:=n.Np-n.W4
 let t:=2*n.Xq+n.RE
 let XP:=n.ABa
 let g:=n.Np
 let wt:=ord x (ur9 A)
 (ur9 A=0 ->(a-w-t)%2=0/\ (t-n.AVK)%4=0)/\
 (ur9 A≠0 ->0<=wt/\ wt%2=0/\ a+g-w-n.AVK<=wt+1/\ (0<g->XP-XP%2<=wt)):=by
 intro n a w t XP g wt
 have dd:∂ (ext (KT B.den))=0:=by
  rw[Zm,show (2:ℕ)^5=16*2 by decide,pow_mul,map_pow,map_pow,uhJ]
 have hn:=u39 data
 have dn:=At2 B.ASI
 have cn:=AWI data.terminalCross_ne
 have gn:=At2 data.Ba0
 have dn1:=At2 A.Ow.ASI
 have dz:n.kU%2=0:=K2 x dn dd
 have oa:ord x (ext (A6U data))=n.kU+a+2*g-w-t:=by
  have o:ord x (ext (A6U data))=n.kU+a+2*(g-3*n.Xq)+
    n.Akp-2*n.BmC-n.RE:=(u2r data x).1
  have vv:n.BmC=n.tE-2*n.Xq:=pr.CNO
  have ss:n.Akp=n.oA+n.W4-g:=pr.BTx
  have de:n.oA=2*n.tE:=pr.det_eq
  dsimp only[t,w]
  change n.Akp=n.oA+n.W4-n.Np at ss
  dsimp only[g] at*
  clear * - o vv ss de
  omega
 have prod:=Jse data J e lB Zm
 have rel:=Sef data J e lB Zm dr
 have tf:t=n.AVK+2*XP:=by
  have sf:n.AVK=2*n.Aiw+n.RE:=pr.Zd
  have de:n.Xq=n.Aiw+XP:=pr.AmH
  unfold t;omega
 have fd:0<=n.AOs:=pr.AmB
 constructor
 .intro z
  rw[z,mul_zero] at prod
  rw[z,mul_zero,mul_zero,zero_div] at rel
  have ADK:=K2 x hn rel
  have c:=K2 x (mul_ne_zero cn dn1) prod
  rw[Tp x cn dn1] at c
  change (XP+n.AOs)%2=0 at c
  have di:n.AOs%2=0:=by
   have ge:KT q=A.Ow.next*(KT A.G)^2:=A.Ow.tX
   have K3:KT A.G≠0:=fun nz=>AXR qn (by rw[ge,nz,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
   have f:=K2 x (mul_ne_zero (AWI K3) dn1) z
   rw[Tp x (AWI K3) dn1] at f
   change (n.Ajb+n.AOs)%2=0 at f
   have fc:0<n.Ajb→n.AOs=0:=K4 A x
   have nn:0<=n.Ajb:=pr.BmB
   clear * - fc nn f
   omega
  clear * - di c dz ADK oa tf
  omega
 intro nz
 have even:wt%2=0:=K2 x nz (uhJ _)
 have nn:0<=wt:=by
  unfold wt ur9
  rw[<-map_mul,<-map_mul,uh8,ufU,ucj]
  exact Int.natCast_nonneg _
 refine ⟨nn,even,?_,?_⟩
 .have nd:∂ (ext (A6U data))≠0:=by
   rw[rel];exact div_ne_zero (mul_ne_zero gn (mul_ne_zero dn nz)) (pow_ne_zero 2 cn)
  have h:=ugV x hn nd
  rw[rel,AOi x (mul_ne_zero gn (mul_ne_zero dn nz)) (pow_ne_zero 2 cn),
    Tp x gn (mul_ne_zero dn nz),Tp x dn nz,Vj x cn,oa] at h
  change n.kU+a+2*g-w-t-(n.kU+a+2*g-w-t)%2<=
    g+(n.kU+wt)-(↑(2:ℕ):ℤ)*XP at h
  clear * - tf h
  omega
 intro pos
 have nd:∂ (ext (A.BGx B)*ext (KT A.Ow.den))≠0:=by
  rw[prod];exact mul_ne_zero dn nz
 have h:=ugV x (mul_ne_zero cn dn1) nd
 rw[prod,Tp x cn dn1,Tp x dn nz] at h
 change XP+n.AOs-(XP+n.AOs)%2<=n.kU+wt at h
 have WU:g=0\/n.kU=0:=pr.A3N
 clear * - pos WU h fd even
 omega
theorem M8W (data:A.AFC B r) (input:AaX A r) (J e:K[X])
 (lB:A.WT B=J^(2^5)) (Zm:B.den=e^(2^5))
 (ON:Finset L) (cover:AAa (ur9 A)⊆ON) (nz:ur9 A≠0):
 2*(∑x∈ON,ord x (ur9 A))<=
   Mb A.P-Mb B.next+2*(A.Ow.den.natDegree:ℤ)-2*B.den.natDegree-2:=by
 rw[yA _ _ cover]
 have prod:=Jse data J e lB Zm
 have cn:=data.terminalCross_ne
 have dn:=AXR A.Ow.ASI
 have en:=AXR B.ASI
 have K5:∂ (ext (A.BGx B)*ext (KT A.Ow.den))≠0:=by
  rw[prod]
  exact mul_ne_zero (AWI en) nz
 have b:=ujh _ K5
 rw[prod,uc8 (AWI en) nz,uec _ _ en,
   uc8 (AWI cn) (AWI dn),uec _ _ cn,
   uec _ _ dn,AAJ,AAJ] at b
 have d:=(utx data input.bn input.qn input.q2 input.width).2.2.2.2
 rw[uec _ _ data.ASI,Ym.AZE,uc8 B.next_ne cn] at d
 omega
end
structure Bxs (i b v k r e w a c j G f:ℤ):Prop where
 base:0<=i/\0<=b/\b<=i/\0<=v/\v+i<=1/\ -i<=k/\0<=r/\0<=e/\e<=1/\0<=a/\2*w-r-6*i<=4*k/\4*v-3*i+b<=2*k-w
 three:v=0 \/(v=1/\ a=1/\w+4<=2*k/\1<=r)
 AVO:0<=G/\ G%32=0/\ c=G-32*((G/32)%2)/\ (k-r+w)%16=0
 fst: -i<=f/\ f<=r/\ a-i-1<=2*f/\ f%2=e/\ (r-f)%2=0
 BIa:(G=0/\ j=0/\ 2*w-2*i<=a/\ (i=0 \/e=0)/\ w<=r+i/\ (e=0 \/w<r)/\ (0<=w \/ -w<=k)/\
   (v=0 \/(e=0/\ 2<=r/\ w<=0/\ (0<=w \/1-w<=k)))) \/
   (32<=G/\ j=e/\ i+v<=e/\ (w<=r+i \/(r+i<w/\ w=2*G+a-r/\ w<=2*r+i-4*v/\ 5*w<=4*G+4*r-2*e+5*i+2)))
end ProximityPrize.SubmissionBinaryLower.T60
