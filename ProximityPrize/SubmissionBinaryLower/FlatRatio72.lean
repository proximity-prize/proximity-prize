import ProximityPrize.SubmissionBinaryLower.FlatCuts72
import ProximityPrize.SubmissionBinaryLower.ContactLog72
local notation "OB" a:arg => (by clear * - a;omega)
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
noncomputable def uuL (A:Ym s p q R T)
 (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q):EL:=
 ext (KT A.Ow.den/A.BGx B)
private theorem K2 (data:A.AFC B r) (x:L)
 {kind:ZR} {m:ℤ} (pr:AIk kind (data.pointNumbers x m)):
 let n:=data.pointNumbers x m
 0<n.ABa ->n.ABa<n.Np ->n.AOs=0:=by
  intro n xp xl
  have ha:0<n.Ajb:=by
   have hu:=pr.DO0
   have hz:=pr.A3N
   have hd:=pr.AmB
   dsimp only[n] at*
   clear * - hu hz hd xp xl
   omega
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
  change 0<ord x (ext (KT A.G)) at ha
  change ord x (ext (KT A.Ow.den))=0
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
private theorem K3 (x:L) {b a h:EL} (bn:b≠0) (an:a≠0) (hn:h≠0) (hs:h=a+b):
  ((ord x h=ord x a/\ ord x h<=ord x b) \/(ord x b=ord x h/\ ord x h<=ord x a) \/
    (ord x b=ord x a/\ ord x a<=ord x h)):=by
 subst h
 rcases lt_trichotomy (ord x a) (ord x b) with l|eq|r
 . left;rw[(uiJ x an bn l).2];exact ⟨rfl,l.le⟩
 . right;right;exact ⟨eq.symm,by simpa only [eq,min_self] using ulG x an bn hn⟩
 . right;left;rw[add_comm,(uiJ x bn an r).2];exact ⟨rfl,r.le⟩
theorem MxZ (data:A.AFC B r) (x:L) (J e:K[X])
 (lB:A.WT B=J^(2^5)) (Zm:B.den=e^(2^5))
 {f:EL} (df:∂ f≠0) (hf:rho data=f^((2:ℕ)^0))
 {kind:ZR} {m:ℤ} (pr:AIk kind (data.pointNumbers x m))
 (dz:∂ (ext (KT (D.gj 1)/KT LY)*ext data.direction)=0):
 let n:=data.pointNumbers x m
 let i:=kind.lowAllowance
 let g:=n.Np
 let z:=n.kU
 let a:=n.leading
 let t:=2*n.Xq+n.RE
 let w:=g-n.W4
 let u:=ord x f
 let l:=ord x (∂ f/f)
 (∂ (uuL A B)=0 ->z+a+2*g-w-t-n.RE-1<=l+u)/\
 (∂ (uuL A B)≠0 ->ush i t n.RE w g a z u l (ord x (∂ (uuL A B)))):=by
 intro n i g z a t w u l
 let h:=ext (A6U data)
 let b:=uuL A B
 let G:=ext (KT (A.WT B))
 let d:=(ext (A.BGx B))^4/((ext (KT (C A.gamma)))^4*ext (A.AHp B)*ext (KT A.Y))
 have ng:=At2 (C_ne_zero.mpr A.AoP)
 have ny:ext (KT A.Y)≠0:=At2 (uic A.Ow.coprime).ne_zero
 have nt:=AWI (A.ulL B)
 have nc:=AWI data.terminalCross_ne
 have nd:d≠0:=div_ne_zero (pow_ne_zero _ nc) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ng) nt) ny)
 have dc:ord x d=4*n.ABa-n.RE-n.AUI:=by
  have zg:ord x (ext (KT (C A.gamma)))=0:=by
   rw[ucj]
   simp [A.AoP]
  dsimp only[d]
  rw[AOi x (pow_ne_zero _ nc) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ng) nt) ny),Vj x nc,
     Tp x (mul_ne_zero (pow_ne_zero _ ng) nt) ny,Tp x (pow_ne_zero _ ng) nt,Vj x ng,zg]
  change (↑(4:ℕ):ℤ)*n.ABa-((↑(4:ℕ):ℤ)*0+n.RE+n.AUI)=_
  norm_num;ring
 have hn:h≠0:=u39 data
 have log:∂ h/h=d:=by
   have eq:∂ h/h+d=0:=by rw[show ∂ h/h+d=_ from IEs data e Zm,dz,zero_div]
   exact (eq_neg_of_add_eq_zero_left eq).trans (CharTwo.neg_eq _)
 have dh:∂ h≠0:=by intro h0;rw[h0,zero_div] at log;exact nd log.symm
 have ds:ord x (∂ h)=z+a+2*g-w-t+4*n.ABa-n.RE-n.AUI:=by
   have oa:ord x h=z+a+2*(g-3*n.Xq)+n.Akp-2*n.BmC-n.RE:=
     (u2r data x).1
   have oh:=congrArg (ord x) log
   rw[AOi x dh hn,dc,oa] at oh
   have vv:n.BmC=n.tE-2*n.Xq:=pr.CNO
   have ss:n.Akp=n.oA+n.W4-n.Np:=pr.BTx
   have det:n.oA=2*n.tE:=pr.det_eq
   dsimp only[w,t,g] at*
   clear * - oh vv ss det
   omega
 have og:∂ G=0:=by
   dsimp only[G]
   rw[lB,show (2:ℕ)^5=16*2 by decide,pow_mul,map_pow,map_pow,Z5.uzS]
 have hh:rho data=f:=by simpa using hf
 have ident:f+1=h+G*b:=by
   rw[<-hh,uwA]
   change _=ext (A6U data)+ext (KT (A.WT B))*ext (KT A.Ow.den/A.BGx B)
   rw[<-map_mul,<-mul_div_assoc]
   rfl
 have sum:∂ f=∂ h+G*∂ b:=by
   have p:=congrArg Ou ident
   rw[ufR,<-map_one (algebraMap L[X] EL),ufU,derivative_one,
     map_zero,add_zero,ufR,ugO,og,zero_mul,zero_add] at p
   exact p
 have lu:l+u=ord x (∂ f):=by
   dsimp only[l,u];rw[AOi x df (Z5.nz df),sub_add_cancel]
 have xn:0<=n.ABa:=pr.A1b
 have ys:n.AUI=0\/n.AUI=1:=pr.A1c
 constructor
 . intro bz
   change ∂ b=0 at bz
   rw[bz,mul_zero,add_zero] at sum
   rw[lu,sum,ds]
   clear * - xn ys
   omega
 intro db
 change ∂ b≠0 at db
 have bn:b≠0:=Z5.nz db
 have bo:ord x b=n.AOs-n.ABa:=by
   dsimp only[b,uuL]
   rw[map_div₀,AOi x (At2 A.Ow.ASI) nc];rfl
 have xx:2*n.ABa<=t+i:=by
   have lo: -i<=n.AVK:=pr.uiX
   have de:n.Xq=n.Aiw+n.ABa:=pr.AmH
   have se:n.AVK=2*n.Aiw+n.RE:=pr.Zd
   dsimp only[t];clear * - lo de se;omega
 refine ⟨n.ABa,n.AUI,xn,xx,OB ys,OB ys,?_,?_,?_,?_⟩
 . change ord x (∂ b)%2=0
   have rn:ABB b≠0:=by intro h;apply db;rw[Ou,h,zero_pow (by decide)]
   rw[Ou,Vj x rn,Nat.cast_ofNat]
   omega
 . have lo:=ugV x bn db
   rw[bo] at lo
   have nn:0<=n.AOs:=pr.AmB
   change _<=ord x (∂ b)
   clear * - lo nn;omega
 . intro xp xl odd
   have den:n.AOs=0:=K2 data x pr xp xl
   rw[den] at bo
   have bo':ord x b%2=1:=by clear * - bo odd;omega
   change ord x (∂ b)=_
   rw[(uq2 x bn bo').2,bo,zero_sub]
 . have gn:G≠0:=At2 data.Ba0
   have tri:=K3 x (mul_ne_zero gn db) dh df sum
   have go:ord x G=g:=rfl
   rw[Tp x gn db,go,add_comm g,ds,<-lu] at tri
   exact tri
def Eul (i r e w g a z u D χ mid:ℤ):Prop:=
 ∃ xx y₀:ℤ,a-y₀+4*xx=2*r-mid/\ 0<=xx/\ 2*xx<=r+i/\ 0<=y₀/\ y₀<=1/\
  χ%2=0/\ -xx-1<=χ/\ (0<xx ->xx<g ->xx%2=1 ->χ= -xx-1)/\
  let ds:=z+a+2*g-w-r+4*xx-e-y₀
  ((D+u=ds/\ D+u<=χ+g) \/(χ+g=D+u/\ D+u<=ds) \/(χ+g=ds/\ ds<=D+u))
theorem OuZ (data:A.AFC B r) (x:L) (J e:K[X])
 (lB:A.WT B=J^(2^5)) (Zm:B.den=e^(2^5))
 {f:EL} (df:∂ f≠0) (hf:rho data=f^((2:ℕ)^0))
 {kind:ZR} {m:ℤ} (pr:AIk kind (data.pointNumbers x m))
 (dz:∂ (ext (KT (D.gj 1)/KT LY)*ext data.direction)=0):
 let n:=data.pointNumbers x m
 let i:=kind.lowAllowance
 let g:=n.Np
 let z:=n.kU
 let a:=n.leading
 let t:=2*n.Xq+n.RE
 let w:=g-n.W4
 let u:=ord x f
 let l:=ord x (∂ f/f)
 (∂ (uuL A B)=0 ->z+a+2*g-w-t-n.RE-1<=l+u)/\
 (∂ (uuL A B)≠0 ->Eul i t n.RE w g a z u l (ord x (∂ (uuL A B))) n.middle):=by
 intro n i g z a t w u l
 let h:=ext (A6U data)
 let b:=uuL A B
 let G:=ext (KT (A.WT B))
 let d:=(ext (A.BGx B))^4/((ext (KT (C A.gamma)))^4*ext (A.AHp B)*ext (KT A.Y))
 have ng:=At2 (C_ne_zero.mpr A.AoP)
 have ny:ext (KT A.Y)≠0:=At2 (uic A.Ow.coprime).ne_zero
 have nt:=AWI (A.ulL B)
 have nc:=AWI data.terminalCross_ne
 have nd:d≠0:=div_ne_zero (pow_ne_zero _ nc) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ng) nt) ny)
 have dc:ord x d=4*n.ABa-n.RE-n.AUI:=by
  have zg:ord x (ext (KT (C A.gamma)))=0:=by
   rw[ucj]
   simp [A.AoP]
  dsimp only[d]
  rw[AOi x (pow_ne_zero _ nc) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ng) nt) ny),Vj x nc,
     Tp x (mul_ne_zero (pow_ne_zero _ ng) nt) ny,Tp x (pow_ne_zero _ ng) nt,Vj x ng,zg]
  change (↑(4:ℕ):ℤ)*n.ABa-((↑(4:ℕ):ℤ)*0+n.RE+n.AUI)=_
  norm_num;ring
 have hn:h≠0:=u39 data
 have log:∂ h/h=d:=by
   have eq:∂ h/h+d=0:=by rw[show ∂ h/h+d=_ from IEs data e Zm,dz,zero_div]
   exact (eq_neg_of_add_eq_zero_left eq).trans (CharTwo.neg_eq _)
 have dh:∂ h≠0:=by intro h0;rw[h0,zero_div] at log;exact nd log.symm
 have ds:ord x (∂ h)=z+a+2*g-w-t+4*n.ABa-n.RE-n.AUI:=by
   have oa:ord x h=z+a+2*(g-3*n.Xq)+n.Akp-2*n.BmC-n.RE:=
     (u2r data x).1
   have oh:=congrArg (ord x) log
   rw[AOi x dh hn,dc,oa] at oh
   have vv:n.BmC=n.tE-2*n.Xq:=pr.CNO
   have ss:n.Akp=n.oA+n.W4-n.Np:=pr.BTx
   have det:n.oA=2*n.tE:=pr.det_eq
   dsimp only[w,t,g] at*
   clear * - oh vv ss det
   omega
 have og:∂ G=0:=by
   dsimp only[G]
   rw[lB,show (2:ℕ)^5=16*2 by decide,pow_mul,map_pow,map_pow,Z5.uzS]
 have hh:rho data=f:=by simpa using hf
 have ident:f+1=h+G*b:=by
   rw[<-hh,uwA]
   change _=ext (A6U data)+ext (KT (A.WT B))*ext (KT A.Ow.den/A.BGx B)
   rw[<-map_mul,<-mul_div_assoc]
   rfl
 have sum:∂ f=∂ h+G*∂ b:=by
   have p:=congrArg Ou ident
   rw[ufR,<-map_one (algebraMap L[X] EL),ufU,derivative_one,
     map_zero,add_zero,ufR,ugO,og,zero_mul,zero_add] at p
   exact p
 have lu:l+u=ord x (∂ f):=by
   dsimp only[l,u];rw[AOi x df (Z5.nz df),sub_add_cancel]
 have xn:0<=n.ABa:=pr.A1b
 have ys:n.AUI=0\/n.AUI=1:=pr.A1c
 constructor
 . intro bz
   change ∂ b=0 at bz
   rw[bz,mul_zero,add_zero] at sum
   rw[lu,sum,ds]
   clear * - xn ys
   omega
 intro db
 change ∂ b≠0 at db
 have bn:b≠0:=Z5.nz db
 have bo:ord x b=n.AOs-n.ABa:=by
   dsimp only[b,uuL]
   rw[map_div₀,AOi x (At2 A.Ow.ASI) nc];rfl
 have xx:2*n.ABa<=t+i:=by
   have lo: -i<=n.AVK:=pr.uiX
   have de:n.Xq=n.Aiw+n.ABa:=pr.AmH
   have se:n.AVK=2*n.Aiw+n.RE:=pr.Zd
   dsimp only[t];clear * - lo de se;omega
 refine ⟨n.ABa,n.AUI,?_,xn,xx,OB ys,OB ys,?_,?_,?_,?_⟩
 . have h1:=pr.A0I
   have h2:=pr.Zd
   have h3:=pr.AmH
   dsimp only[n,t,a] at*
   clear * - h1 h2 h3
   omega
 . change ord x (∂ b)%2=0
   have rn:ABB b≠0:=by intro h;apply db;rw[Ou,h,zero_pow (by decide)]
   rw[Ou,Vj x rn,Nat.cast_ofNat]
   omega
 . have lo:=ugV x bn db
   rw[bo] at lo
   have nn:0<=n.AOs:=pr.AmB
   change _<=ord x (∂ b)
   clear * - lo nn;omega
 . intro xp xl odd
   have den:n.AOs=0:=K2 data x pr xp xl
   rw[den] at bo
   have bo':ord x b%2=1:=by clear * - bo odd;omega
   change ord x (∂ b)=_
   rw[(uq2 x bn bo').2,bo,zero_sub]
 . have gn:G≠0:=At2 data.Ba0
   have tri:=K3 x (mul_ne_zero gn db) dh df sum
   have go:ord x G=g:=rfl
   rw[Tp x gn db,go,add_comm g,ds,<-lu] at tri
   exact tri
end
end ProximityPrize.SubmissionBinaryLower.T60
