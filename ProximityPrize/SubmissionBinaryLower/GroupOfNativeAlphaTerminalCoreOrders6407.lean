import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNormalized6432
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial ubY ubl ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
set_option maxHeartbeats 750000
set_option maxRecDepth 4200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
private noncomputable def K2:I ↪ L:=
 ⟨fun i=>jK (BinaryIRSProfile.domain i),(jK).injective.comp BinaryIRSProfile.domain.injective⟩
noncomputable def uwH (Ya:I->Prop):Finset L:=
 (Finset.univ.filter Ya).map K2
noncomputable def u5m (Ya:I->Prop) (x:L):ℤ:=
 if x∈uwH Ya then 1 else 0
theorem DKP (Ya:I->Prop) (i:I) (x:L)
  (ix:x=jK (BinaryIRSProfile.domain i)):
  u5m Ya x=(if Ya i then 1 else 0):=by
 have e:x∈uwH Ya↔Ya i:=by
  unfold uwH
  rw[Finset.mem_map]
  constructor
  .rintro ⟨j,hj,hx⟩
   have e:K2 j=K2 i:=hx.trans ix
   have eq:=K2.injective e
   subst j
   exact (Finset.mem_filter.mp hj).2
  .intro h
   exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,ix.symm⟩
 simp only[u5m,e]
theorem Jt9 (Ya:I->Prop) (x:L)
  (AOM:¬∃ i:I,x=jK (BinaryIRSProfile.domain i)):
  u5m Ya x=0:=by
 unfold u5m
 apply if_neg
 intro h
 obtain ⟨i,_,e⟩:=Finset.mem_map.mp h
 exact AOM ⟨i,e.symm⟩
theorem M56 (Ya:I->Prop) (s:Finset L) (h:uwH Ya⊆s):
  (∑ x∈s,u5m Ya x)=((Finset.univ.filter Ya).card:ℤ):=by
 unfold u5m
 rw[<-Finset.sum_filter]
 have eq:s.filter (·∈uwH Ya)=uwH Ya:=by
  ext x
  simp only[Finset.mem_filter]
  exact ⟨fun a=>a.2,fun a=>⟨h a,a⟩⟩
 rw[eq,Finset.sum_const,nsmul_eq_mul,mul_one,uwH,Finset.card_map]
def EGB (D:Mt) (i:I):Prop:=
 D.k i=2/\(D.gj 2).eval (BinaryIRSProfile.domain i)=0
end
section
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 625000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
private theorem nz (x:K[X]) (h:x≠0):KT x≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
theorem JsD {F:Type*} [Field F]
  (x:F) {a b c:FractionRing F[X]} (an:a≠0) (bn:b≠0) (cn:c≠0) (e:a+b=c):
  min (ord x a) (ord x b)<=ord x c/\
  min (ord x a) (ord x c)<=ord x b/\
  min (ord x b) (ord x c)<=ord x a:=by
 have AdM:c+-a=b:=by rw[<-e,add_comm a b,add_assoc,add_neg_cancel,add_zero]
 have Af5:c+-b=a:=by rw[<-e,add_assoc,add_neg_cancel,add_zero]
 have a:=ulG x an bn (e.symm ▸ cn)
 have b:=ulG x cn (neg_ne_zero.mpr an) (AdM.symm ▸ bn)
 have c:=ulG x cn (neg_ne_zero.mpr bn) (Af5.symm ▸ an)
 rw[e] at a
 rw[AdM,FG0 x an,min_comm] at b
 rw[Af5,FG0 x bn,min_comm] at c
 exact ⟨a,b,c⟩
namespace Ym
variable {D:Mt} {s:Ra D} {p q:K[X]} {R T:E}
variable {A:Ym s p q R T}
variable {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q} {r:K[X]}
noncomputable def DzI (A:Ym s p q R T):E:=
 (KT (C A.gamma))^2*KT (D.gj 2)*R^2
theorem AFC.terminalV_ne (data:AFC A B r):A.BAv B≠0:=
 div_ne_zero data.C6Z (pow_ne_zero 2 data.ASI)
theorem AFC.terminalZ_ne (data:AFC A B r):A.DED B≠0:=
 div_ne_zero (nz _ data.Ba0) (pow_ne_zero 3 data.ASI)
theorem AFC.terminalCross_ne (data:AFC A B r):A.BGx B≠0:=
 mul_ne_zero (nz _ (C_ne_zero.mpr A.AoP)) (nz _ data.Cpz)
theorem AFC.A3X (data:AFC A B r):R≠0:=
 data.EKO.symm ▸ mul_ne_zero (nz _ data.Ba0) data.BDp
theorem AFC.terminalPhi_ne (data:AFC A B r):A.phi≠0:=
 data.BJv.symm ▸ mul_ne_zero data.terminalCross_ne data.BDp
theorem AFC.HUs (data:AFC A B r):A.DzI≠0:=
 mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (nz _ (C_ne_zero.mpr A.AoP))) (nz _ D.ucc))
  (pow_ne_zero 2 data.A3X)
theorem AFC.terminalPolar_sum (data:AFC A B r):
  A.AY2+A.DzI=A.Ow.next*KT A.G*A.phi:=by
 unfold AY2 DzI
 rw[add_assoc,CharTwo.add_self_eq_zero,add_zero]
theorem AFC.order_rows (data:AFC A B r) (qn:q≠0)
  (p0:s.P0≠0) (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (x:L):
  let o:=ord x (ext A.Ow.next)
  let g:=ord x (ext (KT A.G))
  let KI:=ord x (ext (KT (A.WT B)))
  let xx:=ord x (ext (A.AZE B))
  let wp:=ord x (ext (A.BGx B))
  let Af5:=ord x (ext B.next)
  let κ:=ord x (ext A.AY2)
  let j:=ord x (ext A.DzI)
  let w:=ord x (ext (A.AY2+A.DzI))
  let f:=ord x (ext A.phi)
  let k:=ord x (ext (udG p q r))
  let v:=ord x (ext (A.BAv B))
  let sc:=ord x (ext data.S)
  let l:= -ord x (ext (ud5 s q r))
  let a:=ord x (ext (KT (D.gj 2)))
  let θ:=ord x (ext (KT q))
  let zd:=ord x (ext (KT B.den))
  let yd:=ord x (ext (KT A.Ow.den))
  xx=Af5+wp/\v=κ-2*xx/\k=2*κ/\sc=k+ord x (ext R)-KI/\j=a+2*ord x (ext R)/\
  f=w-o-g/\f=wp+ord x (ext R)-KI/\θ=o+2*g/\l=-(o+2*f)/\
  (min κ j<=w/\min κ w<=j/\min j w<=κ)/\
  (min (g+zd) (KI+yd)<=wp/\min (g+zd) wp<=KI+yd/\min (KI+yd) wp<=g+zd)/\
  min (yd+ord x (ext R)) (g+ord x (ext T))<=f/\
  zd+ord x (ext R)=KI+ord x (ext T):=by
 have en (u:E) (hn:u≠0):ext u≠0:=(_root_.map_ne_zero ext).mpr hn
 have f₁:=en _ A.Ow.next_ne
 have f₂:=en _ B.next_ne
 have kap:=en _ data.C6Z
 have d:=en _ data.ASI
 have wc:=en _ data.terminalCross_ne
 have φ:=en _ data.terminalPhi_ne
 have v:=en _ data.terminalV_ne
 have KI:=en _ (nz _ data.Ba0)
 have zd:=en _ (nz _ B.ASI)
 have yd:=en _ (nz _ A.Ow.ASI)
 have a:=en _ (nz _ D.ucc)
 have ρ:=en _ data.A3X
 have j:=en _ data.HUs
 have k:=en _ data.CHH
 have u:=en _ data.BDp
 have qv:=en _ (nz _ qn)
 have l:=en _ (ukT s p0 q r q2 r2)
 have ge:KT q=A.Ow.next*(KT A.G)^2:=A.Ow.tX
 have gn:KT A.G≠0:=fun z=>nz _ qn (by rw[ge,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
 have g:=en _ gn
 have gamma:=en _ (nz _ (C_ne_zero.mpr A.AoP))
 have IlH:=uiZ x A.gamma
 have K3:=congrArg (ord x ∘ ext) data.EKO
 simp only[Function.comp_apply,map_mul,Tp x KI u] at K3
 have K5:=congrArg (ord x ∘ ext) data.FMy
 simp only[Function.comp_apply,map_mul,Tp x zd u] at K5
 have K6:=congrArg (ord x ∘ ext) data.BJv
 simp only[Function.comp_apply,map_mul,Tp x wc u] at K6
 have wEq:=data.terminalPolar_sum
 have Kj:=congrArg ext wEq
 simp only[map_add,map_mul] at Kj
 have wn:=mul_ne_zero (mul_ne_zero f₁ g) φ
 have we:ext A.AY2+ext A.DzI=ext (A.AY2+A.DzI):=(map_add _ _ _).symm
 have wn':ext (A.AY2+A.DzI)≠0:=(congrArg ext wEq).symm ▸
  (by simpa only [map_mul] using wn:ext (A.Ow.next*KT A.G*A.phi)≠0)
 have tri:=JsD x kap j wn' we
 have IFU:=congrArg (ord x ∘ ext) wEq
 simp only[Function.comp_apply,map_mul,Tp x (mul_ne_zero f₁ g) φ,Tp x f₁ g] at IFU
 have CE7:=congrArg (ord x ∘ ext) ge
 simp only[Function.comp_apply,map_mul,map_pow,Tp x f₁ (pow_ne_zero 2 g),Vj x g] at CE7
 have Eq:=congrArg (ord x ∘ ext) data.Lq6
 simp only[Function.comp_apply,map_mul,map_pow,Tp x qv l,Tp x f₁ g,
  Tp x (mul_ne_zero f₁ g) φ,Vj x (mul_ne_zero (mul_ne_zero f₁ g) φ)] at Eq
 have K8:=congrArg ext data.B07
 simp only[map_mul,map_add] at K8
 have K7:=JsD x (mul_ne_zero g zd) (mul_ne_zero KI yd) wc K8.symm
 rw[Tp x g zd,Tp x KI yd] at K7
 have K9:A.phi=KT A.Ow.den*R+KT A.G*T:=rfl
 have pp:=congrArg ext K9
 simp only[map_add,map_mul] at pp
 have tn:=en _ (data.FMy.symm ▸ mul_ne_zero (nz _ B.ASI) data.BDp)
 have K4:=(JsD x (mul_ne_zero yd ρ) (mul_ne_zero g tn) φ pp.symm).1
 rw[Tp x yd ρ,Tp x g tn] at K4
 dsimp only
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,K7,K4,?_⟩
 .unfold AZE
  rw[map_mul,Tp x f₂ wc]
 .unfold BAv
  rw[map_div₀,map_pow,AOi x kap (pow_ne_zero 2 d),Vj x d]
  rfl
 .have eq:=congrArg (ord x ∘ ext) data.det
  simpa only [Function.comp_apply,map_pow,Vj x kap,Nat.cast_ofNat] using eq
 .unfold AFC.S
  rw[map_mul,Tp x k u]
  linarith only[K3]
 .unfold DzI
  rw[map_mul,map_mul,map_pow,map_pow,Tp x (mul_ne_zero (pow_ne_zero 2 gamma) a) (pow_ne_zero 2 ρ),
   Tp x (pow_ne_zero 2 gamma) a,Vj x gamma,Vj x ρ,IlH,mul_zero,zero_add]
  rfl
 .linarith only[IFU]
 .linarith only[K3,K6]
 .exact CE7
 .have e:ord x (ext (KT q))+ord x (ext (ud5 s q r))=
    2*(ord x (ext A.Ow.next)+ord x (ext (KT A.G))+ord x (ext A.phi)):=Eq
  have qr:ord x (ext (KT q))=ord x (ext A.Ow.next)+2*ord x (ext (KT A.G)):=by
   simpa only [Nat.cast_ofNat] using CE7
  linarith only[e,qr]
 .exact tri
 .linarith only[K3,K5]
