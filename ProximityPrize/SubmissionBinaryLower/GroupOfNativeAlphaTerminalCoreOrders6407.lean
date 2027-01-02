import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNormalized6432
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial lY ubl Hv
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
set_option maxHeartbeats 750000
set_option maxRecDepth 4200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
private noncomputable def dvY:I ↪ L:=
 ⟨fun i=>jK (BinaryIRSProfile.domain i),(jK).injective.comp BinaryIRSProfile.domain.injective⟩
noncomputable def uwH (a:I->Prop):Finset L:=
 (Finset.univ.filter a).map dvY
noncomputable def u5m (a:I->Prop)(x:L):ℤ:=
 if x∈uwH a then 1 else 0
lemma bgJ(a:I->Prop)(i:I)(x:L)
  (ix:x=jK (BinaryIRSProfile.domain i)):
  u5m a x=(if a i then 1 else 0):=by
 have e:x∈uwH a↔a i:=by
  unfold uwH
  rw[Finset.mem_map]
  constructor
  ·rintro⟨j,hj,hx⟩
   have e:dvY j=dvY i:=hx.trans ix
   have b:=dvY.injective e
   subst j
   exact(Finset.mem_filter.mp hj).2
  ·intro h
   exact⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,ix.symm⟩
 simp only[u5m,e]
lemma fyz(b:I->Prop)(x:L)
  (a: ¬∃ i:I,x=jK (BinaryIRSProfile.domain i)):
  u5m b x=0:=by
 unfold u5m
 apply if_neg
 intro h
 obtain⟨i,_,e⟩:=Finset.mem_map.mp h
 exact a ⟨i,e.symm⟩
lemma hTn(b:I->Prop)(s:Finset L)(h:uwH b⊆s):
  (∑ x∈s,u5m b x)=((Finset.univ.filter b).card:ℤ):=by
 unfold u5m
 rw[<-Finset.sum_filter]
 have c:s.filter (·∈uwH b)=uwH b:=by
  ext x
  simp only[Finset.mem_filter]
  exact⟨fun a=>a.2,fun a=>⟨h a,a⟩⟩
 rw[c,Finset.sum_const,nsmul_eq_mul,mul_one,uwH,Finset.card_map]
def bE6(D:kA)(i:I):Prop:=
 D.k i=2/\(D.gj 2).eval (BinaryIRSProfile.domain i)=0
end
section
open Polynomial ubl lY Fl Hv
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 625000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
private lemma nz(x:K[X])(h:x≠0):ji x≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
lemma fwr{F:Type*} [Field F]
  (x:F){a b c:FractionRing F[X]}(g:a≠0)(h:b≠0)(j:c≠0)(e:a+b=c):
  min (ord x a) (ord x b)<=ord x c /\
  min (ord x a) (ord x c)<=ord x b /\
  min (ord x b) (ord x c)<=ord x a:=by
 have d:c+-a=b:=by rw[<-e,add_comm a b,add_assoc,add_neg_cancel,add_zero]
 have f:c+-b=a:=by rw[<-e,add_assoc,add_neg_cancel,add_zero]
 have a:=ulG x g h (e.symm ▸ j)
 have b:=ulG x j (neg_ne_zero.mpr g) (d.symm ▸ h)
 have c:=ulG x j (neg_ne_zero.mpr h) (f.symm ▸ g)
 rw[e] at a
 rw[d,cdO x g,min_comm] at b
 rw[f,cdO x h,min_comm] at c
 exact⟨a,b,c⟩
namespace CQ
variable {D:kA}{s:pX D}{p q:K[X]}{R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}{r:K[X]}
noncomputable def terminalPolar (A:CQ s p q R T):E:=
 (ji (C A.gamma))^2*ji (D.gj 2)*R^2
lemma OR.aMX(data:OR A B r):A.apl B≠0:=
 div_ne_zero data.root_ne (pow_ne_zero 2 data.abU)
lemma OR.bYG(data:OR A B r):A.bcW B≠0:=
 div_ne_zero (nz _ data.secondG_ne) (pow_ne_zero 3 data.abU)
lemma OR.aOH(data:OR A B r):A.arz B≠0:=
 mul_ne_zero (nz _ (C_ne_zero.mpr A.gamma_ne)) (nz _ data.a2g)
lemma OR.am0(data:OR A B r):R≠0:=
 data.R_eq.symm ▸ mul_ne_zero (nz _ data.secondG_ne) data.direction_ne
lemma OR.ii1(data:OR A B r):A.phi≠0:=
 data.amv.symm ▸ mul_ne_zero data.aOH data.direction_ne
lemma OR.dzY(data:OR A B r):A.terminalPolar≠0:=
 mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (nz _ (C_ne_zero.mpr A.gamma_ne))) (nz _ D.GV))
  (pow_ne_zero 2 data.am0)
lemma OR.ics(data:OR A B r):
  A.adO+A.terminalPolar=A.lU.next*ji A.G*A.phi:=by
 unfold adO terminalPolar
 rw[add_assoc,CharTwo.add_self_eq_zero,add_zero]
lemma OR.iAc(data:OR A B r)(qn:q≠0)
  (p0:s.P0≠0)(q2:q^2=(D.gj 2*D.gj 1).derivative)(r2:r^2=(D.gj 1*D.gj 0).derivative)
  (x:L):
  let o:=ord x (ext A.lU.next)
  let g:=ord x (ext (ji A.G))
  let b:=ord x (ext (ji (A.tA B)))
  let xx:=ord x (ext (A.aeo B))
  let wp:=ord x (ext (A.arz B))
  let W:=ord x (ext B.next)
  let κ:=ord x (ext A.adO)
  let j:=ord x (ext A.terminalPolar)
  let w:=ord x (ext (A.adO+A.terminalPolar))
  let f:=ord x (ext A.phi)
  let k:=ord x (ext (PE p q r))
  let v:=ord x (ext (A.apl B))
  let sc:=ord x (ext data.S)
  let l:= -ord x (ext (Uy s q r))
  let a:=ord x (ext (ji (D.gj 2)))
  let θ:=ord x (ext (ji q))
  let P:=ord x (ext (ji B.den))
  let M:=ord x (ext (ji A.lU.den))
  xx=W+wp/\v=κ-2*xx/\k=2*κ/\sc=k+ord x (ext R)-b/\j=a+2*ord x (ext R) /\
  f=w-o-g/\f=wp+ord x (ext R)-b/\θ=o+2*g/\l=-(o+2*f) /\
  (min κ j<=w/\min κ w<=j/\min j w<=κ) /\
  (min (g+P) (b+M)<=wp/\min (g+P) wp<=b+M/\min (b+M) wp<=g+P) /\
  min (M+ord x (ext R)) (g+ord x (ext T))<=f /\
  P+ord x (ext R)=b+ord x (ext T):=by
 have h (u:E)(hn:u≠0):ext u≠0:=(_root_.map_ne_zero ext).mpr hn
 have c:=h _ A.lU.next_ne
 have i:=h _ B.next_ne
 have Q:=h _ data.root_ne
 have d:=h _ data.abU
 have wc:=h _ data.aOH
 have φ:=h _ data.ii1
 have v:=h _ data.aMX
 have b:=h _ (nz _ data.secondG_ne)
 have P:=h _ (nz _ B.abU)
 have M:=h _ (nz _ A.lU.abU)
 have a:=h _ (nz _ D.GV)
 have ρ:=h _ data.am0
 have j:=h _ data.dzY
 have k:=h _ data.bis
 have u:=h _ data.direction_ne
 have qv:=h _ (nz _ qn)
 have l:=h _ (ukT s p0 q r q2 r2)
 have ge:ji q=A.lU.next*(ji A.G)^2:=A.lU.wronskian
 have gn:ji A.G≠0:=fun z=>nz _ qn (by rw[ge,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
 have g:=h _ gn
 have gamma:=h _ (nz _ (C_ne_zero.mpr A.gamma_ne))
 have J:=uiZ x A.gamma
 have m:=congrArg (ord x∘ext) data.R_eq
 simp only[Function.comp_apply,map_mul,sC x b u] at m
 have C:=congrArg (ord x∘ext) data.cjo
 simp only[Function.comp_apply,map_mul,sC x P u] at C
 have H:=congrArg (ord x∘ext) data.amv
 simp only[Function.comp_apply,map_mul,sC x wc u] at H
 have U:=data.ics
 have F:=congrArg ext U
 simp only[map_add,map_mul] at F
 have wn:=mul_ne_zero (mul_ne_zero c g) φ
 have we:ext A.adO+ext A.terminalPolar=ext (A.adO+A.terminalPolar):=(map_add _ _ _).symm
 have wb:ext (A.adO+A.terminalPolar)≠0:=(congrArg ext U).symm ▸
  (by simpa only[map_mul] using wn:ext (A.lU.next*ji A.G*A.phi)≠0)
 have wa:=fwr x Q j wb we
 have O:=congrArg (ord x∘ext) U
 simp only[Function.comp_apply,map_mul,sC x (mul_ne_zero c g) φ,sC x c g] at O
 have y:=congrArg (ord x∘ext) ge
 simp only[Function.comp_apply,map_mul,map_pow,sC x c (pow_ne_zero 2 g),tI x g] at y
 have Eq:=congrArg (ord x∘ext) data.E_eq
 simp only[Function.comp_apply,map_mul,map_pow,sC x qv l,sC x c g,
  sC x (mul_ne_zero c g) φ,tI x (mul_ne_zero (mul_ne_zero c g) φ)] at Eq
 have V:=congrArg ext data.aIC
 simp only[map_mul,map_add] at V
 have N:=fwr x (mul_ne_zero g P) (mul_ne_zero b M) wc V.symm
 rw[sC x g P,sC x b M] at N
 have t:A.phi=ji A.lU.den*R+ji A.G*T:=rfl
 have pp:=congrArg ext t
 simp only[map_add,map_mul] at pp
 have tn:=h _ (data.cjo.symm ▸ mul_ne_zero (nz _ B.abU) data.direction_ne)
 have n:=(fwr x (mul_ne_zero M ρ) (mul_ne_zero g tn) φ pp.symm).1
 rw[sC x M ρ,sC x g tn] at n
 dsimp only
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,N,n,?_⟩
 ·unfold aeo
  rw[map_mul,sC x i wc]
 ·unfold apl
  rw[map_div₀,map_pow,Xq x Q (pow_ne_zero 2 d),tI x d]
  rfl
 ·have eq:=congrArg (ord x∘ext) data.det
  simpa only[Function.comp_apply,map_pow,tI x Q,Nat.cast_ofNat] using eq
 ·unfold OR.S
  rw[map_mul,sC x k u]
  linarith only[m]
 ·unfold terminalPolar
  rw[map_mul,map_mul,map_pow,map_pow,sC x (mul_ne_zero (pow_ne_zero 2 gamma) a) (pow_ne_zero 2 ρ),
   sC x (pow_ne_zero 2 gamma) a,tI x gamma,tI x ρ,J,mul_zero,zero_add]
  rfl
 ·linarith only[O]
 ·linarith only[m,H]
 ·exact y
 ·have e:ord x (ext (ji q))+ord x (ext (Uy s q r))=
    2*(ord x (ext A.lU.next)+ord x (ext (ji A.G))+ord x (ext A.phi)):=Eq
  have qr:ord x (ext (ji q))=ord x (ext A.lU.next)+2*ord x (ext (ji A.G)):=by
   simpa only[Nat.cast_ofNat] using y
  linarith only[e,qr]
 ·exact wa
 ·linarith only[m,C]
