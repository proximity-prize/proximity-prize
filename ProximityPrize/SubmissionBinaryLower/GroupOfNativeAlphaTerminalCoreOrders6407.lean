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
private noncomputable def geometricNode:I ↪ L:=
 ⟨fun i=> jK (BinaryIRSProfile.domain i),(jK).injective.comp BinaryIRSProfile.domain.injective⟩
noncomputable def uwH (a:I-> Prop):Finset L:=
 (Finset.univ.filter a).map geometricNode
noncomputable def u5m (a:I-> Prop)(x:L):ℤ:=
 if x∈uwH a then 1 else 0
lemma uAPw (a:I-> Prop)(i:I)(x:L)(ix:x=jK (BinaryIRSProfile.domain i)):
  u5m a x=(if a i then 1 else 0):=by
 have e:x∈uwH a↔a i:=by
  unfold uwH;rw[Finset.mem_map];constructor
  .rintro ⟨j,hj,hx⟩
   have e:geometricNode j=geometricNode i:=hx.trans ix;have b:=geometricNode.injective e;subst j;exact (Finset.mem_filter.mp hj).2
  .intro h
   exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,ix.symm⟩
 simp only[u5m,e]
lemma uDh8 (b:I-> Prop)(x:L)(a: ¬∃ i:I,x=jK (BinaryIRSProfile.domain i)):
  u5m b x=0:=by
 unfold u5m;apply if_neg;intro h;obtain ⟨i,_,e⟩:=Finset.mem_map.mp h;exact a ⟨i,e.symm⟩
lemma uBOn (b:I-> Prop)(s:Finset L)(h:uwH b⊆s):
  (∑ x∈s,u5m b x)=((Finset.univ.filter b).card:ℤ):=by
 unfold u5m
 rw[<-Finset.sum_filter]
 have c:s.filter (·∈uwH b)=uwH b:=by
  ext x
  simp only[Finset.mem_filter]
  exact ⟨fun a=> a.2,fun a=> ⟨h a,a⟩⟩
 rw[c,Finset.sum_const,nsmul_eq_mul,mul_one,uwH,Finset.card_map]
def terminalExceptional (D:ubN)(i:I):Prop:=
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
private lemma nz (x:K[X])(h:x≠0):planeMap x≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
lemma uAml {F:Type*} [Field F](x:F) {a b c:FractionRing F[X]}(d:a≠0)(f:b≠0)(g:c≠0)(e:a+b=c):
  min (ord x a) (ord x b)<= ord x c /\
  min (ord x a) (ord x c)<= ord x b /\
  min (ord x b) (ord x c)<= ord x a:=by
 have h:c+-a=b:=by rw[<-e,add_comm a b,add_assoc,add_neg_cancel,add_zero]
 have i:c+-b=a:=by rw[<-e,add_assoc,add_neg_cancel,add_zero]
 have a:=ulG x d f (e.symm ▸ g);have b:=ulG x g (neg_ne_zero.mpr d) (h.symm ▸ f);have c:=ulG x g (neg_ne_zero.mpr f) (i.symm ▸ d);rw[e] at a;rw[h,ord_neg x d,min_comm] at b;rw[i,ord_neg x f,min_comm] at c;exact ⟨a,b,c⟩
namespace NativeAlphaData
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q} {r:K[X]}
noncomputable def terminalPolar (A:NativeAlphaData s p q R T):E:=
 (planeMap (C A.gamma))^2*planeMap (D.gj 2)*R^2
lemma TerminalData.terminalV_ne (data:TerminalData A B r):A.terminalV B≠0:=
 div_ne_zero data.root_ne (pow_ne_zero 2 data.den_ne)
lemma TerminalData.terminalZ_ne (data:TerminalData A B r):A.terminalZ B≠0:=
 div_ne_zero (nz _ data.secondG_ne) (pow_ne_zero 3 data.den_ne)
lemma TerminalData.terminalCross_ne (data:TerminalData A B r):A.terminalCross B≠0:=
 mul_ne_zero (nz _ (C_ne_zero.mpr A.gamma_ne)) (nz _ data.cross_ne)
lemma TerminalData.R_ne (data:TerminalData A B r):R≠0:=
 data.R_eq.symm ▸ mul_ne_zero (nz _ data.secondG_ne) data.direction_ne
lemma TerminalData.terminalPhi_ne (data:TerminalData A B r):A.phi≠0:=
 data.phi_eq.symm ▸ mul_ne_zero data.terminalCross_ne data.direction_ne
lemma TerminalData.polar_ne (data:TerminalData A B r):A.terminalPolar≠0:=
 mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (nz _ (C_ne_zero.mpr A.gamma_ne))) (nz _ D.ucc))
  (pow_ne_zero 2 data.R_ne)
lemma TerminalData.terminalPolar_sum (data:TerminalData A B r):
  A.terminalK+A.terminalPolar=A.layer.next*planeMap A.G*A.phi:=by
 unfold terminalK terminalPolar;rw[add_assoc,CharTwo.add_self_eq_zero,add_zero]
lemma TerminalData.order_rows (data:TerminalData A B r)(qn:q≠0)(p0:s.P0≠0)(q2:q^2=(D.gj 2*D.gj 1).derivative)(r2:r^2=(D.gj 1*D.gj 0).derivative)(x:L):
  let o:=ord x (ext A.layer.next);let g:=ord x (ext (planeMap A.G));let g₁:=ord x (ext (planeMap (A.secondG B)));let xx:=ord x (ext (A.terminalD B));let wp:=ord x (ext (A.terminalCross B));let af:=ord x (ext B.next);let κ:=ord x (ext A.terminalK);let j:=ord x (ext A.terminalPolar);let w:=ord x (ext (A.terminalK+A.terminalPolar));let f:=ord x (ext A.phi);let k:=ord x (ext (udG p q r));let v:=ord x (ext (A.terminalV B));let sc:=ord x (ext data.S);let l:=-ord x (ext (ud5 s q r));let a:=ord x (ext (planeMap (D.gj 2)));let θ:=ord x (ext (planeMap q));let zd:=ord x (ext (planeMap B.den));let yd:=ord x (ext (planeMap A.layer.den))
  xx=af+wp/\v=κ-2*xx/\k=2*κ/\sc=k+ord x (ext R)-g₁/\j=a+2*ord x (ext R) /\
  f=w-o-g/\f=wp+ord x (ext R)-g₁/\θ=o+2*g/\l=-(o+2*f) /\
  (min κ j<= w/\min κ w<= j/\min j w<=κ) /\
  (min (g+zd) (g₁+yd)<= wp/\min (g+zd) wp<= g₁+yd/\min (g₁+yd) wp<= g+zd) /\
  min (yd+ord x (ext R)) (g+ord x (ext T))<= f /\
  zd+ord x (ext R)=g₁+ord x (ext T):=by
 have en (u:E) (hn:u≠0):ext u≠0:=(_root_.map_ne_zero ext).mpr hn;have b:=en _ A.layer.next_ne;have ag:=en _ B.next_ne;have i:=en _ data.root_ne;have d:=en _ data.den_ne;have wc:=en _ data.terminalCross_ne;have φ:=en _ data.terminalPhi_ne;have v:=en _ data.terminalV_ne;have g₁:=en _ (nz _ data.secondG_ne);have zd:=en _ (nz _ B.den_ne);have yd:=en _ (nz _ A.layer.den_ne);have a:=en _ (nz _ D.ucc);have ρ:=en _ data.R_ne;have j:=en _ data.polar_ne;have k:=en _ data.det_ne;have u:=en _ data.direction_ne;have qv:=en _ (nz _ qn);have l:=en _ (ukT s p0 q r q2 r2);have ge:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian;have gn:planeMap A.G≠0:=fun z=> nz _ qn (by rw[ge,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
 have g:=en _ gn;have gamma:=en _ (nz _ (C_ne_zero.mpr A.gamma_ne));have ae:=uiZ x A.gamma;have c:=congrArg (ord x ∘ ext) data.R_eq;simp only[Function.comp_apply,map_mul,ord_mul x g₁ u] at c;have t:=congrArg (ord x ∘ ext) data.T_eq;simp only[Function.comp_apply,map_mul,ord_mul x zd u] at t;have y:=congrArg (ord x ∘ ext) data.phi_eq;simp only[Function.comp_apply,map_mul,ord_mul x wc u] at y;have m:=data.terminalPolar_sum;have ah:=congrArg ext m;simp only[map_add,map_mul] at ah;have wn:=mul_ne_zero (mul_ne_zero b g) φ;have we:ext A.terminalK+ext A.terminalPolar=ext (A.terminalK+A.terminalPolar):=(map_add _ _ _).symm
 have aj:ext (A.terminalK+A.terminalPolar)≠0:=(congrArg ext m).symm ▸
  (by simpa only [map_mul] using wn:ext (A.layer.next*planeMap A.G*A.phi)≠0)
 have ai:=uAml x i j aj we;have ab:=congrArg (ord x ∘ ext) m;simp only[Function.comp_apply,map_mul,ord_mul x (mul_ne_zero b g) φ,ord_mul x b g] at ab;have h:=congrArg (ord x ∘ ext) ge;simp only[Function.comp_apply,map_mul,map_pow,ord_mul x b (pow_ne_zero 2 g),ord_pow x g] at h;have Eq:=congrArg (ord x ∘ ext) data.E_eq
 simp only[Function.comp_apply,map_mul,map_pow,ord_mul x qv l,ord_mul x b g,
  ord_mul x (mul_ne_zero b g) φ,ord_pow x (mul_ne_zero (mul_ne_zero b g) φ)] at Eq
 have ac:=congrArg ext data.cross_eq;simp only[map_mul,map_add] at ac;have aa:=uAml x (mul_ne_zero g zd) (mul_ne_zero g₁ yd) wc ac.symm;rw[ord_mul x g zd,ord_mul x g₁ yd] at aa;have ad:A.phi=planeMap A.layer.den*R+planeMap A.G*T:=rfl;have pp:=congrArg ext ad;simp only[map_add,map_mul] at pp;have tn:=en _ (data.T_eq.symm ▸ mul_ne_zero (nz _ B.den_ne) data.direction_ne);have n:=(uAml x (mul_ne_zero yd ρ) (mul_ne_zero g tn) φ pp.symm).1;rw[ord_mul x yd ρ,ord_mul x g tn] at n;dsimp only;refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,aa,n,?_⟩
 .unfold terminalD
  rw[map_mul,ord_mul x ag wc]
 .unfold terminalV
  rw[map_div₀,map_pow,ord_div x i (pow_ne_zero 2 d),ord_pow x d]
  rfl
 .have eq:=congrArg (ord x ∘ ext) data.det
  simpa only [Function.comp_apply,map_pow,ord_pow x i,Nat.cast_ofNat] using eq
 .unfold TerminalData.S
  rw[map_mul,ord_mul x k u];linarith only[c]
 .unfold terminalPolar
  rw[map_mul,map_mul,map_pow,map_pow,ord_mul x (mul_ne_zero (pow_ne_zero 2 gamma) a) (pow_ne_zero 2 ρ),
   ord_mul x (pow_ne_zero 2 gamma) a,ord_pow x gamma,ord_pow x ρ,ae,mul_zero,zero_add]
  rfl
 .linarith only[ab]
 .linarith only[c,y]
 .exact h
 .have e:ord x (ext (planeMap q))+ord x (ext (ud5 s q r))=
    2*(ord x (ext A.layer.next)+ord x (ext (planeMap A.G))+ord x (ext A.phi)):=Eq
  have qr:ord x (ext (planeMap q))=ord x (ext A.layer.next)+2*ord x (ext (planeMap A.G)):=by
   simpa only [Nat.cast_ofNat] using h
  linarith only[e,qr]
 .exact ai
 .linarith only[c,t]
