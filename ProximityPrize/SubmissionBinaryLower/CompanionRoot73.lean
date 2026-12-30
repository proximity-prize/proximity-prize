import ProximityPrize.SubmissionBinaryLower.CompanionRoot67
import ProximityPrize.SubmissionBinaryLower.CompanionNrRoot67
import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false
set_option linter.all false
section ProofsCompanionRoot73
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
open ucs
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
local notation "deg" => spatialDegree
attribute [local irreducible] Ndom
private lemma uDH4 (u:G)(un:u≠0)(e:∀x:L,ord x u%2=0) :
    ∃ h:G,u=h^2:=by
 apply (uh9 u).mp
 by_contra nd
 let m:=∂ u/u;have c:m≠0:=div_ne_zero nd un
 have b:deg m<0:=by
  unfold m;rw[ufz nd un];have l:=ujh _ nd;omega
 let s:Finset L:=(ratModel m).num.roots.toFinset∪(ratModel m).denom.roots.toFinset
 have a:0<=∑ x∈s,ord x m:=by
  apply Finset.sum_nonneg;intro x _;unfold m;rw[ord_div x nd un];have l:=ugV x un nd;rw[e x] at l;omega
 rw[ujp _ _ Finset.subset_union_left Finset.subset_union_right] at a;exact (not_lt.mpr a) b
private lemma uAlP {R T ν h:G} {b:ℤ}(g:T≠0)(l:R/T=h^4)(o:4*deg T<=b-2097152)(m:R+ν*T=0\/4*deg (R+ν*T)<=b-2097152)(k:∃ a:G,deg (ν+a^8)<8)(c:∂ h≠0) :
  4*deg ((∂ h)^4)<=b-2097152-4*deg T:=by
 obtain ⟨a,ha⟩:=k;let v:=h+a^2;have d:∂ v=∂ h:=by unfold v;rw[ufR,uhJ,add_zero]
 have i:v≠0:=by
  intro z;apply c;rw[<-d,z]
  exact (uh9 _).mpr ⟨0,by simp⟩
 have cap:deg (v^4)<=max 7 ((b-2097152-4*deg T)/4):=by
  have j:v^4=(R/T+ν)+(ν+a^8):=by
   unfold v
   rw[show (h+a^2)^4=h^4+(a^2)^4 from add_pow_char_pow _ _ 2 2,
    <-pow_mul,l,add_assoc,<-add_assoc ν,CharTwo.add_self_eq_zero,zero_add]
  have e:=pow_ne_zero 4 i;rw[j] at e ⊢;refine cap_add ?_ (fun _=>le_max_of_le_left (by omega)) e
  rw[show R/T+ν=(R+ν*T)/T by rw[add_div,mul_div_cancel_right₀ _ g]]
  intro n;have f:R+ν*T≠0:=by intro y;apply n;rw[y,zero_div]
  rw[ufz f g];have z:=m.resolve_left f;omega
 have bound:=ujh v (d ▸ c);rw[d] at bound;rw[udA i] at cap;rw[udA c];omega
private lemma uAlN {R T ν h:G} {b:ℤ}(g:T≠0)(l:R/T=h^2)(o:4*deg T<=b-2097152)(m:R+ν*T=0\/4*deg (R+ν*T)<=b-2097152)(k:∃ a:G,deg (ν+a^4)<4)(c:∂ h≠0) :
  4*deg ((∂ h)^2)<=b-2097152-4*deg T:=by
 obtain ⟨a,ha⟩:=k;let v:=h+a^2;have d:∂ v=∂ h:=by unfold v;rw[ufR,uhJ,add_zero]
 have i:v≠0:=by
  intro z;apply c;rw[<-d,z]
  exact (uh9 _).mpr ⟨0,by simp⟩
 have cap:deg (v^2)<=max 3 ((b-2097152-4*deg T)/4):=by
  have j:v^2=(R/T+ν)+(ν+a^4):=by
   unfold v
   rw[show (h+a^2)^2=h^2+(a^2)^2 from add_pow_char_pow _ _ 2 1,
    <-pow_mul,l,add_assoc,<-add_assoc ν,CharTwo.add_self_eq_zero,zero_add]
  have e:=pow_ne_zero 2 i;rw[j] at e ⊢;refine cap_add ?_ (fun _=>le_max_of_le_left (by omega)) e
  rw[show R/T+ν=(R+ν*T)/T by rw[add_div,mul_div_cancel_right₀ _ g]]
  intro n;have f:R+ν*T≠0:=by intro y;apply n;rw[y,zero_div]
  rw[ufz f g];have z:=m.resolve_left f;omega
 have bound:=ujh v (d ▸ c);rw[d] at bound;rw[udA i] at cap;rw[udA c];omega
private lemma uw7 (u v:K[X]):(u*v).natDegree<=u.natDegree+v.natDegree:=natDegree_mul_le
private lemma u6E (u v:K[X]):(u+v).natDegree<=max u.natDegree v.natDegree:=natDegree_add_le _ _
private lemma uAGu {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E}(A:NativeAlphaData s p q R T)
  : ∃ h:G,deg (ext (planeMap A.nu)+h^16)<16:=by
 obtain ⟨l,m,_,bound,_,split⟩:=usP 6 (by decide)
 change l.natDegree<64 at bound;change Ndom=l+m^64 at split;let P:=(C A.gamma)^4*((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
 have d:P.natDegree<=2:=by
  have r:=uw7 (C A.gamma^4)
   ((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
  have h:=u6E (Polynomial.X:K[X]) ((C A.eta)^2*Polynomial.X^2);have e:=uw7 ((C A.eta)^2) ((Polynomial.X:K[X])^2);simp only[natDegree_pow,natDegree_C,natDegree_X,mul_zero,zero_add,mul_one] at r h e;exact r.trans (h.trans (max_le (by decide) e))
 have a:(A.nu+m^16)^4=l+P:=by
  have h:Ndom=A.nu^4+P:=A.loc;rw[show (A.nu+m^16)^4=A.nu^4+(m^16)^4 from add_pow_char_pow _ _ 2 2,<-pow_mul];rw[split] at h;linear_combination -h+((m^64)-P)*CharTwo.two_eq_zero (R:=K[X])
 have c:(A.nu+m^16).natDegree<16:=by
  have b:=natDegree_add_le l P;rw[<- a,natDegree_pow] at b;omega
 refine ⟨ext (planeMap m),?_⟩;rw[<-map_pow,<-map_add,<-map_pow,<-map_add]
 by_cases z:A.nu+m^16=0
 .rw[z,map_zero,map_zero]
  simp[spatialDegree]
 rw[uec jK _ (show planeMap (A.nu+m^16)≠0 from fun hz=>z ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using hz))),spatialDegree_algebraMap]
 exact_mod_cast c
private lemma uAHm {R T ν h:G} {b:ℤ}(g:T≠0)(l:R/T=h^8)(o:4*deg T<=b-2097152)(m:R+ν*T=0\/4*deg (R+ν*T)<=b-2097152)(k:∃ a:G,deg (ν+a^16)<16)(c:∂ h≠0) :
  4*deg ((∂ h)^8)<=b-2097152-4*deg T:=by
 obtain ⟨a,ha⟩:=k;let v:=h+a^2;have d:∂ v=∂ h:=by unfold v;rw[ufR,uhJ,add_zero]
 have i:v≠0:=by
  intro z;apply c;rw[<-d,z]
  exact (uh9 _).mpr ⟨0,by simp⟩
 have cap:deg (v^8)<=max 15 ((b-2097152-4*deg T)/4):=by
  have j:v^8=(R/T+ν)+(ν+a^16):=by
   unfold v
   rw[show (h+a^2)^8=h^8+(a^2)^8 from add_pow_char_pow _ _ 2 3,
    <-pow_mul,l,add_assoc,<-add_assoc ν,CharTwo.add_self_eq_zero,zero_add]
  have e:=pow_ne_zero 8 i;rw[j] at e ⊢;refine cap_add ?_ (fun _=>le_max_of_le_left (by omega)) e
  rw[show R/T+ν=(R+ν*T)/T by rw[add_div,mul_div_cancel_right₀ _ g]]
  intro n;have f:R+ν*T≠0:=by intro y;apply n;rw[y,zero_div]
  rw[ufz f g];have z:=m.resolve_left f;omega
 have bound:=ujh v (d ▸ c);rw[d] at bound;rw[udA i] at cap;rw[udA c];omega
private lemma uCb0 {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E}(A:NativeAlphaData s p q R T)
  : ∃ h:G,deg (ext (planeMap A.nu)+h^32)<32:=by
 obtain ⟨l,m,_,bound,_,split⟩:=usP 7 (by decide)
 change l.natDegree<128 at bound;change Ndom=l+m^128 at split;let P:=(C A.gamma)^4*((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
 have d:P.natDegree<=2:=by
  have r:=uw7 (C A.gamma^4)
   ((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
  have h:=u6E (Polynomial.X:K[X]) ((C A.eta)^2*Polynomial.X^2);have e:=uw7 ((C A.eta)^2) ((Polynomial.X:K[X])^2);simp only[natDegree_pow,natDegree_C,natDegree_X,mul_zero,zero_add,mul_one] at r h e;exact r.trans (h.trans (max_le (by decide) e))
 have a:(A.nu+m^32)^4=l+P:=by
  have h:Ndom=A.nu^4+P:=A.loc;rw[show (A.nu+m^32)^4=A.nu^4+(m^32)^4 from add_pow_char_pow _ _ 2 2,<-pow_mul];rw[split] at h;linear_combination -h+((m^128)-P)*CharTwo.two_eq_zero (R:=K[X])
 have c:(A.nu+m^32).natDegree<32:=by
  have b:=natDegree_add_le l P;rw[<- a,natDegree_pow] at b;omega
 refine ⟨ext (planeMap m),?_⟩;rw[<-map_pow,<-map_add,<-map_pow,<-map_add]
 by_cases z:A.nu+m^32=0
 .rw[z,map_zero,map_zero]
  simp[spatialDegree]
 rw[uec jK _ (show planeMap (A.nu+m^32)≠0 from fun hz=>z ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using hz))),spatialDegree_algebraMap]
 exact_mod_cast c
private lemma uDIE {R T ν h:G} {b:ℤ}(g:T≠0)(l:R/T=h^16)(o:4*deg T<=b-2097152)(m:R+ν*T=0\/4*deg (R+ν*T)<=b-2097152)(k:∃ a:G,deg (ν+a^32)<32)(c:∂ h≠0) :
  4*deg ((∂ h)^16)<=b-2097152-4*deg T:=by
 obtain ⟨a,ha⟩:=k;let v:=h+a^2;have d:∂ v=∂ h:=by unfold v;rw[ufR,uhJ,add_zero]
 have i:v≠0:=by
  intro z;apply c;rw[<-d,z]
  exact (uh9 _).mpr ⟨0,by simp⟩
 have cap:deg (v^16)<=max 31 ((b-2097152-4*deg T)/4):=by
  have j:v^16=(R/T+ν)+(ν+a^32):=by
   unfold v
   rw[show (h+a^2)^16=h^16+(a^2)^16 from add_pow_char_pow _ _ 2 4,
    <-pow_mul,l,add_assoc,<-add_assoc ν,CharTwo.add_self_eq_zero,zero_add]
  have e:=pow_ne_zero 16 i;rw[j] at e ⊢;refine cap_add ?_ (fun _=>le_max_of_le_left (by omega)) e
  rw[show R/T+ν=(R+ν*T)/T by rw[add_div,mul_div_cancel_right₀ _ g]]
  intro n;have f:R+ν*T≠0:=by intro y;apply n;rw[y,zero_div]
  rw[ufz f g];have z:=m.resolve_left f;omega
 have bound:=ujh v (d ▸ c);rw[d] at bound;rw[udA i] at cap;rw[udA c];omega
private lemma uCb1 {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E}(A:NativeAlphaData s p q R T)
  : ∃ h:G,deg (ext (planeMap A.nu)+h^64)<64:=by
 obtain ⟨l,m,_,bound,_,split⟩:=usP 8 (by decide)
 change l.natDegree<256 at bound;change Ndom=l+m^256 at split;let P:=(C A.gamma)^4*((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
 have d:P.natDegree<=2:=by
  have r:=uw7 (C A.gamma^4)
   ((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
  have h:=u6E (Polynomial.X:K[X]) ((C A.eta)^2*Polynomial.X^2);have e:=uw7 ((C A.eta)^2) ((Polynomial.X:K[X])^2);simp only[natDegree_pow,natDegree_C,natDegree_X,mul_zero,zero_add,mul_one] at r h e;exact r.trans (h.trans (max_le (by decide) e))
 have a:(A.nu+m^64)^4=l+P:=by
  have h:Ndom=A.nu^4+P:=A.loc;rw[show (A.nu+m^64)^4=A.nu^4+(m^64)^4 from add_pow_char_pow _ _ 2 2,<-pow_mul];rw[split] at h;linear_combination -h+((m^256)-P)*CharTwo.two_eq_zero (R:=K[X])
 have c:(A.nu+m^64).natDegree<64:=by
  have b:=natDegree_add_le l P;rw[<- a,natDegree_pow] at b;omega
 refine ⟨ext (planeMap m),?_⟩;rw[<-map_pow,<-map_add,<-map_pow,<-map_add]
 by_cases z:A.nu+m^64=0
 .rw[z,map_zero,map_zero]
  simp[spatialDegree]
 rw[uec jK _ (show planeMap (A.nu+m^64)≠0 from fun hz=>z ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using hz))),spatialDegree_algebraMap]
 exact_mod_cast c
private lemma uDIF {R T ν h:G} {b:ℤ}(g:T≠0)(l:R/T=h^32)(o:4*deg T<=b-2097152)(m:R+ν*T=0\/4*deg (R+ν*T)<=b-2097152)(k:∃ a:G,deg (ν+a^64)<64)(c:∂ h≠0) :
  4*deg ((∂ h)^32)<=b-2097152-4*deg T:=by
 obtain ⟨a,ha⟩:=k;let v:=h+a^2;have d:∂ v=∂ h:=by unfold v;rw[ufR,uhJ,add_zero]
 have i:v≠0:=by
  intro z;apply c;rw[<-d,z]
  exact (uh9 _).mpr ⟨0,by simp⟩
 have cap:deg (v^32)<=max 63 ((b-2097152-4*deg T)/4):=by
  have j:v^32=(R/T+ν)+(ν+a^64):=by
   unfold v
   rw[show (h+a^2)^32=h^32+(a^2)^32 from add_pow_char_pow _ _ 2 5,
    <-pow_mul,l,add_assoc,<-add_assoc ν,CharTwo.add_self_eq_zero,zero_add]
  have e:=pow_ne_zero 32 i;rw[j] at e ⊢;refine cap_add ?_ (fun _=>le_max_of_le_left (by omega)) e
  rw[show R/T+ν=(R+ν*T)/T by rw[add_div,mul_div_cancel_right₀ _ g]]
  intro n;have f:R+ν*T≠0:=by intro y;apply n;rw[y,zero_div]
  rw[ufz f g];have z:=m.resolve_left f;omega
 have bound:=ujh v (d ▸ c);rw[d] at bound;rw[udA i] at cap;rw[udA c];omega
lemma uDIH {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E}(A:NativeAlphaData s p q R T)
  {r:K[X]} {c:Tag} {v w:G}(j:Pass A r c v w)(Rn:R≠0)(d:T≠0)(norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4):
  ∃ (flat pure fine deeper top:Bool)(cost:G),cost≠0 /\
    4*deg cost<=NativeAlphaData.bound4 D s-2097152-4*deg T /\
    (∀ x:L,u2s c flat (ord x (ext R)) (ord x (ext T)) (ord x cost) /\
      (((c=.nq\/c=.nr)\/c=.eight)->uwk flat pure fine (ord x (ext R)) (ord x (ext T)) (ord x cost))) /\
    (fine=true -> ∀ x:L,if deeper then (ord x (ext R)-ord x (ext T))%32=0 /\
      (if top then (ord x (ext R)-ord x (ext T))%64=0
       else ord x (ext R)-ord x (ext T)-(ord x (ext R)-ord x (ext T))%64<=ord x cost)
      else ord x (ext R)-ord x (ext T)-(ord x (ext R)-ord x (ext T))%32<=ord x cost):=by
 by_cases c0:(c=.nq\/c=.nr)\/c=.eight
 case neg =>
  obtain ⟨flat,cost,nz,bd,loc⟩:=uDIG A j Rn d norm
  exact ⟨flat,false,false,false,false,cost,nz,bd,(fun x=>⟨loc x,fun e=>False.elim (c0 e)⟩),by simp⟩
 have f:ext R≠0:=(_root_.map_ne_zero ext).mpr Rn
 have b:ext T≠0:=(_root_.map_ne_zero ext).mpr d
 obtain ⟨td,rd⟩:=A.u2l d norm
 have zero:4*deg (1:G)<=NativeAlphaData.bound4 D s-2097152-4*deg T:=by
  have z:deg (1:G)=0:=by simp[spatialDegree]
  rw[z];omega
 have am (x:L):ord x (ext R/ext T)%2=0:=by
  rw[ord_div x f b]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,pick⟩:=(j.atSite x).atPlace
  have a:=pick.new
  rcases c0 with (rfl|rfl)|rfl
  ·exact a.1
  ·exact a.1
  ·have h:=(pick.old rfl).2.1
   clear*-h
   omega
 obtain ⟨h,eq⟩:=uDH4 _ (div_ne_zero f b) am
 have hn:h≠0:=by
  intro z;apply div_ne_zero f b
  rw[eq,z,zero_pow (by decide)]
 have al (x:L):ord x (ext R)-ord x (ext T)=2*ord x h:=by
  rw[<-ord_div x f b,eq,ord_pow x hn];rfl
 have t:4*deg (ext T)<=NativeAlphaData.bound4 D s-2097152:=by
  rwa [uec jK _ d]
 have o:ext R+ext (planeMap A.nu)*ext T=0 \/
   4*deg (ext R+ext (planeMap A.nu)*ext T)<=NativeAlphaData.bound4 D s-2097152:=by
  rw[<-map_mul,<-map_add]
  by_cases z:R+planeMap A.nu*T=0
  .left;rw[z,map_zero]
  right
  rw[uec jK _ z]
  exact rd.resolve_left z
 by_cases i:∂ h=0
 case neg =>
  have cap:=uAlN b eq t o (uABQ A) i
  rw[uec jK _ d] at cap
  refine ⟨false,false,false,false,false,_,pow_ne_zero 2 i,cap,?_,by simp⟩
  intro x
  have h4:ord x (ext R)-ord x (ext T)-(ord x (ext R)-ord x (ext T))%4<=ord x ((∂ h)^2):=by
   rw[al,ord_pow x i]
   have l:=ugV x hn i
   omega
  exact ⟨fun _=>h4,fun _=>⟨h4,fun z=>False.elim (Bool.false_ne_true z)⟩⟩
 obtain ⟨u,sq⟩:=(uh9 h).mp i
 have un:u≠0:=by intro z;apply hn;rw[sq,z,zero_pow (by decide)]
 have ae:ext R/ext T=u^4:=by rw[eq,sq,<-pow_mul]
 have ah (x:L):ord x (ext R)-ord x (ext T)=4*ord x u:=by
  rw[<-ord_div x f b,ae,ord_pow x un];rfl
 by_cases m:∂ u=0
 case neg =>
  have cap:=uAlP b ae t o (uAVp A) m
  rw[uec jK _ d] at cap
  refine ⟨true,false,false,false,false,_,pow_ne_zero 4 m,cap,?_,by simp⟩
  intro x
  have l:=ugV x un m
  have h4:(ord x (ext R)-ord x (ext T))%4=0:=by rw[ah];omega
  refine ⟨fun _=>h4,fun _=>⟨?_,fun _ z=>False.elim (Bool.false_ne_true z)⟩⟩
  simp only[u0s,ite_true,Bool.false_eq_true,ite_false,ah,ord_pow x m]
  omega
 obtain ⟨y,sq'⟩:=(uh9 u).mp m
 have yn:y≠0:=by intro z;apply un;rw[sq',z,zero_pow (by decide)]
 have af:ext R/ext T=y^8:=by rw[ae,sq',<-pow_mul]
 have ai (x:L):ord x (ext R)-ord x (ext T)=8*ord x y:=by
  rw[<-ord_div x f b,af,ord_pow x yn];rfl
 by_cases dy:∂ y=0
 .obtain ⟨z,sq16⟩:=(uh9 y).mp dy
  have zn:z≠0:=by intro g;apply yn;rw[sq16,g,zero_pow (by decide)]
  have ad:ext R/ext T=z^16:=by rw[af,sq16,<-pow_mul]
  have aa (x:L):ord x (ext R)-ord x (ext T)=16*ord x z:=by
   rw[<-ord_div x f b,ad,ord_pow x zn];rfl
  have ab (cost:G) (x:L):u2s c true (ord x (ext R)) (ord x (ext T)) (ord x cost) /\
      (((c=.nq\/c=.nr)\/c=.eight)->uwk true true true (ord x (ext R)) (ord x (ext T)) (ord x cost)):=by
   have h4:(ord x (ext R)-ord x (ext T))%4=0:=by rw[aa];omega
   refine ⟨fun _=>h4,fun _=>?_⟩
   simp only[uwk,u0s,ite_true,aa,true_implies]
   omega
  by_cases n:∂ z=0
  .obtain ⟨r₅,sq32⟩:=(uh9 z).mp n
   have ac:r₅≠0:=by intro g;apply zn;rw[sq32,g,zero_pow (by decide)]
   have aj:ext R/ext T=r₅^32:=by rw[ad,sq32,<-pow_mul]
   have ag (x:L):ord x (ext R)-ord x (ext T)=32*ord x r₅:=by
    rw[<-ord_div x f b,aj,ord_pow x ac];rfl
   by_cases k:∂ r₅=0
   .refine ⟨true,true,true,true,true,1,one_ne_zero,zero,ab 1,?_⟩
    intro _ x
    have g:=flat_order ac k x
    simp only[ite_true,ag]
    omega
   have ak:=uDIF b aj t o (uCb1 A) k
   rw[uec jK _ d] at ak
   refine ⟨true,true,true,true,false,_,pow_ne_zero 32 k,ak,ab _,?_⟩
   intro _ x
   have g:=ugV x ac k
   simp only[Bool.false_eq_true,ite_false,ite_true,ag,ord_pow x k]
   omega
  have dc:=uDIE b ad t o (uCb0 A) n
  rw[uec jK _ d] at dc
  refine ⟨true,true,true,false,false,_,pow_ne_zero 16 n,dc,ab _,?_⟩
  intro _ x
  have g:=ugV x zn n
  simp only[Bool.false_eq_true,ite_false,aa,ord_pow x n]
  omega
 have cap:=uAHm b af t o (uAGu A) dy
 rw[uec jK _ d] at cap
 refine ⟨true,true,false,false,false,_,pow_ne_zero 8 dy,cap,?_,by simp⟩
 intro x
 have l:=ugV x yn dy
 have h4:(ord x (ext R)-ord x (ext T))%4=0:=by rw[ai];omega
 refine ⟨fun _=>h4,fun _=>?_⟩
 simp only[uwk,u0s,ite_true,Bool.false_eq_true,ite_false,ai,ord_pow x dy,true_implies]
 omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionRoot73
section ProofsCompanionPb71
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionPb71
