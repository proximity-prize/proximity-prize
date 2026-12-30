import ProximityPrize.SubmissionBinaryLower.CpNative60
set_option Elab.async false
set_option linter.all false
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
private lemma root67 (u:G)(un:u≠0)(e:∀x:L,ord x u%2=0) :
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
private lemma uBE2 {R T ν h:G} {b:ℤ}(g:T≠0)(l:R/T=h^2)(o:4*deg T<=b-2097152)(m:R+ν*T=0\/4*deg (R+ν*T)<=b-2097152)(k:∃ a:G,deg (ν+a^4)<4)(c:∂ h≠0) :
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
def uAlR (c:Tag):Bool:=match c with
 | .qa | .nr=>true
 | _=>false
def u2s (c:Tag)(b:Bool)(R T a:ℤ):Prop:=
 uAlR c=true -> if b then (R-T)%4=0 else R-T-(R-T)%4<=a
lemma uDIG {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E}(A:NativeAlphaData s p q R T)
  {r:K[X]} {c:Tag} {v w:G}(j:Pass A r c v w)(n:R≠0)(e:T≠0)(norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4):
  ∃ (flat:Bool)(cost:G),cost≠0 /\
    4*deg cost<=NativeAlphaData.bound4 D s-2097152-4*deg T /\
    ∀ x:L,u2s c flat (ord x (ext R)) (ord x (ext T)) (ord x cost):=by
 have f:ext R≠0:=(_root_.map_ne_zero ext).mpr n;have d:ext T≠0:=(_root_.map_ne_zero ext).mpr e;obtain ⟨td,rd⟩:=A.u2l e norm
 have zero:4*deg (1:G)<=NativeAlphaData.bound4 D s-2097152-4*deg T:=by
  have z:deg (1:G)=0:=by simp[spatialDegree]
  rw[z];omega
 by_cases k:uAlR c=true
 case neg=>
  exact ⟨true,1,one_ne_zero,zero,fun _ h=>False.elim (k h)⟩
 have m (x:L):ord x (ext R/ext T)%2=0:=by
  rw[ord_div x f d];obtain ⟨_,_,_,_,_,_,_,_,_,_,pick⟩:=(j.atSite x).atPlace;have a:=pick.new
  cases c <;> simp only[uAlR,Bool.false_eq_true] at k
  all_goals exact a.1
 obtain ⟨h,eq⟩:=root67 _ (div_ne_zero f d) m
 have g:h≠0:=by
  intro z;apply div_ne_zero f d
  rw[eq,z,zero_pow (by decide)]
 have i (x:L):ord x (ext R)-ord x (ext T)=2*ord x h:=by
  rw[<-ord_div x f d,eq,ord_pow x g];rfl
 by_cases b:∂ h=0
 .refine ⟨true,1,one_ne_zero,zero,?_⟩
  intro x _;change (ord x (ext R)-ord x (ext T))%4=0;have l:=flat_order g b x;rw[i];omega
 have t:4*deg (ext T)<=NativeAlphaData.bound4 D s-2097152:=by
  rwa[uec jK _ e]
 have o:ext R+ext (planeMap A.nu)*ext T=0 \/
   4*deg (ext R+ext (planeMap A.nu)*ext T)<=NativeAlphaData.bound4 D s-2097152:=by
  rw[<-map_mul,<-map_add]
  by_cases z:R+planeMap A.nu*T=0
  .left;rw[z,map_zero]
  right
  rw[uec jK _ z];exact rd.resolve_left z
 have cap:=uBE2 d eq t o (uABQ A) b;rw[uec jK _ e] at cap;refine ⟨false,_,pow_ne_zero 2 b,cap,?_⟩;intro x _;change ord x (ext R)-ord x (ext T)-(ord x (ext R)-ord x (ext T))%4<=ord x ((∂ h)^2);rw[i,ord_pow x b];have l:=ugV x g b;omega
def u0s (a b:Bool)(R T pay:ℤ):Prop:=
 if a then ((R-T)%4=0 /\ (if b then (R-T)%8=0 else R-T-(R-T)%8<=pay))
 else R-T-(R-T)%4<=pay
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
def uwk (b c d:Bool)(R T a:ℤ):Prop:=
 u0s b c R T a /\
 (b=true->c=true->if d then (R-T)%16=0 else R-T-(R-T)%16<=a)
