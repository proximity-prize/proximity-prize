import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.CompanionHaX67
import ProximityPrize.SubmissionBinaryLower.CompanionHaXBase72
import ProximityPrize.SubmissionBinaryLower.CompanionHaXAlt71
import ProximityPrize.SubmissionBinaryLower.IntSum73
import ProximityPrize.SubmissionBinaryLower.CompanionCharge70
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.ue5
section ProofsCompanionSecond73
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
private theorem uAHo (u:G) (un:u≠0) (e:∀x:L,ord x u%2=0) :
    ∃ h:G,u=h^2:=by
 apply (uh9 u).mp
 by_contra nd
 let m:=∂ u/u
 have mn:m≠0:=div_ne_zero nd un
 have neg:deg m<0:=by
  unfold m
  rw[ufz nd un]
  have l:=ujh _ nd
  omega
 let s:Finset L:=(ratModel m).num.roots.toFinset∪(ratModel m).denom.roots.toFinset
 have nonneg:0≤∑ x∈s,ord x m:=by
  apply Finset.sum_nonneg
  intro x _
  unfold m
  rw[ord_div x nd un]
  have l:=ugV x un nd
  rw[e x] at l
  omega
 rw[ujp _ _ Finset.subset_union_left Finset.subset_union_right] at nonneg
 exact (not_lt.mpr nonneg) neg

theorem pairParity80 {R T g z:G} (rn:R≠0) (tn:T≠0) (gn:g≠0) (zn:z≠0)
 (un:z*R+g*T≠0) (h:∀y:L,(ord y R-ord y T)%4=0) (k:∀y:L,(ord y g-ord y z)%2=0) (x:L):
 (ord x (z*R+g*T)-ord x T-ord x z)%2=0:=by
 obtain ⟨p,hp⟩:=uAHo (R/T) (div_ne_zero rn tn) (by
  intro y
  rw[ord_div y rn tn]
  have e:=h y
  omega)
 obtain ⟨q,hq⟩:=uAHo (g/z) (div_ne_zero gn zn) (by
  intro y
  rw[ord_div y gn zn]
  exact k y)
 have eq:(z*R+g*T)/(T*z)=(p+q)^2:=by
  rw[add_pow_char _ _ 2,←hp,←hq]
  field_simp
 have sn:p+q≠0:=by
  intro e
  apply div_ne_zero un (mul_ne_zero tn zn)
  rw[eq,e,zero_pow (by decide)]
 have hh:=congrArg (ord x) eq
 rw[ord_div x un (mul_ne_zero tn zn),ord_mul x tn zn,ord_pow x sn] at hh
 omega

private theorem uBE4 (u:G) (un:u≠0) (e:∀ x:L,ord x u%4=0): ∃ v:G,u=v^4:=by
 obtain ⟨v,h⟩:=uAHo u un (by intro x;have t:=e x;omega)
 have vn:v≠0:=by intro z;apply un;rw[h,z,zero_pow (by decide)]
 obtain ⟨w,hw⟩:=uAHo v vn (by
  intro x
  have t:=e x
  rw[h,ord_pow x vn] at t
  omega)
 exact ⟨w,by rw[h,hw,←pow_mul]⟩

private theorem uBE5 (u:G) (un:u≠0) (e:∀ x:L,ord x u%8=0): ∃ v:G,u=v^8:=by
 obtain ⟨v,h⟩:=uAHo u un (by intro x;have t:=e x;omega)
 have vn:v≠0:=by intro z;apply un;rw[h,z,zero_pow (by decide)]
 obtain ⟨w,hw⟩:=uBE4 v vn (by
  intro x
  have t:=e x
  rw[h,ord_pow x vn] at t
  omega)
 exact ⟨w,by rw[h,hw,←pow_mul]⟩

private theorem uDID (u:G) (un:u≠0) (e:∀ x:L,ord x u%16=0): ∃ v:G,u=v^16:=by
 obtain ⟨v,h⟩:=uAHo u un (by intro x;have t:=e x;omega)
 have vn:v≠0:=by intro z;apply un;rw[h,z,zero_pow (by decide)]
 obtain ⟨w,hw⟩:=uBE5 v vn (by
  intro x
  have t:=e x
  rw[h,ord_pow x vn] at t
  omega)
 exact ⟨w,by rw[h,hw,←pow_mul]⟩

def upC (n g z cost r t u:ℤ):Prop:=
 let w:=u-t-z
 (g-z)%n=0 ∧ g-z-(g-z)%(2*n)+2*z≤cost ∧
 w%n=0 ∧ w-w%(2*n)+2*z≤cost ∧
 -max 0 (-u)-t-z-(-max 0 (-u)-t-z)%(2*n)+2*z≤cost
def u1V (n:ℤ) (g z cost:G):Prop:=
 ∀ R T:G,R≠0→T≠0→z*R+g*T≠0→(∀ x:L,(ord x R-ord x T)%(2*n)=0)→
 ∀ x:L,upC n (ord x g) (ord x z) (ord x cost) (ord x R) (ord x T) (ord x (z*R+g*T))

theorem uBhZ (g z v74:G) (gn:g≠0) (zn:z≠0) (eq:g/z=v74^1) (dy:∂ v74≠0):
 u1V 1 g z ((∂ v74)^1*z^2):=by
 intro R T rn tn un ht x
 obtain ⟨p,ep⟩:=uAHo (R/T) (div_ne_zero rn tn) (by
  intro w
  rw[ord_div w rn tn]
  exact ht w)
 have yn:v74≠0:=by
  intro t
  apply div_ne_zero gn zn
  rw[eq,t,zero_pow (by decide)]
 have comb:(z*R+g*T)/(T*z)=(p^2+v74)^1:=by
  calc
   _=R/T+g/z:=by field_simp
   _=_:=by
    rw[ep,eq,show (p^2+v74)^1=(p^2)^1+v74^1 from add_pow_char_pow _ _ 2 0,←pow_mul]
 have sn:p^2+v74≠0:=by
  intro t
  apply div_ne_zero un (mul_ne_zero tn zn)
  rw[comb,t,zero_pow (by decide)]
 have h0:=congrArg (ord x) eq
 rw[ord_div x gn zn,ord_pow x yn] at h0
 have h:=congrArg (ord x) comb
 rw[ord_div x un (mul_ne_zero tn zn),ord_mul x tn zn,ord_pow x sn] at h
 have dy2:∂ (p^2+v74)=∂ v74:=by rw[ufR,uhJ,zero_add]
 have h2:=ugV x sn (by rw[dy2];exact dy)
 rw[dy2] at h2
 have h1:=ugV x yn dy
 rw[ord_mul x (pow_ne_zero _ dy) (pow_ne_zero _ zn),ord_pow x dy,ord_pow x zn]
 unfold upC
 clear * - h h0 h1 h2
 omega

theorem uBha (g z v74:G) (gn:g≠0) (zn:z≠0) (eq:g/z=v74^2) (dy:∂ v74≠0):
 u1V 2 g z ((∂ v74)^2*z^2):=by
 intro R T rn tn un ht x
 obtain ⟨p,ep⟩:=uBE4 (R/T) (div_ne_zero rn tn) (by
  intro w
  rw[ord_div w rn tn]
  exact ht w)
 have yn:v74≠0:=by
  intro t
  apply div_ne_zero gn zn
  rw[eq,t,zero_pow (by decide)]
 have comb:(z*R+g*T)/(T*z)=(p^2+v74)^2:=by
  calc
   _=R/T+g/z:=by field_simp
   _=_:=by
    rw[ep,eq,show (p^2+v74)^2=(p^2)^2+v74^2 from add_pow_char_pow _ _ 2 1,←pow_mul]
 have sn:p^2+v74≠0:=by
  intro t
  apply div_ne_zero un (mul_ne_zero tn zn)
  rw[comb,t,zero_pow (by decide)]
 have h0:=congrArg (ord x) eq
 rw[ord_div x gn zn,ord_pow x yn] at h0
 have h:=congrArg (ord x) comb
 rw[ord_div x un (mul_ne_zero tn zn),ord_mul x tn zn,ord_pow x sn] at h
 have dy2:∂ (p^2+v74)=∂ v74:=by rw[ufR,uhJ,zero_add]
 have h2:=ugV x sn (by rw[dy2];exact dy)
 rw[dy2] at h2
 have h1:=ugV x yn dy
 rw[ord_mul x (pow_ne_zero _ dy) (pow_ne_zero _ zn),ord_pow x dy,ord_pow x zn]
 unfold upC
 clear * - h h0 h1 h2
 omega

theorem uBhb (g z v74:G) (gn:g≠0) (zn:z≠0) (eq:g/z=v74^4) (dy:∂ v74≠0):
 u1V 4 g z ((∂ v74)^4*z^2):=by
 intro R T rn tn un ht x
 obtain ⟨p,ep⟩:=uBE5 (R/T) (div_ne_zero rn tn) (by
  intro w
  rw[ord_div w rn tn]
  exact ht w)
 have yn:v74≠0:=by
  intro t
  apply div_ne_zero gn zn
  rw[eq,t,zero_pow (by decide)]
 have comb:(z*R+g*T)/(T*z)=(p^2+v74)^4:=by
  calc
   _=R/T+g/z:=by field_simp
   _=_:=by
    rw[ep,eq,show (p^2+v74)^4=(p^2)^4+v74^4 from add_pow_char_pow _ _ 2 2,←pow_mul]
 have sn:p^2+v74≠0:=by
  intro t
  apply div_ne_zero un (mul_ne_zero tn zn)
  rw[comb,t,zero_pow (by decide)]
 have h0:=congrArg (ord x) eq
 rw[ord_div x gn zn,ord_pow x yn] at h0
 have h:=congrArg (ord x) comb
 rw[ord_div x un (mul_ne_zero tn zn),ord_mul x tn zn,ord_pow x sn] at h
 have dy2:∂ (p^2+v74)=∂ v74:=by rw[ufR,uhJ,zero_add]
 have h2:=ugV x sn (by rw[dy2];exact dy)
 rw[dy2] at h2
 have h1:=ugV x yn dy
 rw[ord_mul x (pow_ne_zero _ dy) (pow_ne_zero _ zn),ord_pow x dy,ord_pow x zn]
 unfold upC
 clear * - h h0 h1 h2
 omega

theorem uBhc (g z v74:G) (gn:g≠0) (zn:z≠0) (eq:g/z=v74^8) (dy:∂ v74≠0):
 u1V 8 g z ((∂ v74)^8*z^2):=by
 intro R T rn tn un ht x
 obtain ⟨p,ep⟩:=uDID (R/T) (div_ne_zero rn tn) (by
  intro w
  rw[ord_div w rn tn]
  exact ht w)
 have yn:v74≠0:=by
  intro t
  apply div_ne_zero gn zn
  rw[eq,t,zero_pow (by decide)]
 have comb:(z*R+g*T)/(T*z)=(p^2+v74)^8:=by
  calc
   _=R/T+g/z:=by field_simp
   _=_:=by
    rw[ep,eq,show (p^2+v74)^8=(p^2)^8+v74^8 from add_pow_char_pow _ _ 2 3,←pow_mul]
 have sn:p^2+v74≠0:=by
  intro t
  apply div_ne_zero un (mul_ne_zero tn zn)
  rw[comb,t,zero_pow (by decide)]
 have h0:=congrArg (ord x) eq
 rw[ord_div x gn zn,ord_pow x yn] at h0
 have h:=congrArg (ord x) comb
 rw[ord_div x un (mul_ne_zero tn zn),ord_mul x tn zn,ord_pow x sn] at h
 have dy2:∂ (p^2+v74)=∂ v74:=by rw[ufR,uhJ,zero_add]
 have h2:=ugV x sn (by rw[dy2];exact dy)
 rw[dy2] at h2
 have h1:=ugV x yn dy
 rw[ord_mul x (pow_ne_zero _ dy) (pow_ne_zero _ zn),ord_pow x dy,ord_pow x zn]
 unfold upC
 clear * - h h0 h1 h2
 omega

theorem uBhR (g z:G) (gn:g≠0) (zn:z≠0) (nz:∂ (g*z)≠0):
 u1V 1 g z (∂ (g*z)):=by
 have eq:∂ (g*z)=∂ (g/z)*z^2:=by
  rw[show g*z=(g/z)*z^2 by field_simp,ugO,uhJ,mul_zero,add_zero]
 have h:∂ (g/z)≠0:=by intro u;apply nz;rw[eq,u,zero_mul]
 rw[eq]
 simpa using uBhZ g z (g/z) gn zn (by simp) h

private theorem nz69 (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private theorem cop69 {D:ubN} {s:ubh D}
 {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
 (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q):
 IsCoprime (A.secondG B) B.den:=by
 obtain ⟨u,v,h⟩:=B.coprime
 let inv:=C A.gamma⁻¹
 have unit:inv*C A.gamma=1:=by
  unfold inv
  rw[←C_mul,inv_mul_cancel₀ A.gamma_ne,map_one]
 refine ⟨u*inv,v-u*inv*A.nu,?_⟩
 unfold NativeAlphaData.secondG alphaG
 calc
  _=u*(inv*C A.gamma)*B.num+v*B.den:=by ring
  _=_:=by rw[unit,mul_one,h]
private theorem uAk8 (x:L) (p q:K[X]) (pn:p≠0) (qn:q≠0)
  (h:IsCoprime p q):ord x (ext (planeMap p))=0∨ord x (ext (planeMap q))=0:=by
 rw[ucj,ucj]
 by_contra! bad
 have pm:=(Polynomial.map_ne_zero_iff (jK).injective).mpr pn
 have qm:=(Polynomial.map_ne_zero_iff (jK).injective).mpr qn
 have pr:(p.map jK).eval x=0:=(rootMultiplicity_pos pm).mp (by omega)
 have qr:(q.map jK).eval x=0:=(rootMultiplicity_pos qm).mp (by omega)
 obtain ⟨u,v,e⟩:=h
 have eq:=congrArg (fun z:K[X] => (z.map jK).eval x) e
 simp only[Polynomial.map_mul,Polynomial.map_add,Polynomial.map_one,eval_add,
  eval_mul,eval_one,pr,qr,mul_zero,add_zero] at eq
 exact zero_ne_one eq

private theorem uAlP {R T ν h:G} {b:ℤ}
  (tn:T≠0) (eq:R/T=h^4)
  (td:4*deg T≤b-2097152)
  (rd:R+ν*T=0∨4*deg (R+ν*T)≤b-2097152)
  (low:∃ a:G,deg (ν+a^8)<8) (dn:∂ h≠0) :
  4*deg ((∂ h)^4)≤b-2097152-4*deg T:=by
 obtain ⟨a,ha⟩:=low
 let v:=h+a^2
 have dv:∂ v=∂ h:=by unfold v;rw[ufR,uhJ,add_zero]
 have vn:v≠0:=by
  intro z;apply dn;rw[←dv,z]
  exact (uh9 _).mpr ⟨0,by simp⟩
 have cap:deg (v^4)≤max 7 ((b-2097152-4*deg T)/4):=by
  have form:v^4=(R/T+ν)+(ν+a^8):=by
   unfold v
   rw[show (h+a^2)^4=h^4+(a^2)^4 from add_pow_char_pow _ _ 2 2,
    ←pow_mul,eq,add_assoc,←add_assoc ν,CharTwo.add_self_eq_zero,zero_add]
  have nz:=pow_ne_zero 4 vn
  rw[form] at nz ⊢
  refine cap_add ?_ (fun _=>le_max_of_le_left (by omega)) nz
  rw[show R/T+ν=(R+ν*T)/T by rw[add_div,mul_div_cancel_right₀ _ tn]]
  intro n
  have rt:R+ν*T≠0:=by intro y;apply n;rw[y,zero_div]
  rw[ufz rt tn]
  have z:=rd.resolve_left rt
  omega
 have bound:=ujh v (dv ▸ dn)
 rw[dv] at bound
 rw[udA vn] at cap
 rw[udA dn]
 omega

private theorem uAlN {R T ν h:G} {b:ℤ}
  (tn:T≠0) (eq:R/T=h^2)
  (td:4*deg T≤b-2097152)
  (rd:R+ν*T=0∨4*deg (R+ν*T)≤b-2097152)
  (low:∃ a:G,deg (ν+a^4)<4) (dn:∂ h≠0) :
  4*deg ((∂ h)^2)≤b-2097152-4*deg T:=by
 obtain ⟨a,ha⟩:=low
 let v:=h+a^2
 have dv:∂ v=∂ h:=by unfold v;rw[ufR,uhJ,add_zero]
 have vn:v≠0:=by
  intro z;apply dn;rw[←dv,z]
  exact (uh9 _).mpr ⟨0,by simp⟩
 have cap:deg (v^2)≤max 3 ((b-2097152-4*deg T)/4):=by
  have form:v^2=(R/T+ν)+(ν+a^4):=by
   unfold v
   rw[show (h+a^2)^2=h^2+(a^2)^2 from add_pow_char_pow _ _ 2 1,
    ←pow_mul,eq,add_assoc,←add_assoc ν,CharTwo.add_self_eq_zero,zero_add]
  have nz:=pow_ne_zero 2 vn
  rw[form] at nz ⊢
  refine cap_add ?_ (fun _=>le_max_of_le_left (by omega)) nz
  rw[show R/T+ν=(R+ν*T)/T by rw[add_div,mul_div_cancel_right₀ _ tn]]
  intro n
  have rt:R+ν*T≠0:=by intro y;apply n;rw[y,zero_div]
  rw[ufz rt tn]
  have z:=rd.resolve_left rt
  omega
 have bound:=ujh v (dv ▸ dn)
 rw[dv] at bound
 rw[udA vn] at cap
 rw[udA dn]
 omega

private theorem uw7 (u v:K[X]):(u*v).natDegree≤u.natDegree+v.natDegree:=natDegree_mul_le
private theorem u6E (u v:K[X]):(u+v).natDegree≤max u.natDegree v.natDegree:=natDegree_add_le _ _
private theorem uAGu {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  : ∃ h:G,deg (ext (planeMap A.nu)+h^16)<16:=by
 obtain ⟨l,m,_,bound,_,split⟩:=usP 6 (by decide)
 change l.natDegree<64 at bound
 change Ndom=l+m^64 at split
 let P:=(C A.gamma)^4*((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
 have sd:P.natDegree≤2:=by
  have r:=uw7 (C A.gamma^4)
   ((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
  have h:=u6E (Polynomial.X:K[X]) ((C A.eta)^2*Polynomial.X^2)
  have e:=uw7 ((C A.eta)^2) ((Polynomial.X:K[X])^2)
  simp only[natDegree_pow,natDegree_C,natDegree_X,mul_zero,zero_add,mul_one] at r h e
  exact r.trans (h.trans (max_le (by decide) e))
 have form:(A.nu+m^16)^4=l+P:=by
  have h:Ndom=A.nu^4+P:=A.loc
  rw[show (A.nu+m^16)^4=A.nu^4+(m^16)^4 from add_pow_char_pow _ _ 2 2,←pow_mul]
  rw[split] at h
  linear_combination -h+((m^64)-P)*CharTwo.two_eq_zero (R:=K[X])
 have sm:(A.nu+m^16).natDegree<16:=by
  have dc:=natDegree_add_le l P
  rw[← form,natDegree_pow] at dc
  omega
 refine ⟨ext (planeMap m),?_⟩
 rw[←map_pow,←map_add,←map_pow,←map_add]
 by_cases z:A.nu+m^16=0
 ·rw[z,map_zero,map_zero]
  simp[spatialDegree]
 rw[uec jK _ (show planeMap (A.nu+m^16)≠0 from fun hz=>z ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using hz))),spatialDegree_algebraMap]
 exact_mod_cast sm
private theorem uAHm {R T ν h:G} {b:ℤ}
  (tn:T≠0) (eq:R/T=h^8)
  (td:4*deg T≤b-2097152)
  (rd:R+ν*T=0∨4*deg (R+ν*T)≤b-2097152)
  (low:∃ a:G,deg (ν+a^16)<16) (dn:∂ h≠0) :
  4*deg ((∂ h)^8)≤b-2097152-4*deg T:=by
 obtain ⟨a,ha⟩:=low
 let v:=h+a^2
 have dv:∂ v=∂ h:=by unfold v;rw[ufR,uhJ,add_zero]
 have vn:v≠0:=by
  intro z;apply dn;rw[←dv,z]
  exact (uh9 _).mpr ⟨0,by simp⟩
 have cap:deg (v^8)≤max 15 ((b-2097152-4*deg T)/4):=by
  have form:v^8=(R/T+ν)+(ν+a^16):=by
   unfold v
   rw[show (h+a^2)^8=h^8+(a^2)^8 from add_pow_char_pow _ _ 2 3,
    ←pow_mul,eq,add_assoc,←add_assoc ν,CharTwo.add_self_eq_zero,zero_add]
  have nz:=pow_ne_zero 8 vn
  rw[form] at nz ⊢
  refine cap_add ?_ (fun _=>le_max_of_le_left (by omega)) nz
  rw[show R/T+ν=(R+ν*T)/T by rw[add_div,mul_div_cancel_right₀ _ tn]]
  intro n
  have rt:R+ν*T≠0:=by intro y;apply n;rw[y,zero_div]
  rw[ufz rt tn]
  have z:=rd.resolve_left rt
  omega
 have bound:=ujh v (dv ▸ dn)
 rw[dv] at bound
 rw[udA vn] at cap
 rw[udA dn]
 omega

inductive SecTier73 where
 | two | four | eight | full

def utv (tier:SecTier73) (g z cost:ℤ):Prop:=
 match tier with
 | .two => g%2=0 ∧ z%2=0 ∧ g-g%4≤cost
 | .four => g%4=0 ∧ z%4=0 ∧ g-g%8≤cost
 | .eight => g%8=0 ∧ z%8=0 ∧ g-g%16≤cost
 | .full => g%16=0 ∧ z%16=0

/-- A separate derivative controls even orders of the second locator. -/
def uAnx (flat:Bool) (tier:SecTier73) (g z cost:G):Prop:=
 if flat then match tier with
 | .two => u1V 2 g z cost
 | .four => u1V 4 g z cost
 | .eight => u1V 8 g z cost
 | .full => True
 else u1V 1 g z cost

theorem uDKa {D:ubN} {s:ubh D}
 {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
 (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
 (Gnz:A.secondG B≠0):
 ∃ (flat:Bool) (tier:SecTier73) (cost:G),cost≠0 ∧
   deg cost≤(max B.num.natDegree B.den.natDegree:ℤ)+B.den.natDegree ∧
   uAnx flat tier (ext (planeMap (A.secondG B))) (ext (planeMap B.den)) cost ∧
   ∀ x:L,let g:=ord x (ext (planeMap (A.secondG B)))
         let z:=ord x (ext (planeMap B.den))
         ((g=0∨z=0) ∧ (if flat then (g-z)%2=0 ∧ g%2=0
          else g-(g-z)%2≤ord x cost ∧ g-g%2≤ord x cost)) ∧
         (flat=true→utv tier g z (ord x cost)):=by
 let U:ℤ:=max B.num.natDegree B.den.natDegree
 let xx:=ext (planeMap (A.secondG B))
 let yy:=ext (planeMap B.den)
 let ν:=ext (planeMap A.nu)
 have gn:=Gnz
 have xn:xx≠0:=(_root_.map_ne_zero ext).mpr (nz69 _ gn)
 have yn:yy≠0:=(_root_.map_ne_zero ext).mpr (nz69 _ B.den_ne)
 have rel:xx+ν*yy=ext (planeMap (C A.gamma*B.num)):=by
  unfold xx yy ν NativeAlphaData.secondG alphaG
  simp only[map_add,map_mul]
  rw[add_comm (_+_),←add_assoc,CharTwo.add_self_eq_zero,zero_add]
 have red (x:L):ord x xx=0∨ord x yy=0:=uAk8 x _ _ gn B.den_ne (cop69 A B)
 have yd:deg yy=B.den.natDegree:=by
  unfold yy;rw[uec jK _ (nz69 _ B.den_ne),spatialDegree_algebraMap]
 have ud:4*deg yy≤4*U:=by unfold U;omega
 have xd:xx+ν*yy=0∨4*deg (xx+ν*yy)≤4*U:=by
  rw[rel]
  by_cases z:planeMap (C A.gamma*B.num)=0
  ·left;rw[z,map_zero]
  right
  rw[uec jK _ z,spatialDegree_algebraMap]
  have v:natDegree (C A.gamma*B.num)≤(C A.gamma).natDegree+B.num.natDegree:=natDegree_mul_le
  rw[natDegree_C] at v
  unfold U;omega
 by_cases h:∂ (xx*yy)=0
 case neg =>
  have q:=uAki xx yy ν (4*U) yn (ext_deriv (nu_low A)) ud xd h
  refine ⟨false,.two,_,h,by unfold U at q;omega,uBhR xx yy xn yn h,?_⟩
  intro x
  have a:=ugV x (mul_ne_zero xn yn) h
  rw[ord_mul x xn yn] at a
  have z:0≤ord x yy:=by unfold yy;rw[ucj];omega
  have r:=red x
  refine ⟨⟨r,?_⟩,by simp⟩
  simp only[Bool.false_eq_true,ite_false]
  unfold xx yy at r a z ⊢
  clear * - r a z
  omega

 have td:4*deg yy≤(4*U+2097152)-2097152:=by omega
 have rd:xx+ν*yy=0∨4*deg (xx+ν*yy)≤(4*U+2097152)-2097152:=by
  simpa only[add_sub_cancel_right] using xd
 obtain ⟨w,sq⟩:=(uh9 (xx*yy)).mp h
 let v2:=w/yy
 have eq2:xx/yy=v2^2:=by
  unfold v2
  rw[div_pow,←sq]
  field_simp
 have normal (x:L):0≤ord x yy:=by unfold yy;rw[ucj];omega
 have n2:v2≠0:=by
  intro z
  have o:=div_ne_zero xn yn
  rw[eq2,z,zero_pow (by decide)] at o
  exact o rfl
 have ord2 (x:L):ord x xx-ord x yy=2*ord x v2:=by
  rw[←ord_div x xn yn,eq2,ord_pow x n2];rfl
 by_cases dv2:∂ v2=0
 case neg =>
  have cap:=uAlN yn eq2 td rd (uABQ A) dv2
  have nc:=pow_ne_zero 2 dv2
  have ny:=pow_ne_zero 2 yn
  refine ⟨true,.two,(∂ v2)^2*yy^2,mul_ne_zero nc ny,?_,uBha xx yy v2 xn yn eq2 dv2,?_⟩
  ·rw[uc8 nc ny,udA yn]
   unfold U at cap;omega
  intro x
  have r:=red x
  have z:=normal x
  have t:=ord2 x
  have l:=ugV x n2 dv2
  simp only[ite_true,utv,true_implies,ord_mul x nc ny,ord_pow x dv2,ord_pow x yn]
  simp only[xx,yy] at r t z ⊢
  clear * - r t z l
  omega
 obtain ⟨v4,sq4⟩:=(uh9 v2).mp dv2
 have eq4:xx/yy=v4^4:=by rw[eq2,sq4,←pow_mul]
 have n4:v4≠0:=by
  intro z
  have o:=div_ne_zero xn yn
  rw[eq4,z,zero_pow (by decide)] at o
  exact o rfl
 have ord4 (x:L):ord x xx-ord x yy=4*ord x v4:=by
  rw[←ord_div x xn yn,eq4,ord_pow x n4];rfl
 by_cases dv4:∂ v4=0
 case neg =>
  have cap:=uAlP yn eq4 td rd (uAVp A) dv4
  have nc:=pow_ne_zero 4 dv4
  have ny:=pow_ne_zero 2 yn
  refine ⟨true,.four,(∂ v4)^4*yy^2,mul_ne_zero nc ny,?_,uBhb xx yy v4 xn yn eq4 dv4,?_⟩
  ·rw[uc8 nc ny,udA yn]
   unfold U at cap;omega
  intro x
  have r:=red x
  have z:=normal x
  have t:=ord4 x
  have l:=ugV x n4 dv4
  simp only[ite_true,utv,true_implies,ord_mul x nc ny,ord_pow x dv4,ord_pow x yn]
  simp only[xx,yy] at r t z ⊢
  clear * - r t z l
  omega
 obtain ⟨v8,sq8⟩:=(uh9 v4).mp dv4
 have eq8:xx/yy=v8^8:=by rw[eq4,sq8,←pow_mul]
 have n8:v8≠0:=by
  intro z
  have o:=div_ne_zero xn yn
  rw[eq8,z,zero_pow (by decide)] at o
  exact o rfl
 have ord8 (x:L):ord x xx-ord x yy=8*ord x v8:=by
  rw[←ord_div x xn yn,eq8,ord_pow x n8];rfl
 by_cases dv8:∂ v8=0
 case neg =>
  have cap:=uAHm yn eq8 td rd (uAGu A) dv8
  have nc:=pow_ne_zero 8 dv8
  have ny:=pow_ne_zero 2 yn
  refine ⟨true,.eight,(∂ v8)^8*yy^2,mul_ne_zero nc ny,?_,uBhc xx yy v8 xn yn eq8 dv8,?_⟩
  ·rw[uc8 nc ny,udA yn]
   unfold U at cap;omega
  intro x
  have r:=red x
  have z:=normal x
  have t:=ord8 x
  have l:=ugV x n8 dv8
  simp only[ite_true,utv,true_implies,ord_mul x nc ny,ord_pow x dv8,ord_pow x yn]
  simp only[xx,yy] at r t z ⊢
  clear * - r t z l
  omega
 obtain ⟨v16,sq16⟩:=(uh9 v8).mp dv8
 have eq16:xx/yy=v16^16:=by rw[eq8,sq16,←pow_mul]
 have n16:v16≠0:=by
  intro z
  have o:=div_ne_zero xn yn
  rw[eq16,z,zero_pow (by decide)] at o
  exact o rfl
 refine ⟨true,.full,1,one_ne_zero,by simp[spatialDegree];omega,True.intro,?_⟩
 intro x
 have t:ord x xx-ord x yy=16*ord x v16:=by
  rw[←ord_div x xn yn,eq16,ord_pow x n16];rfl
 have r:=red x
 simp only[ite_true,utv,true_implies]
 simp only[xx,yy] at r t ⊢
 clear * - r t
 omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionSecond73

section ProofsCompanionHaX73
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
open ProximityPrize.SubmissionBinaryLower.ugQ
private abbrev WD:=Proof.step
private abbrev WS:=Proof.sum
private abbrev JA:=(nG 0x87887a)
private abbrev JB:=(WD 52 (jI 2688405 0x576d1c181d49b513826c30083eba1c31108ddc833aef126d44cbcb7c1219b4c0a044b61a624c261e1736df34c49826d44eb4b3c1a33aec65d0e180b3b80c3c252a0f3f6) (WD 21 (jI 2418067 0x1e1b1c12b53986b821fc0837117a4f3b986b28ddd5140837026abf61636709dcbf36df2c6ce0e61aeb69cdef8106e0e21c0ee5d4e61ae0ceb95) (jI 2557461 0x4dce3c078d4df4d3843fd4cbfc5f19f16a65fe1afa6997b96016997fc3437e2f45e40ca083db6ff45e406fa69d74c58544a65fcd532ff04dfe40a820a99502700f98feb)))
private abbrev JC:=(WD 53 (jI 2688405 0x576d1c181d49b513826c30083eba1c3050225c24237720cebbc49b5132f2df0726b1f61a624c261e1736df34c49826d44eb4b3c19f3aec64336984b3b80c3c252a0f3f6) (WD 21 (nCL 0x1edc671c10fd9af066be19580c718ce32f683921d05dd858e18aee6dfece3acd4f7335e125007c519c707695) (jI 2696724 0x26a31e00cda967823843fe95f3031c06f0cf1f717da2783cf0445a06801d0872e48850c4d358f36ffd9e08ebc3c3e3dda271ac94870c43c30226b1a949dfb81639dab)))
private abbrev JD:=(jI 1197197 0xc0ffd17001a2fd17f382b734feb381aff722e22a80ae2bb829f)
private abbrev JE:=(jI 1210000 0x14f183edd81bba0c785bb931385286abf9430c00c63310e6ec1ec0220195e9)
private abbrev JF:=(nLk 0x15f1bb4ee78863c544e1181aafe50c940318c2e38dd83d80440295e9)
private abbrev JG:=(jI 1209999 0x14f183edda2c783bb951385286abf9430c00c63310e6ec1ec0220195e9)
set_option maxRecDepth 19000
private def bKA:=tree85 WD (fun i=>[JA,JB,JC,JD,JE,JF,JG].getD i JA) (fun i=>[(nPp),((fun t=>jI (t%268435456) (t >>> 28))),(nCL),(nEQ),(nFt),(nQC),(nG2),(nC2),(nCI),(nRI),(nM5),(nDB),(nEx),(nHh),(nAj),(nBi),(nHd),(nMl),(nJp),(nMY),(nMA),(nAm),(nEe),(nAE),(nMx),(nF9),(nER),(nFN),(nM),(nGt),(nMM),(nFT),(nI3),(nI),(nD7),(nG),(nDn),(nGg),(nQN),(nAS),(nHb),(nOw),(nFQ),(nA9),(nHQ),(nCk),(nDq),(nI1),(nDi),(nIz),(nJW),(nIu),(nAt),(nPF),(nK7),(nCG),(nAu),(nLu),(nCu),(nBz),(nLW),(nOl),(nG4),(nEf),(nDp),(nPf),(nCZ),(nBt),(nK8),(nA5),(nOm),(nKa),(nCJ),(nBE),(nA8),(nFF),(nBK),(nIW),(nBC),(nAf),(nFu),(nN6),(nJD),(nLh),(nDD),(nPZ),(nIq),(nIy),(nPE),(nA7),(nFS),(nJQ),(nKv),(nCK),(nJd),(nEk),(nRG),(nM0),(nHK),(nLi),(nFf),(nMz),(nDz),(nQ2),(nHG),(nLz),(nME),(nJE),(nEw),(nC4),(nJP),(nAJ),(nEU),(nLQ),(nC8),(nAV),(nAA),(nRV),(nIp),(nBr),(nBv),(nAr),(nJG),(nO9),(nQ4),(nQx),(nHR),(nQI),(nK9),(nBa),(nBP),(nLJ),(nD4),(nHN),(nHI),(nEo),(nCf),(nAN),(nJh),(nD2),(nGu),(nCO),(nDJ),(nHH),(nBu),(nJX),(nAW),(nCY),(nAo),(nM4),(nMr),(nCl),(nBJ),(nPg),(nJV),(nHO),(nG1),(nLm),(nP0),(nPT),(nOz),(nLG),(nET),(nBF),(nC9),(nQa),(nCE),(nBg)].getD i (nPp)) (nPp) 7 3 8
set_option maxHeartbeats 140000000 in
private theorem uDxp {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rD rE rF fee:ℤ}
 (d3:0≤ i)
 (j:0≤ b)
 (x:0≤ -i+e)
 (b1:0≤ 1-e)
 (B:0≤ H)
 (N:0≤ 1-i-H)
 (b5:0≤ a)
 (I:0≤ a-z)
 (d0:0≤ z)
 (b0:0≤ 1-z)
 (e4:0≤ m)
 (d5:bZAT o g m)
 (C:0≤ k+2*i-m)
 (g5:0≤ -2*d+o)
 (p:0≤ 1+2*d-o)
 (a2:bZDN a d o i)
 (E:0≤ g)
 (t:0≤ yy)
 (q:0≤ -l+2*s-o)
 (L:0≤ k+3*i+T)
 (e5:bZm l i m)
 (A:bZAI o g m a i R)
 (Xh:bZG s yy R T g)
 (W:bZ7 a d o R g i e m)
 (c0:bZq k a R H xr)
 (M:bZj k a R H xr)
 (c2:bZl l a o R g yr)
 (h:bZh l a o R g yr)
 (F:0≤ a-o-yy+R-g+zz)
 (c4:bZF3 a o yy R g zz)
 (d4:bZAR xr yr)
 (J:0≤ 2+yy+v-g)
 (g7:bZBE k s a d o z i b)
 (g0:bZC1 k l s a d o z i b yy H v)
 (G:bZEK k l s a d z i b yy v)
 (a6:bZC5 k s a d z i b yy v)
 (S:0≤ 2-rA)
 (V:0≤ yy+v-g+rA)
 (a3:0≤ 2-rE)
 (g8:0≤ 2-rF)
 (d2:bZAi yr)
 (b6:bZAB d)
 (r5:bZD3 xr rE)
 (h6:bZFO k z)
 (q9:bZCh k a)
 (c3:bZAi rA)
 (n:bZHV yy g rA)
 (P:bZH i)
 (j5:bZEo yy g rA)
 (k7:bZDT d)
 (k1:bZAi rE)
 (v1:bZId R)
 (j6:bZGq R T zz)
 (u8:bZGN R T zz)
 (x9:bZHG R T)
 (y1:bZHk k z)
 (l0:bZEG yy g xr rA rE)
 (ubc:bZC a e i m k z)
 (uo6:bZAo a e i m o)
 (ulW:bZAx a e i m o)
 (ucr:bZR e g o d)
 (ubW:bZBY o d)
 (ub3:0≤ 1-i)
 (plush1:0≤ v-g+yy+zz-xr+rE)
 (plush2:0≤ v-g+yy+zz-yr+rF)
 (uce:bZAd a z)
 (udJ:bZFG k s a d o z i b yy H v)
 (base73_14:0≤ s)
 (base73_18:bZBl R e π₀)
 (base73_19:bZAh T π₀)
 (base73_21:bZAK a i R m)
 (base73_28:bZBJ a o R T g uu)
 (base73_30:bZAC xr yr)
 (base73_31:bZAZ uu zz yr)
 (base73_45:bZDc a e i m)
 (base73_52:bZBr π₀ i a m e)
 (base73_54:bZS R)
 (base73_55:bZn R)
 (base73_64:bZAC g yy)
 (b73:0≤ i-b)
 (bn73:0≤b)
 (z73:0≤1-z)
 (f273:0≤a-o+2*R-T-2*g+uu)
 (f373:0≤-a+o+yy-R+g-zz)
 (t173:0≤xr-yr∨0≤xr)
 (t473:0≤yr-uu∨0≤yr-zz)
 (q73:0≤-s∨0≤-2*s+l+o)
 (m73:0≤-l+2*i∨0≤2*m+2*i-o-2*g-l)
 (sk73:0≤-s∨0≤π₀-4*yy-4*s∨0≤2*d-o-4*T-4*s)
 (red73:0≤e-H)
 (max73:bZKz π₀ i a m e o d)
 (pr73_keep:0≤5*k-2*l-6*s+4*a+7*d-4*z+21*i-1*b+14*yy+6*H+7*v)
 (pr73_r71haX:0≤59*k-42*l-15*s+20*a+34*d-17*o-5*z+244*i-42*b+52*yy+26*v)
 (v073:0≤v-g+yy+rA)
 (r73loA:0≤rA)
 (r73hiA:0≤2-rA)
 (r73loB:0≤rB)
 (r73hiB:0≤2-rB)
 (r73loE:0≤rE)
 (r73hiE:0≤2-rE)
 (extra122:0≤(2)-(k-2*o)∨0≤(k-2*o)-(3))
 (extra123:0≤(-4)-(R)∨0≤(R)-(-3))
 (extra124:0≤(4)-(g-yy-rA)∨0≤(g-yy-rA)-(8))
 (extra125:0≤(32)-(R-T)∨0≤(R-T)-(36))
 (extra126:0≤(-3)-(R)∨0≤(R)-(-2))
 (extra127:0≤(16)-(xr-rE)∨0≤(xr-rE)-(20))
 (extra128:0≤(20)-(xr+uu-rB)∨0≤(xr+uu-rB)-(24))
 (extra129:0≤(28)-(R-T)∨0≤(R-T)-(32))
 (extra130:0≤(0)-(a-z)∨0≤(a-z)-(2))
 (extra131:0≤(-1)-(k-4*d)∨0≤(k-4*d)-(0))
 (extra132:bZLi v)
 (extra133:0≤(8)-(xr+uu-rB)∨0≤(xr+uu-rB)-(12))
 (extra134:0≤(0)-(rB)∨0≤(rB)-(2))
 (extra135:0≤(4)-(xr+uu-rB)∨0≤(xr+uu-rB)-(8))
 (extra136:0≤(0)-(k-4*d)∨0≤(k-4*d)-(1))
 (extra137:0≤(3)-(d)∨0≤(d)-(4))
 (extra138:0≤(0)-(k-2*o)∨0≤(k-2*o)-(1))
 (extra139:bZLi H)
 (extra140:0≤(0)-(k+T)∨0≤(k+T)-(1))
 (extra141:0≤(4)-(v)∨0≤(v)-(5))
 (extra142:0≤(1)-(k-2*o)∨0≤(k-2*o)-(2))
 (extra143:0≤(-5)-(R)∨0≤(R)-(-4))
 (extra144:0≤(24)-(R-T)∨0≤(R-T)-(28))
 (extra145:0≤(-7)-(R)∨0≤(R)-(-6)):
 0≤25*k-50*s+23*a+42*d+4*o-23*z+100*i+74*yy+37*v:=by
 by_contra! bad62
 exact ugQ.sumFalse
  (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 5 (.branch 4 (.leaf a) (.leaf d)) (.branch 6 (.leaf o) (.leaf z)))) (.branch 10 (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))) (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.leaf v))))) (.branch 21 (.branch 17 (.branch 15 (.leaf w) (.branch 16 (.leaf g) (.leaf e))) (.branch 19 (.branch 18 (.leaf m) (.leaf π₀)) (.branch 20 (.leaf xr) (.leaf yr)))) (.branch 25 (.branch 23 (.branch 22 (.leaf uu) (.leaf zz)) (.branch 24 (.leaf rA) (.leaf rB))) (.branch 27 (.branch 26 (.leaf rD) (.leaf rE)) (.branch 28 (.leaf rF) (.leaf fee))))))
  jNH
  (WD 61 (WD 22 (WD 46 (nPp 0x1080fbed1d068ec0c610c1f33307c87c0070048b729a8ce1fcf56e68edcd476) (jI 1598860 0xb80fbea750e2144753ac22bb39a6c016720eace1fce8ee53adca276)) (WD 22 (bKA 0x1697158fba570b2bb12b828d8431892b84958a3185347098e13b4230228c6387fc0cedcc095c10614513d8062964c5601f764549e12694988925e0580bb864236884e1239c9f99dc93024c28a38ec1d81f238e015464f118662519f0a338ada7328ce228ccbb006c60e98e3348c1a804cdb394c70fe5c5bada7bdb4f615c0bab2aeca8107d32c2308cbd8132c18e14a89fe2e380c6385f3ff7a65852944afb00b42c788a03dbac4083e93ceb7024e06217c065018c152393f42de9384c28c7d8049d6383c01e09) (WD 73 (bKA 0xb4b8910c53576631e0257731e02566042630650895c3abc260630020b1ca02500c46dfeaed67c5cfb40fb6d44ec2b8378e38054b69c032788c33128cf8519c56d39d93f094665d80363074c719a460d40266d9ca636ffb69d65c5bada7bdb4f618017ac217117e08b8107d00610e0c8bf5430c0803054428b845333b9c0d88db7d17eb36dbd0060602a8bfb0a009c7b9f300f8041f49f47cc8958310e06f7031c23e096f1bdffccb42f7a4f8030ab1fd805a56404b01e07) (WD 50 (WD 43 (WD 46 (nC2 0x1718e08be93224c988ac07271a54588368788188dc7d8eba4e49898518f6) (jI 1074576 0x5c63821fa4d588ac05272254588368788188dc7d8eba4e49898518f6)) (WD 45 (bKA 0x54a85cd02df225d29e6b5cf2603cdeeac51b5067881d62cc34d6b0d1783fca85fa633f0a41a166978526dffcd6bae949e89fad8717a25eeac5a434eb6f602ec1d63d07f609696a17aa0c054d3832016facf907be8553067c276c1d3f4fc82fd815102a6054cdaff20074e5f08abe836eb8800181e0202b1843bdbc1e095a93137c34d5428350163276691079f19385c4dc1a32624b1250d6b854cf5991482a90fb2d03bed9b5fe9aa833137d7df04ac64e0e4ba0a6c4cd69f581842d40e5ad59181bdfc17e770606352b3ae18ce05c8a59ad3e9f2290b675069140e306028ef61f8f5a6af1a2a45383067030670306736bfc6700d675d74639564520e5db73bb1b01228ac840ce230615aa5b843fdafc33005f814a1c7bc525b04109a064f8c3621490c12a76dffa5bae2268fb0e99e2dc78a15289082b5e061563385f19c84540c4f038f9239e852c2573789a4f2c254540e3c38e043d9ac05e6430de2693ff80068a61978821b7ff038fae473aaa470392f1348a8a3256ba641fb58c043426b21c2ba1e2479ce9eaf7f3c706cea49b0c8640f1361c7061557bf0c63051c40d716a49b051f8b4561b32cdf6f6dffd5efeba6e9ea98c164d49361efb4097e073d5efe01850f590c13da9c95f821fe76449500c6012854af9750167640c914331c2630fe636ff95fad88efcec84c6a4afc1a8545408e0f) (bKA 0x5c96967c30097e92df708c08c485a6efe30d4275682b6cc76010058c0c80795346823c030a50660e6142cf3bfb80c439bbfc920c83f3b89679c87cbb14d26a20b5801bcefc3985012d49b5ff30a068332e832947cee0cf3be3b8b4417168db3b090130af591051db2b9aadcabb3f1c0ffff30a620eb81b18963e1eef4d1382c60d8fb59feb8dabb5fec68c017c0b8e1d8982c4ed95e02bbac5c27ea05ca01c0c29dfa9e3e80ffe0790c7d0a0c828f86a3b48c3491bf300c7051f70ce1020c8dbffbf55ea92a3e870e408722571b04e0077ea0752ea381379c959f101fff80e223033cc8c722244c7375f95ae52b10fc03c12570c4095818f510897b8393939374e2f333c3c43d43c00c47d2f4201ffe88c75e36f9188ea97f0578546a0df36bfc21b82057f8a8ac35e1da073fa0a232cbfc64c0253ac5624f0f10bd8080490f787887a8780188f92d8f076b55d0bf2e04d107156771c797c7f2e15d76c37962c95ac1acef46081cbd34d0541bdb5feae8eedd38b9bae28aeb8a463a0f970eacee5f5dbc9c75f58fe45e17a1e30100921f316192516c869fd26089074992450448691532c86cd0c8a2c9db4ff2f743a3b64124a31f05265a2e46cd6298ff828213039c2fe1c4af0000786054079719e6ac9e21736760d5334428aab112464cdf4df6866f5a8feab1bab27b471c448e954110a1845f4658344c040758b641ef3653c139b4c17d9a0915648aac98fa6890d2ad47f5937653db638e474482090c73ea1c19580cfac501fec194ac1da458bc2b95689f7e157fbd81391d33efc15a0b2e3d55c2c119855c0d9eff145a42bc26b0ee5583692313b9afbfc65c780e55d6350f7ccd04d549464d153610ff27c327ca926d32327e2b8c301d34a1c0997fd243787d126d4ddf147ef045fa07022b057f014851518007a45fd2040b40493a04b3dfe01cb2c091fc081ad1b00d5803038886803f398cf0131456d15ff544c01fff3660b9d8a2b66affa3856a9ab8ee20cd7f2770c4cf31306cb2c773b4d2b8dbff8d30c0bffac06018546a01ec23cdc5d485c2936a74c4593874985521619244c4858599256e096e2dd9afe74c4167cf79d31650059ee2dcd498563e26d2178e2401c5bd60392c2e3b80f3567f0d3fb76289239262b8c7a6449124cda3c6a2926d97f93c34f553ecf9fc712496ec1d0cde36312409feb16077e1144e42d42e01839ca089f61a3186d8680b9ccfd030040236e06bb54028d6382e01ef0f01878c2285a85c03073b334b19ec613ff4924c51934d7cb636a7f98b6c6b94826229896304a482936b18063588637cb9804ec02c1f89e4e6d0299a48ac0621b09ec06d8a9b59fd86f15ca05315d3490c6c4407100eac03018605101e54e0547d27b0f5690e0205a41b0c57a066177a219bc5c3b59fde8dfa570c8283168e59c816186d2c4c20fa401fd62e0d71e463c3d72e50b7d1a09be7a3ee7d7aef125667c36454e2a826f0c885bbb348dc9885bed67f27f1edd04df5e4e302900bc54805e09d76178ef0638f541442dfab5edf06bb5f80fbbab24867fc10f94093f2ba380be903c0ac6973f16387c51b6748a481747a00f100790b640a72e3c228605780d29c88aa03ecc0e18e071f6bc0d09c90c2b2e21067d0c829918fc22b5bc36541a00e212b5bce1fc7fad1a00e2342b2cd4e10829c2121067f142b2c08678d47218e27a70b580fff5787209744a943dd92a894482703778671b6fe71bf84c81460bd8993db2b02556268bf41c2bb39880ffd2143f2157023021c18674d261a0c7058c6b3f5c695dacb24c620b182621b6e81b76cd4761585bb93939331c093a4f043d27c934fb193f2fd15c7cc34395f1c4f4e6be52647c093dc9f127c0b763e17c05780a41ca0a803db8b8447a501514f03ff5401453c84539ad1126933c53e186bcdb7e5035600d47d0c0a010d63453c6c000c02b1180d7981ea5406a96546801eacf74a16c0783ffc8a06c07926039a805938699f80f86f47b6dff4a376d075fe438540fa21d80f1cef504ef5ad11f061fb00be56340af7dcaf8e7dfe95c33ef895e0fdc48982a3f275c67f383dee2578dbfebe5e5c5a1805b0ae801f7c6a3f028fec59f075d517c53974ddcb382260a558c7e964358c712cc12c63336f79e449c210fe2b0db01fe2856636bf13050d9cb21931b125888fbc6b18e36def036f7d41efc0e5ae01df3a80f4acc90803fbb90383530a829fa4086829c48182414cca6bcebf1c29785012c061342818dafea606072c6618cecd885b78d0538d4d7814d7d7df0125b80431d47513e24093dc4087dc517097915c783823b89b46de114e71bb44c7c4793b89ae385c702dfe6077015e02d27262a00f24093dc4087dc517097915c783825b08b8660105207c38bda263e23c9dc4d71c2e3816ff303b80af016939415c07d7c7030a083387ce812fd82ac9064639390f320867d0e7c8a07061f9d020c8daffce8220ceb4063742ca821656d0d220144fa8ca25d179f0097e53358c7c316f0f00e2730638dd7df0d25ab9876061d84c54383d83e00e54a85c2138350291da5a3de3f3c816d7785c34078139f83de170c81615bc7c12810983f99777b25b7606d1e6dffef1faf06f3bbc2e288d00b8452d20c0ef1f81cfb563f88fa4173adaf3fc376b6e4b0ed630640b81b72587e1b856b6b86843077c0ccf9be15086e2fb266dffeb6bd7de8cac21a1edc9629ec805b294b6867075b5e02e85eb20043a1e2479ce9eaf7f3c706d6a49b048640f1360ea49b0c7061557bf0c63051c40d71fc4274561b32cdf6f6dffd5efeba6e9ea98c163d49362efb4097e073d5efe01850f590c13c6a712bf045f676429500c601280676484af97501ccd68331c2630fe636ff4afd6623b99d9118d44afc1a8545702e5d))) (WD 45 (bKA 0xacb12929285682a31b221220cdad1c72fc21fea407166b45bea5c3472f963c5d04ad1e1e7a7c3d181e46232e8fcdb7f36b031cbf5d0ade89f52cd52038651ea5ec0602efc6b020c61620c07c65768bab821fc578930027cc7565121145780e1d097e14c316736dfec075759efbe2bc33a8eae0149a8a65dcba5a5a3d6382ef0ad38a29531c2885807ff255dce8e8bc44a98ca33a0044aee14b68e10dc03b1b0715a7107daf81ed7c6d7e885814a98ebeef4411d17349577aeae8035407d8093d65c8d01ec054aa0f2554e26f0e251744b1a240bf053e890ac4dc35106cf8f3c78486a17c5144e0941d0511682c4ddb5ff1283c4deb9a41648448ab9eeb9c00f39f00626d63e96f292e391f6a5e55f0c1082bceec3cee03e3cf3e58e12f2af09e763733f738e4e70a748f179de01ccbd020dc702f2af36bf82101bcabeb45eee8289c36f18e2d60d6dfbae0ad6d5024e599250079e6bae3818fc29c092275347092b1807fecc47f1986ec3300af8b93ee81842c13f45f89acac0da3ac0e4fb8dafc958c09d4d1d6850b2300ae19b0c7c53879f7056cc6958d80caa2fb0148acb92c03c6fc1c0b48aa10808f9caf31269e03fed5574cd620ccdff970ed081ce7173f0a108f281301b35a0e1da36be4d3c272bced149a337f8cdcae950ebbe073a69a7e0666e605bc093d2609001ebdc703984be944f6ee116080ffd83ae304886558f17b7452ac00538f09b11d282e312d5c1a158142b1b5f8b0413dbbae9ae4558c660ebd6014043f7ec041ab2e4000f134384052aa7399560ca80e369d3eb12aa6119420f206eb0f9a01c7c132b0220011000554cdbfeaa75ae822178ce36d55f3069db61a4b38fe7cc10fe462319df25250a4605f903030894c66dbec707cd6eb7c8c04a00629f3b08853cad0552e76c10ff5c6488879f06da2cd82c23047449607c116466dffed979b229e3571823804214c58077562895f15c63821feec8914c65c05bb03cd0eb2cc6dfec75afdfbb0100228c706150f0ab8e2c05041ff0c43788a8702c32926098041b02c029b7fad6b41cde02ab3b00502cb08603ff0c6087f2750c4a1804ac327049c84a0b1c2b71b1c0c7371f31ad4ef9384c74c7d84329e1f) (WD 46 (bKA 0x2b2c4a4a4a25a8a8e58f843fe40382cfaee198f2c638e24d15849c10ce0b6bfce082c7d7507abb36e086c2bc40419ac4f33e2db88fb821faa3e0a8fc263018e311f65a206e7ba0c9f0b1c29581f31b6fcac047dd64cfb951fba3ee0d42a2b8172e96965f2a5244b27084c03ff5c9c11df801304d50ca8f1592291c515009b4225f01688092c6d7e1302593acef1ea318c97b3f40234f601aa5971b8079e6bae3818fc29c092275347092b1807fecc47f04e1e7c461bb0cc02be2e4fba0610b04fd17e26b2b0368eb0393ee36bf256302753475a142c7c02b8c6c31f7856cc6958d80caa2fb0148acb92c03dbf0381690aa10a272bcc24d3c07fed5574143aec46b103337fe2e1da081ce38b9f828423c502601b35a070ed1b5f934f04e579ad1498f9bfc6372baf073a34d3f0199b9d8093d6609001e5394212c5197089807ff2e383a7f018c19086887888cb2c40a8802b5489e00914a02b1cdafc4c0a32ebd18e443994b7b0cca06d5ec3519784c8e4d751b5bb8108e041f7a1460aa7ce344e849357c46d6eca7b623ed809b9570900a729b95736ff6d6eeb08fee724d5e63068766639e09244f6024d5941f407bdc7ce087e91c123c38c73e65941bc72180c88b8c6dbe63c0f9d675dc91c328030a3e7b08e63d2d4544b9db043fd7183c1c7110f3e0db459b078be49607c116466dffed979b1e9e3611863804214c58077562915f570c7043f6ec1bb8d228c65c0757a0eb2cc6dfe63acbf73761200450c706150f8c38e580a041f7a0b6220fc252658d434e09e120568168146dff65d8ee37034aa7b00622cb08e03c7718c087e93c127d26228c0095c527c8940e3836e1e3818e371f632e9ce49e263518fd8472fe1b) (WD 75 (nAt 0xdec00ffd27898e1f7c2319b001d23c0181b6fe0d42dd5b818fb31f6) (WD 75 (WD 87 (nPF 0x3731810fd275311b1838b84c0c600e819800c0d57d89b8cbd873de0c6b31f6) (WD 54 (bKA 0xb054a8d1e763c08aaa6d86e0e2cf22f85def410aa1d92c861ad86c8c0708c3a3928b7de483224a898b3c8163639b5ff1679076c372e448b334a5bc0d01c229f0bbd3908fac0459e7d60522c2c4880f502e538f9cf8ec63819c3e388c6333b22ed10c03c60a500ed42c6371f7ceb8218c47ce15f3c0c4089606a3514cfbae4a9cc706203c3989060cf2463222098cdd7e5564ae3c2cac0c412a063a8787bde1e038450b50f10b8060e76e661a9c7cfc6087fa4eab123279f8c1afe5e3ed4ff626f197a62f181c6155d2527bd8f031ab120f3b835168149c682aa6ce67a34c22ff8f8359c86498d7899ec78388c2c9e0eff03cd9a9ff001bb39af2781bfc3e820c3c03e20dd07def630100758de77e0a09c9c9c9b04fdc0ff3f0e381ac00818241901f385c6518f9d6cb0e157da93f21983d612180c65933aaec6abe8644f78838eb40c93c28a022858e4c3a186063ac2b1cfde302093eef8ba6c29f040ebe34ff0e7c8262bc4824f81ff46a5c70bd72f8bc24127d745637de764f967c81d3fd89bae933e4e55c281039bc23afc087d37de1b1e7816f022e49823807e1142d44e42e01839dc4ce5ecd57ce9898d84138393c5d81d3ae781c0020720749ab5c5290bbe314f088845c80047355a71d266c7e21957ae68907015eb1178b0148d104c510187d9c4090e4845ce22e16c0390b303b00f2e9c328c7e61c2afb527e43307ac243018cb2671ad8d76355f43227bc41c75a0649e14501142c7261d0c3031d6158e7928c7cc68b24087f6c2280312c998d68d746abe5089ee21a7530cad85100202c61d93011114a1840c6b0a60dc77578386a0cd00bc20a1a350c341da2c45251295bfe30d0765e1a8303ff9a28fb1a65e032d2b7f0d86a09273f26e6675c6dbdfc341d8652b7fdfce2fc73996268a86007451f01dfd40ffd861a8dd80d077815fc0b4d460ae01e5c5ff1c1cfa8b53410c902ffbf63fdf9100f189307f0bfdf43bef84ff7f86cfd70260fe6d7e192015a9a3baa9e31c2e04bd6a5dd28040981902630204c648198e0648c07acfec045eb324900f1b431c0986e374ebe1ba75ca383109ba75c4c8270774ea8223158b74ebc33780e09c458dffe4031c626df026f01caa7e30ac32456413d047067029f8d6027159420407b5140a3fdd719faa07ff8383490b700e3c6b7725258b12263f868cdaaff706d71aefa05198e9215141b40b49f6a57012d58c071f017fe8e16f80ffd982eb8a1837c693c8c38ad897f8577355f8658e36980ac8ef831408a3dfe443e2c7d8049d65c5b01e4888e4531b96ce2fec86000a16412458a80ea0100b1e1600f35cfc820fff20502d57c06f824e0c39a70cc479418a7ced67f7c37f25cabdd59b071c08c03f94eaee07cab158df8db976810fd02ea5d86a2419a784631e831affaec6dda5d5e72cdc0c78018aaaef01f2a80c52c809c03c41f7d262c61f708c19f015437c03e1c4fa13ab40c6031ab1d83236e2f) (bKA 0x54a8e4e4e4d434288c8c3fafa232345726c27fd336caa6463b93023212daadc73fff17a5f0b6cdb5ffc379b5c9bbdd2c7faf8b014069902990cf321813fdf65c104760afe03daa2e4200f70662e5e96e7ee0ff807ffa7fe0cffe29f46bec089ff097c60b11e1a9f6298020becdafffe03fb975e8927fc91bb4127fc5bb6414ffed100c14f5c02f8eb1d143ce3834ffa85c0071b9ffd2045855cb8389fdc1ffc5c0071b9ffd20458503ec5c1c4ffd255c45e73f185081b9e2e8171770411a4dabe65871c79ff70580ccb43f9b5fe7e346c29e0eafc4da800eafc3cea1db9a303f8f01f535603dac2a3a80f78780c2d61143c42e01839e70b9c1a7fd42e2050d9ffe308045b45c1c4fe344b8f01267856bbe2f8d8287e241aa16ef35ff3c1064f50721e39893050f8166bfe17cc1f789996238d7d6d39b2ff8a0dce4b050fccfb5bec2dc206c0e6bfe41b050fc28bccf40e6bfe5ab0d7e3857081b5605eac2e5600f85ac2285c89c03073b74c5a1932f06c20ff2605bbaa8343491bbbc95d63cb816ae2a4f1d34d47f41aaf285836bfd89930a923e4d6caf025d58b84fde1e0229098c167fa381cb090c0f518dca5272a3d47c3e381189b4ff953a9b0307a2f1c0d1c09c418c47b88da310031562da7760767676d23963087fa4ab823264e04d80e05e0cb7f638f06d8d7a1949cd8c0c2b0e137c14144143960c60201839d0a4bb19e96331ba1380691b264b99e9e1ecd57fc1b633f61e804816c0523cc1576d6301cac4a4cea19c63e092192719206ddc472450c05270730cc7f7cfb1e5d300bc024036c049152788c7a2c780adaa024ed2a2b80fd49cce39c69c73820625e0ccaaa2bd79d2f0660cf3849549870e969ec205f3b0706666bfc5cb754537f6a0cda81b2c0179d2b57a24833e354c300c02eb1d03fba3a3a6b098a08b070d37f07f747c8cb03097f60e16a8749ec8902249b17b24baa073c4a2f0e4fa29c09bf153f86c4caff9e06aa7545d883aa5ca7932410ff63e023bac5f4aeb87dfc14ba1c19c08fa2cdff8d50a3e8cf1c0a2317533cb608fdb06057e01468262100fc8f12052f3a2c230affb235361182bc165d12ca4261fa09e04f48597ff790ac8dc591b1b6d4383019a29b79278478cba20554eb19d278c8f0902b87d1611857fe2a26c2305c317740b1484c864be90b2fff870b15318a8c91a26bda1c1a06aa66f0e4f08f1dd00226f58ce91c64784815c3e8b08c2bff151361182e18bba058a4264325e41597ffc3858a98c54669b135ed0e0d035533787278478ee801137ac6748e831e0190aa11e8d2cc177f41b8d635505006379ec25f1a26815cbac1765ffc01dbc345b2ed312ac162d34d9b007278d572534dd603dac263780fb419901d85197f90704ff84600a6277350851fb857d7c73d7f17934cc9630cf0d9b268095b05483f30d49aafec6de3aea6097824428caacf6e3809358a48de43897959f8b1c40f8552a1b037764b1c94482c036386c1aafe956e56bfc05802c15a08ac7b656030ac5245ea1315e54f31c4c413c5528318377496325105636b3fa5372ab9f023008c2b402b1db2a00c560200c2a2900f182fb433cbe0496179a4c91e7bf0c59b5fc58031a52050116817c45e4d512fd98c05b5010059513407906305bf249a491286f802f1be01f0e27c50a62131344018ec6204aa87089de1e030f10b90b5844060e770667963087fa4aa628c9a6be6b1b51fcc5b635ca413114c4b182526f6300c6b010061010c07b0174e2a9f2d25cc67a59e80edd3c019972697b35fff04696498d9c0520131964f0ccc7a04c6039589487d54f96497c4792cda03a93600a65e616d9affec11a5938996028807117383ace2e81c401cac4a42e4c2f70eea0dd41ba9ff33def89f413c82f34df218fa1540afb6b3fbe5bf9ae1806702ce013c9f6dc6e20fcc05d562e0d72e1e964e4dd9c21fe93e0c9fa7d94bd71b63351ffb26dd9d713813385c7854985420549fc526058fc0c7ab15107c2913d589144e14ff15d1735533d13b144e057d2c41be9630418454389e34e6aa432268514cc5affe54e02db9aa9ae14a266938d18a2e51a2afa58e2853760a61d780a9c0758135b0b92403f308855eac9e217132e0b3b55560632cdf067a630da38acbc76f6d47f558dd595d1082d5456aa09110c22a242eda260203ac6340f728b087fa4d5886e20e4e8e2057e6ba6a3fc46d16bd21d30a98f49dec703156020cc222300f1728b087fa4d5886e20e4e8ba052e3a6171351fe2368b5e90e9854c7a4ef63818ab0106612128079173c1041fd8e054cd57003318944b0e99d17c8152f171e1d2a6a3fb80df04bde4698c7a998ec74ee0e070558b07fe4480632818c8ddd021fa4bb53770d89a0d9df08f98c3e606c0824ae35bf62637774bc8f39a91820cd668ae041954073164c6301e57))) (jI 1049996 0x7c3007fe933f708c08c485a6efe30d42756818ecc76))))))))) (WD 41 (bKA 0x5858acb92d2cbd801ff927349c24a82150e00c04304bf375fc38498b00caf231ec1b1a72a907272725a589a12e38a192ab8165c7c4b8e58307dc48ea00c8d43b889df014f035c786b836dfd70f66016fa72971c0b8ab15d6f883efa4c58c3ee11802118b40f827c03e1d3fd6818c063563b0646dd8075cf018e88ed715067aa2288b1daf88ed705087aa833c30ed64adeb0e10f8a89acf446619daf049f0030c0db6fe22885833eea67f450879a47de5a0ee0490bac07818608701e49c7a157f5c121e2d707ae051d82dd2eb219447b8b73fee2edc515c0b710c3a1cae6b8d6242d757b285e3638c0f91f8c4b11a79c32560d4715887546298f07e1b7ff29198f57c89c7f2a57018ab13967de3003ff929a4e1f8068223013505551981b6f9846515242620fcf2c6b074b1d78c00ffe4a649c257411b446026a09231311b7f9846515242620d77963583c57ede9803ffd2765889c60e4f0fe01e54b0e0db10d8f0cc1b6fe602e366938ac41fcf2b1e0635625ab73bd2807fe49f1c60a4f848940f8251e09ca8e50db7e53849e2c60c4bc8c7c18d510557af1801ffc94d270fc034111800c02d4148cdd7cc39242620fcf2c6b0093ac787c03e5a5af18020fc91249ff007aa27a00b05a8248cdd7cc39242620d0f963583753e3a9a59570041f4558c940455bc8820bfe88b8e312380cf23b81b6fdc388ab15983f679171ec25aa7bc60083f244927fc01ea89e80f416a0923375f30e490988343e58d60dd4fa164229b873adc3e0a7826a3d5b7430693624c89311246c704adc125e10c0f94133b09279d8fd00373f2c7583d52e85908a6e1ceb70f829e09a8f565c1f7e44c93098e093cad027a9d7fc81300d772c56012658b0bc07881ffe48924f31e0a6624802405a827acebfe484c41d3f2c6b00a3ac687203d0b2114dc39d6e1f053c1351e27) (WD 52 (WD 22 (WD 46 (jI 1336716 0xc4cc782afa31046303094633620929393fcce462457722576) (jI 1336715 0xc4cc782afa310b08c633e20929393fcce462457722576)) (WD 22 (bKA 0x14169c17329b1c9a20df36c301c141f996a57162c1a204c7065239dff9931ab0415631fd8405fe3713280691d0e39ac2e858e841ea5230a00678a1e8447407dc0e129861409a01d72040fe03b6676bfd4a6f058ec2daf75c585641470580432811dd22b12543fb032d743fb032c84593110fe84ca28e7e837edc82b12b547f385fcb9c87f6043fb08b1e8555be53777601e95961cc07cd4c31f4fc8a951818d74a8c0c6263869b5889510988a31882ddf27c84ae39cbfe99c951812a30056a012a429c3c9b3bb0c2bbfd1804df496fb912826222d393f077248124030263931d804016343501f72c8466ca886cd107c15717e15c5e0ec0c857178a33705d811aeeae2bee414e2180da4016f1a0a96c1311c73bfd8193b86701fb62214e8d5e7ec041cb2c3d80f56a9f248b041f6ac211f6c0d5838445ae073a5f6ac24285ff945f6012358e0ec07ea6e489a820fa0590ce8e302058cde4248604e7397f05f7a05844d42a4f24d7b00b22c788e03d61697060c0701d32f1b1c0b7ee5fa081c0003ed2525fe2910d7930b41984c6c60b1b1818d8e3b5f3761e80dd87a338f47805fe2f12ff17d80a416447101e4874c78df4f0c0336384a2b614560bc14e021486756385456214547b2dbc023ab80aaff0f0c0224ffced7de0a70d9e953d77ec045ab263680f3f20e13cb24e5c157d52550af7003cb30b481456f3455c4a0800f4c49cb9cbf9272ef549547607f80ade78ab79f6022b59018c07d418147f001b02e078d05131b0fab3e105f03e37b04eb9cc0a3f800d81703c682898d87d59f082f8171bd8275ce19) (WD 46 (bKA 0xd4ad3558b07881ffdee4498b10311d80a4e1a46b467c9a9fe243e6ec0cf70b06b1fc020cb201f80f59f8837dac0f09758f2689594830bbd424429c2ffd827fec3dc51309901b3298e5295cd3355f3389a8331f7888522b1e4d098ff37ff68f10a56024f5941e8078b107ff50c8003010f986a121577b3356141395b560da8843e632579aaf8f9d1067c15dcaa1908daaa577b00d02c90ba03c640fffa60188718c2aed92b43ea2fc8143cac7cd57df088338ae174d7ae58052163c4401eb12d2d61605557b55041fea2c965b150bd7ecf1e325df9da7ff12335537f01f0b1b51618380bf01d57cd915602d2c222980fb7a54083eddc8dddd35c6c45c4f34ff953254d3f39bb84f8089054bcd095014858f10c07cc043f318495612a0d42489510be44250fad7097412bb80c61e305c78d47f1e663d6188b50912541351c862b00c4aca8be03db6160c95905045c79574412aa0ac03f34e3c2a00dde1804612d0123a8893eaf022802705ad1570dcd57d39595271e6a2d9e727d5cdc3008694203f8804c1d35450066271fee045cb2c4080f1740d2057637ad64cc21ed97fbccff189fd1e0f33fc6339e58c473cb1d5845a705093ee6a3f593305d60134564cfe1ac99929b4038cb739f7733fc61414800bbff2b1cf2c7315933f702b1596264079e0924080c3962448c2fe6363f98c16ceed18f1300d8f5a1fac304a6e544fe62200e7a2a345e6abe598fb83f98f380e78cd9dda2ebd704aa54d4a6e566866afb81382ca90a03c49e0906339b0e13fbae6f4b10c44e00389206b386c2c5ecf0d282e15282eb466abcd47cc5ec053953f8b0ff08c5ecc5737a5850a49031495314a0be69471bdc0a496508601ecc54ccaa569d2b0a31bb71f92e3f5d12e2a6fc33604fc63d8f032b9a7ff1f194ac9c49db95c4b8ff04afd60314c242c80fb764063c1c4da789b08a26ec20bc9884f0a007d2fac714277c24781239bdcf5df1a8f9ffb4231f2b1364d9c5d8400f0601448417e0833f5020d5951d807aa15753e3c0e030bf95391a6f5cafe54e2cd7b0fd6fb4ef1427971311cef8a7961913c757c39cae829121fe1935aced87f3dd601d37ae57f2a756bed3b86475b017961c3df69de3a28c3f42e087f5815930b94003f995adc831e56b715e67d793e218e23c6e2706431be187a14a1053471a07e6b3ebb4131e56b755e4f0c0c038387e4f8ec77a76954682ce8782552ec1e04405e8dc1dd8322788020046a7f102a85c0404e05201dd40188d282100f2e3c7e61c05f7b05276083f7ba811ad701293be018e426a6c911731b01f55e6abeaf2022f44b08527699ef7c6bb4c9ca4ef35eea010ab7051312a8c7213149df7024059521007941083965513542393dd6da2911bca29abc0810828109075a84ae14047999aaff9ec443b3c226a9380371c1b23a6ae336d143cae8466794810b326aeb8f2cfcbdf1d0540dfe82df8cda40a691c2ca43a13d08ede0df28f2ac9be6abeb585d164df6194865416fc292e108fc7197b2c06521d808b16486d01f03ffa4c8935e149df7734ff015fe022e49845a016858e0a7e0204b1a1c00fac542ac1632258e7d5c22a30a1c3cc2bc9bbfae35b9e295117129aff78eaf9b07c262be1cb2981a85a099308a8c0dc99f351fc83e303ad2de561151ab635b9c5af9b21f1adcf14511c014d50ae884547eb02b361728c078bbf0514a746e7b4f73d8b2783eb212f01111000718ba44c28a52434fbe1a60c331d2e15315c689739a8fbc68040719072dc1dcf6ab212e6c84bc7b1d7d1269fa8117acb91003ca8ab7bf785dedddf3e4d57e2cde1cdeb251371603f5e2c70fef02defb51fcb9167ef37100f4dc2b7ae3df3e1fde0487b05bd7a1f7fac6a66f62f500097bbb5af92d830911111c895382857db40005efcd47f3b15d301a0068c42044031cc3ad7c2d540a0c04735355aa0356b2c3480f73380ff8584262af92501e06bd6fdf48f27c5f4cf42501d067472acdfd0b0e816183157f351f9b40d05af41616ccf10332f8a501e6b7ef89d8ae042fb82bf1f597950af2b0669ce70295dbb9b8f24b59c539cf5d555c363b0703406b58398e891f3035de6a3fb4519a2757ce6366e3c539c5456b7580f630a0da03c4d9495d618eee3c722b877557f094e709b57039c0cc73925780c7c6a3fc1cce0ee63c7c39c54072d6405301ed35eee041f35b00a0cd6dd4eeeae01d39b4ff735b9c6b6186008a851be477f60f993cb4b15ec2041f656437622debeae326205437bf44e1c26f91ed8ccac31c0880bdf9257b086c7eb0b8aaf441b083fc2e64c90b06f9e60bc0ae59e1ed5ff624701f0c41b6dff33d06f361730cff5050590eaa78c57908b8bac5d62e3af3e6041f4fd64115623e7e75d8b5cbe5242e6aff76912cfc2f99a73dce3e7cc9fac250140678429d9e3c583712a2eaf7303ffa4e312024f666263031804c6cff27be47724e1e804207178c9f7012758f10007940ffd36d374463f18e29b77171b1f25784af01fe69ef8e64db1820280625c14f80b424789003d5e31c083e98b21ba17ce5d5bce98f375f5db84c737ff1df31931618480aa018fbc92b5806296404e01e7ff48448b622f666212c362062713e0dc904602c64c6c01c0b1c1a00f2e9696a2f7537c04b44209f841df603be09821e066d870eef85608f203bc42af9c96a70cf9812d17e4372fc06bdf9b5fcb4552b99cc6087d86e5f03e1bf61d983d61e35d71c31f8586ed3958c041f6c31f161bb07311fc2c02be115b260850b9308582fd17e447e8501c9f7806b2b4d4fcea68d52b195300af33618fbcad98c4ac6e0556e7b0137acb11a03cdf81c2d214e2139a78107db95d16b101d55742cdff8439c1073891149c973f06108f22691a03876c040989a9f9caf2a9a7aa66ff99b95d78e746269fc0b43fd88061e4a3c282e98b3d81613e20753221e04ce81521d025241e14807fb8f928ca868d02ef90cc482202d0679aafe99a2b605aa4807f326443ec3605f01f837ec051eb284080fa2f7537c04b44209f841df603be09821e066d870eef85608f203bc42af9c96a70c5ae112d17e4372fc06bdf9b5fcb4552b99cc6087d86e5f03e1bf61dd83d60aab0703a6b2053b098ed2c31da41a42b0630570250374307e06431da1244e91365c60f0d402bf8f85a86b1aafccb2c083fac0b1a90acb43cb9835816b0138aca10203c6da021f8c7e1599ac599a0e9301982a0654c43859b22ccc76cba0a75c448db716256355f1d358048c74aff9b4985ad0c604affd8083964c6f01e57) (WD 23 (bKA 0x909696176ad02581718188d2c5609cd4353e2e26403c29605d95f81232079ac161d93b88bb02ac296058a4d6426532d32d026b0008de159847f8454ddfc6a7c5c4bb02af35f81232afc091d97b422c193fb07602f259729c07ce375636573939391530736450025690256d801463e1796ac796a05142cb59083e5a8972d0da05b168100f3844b51751e1be5abff0032b6c046b2ee8a285e292de0db038082db58f4d9fd0e083fcd12492aaa6e21ccb63fdd450e6c687620c941092e6b15f04c4048ac04018444601f856c0507598080f5dff7eab2ef0435a388a0eb01ff61a3bc59aac7254a7c2283aad80d9b4239b1d1297e912bad24da7d97782a94fdc680378b3336230d1dc0e7b18d1e11492f83c59202be056492e4e80f2a6afd0c097fc98a26ad38a6648f873e3ab0b8ed47f63058d50c8d8c5290427b3f0a5eb10c6f9619a08ff340ffd6d998f94cd3ceb6928acd50a937154ab04da8fa5714ae0e7d52abc0bc03bf506482415f80a3a0a0ba03cfd360f059f5a045c1c6f0e37889cd73e22ef8556c22e35bf36b0559a9cf0b0098df91ae06370123d4516be7700ea53cd2611d01ffc4961a9fc838eaa9c2c899bd7f351f3c6c078d9c7f7a3c6e15cf4027885521e4cde040bec2e3572bd814e520989dadec2a72f29101846b0b671e453874c3fe540ffc5769f9a8f903fe0207fce1257d103ff0978ca00bf5426a46f1840701496f6022b5951e807fe69382cf8483ddc3bb8893589e4d6c2b69a33351f58c067b527827c26ef97181bbb00a02c889603eb9c9c9c8740333c6ccefc840d598999120903fbe3e678307609046a3ff400f407819483b056a01ec0624726bc0413585769ecc6113e49866b1146728d091a18f363f75caa3a86b28c6036429a80f4dafe083ec0280b202380f2af05d7ecb82dd707ff8ee1c9e49d6984e4fd64f5e0b842a8eda7f2e239ec90ec12a3793c1c7c019eb014061315c0789c03fff74029ffc0fff8e0b4bc9ff245e24bfc8fff022344667363f6785a04579e4a581926d8be07cf8066a8b0d1d8550110232084016a94561a7044080ffd4a4ec3eaf2e243c2109100e5d1fb363f185a1450eab961e10d442646330b430876a280321242f4693c9d1c30435c9d809b56548701feab8e086f2fad9e05ff1d1b81004af0ef03fc45a0d98331bfca5b833124657cd47edc1842ef13cab41b353f59432dc198544fe13781ff931e1703781fec0522b264100f4113e930b8c502123432cd47f000f1e71506a105c40281e1c5d810f601065900fc0788c4e028966af4187e0558784788d5eac22b1177d0517a9a0159a9fabee3afe32b57b8115013847e3ddf03847b00f02c88c203d80c032047f32cf91e1b12f04608ad817862453a0db05981e40f2373fbe83c0bc87e5849c127d8049d6545201e80fff604dc0cae26236301894486e3f1597194f453012563b0c3e607cec1dac7274c7817932303834b13639bb4fb7612f26593651a98448e000575fdc3876d09b57fb620d3a4784bc9870a2f89cdd7e24b17651a748fa857611e83651a994d946a766d4f4380d946a760311595268078c1e9c31cac82810c77984af08514034b8984af88a4f931cce6025f24741918e51f2431c6dbe29cd8949f39b095e5612becb9f3833353b0116aca0ea03c81f7db8ec641823185e444a6441319bbf98ccc4add63104ad83236e2d) (WD 72 (jI 1181073 0x6cd8e0abf3d0860ac721288630ecc48f337452b031c0c7373f4accc659edd8f6) (WD 75 (jI 3634582 0x4913263838b070067263944928ceeaef419a03ff7ffa7ef1075f7f01ee3e88720f669e22c96483299951e09bde723c44eedcbe655e5763088b2481884cbf5ccdb7fbd06684b25920f3483d9a72bffd3f7da65fae01081c02f6) (WD 75 (WD 54 (bKA 0x547272725e665a643024f26043e4c85c18d85c127a5354ae187963e6f397808ff7269a31cb1f849e127a56e04ffb80b7014839415c07c14160c60243944101839f224c2921058c620058126114825a4969b9fc5c65f1cb42490988331024c093092537b580401a504e01ee1203151c2fbda58cde951aa87e6229ca396fed7f6a80345c9408939d86728e5be20dc1d530912738906cf32f312e7751905b1c60cdb7e87e6210dc1d53bce0d2e8c256b308e22c1708f0224e743e0d2e8fb050fcc780d5e475ec06eab2e5d00f1f13c2320c0f6bc0b02cdcffe63a0e1585e0300e4fdbf600a05910d407b07fc3800ffe4f9d8faf0f88eb858f8d2b829b90d41b6f8e0a12b098f023e149f039cb863063fb00b02c90a603e34f3958007ff4ce466127fb9f83dc460f22789b6fe0519824fe04812b380ea43f9f521702f7d84d73f38c8c1582cf16e3b041877263d6263d01a011e63d0901e0531e1988fe27cd41e07865a8d829c261eb640404f9aafe0606c07a7720e12a8a2a41ef007400aa2ac3c33f21c57b4e102eb41615137e1137a113789f78244dccf69c44c7c2cd1c89dc13af20c4b21357a07de355f46654160bef9c4a3c5a5c57b4f95bcf601cb5981e807c14160c60243944101839ca989a9b2272a72a148977637023bba29a786f06b1250387137ba3b4b6dfc29117e545571c4c71c9bf1d34f0c75904777b4604a8f00f07ac06958607001e2383836944041f78e4a672d7e9f406cfe85c45112e7c60ac6cec40c407048f1c0ce2e63c1c1ec02c0b242a00f1ab3802822fd5376ac4b020f4ee56d40ebc8bc2ab9535d32af6f01a3fc878ad9b3fef5b6589625e156c51b8dcd548a075ca21a382772b031e1a42c1721b816f024c49621807957d01192509e286dbe059c8d851269e02a846b9cc99bcdc263b3d1367ffc402e370f90c0815f860758028d6443101edd2049f4d60bdeec14d6274126a46560740ec29c14e279ae18de6e7fd9cc6c229c04cc69af42a4117ec28b97d21eefdc09ee12c08f6237e02c05c13c0843bde032e04ce6e7fb8e11c1d8326403dda10c06fd6135c7a1e765814f5701ffa67f3ccff119df330ff0188f7c967367fef6e2e133bf51b471984710e070a67f003fd2267fb1887065c7b00e1aca8d803d69b9c1aab3036a384cb702459382b6dc7d08b7e3da04e6c2404ba784a2320a01e9730039d10944608926f444c45e095a02d36bf56b1ffc3b4fa6037073e1b7bce0100f4b2d11d3f04defe7b403d25c0b4d6589b01e9f51c050425054e87850ed6b1b0b92f5a45651a7d5c234d337ba04011b2090d519b1fceec9ad34e55878868af4c1c97a091590045642f637f069b23b0ada2e04a0b2c4280f649c7069ff50c071b9ffc21c08b0ab970713fb83ff8c071b9ffc21c08b0a07d8b8389fcca52f293821fade2a41e8461c1486483b0f919bbf94ee2dc0e824581108eb145e04dc11ab2011bd8506decd158e01384e9e3a068f43cdb60bd1f31ede0f9b610d1e0de8e3258fe2abcc174f1cfa7039bbf9a3e73a78e086cc02e2dc06a3f88bc5d1eda60a1b3f6351fec045cb2e4200f6a32adb281e17f311071897c461c3278a9836c7edce57ed80f412400e059071785efb31f611dc3cab59bd85f99905d62841bc461821024e2a41b47ed9bbfa1dd68178310110b170dfed4fb00832cb09e03e448630225cdffe606000a12c1209b4d802016342701ec1b537afdaf5c2d52c6a902b18fb9446a827990551720fa1ce58327c713f3bc3462123b040e8758c0dafee4d804f9ec0356b2a3200f1ae519a3a11b1db116e16ab90264272f433ac012c0881dce57c8b5c647c620eb04e5c3f7b02433c2989f53d80120d601ec59319407ad37574e323133303ef92752d1d68153ce91d0c7cdbfed95ac5c60247127d0aff142702ffb247b080afdc0e55da6aa2fbb25e05879bdc21700b8f2a136f0d57c5c8a4f12a845e51358e6002ab09b84a602eb5dc018fd85739ed4556f6e059abe28fe0878f931247e6b778bf625afc98ff04c94517369fee11a4b8326162c1e88b47fb52bc097562c37f3bcd82efb0a7c08e3cb894e349f1538915c94fc1fc36ff6c456b81bc003048c18a1577d98f805d50148595158078de182df617f0331dd714306f881c193c54c48bc97f815d357f8658c090f72ee0be0c50228f4bd98fb0093acb8b203dc1ede0838b1eb612220a36799d0dc4863049104e88c6f12852231acfa18c8972f1041c28639ce47011b2009702a0b84e9bf934f818375807b56587301ec6093e739e13372a17c3622f7c24cd9424d1c9a64c1704c5337813230e353f26450e4b957bf726460130c6be98b9571a61f65f4ec0344b2e3800f234a29ebcf040b0949e087ea4f135c129395ae0331c5d718f61515c06d108bc6d7f9e0b5e72ffc442f1a93c6cc70331ea7b0224f61a5bbe1142e44e42d01839c4f7d49c6dbf5c12f84456611a06b0681a0243c0e142ed164a42b126b0ba11a061452dc11bc52964955f805447f353f38aa6d704be14d61770218eb403f9258521e072a43c0f6104bfc0f11a9d80ac1660a101edec45c58c4630c295898058158024f114e646c463812b36ffc42c4e63c24a8b1165304a767cec26b6f66f7a0807ff27cec7d77e12b89ee0c0f18a04d5cda7e09163e24b071c078164fd5ec0c7f611cbfb04cae2a4d41c203832d274e5592f054523fe1148fe06e878e8a47f124e9c12291f999528e2fa1188ed34f0c3bdc28a47f80af8fa6dff64bc0a4e9e728c25c5b57f155de4f83d5380e90e7b0148acc13803e924d7d2558f4216185c936392603fe6900d813b7591c927512d85365c4c36e6e3f63d4615cc477c05ee0021c424209160ebd6c7a06fe5d807b56587601e49e616be3cc1f2b86c56940e65ea499cc07ffa2db2034d62745b79584e2035f1cd22e08c3f95347c3e067254107e28dcfa4ce62584e3f794a84e8b6cbd16d8daf8f012f33de810795702de05249304e80f34270d197981edd46057f5b12403fec661e45811e0195e3c661f242c3b05197346828cc455d98cbc26057e3bbb036ffb124285877e5a75746330f56330f3a32f012f8e9f067bd3816f027049826407ad0c0bfe8c00ffd267a588e612f94e609388a616188b64bf811405d9b6f8c04e789142a52f7c14b12fe7afb00902cb8b803d6dd32137a8dfcf171fc164bf1c26c3b25f88aa761b8f8a9650dc9621525c2913f125f1c0dd401332e6dbe6fe0954ef1abb82b25f3592fc45c7f96fec08aa3d808356608601e5d) (WD 86 (jI 2098578 0x889380aeae11ac157f3594212be5d6a511cb5982bbc3884a263d334c0780f22cd7fddc8dae5af112740b5a9173596ec79b6) (WD 42 (WD 45 (jI 2696599 0x1303a4107ae57fc8650d3aa106d82dd0b0607c5a3c6a7d886fbfe322858233d5aac5657a8849d283294eb27710a357fe9c4ca1a755401f981fbfe06f8b478a858349a7570163da76) (WD 21 (jI 1340821 0x3bc39eee024f393f23b1103864f88a798b78138277c06004e36df1cb4f15c7809f8bba6c7c04d5) (nAA 0xde847b3c0a4e7cf129c4a2e1c9e2d31b6c093069f823809336dfc22d4e2dc7067859e9d8f009ab))) (WD 57 (jI 1885590 0xc60d27a326e51d70449ae6128eeea1a938e86ad28be013200dc4c323a14569369f3ae4785825d804ee85c250e93d20a4032756) (WD 57 (jI 1705366 0x18c2a4f413e1093750eb8424de3094e7751949cf0d54917c107b05a408fa4369f1d745c2c22ec0477456128d49f20520193b6) (WD 57 (WD 45 (bKA 0xc054655a8786aa4023f2441ed37c1e40d8ec14ec43eaf8dde0a13569cd11cb79e88e5b8a688a3cd7ca48ed87f4de0d6af8dde464bcedc5618524688e5bd717ef00b656a30105de2d605a6c284a00fd138b1556083b5944dede026f6f543b90abb7ec2edf80aa43e79c3f10bb7c6b3c9711a71b9901d3c576fe03fb80d67c9bdbd50ee48906e3907cfc366777ca3d0b8173dd5027059723c079e6bae70c7e2c37681c9f7d4ac601ff6623f9e1bb198057c456cb02142e9842c27e8bf423f42886b2b4d4f8ea68ea56300b78c02bccd863e53879fe2b66612b1b8155b9c0b78147a4b12003cdf8385a4538840e1dba9a780ffb555d3d620ccdff8873841ce4845274b9f850847a1348d1102626a7c72bcd4d3c05bc66ff99b95d2a1d77c39d309a7f02d0fe05bc8375e07) (WD 55 (nIp 0x6f2c01ffa4e7c65c9e2a636f02784868938da7d622b386780741622bde0c6b31f6) (bKA 0x15c54d44dea8012ff5c71571d5b8f17460cbe25dfc7490588f6a3ffcc0fccaa811ccc197c0c440dc5f4d7d602d2c242b80f709819d8c1634c601ffe933c98a526af8e30db7f6304623315526f6300c6b010060f10007af335e0e4f733e020feddf25bbe5a4e54771afaf0d27e2cd86dbfcf88f8703278324c2a141f6220c9eb5bb032bf012bf58bb0dd80d0ce6f1173b1141b5c96b9a113244a9436f8a58350db7fc51b341847b6059f7c8071e076ac4a17e309eeb4107fe17472101e1761e2895abc3a83cb429a9ff06c8306cabad46f1d8a6b78a63f8bc2e82cb1de6b7851bbd62fc2f9c8282dcda9d1b007808fba8082371f41d21d9393d9aa550296f0f202be0d56dabe0d56f92f8355be1be0d56d3d7de3c47f58f8bcc97f12826981714782fb4e0171256cd52a88d2446e9c17c1aad831c8864bd8a96b301ac32913011e750c6b03796162f007f3326654c1be733dad6cf1403835460e67876088f7d8b01e048a98cfe6f9bcdb033ac7d187652b878e224ad997825ae0d04ea558c709d99849fd27abbcd5d922b4ee66e1c5578f8f633fa3f73182633e2eccad11d86130426194812bf0c7ac4f83ec1d5dc58df3778ed71c6e389631a8fc5971abbc563e3ea3623ffc8331775c06b9cb18dc70656c4c40fc80c75629c1731accbdc2e485df6bb39b7d5a2ec7ff960d13bc60718fa5c5246d2874641be4602f780a4ab12a07f60cd33ed7f533357c92f34cc57f250038b1d58586627fdf8a45bb182c7cb81abfa860493589101cbc0e43896dd57494c2cffb758e0086a434687f960140c87313fd21f0526bb49441494712c21d24706438f8c8c64882936ac06ad8506a01e2c093fbb6a23cdbb1186743b9187ccb7e6eacac0958f11f07987ef006626500c382dde042fbbdc147aa02d2b282d00fde666093fb16ac79a95bb1b9b879b8fb21ff081c6b6501943f39995d16215883f8e58804aeb11cf3b03256381c407113c52e4e6f0e258095bb27fec27e236783b1c8de0b795b0038f01895808338909603c749093063be15ea21cb29c6161381ee5c018563c2801fd0215c6e7c1af880b8c1d2b62ffdf3135281945b2806507b8e845a5b102c656024ee1e2200f5ac1bc18aeb88d739a30bc633f4f83b0e305754221f7099636be475962b06e06ea8a01d76012659514007ed6f3df212e05f2e83b83817c2bfe2e52083484591ff42c05b9f87e411f7e0abf9ed16035df8046bd580d53880ae03f798186de37889e296c7378712c02b1c1adc5e264bfd845c46cf076391bcc5801c780c4ac0419c484b01e207ff63d26107ccccfe480c40ceaca0188ecc195c6c4a4ec78c863c095dd8ae1f9afe08c78c09ff72400c20e663f02e0007a88b85e33a96d5de05600815940dc07f1721e3027fdc9003083996fc08370003d445c2f19d4b6aef02b0040aca06e03c462e0ca55a38361c023fc09fd570b82e72958a1012ae63bf8310fe0a080d59820fbe5c0e0155ea4ccce6c4d22207f80ff015f45805fc6c7fe645330a0157d882a45164389211f10318ffd3029806c0a002dba9d21b835dc0502c652031e6259cdd42e2a037665a58e98c425fedd5cc61eec53e92bb3d8edaff18a71f3c62592896e82ddb6560256b012061112c0792a3c0091e261429a1e26d789f25ccbaf73f47839a8fee4282e969ede9b2d738e80c3b8be0f13126cdbf1705cf558b8fdd922a95f348d6eb93241a40f291c402002cb357fe501943ea18688e94124ba964ac546bf7824aac4c59ec0f4b01f2783ffdae193c9101ad714926e80541828a0d80d4ff6382c7a5807ba010696410c6f88b823bd6298ff2024fee6a2336e08882c106044c39acfdc0250f1187291a31a1d1bc0fd80305c20b76042eef570127595150078b4f83423a8a009b00112b825d6fbcca61b14501301ffbca1a0c6a4210ef6a0284747af1d838aaba365f8248e424100280a61b08ef6b2be29a12d48908f28616ec73016a44fb530de0715ecb01592cc13e03e0a0a629d8c1634c601ffedd19887ba29f1b1edd7f9504613313c6156ebe5404aac04018404301ebcc0bd605a6c6703a8f4c4a6364e2d227b07b854f8361b7fec23458298f340f60e75ac701d56240bf4016376f807ffa9964c46d3316f04ca8352e2e3819536ffdf11a25058c1988b4202aef17060702b13de3b0660d2c698c03ffd2679314a4d5f1c6036366bfb1ea31198a2939b180635808030788003f68f4012e519a0052e0fb2b74b1771c665de73ee3826e50362f1e293db432e3b8b73212b94765bf95f4cdb1b1f07d95ba5a3ba581b9a152ddfdaba5f02f4eac7c7dee8e8e99cd5c782565f1372a6653d4e1c6ae9fcd270c6e34dc5c92c4e26e0ee0b0b387814b60cdff6ced0e26e54cca423b58160dc0a70e55a56f6e65601387563bbe71048f04677b4708cafcab87f1d6800510b82df00614910b4078b4c0a04fcd026cbb32e5544417b3b81fff12983d9dc4c09e352bce2e20e2599706ceef1604fe0aed46b3fb32e5544442baf81430f8251395a27d6a889c0958d590221f01bbee22a4e087e9389704dd349e229c94c93770282657ee8d87b972f10af36401a501268e8193ecc7d8547bec06efb88a93821fa4e25c1374d2788a725c64ddc0c5995f90a6c3dcb9788579b200d2809342a0c9f663ec2abdf5808bfd2280fff762004245f121818b8cd8e27a88cde48bf077c1018d4fd0c5333808a1434e44b022f8a2e24e7890dec8bf6191ebb03d20b4b1981d0f489489e8393168276253db8fe427b1e40291e60b35ac6039587ef3c40163769407ffa9964c44e383a662de094664e38795369fd289a973d280b183311684cdc181c0ac4f78ec040ce97b03d93605a6cf51e9894c6c9c5a46b9c54f8361b7fec13ec7a2c14c79a1675ac701d562621713f40f49a5ecc0a49f31291b262d06b98a9e0e0dbff493e8f4506615226c166b58c022b11ddf8988157da9000937f8919158539939a8ff01cf490d712a80622c786a03df24a7261502318360cc66a3fc00c1ec0849b80395a2c2c01e5f))) (WD 47 (bKA 0x54c4d4a2838071a9c60d6b3d14e3055ff3840e708f7e531500c5b0c587302e8a3adb63fe71d8e88875acf149b009f948eb58e19edd9300e9fb0c02d67d63ac97709c8282860c4c72488f042e14cab44e175414083fb75e2e346a3860cc46f54fa55ad9ff2a3c505058e1cd5c5c756877d0c1131c3158d448727e6eb1be47b20e244b3b8f4db9c2b5ef736143a20bab356f83c22b6bfc81d968f3d8a4121f0d146aeede4420d138080f58ae6ffcb3ad83dc44a0de086214dc7450670affcf56995c05b842aa0122dc9660cd7f8a509e127eca2d5d3a44283b8913f7ef870144aac6415f983bcc589214bcf458470affb2369a4ea0af28588f2d333623fc1a8cbd43740f646cb93acd46c394a1df0306f322999e4f81d6330afccf020328d15d6710107fa3c5586da06842c98293976988fe8ac6cbdf88510296eea4609468d6bd10298049eb156439cac453874caf850c06a54052a1a6313bc068c4c47f8314e64c5cac34660f2f07bb00cac46ec5e7c027c9580b4b8a0ba03f3be0f0e2527e39ef6763020ff27f55862cc8eb96fc56718afec7477f6ec636771387238f5f8b02c7f031eac558fe8c931b741a7e4e92c67b80b28809ba62bf22293061fab8de06f87213a1bc803dec2112f90e0ffe301c6e7ff08702440fb170713fb2414144143960c60201839f3049fe16c4aa60b3bcf8589aa09ab3879df14ef619807aa9c353186d137dfda3e7a55c1ce8345bd2101a278080fac5d5bec0ecececb5a575518cf1ef02ddd96264387bbc53ce7c2f0d28b35fe17f70ff0689c1e3d9be2c0caf011bd60286c282880fd49cce798f0c6146391419eaa3e7b1f40b237651f0dc8de29abf0d83094fde29387673ff2342833d547c4fa90b2ec163e912453891f7023eab1b23bba3a3a6b098a08b070d37f07ef47d0cb03097fc048d85d224482564f48932fd1bd9c3cddb9825096d8780b3c52ad7e691d3d14b7338789b81c4dcc47f4ca4ece912a71372afd1a1add00fa100670f2a4e1fed54dce012047ac8a19e24b9c3853fdc0935824562f8d4bd0cc589aa6cae5ae9b13fd2cdd76fd5aecb97b3569c71b31d74c1722ba792e9d602c8c2a3180f663c490af81a2c23857fd91b4d275057942b2b8278854ccd99ff7985646e1ba07b2365c9d6a94a160d02d739b7985ba7f27c0eb19c57b31e1242be068b08e15ff8aa4d27505c3a1623c72c2667ff0f0b1550ae81f1545c9d6691b0e2942c1b02f819bc3c2dd3f92d9758cf1bc858f088856bd745bedc2bffaf50215c22a1c20b5e90b6e7b3bff5ea175ea849043f5ea2e870cd9e1872318572081885b375ea16d7ff26bd7ac07b58547901fed8f007e15132ba33dcc167f08d0050d58f585606265212c22eceff22657bc9f872ec2b8d14121f88c872459e69132b14f5f5df03841508556049ec263c80f2581090003a01b999fc0f041f8d250221c0e17b5600615920c007af078630be748c266157f894490302ced11a9dc5e02351bf17ce9adfee8cb6ed4ee0d230480c2661b45758c70551558bcfdcd1e060a672310c2b4e2b4829502951ab48a06065a122c06950aac9b15826007d135bfe146c1964ce5ee2c45800ceac5e8ced41e318511928a0cf86ed63768146ca7dda25761376838d96295a90cae12664c52902d6ff419fac7c0c464a28d941419f8dda01765635c5f6a0f18c288c945067c376b1bb40a3653eed12bb09bb41c6cb14ad48776892a2a294816b7fa0cfd63e06351d146ca0a0cfc6ed00bb2b1ae2f8d84d4f0a00029f25454edb74c1caa72aa6c7a7116528475412dfffa6e36c2072c9239f1d455381bb3f7801054ed58bb15d6981bd385ceccd73e71338945c393c529cb4c09be2a7e19c6dbf9c967164f86d8110193f6b1e076ac4d89e32a1138403ffd273e7894e25170e4f1698b2607785525b8fe112cf0a9c2cf076c093073d6b1e0135628ba78411e2b10a55e2515b0b6afd9c28769714d02cc9bdd8e6e40e6810a3f7ec31a00d26f7688abcb6f3ffd9c29fbf7544a7a8e446e4d340858e2ae1937bbac37e047d9f80825e6b024d61824c07a8446151696d485cac728d43b0d41c964259bc97052e9bc1a0b24c65abfe65c98c8a4b2190e8b3abab198063358b511c8e09e641f3e83efd51704fb847db27739cfb0c791ddcf220fa3c60123bcdd7e2e44b4111263444203b9c6f7a68278209546287e3f) (bKA 0x54d5419f737012ff6ec56ec51e2d0b0f7717e8d44c15ac17e16e1b6ff714de03b85d8a49f4f2b8173d627c0f5a6e6076767664cc1f4601ffe933c98a521af96be3a3337fd8f5188cb5149052b16300c6b010060f10007c14144160c43960201839d129ebccde05cd8cc0b5b291b0e2d41e99e9e1dab6dff04dbcf5b45a0516f481c703aac4698ee139e117e4013894d9ffe10c04585772e0ea7f4013894d9ffe10c04583e0bb970693fe70c0b176c40fff49d9303717169836c4b840f183e866bfaf6ec4f98076c0b122c41e35ac780c5589b03fd96828a80f223bc0d02ccd7de0fe80b1a6542ca7db58020964c3301ee1390bc22fc8027129b3ffc218091772e0ea7f8247c8027129b3ffc21808fe0bb970753f8a14cdb02d367a994c6c9c5a41b9cbdc1a7c346b6dfd8476814c5ce0cd027039d6b1c07558922ff30b64e7403ea91dc5c2b4ef169d838f69d9269d370a7730ef7a5df143d2f8734966ff92af523bbe69d0d066117f8ef808f3ac06098586a01fa8c9399df037a600fff49e3c60e4f1698db60718730617fb1f4a4fb986ff18b1e06356024ec1e2180f70ed40985bcf145514884ae1b245f32c25719a16f3aadf5ee09f179568a41f67f207e2fc2c232c82df5eec27fea76061fc917cc5df5ef648f3c1a3fd0830b782df17daa72401917cf03509feb027061827807b8c0a4f0e455c5126b79e0d32cb8a3d7558478649c4ee706d95c5237e7c970727c1b1a905847b09fc8a7861ff9e05c23eea32f0527821ff1edc0ba2f58f32fe0a08d989798d8a4420ebf9e38d597683cae9cf49e2cb1ec16123b2dfc72be2bcc6e17ac1ef31b2ecbb66b757c7bd507da60e1da668e57c5391652c7bac7696e397589cee2662956a40811fd5d4bdc58f92afc41afe447c9578a2b6e943035fab65ea3a09c24c765bf8f77af173b899c2454884fcee2662d4bdc295b74b36097aa965f2b14322538628a97bff7ad50097ef7bd605a2c305700ff4d6817be0b3f80868981c82e2cc3fff761df172e640c4ff180ab00616140e007fb16fc2a53c1e4041c535f934a79909469847fe53e34502fe1929cf8b21bc32851a8ea542504502fec2ff24857be94f0f90107c72020e284a34c52817faa2efc30c66e3a18da0bc21fe14601093f93758146b0c14a03c6344e0ce0bc5986ff0337ce10ff9d8d38bbc602ac02058403001e26c4d6598a0dd083ff76004edc850d745edd857b6505235d86fec53efbb742d659c28ba1f59665b7619bbfb0f4470ead726bb75aa4a812231d603dac2a3d00f165c7892e04b3f6e463821fe4638547e5c148290a432a1cb9c05175715ee3b05985f65bfd9ba9c8f473d9d472e3f2f669a206cd7a9b20ab87b8eeb1da57bd89c161407ad9022d47fcf058f51fc9a3e370585d9a0f0bf2e6390e8ff0eb79054f9aafea7cac813f0601ab4e6a8ffa9260320781db558dd29c978404a5c784f7417189c127b2b8084e21a30b1d9e7bc082a074b32ff2131ba5e84045e60338472d084e2427b203d8059165c6501eaf650bc6c7181f23f18962377717e83a8cb5dc363c36a5b6ff28fb10689a34182601b1f6cae03156283a757b285e3638c0f91f8c4b11bbb8bf41d465a261b1e1a8adb7f947d88344d1a0c1300d8fb657018ab141d3ce3840f7fea2009c4a6cfff0860245dcb83a9fd7ac3dc40a4d9606c9c5a41c8cbb41b1c378b6dfd846bf07102c0d7d8295c58e062ac4493e833c7c9803ffe48124eaf84ab40bc7159cb67fffb8a60d9f31ef833036481d4a49e39491838c0315628acf20fbe493b1c44a325404a024c4292a6425f13e40f9373f4ac0c61319a22063d9f3610ca79bd8f085972bf7ab0ba03ffd96cea95fbcd643f86cb6714877e7a86bc77122b6dfe174155fbeea573c54538db790365b3d6abf033d07020c4f58106b0a0f403c986095cbf13c6ca9d4c08fe3c682a13796b971d426f1686e3198360bb8405af6c440859abf9e3654ea6a3196346e9642b97e464c0084838303c5408b96547c01e3f)))))))) (jI 3098005 0xf4d30e09b125f541295af2d200ba9ebce6b00a21bdb304063982781adf173b2b90dd2a56227926f09743db9129425c9d504a36dfeeea708e7657e6781ade5735805b34cb9814fb17f6)))))))) (WD 44 (bKA 0x1e4936540e9873d816f15ec5e1b600e3ae00f7483803170de2ae1de05f5c0f77361f3ddd87185ce15c743682cf80c32ca8b203c42b1c1dcb107a760564b81ffe1181e0638340d808a074915800b3338e0dc30340d2642eb82281dcd87d140efa2ccce948afd69c001f809b16487301eac5859cc4137ed6c29bef7b5601672021ba77102de010091c1580f11c09bdeae237df5d13800bd4f016f006148d09407ad2e08157dd7c39befadd8155820821fa80f78030a4705003d4ce43ccc93c24c59718c3d9a95e2e847d01f4e07de72b83232e5c3e028661cf35804156504901f94f1e456c087e46308c46413a9916038d9c6fd6cb31f995a0904cc463031806303057556c795ac27027a8c157f20fd089222cd879a76e1b9003e981ef00604900ac07e0abf907e84491166c3cd3b70dc801f540f7803024805603ea07013f49d1188d5301ff090cd2b2460ed2b08c501181e70231cd87c62a8c5690788c4f188a26e0a7c06292485701e3a693911886a980ffc2419a56246076958231202301e70118e6c3f1895189690744623c62144dd518bc0314b262d00fac565cb0b096964f4cfa4d198193884f156e6b7fc0c98d209c9304820580b1e90ca87ca4a4a65b0b0b1de6203ff49e9c61631a4f88a78544961e858f84ae9abfe329881f1b49e1e805b30c79cc7d84a9cfbd203ff49e7ef91712fca34d4db7e404859e309e749c282805b0b1f263ec1e507103efc94d2726316471e31b7fe33039d24190016071a58d6012758d0dc07b01ef1203fe93c31e18c58cdefa2e2b8838f8a6a6aff1a848121c1e6761c6549c4f016858fa63c0f78093a4b0b003c44f18cfa99a3f3034ce539f86631a9fdc030c6031e3250394cc180006701707a405a5a3c4801f9113c633ea668fcc0d3394cee6b7f700c318d940e5330600019c05c1e9016968d10007cb4b109363aa4218218239e71095e2a45cd6ff2b192b1a871c843073e02a8055df480c4b4708c03e69b2a98754afa31fd43b4231f01cf3587c128dc04a3735c7f4257faa26fcd6fbc2044a3604a37995f6e2f99dace6b0f113f3873d85193e0a7c08312547301f29292951d1c730c407fe93d38e1318d27c54e0a892c3d0b1f0d70d5ff1c0c724c407c6d2785d005b331de13a7f92aa64846fd680e798329110890c6702a88a26b7ea148129a80afceb8c1214c4cba480f78092a4b09e03eb5594f1f34c772f922bb015d08951a2be8afc6c7eae80c78f5d9efb8c4a824a8b7c821900e103c19495bc294f775e8e3aa09bd3ed6f4dc364dd0e93816e484a6f0cffaf9494f08ab4b284a6353f094c1b7240c75478b2ac21299b3988c406984e9314d937172cc09092eaa6f5e022e59821c078a07dfdd218f8254295131c1d2e0631d438e579adfca912bdef64638bba0c101cc0be75257f0973bc49263e7d46c9827c232439457b9adfe563256364e38d9306ee004b10512fa406a5a344501e324cc7ea46304c48c6394ade6b7f257699c7231838c03180abbd202d0d181e00fb0b0969627a67d26049d098293864f156e6b7fc0c98d209c9304820580b1e9010568f0f407ca4a4a44501f7d6482c988c0b8c2c63c0309370fc1612857687e00c46abe4ad7f1b5921e207130c7f84a9ce89e319f5330299d0f982a6725cfc3318d4fee01863018f19281ca660c0003380b83d202d2d202600f8a278c67d4cc0a6743e60a99c967735bfb80618c6ca07299830000ce02e0f480b4b4708803e5a58e89043c50b635aa52e17ab410dc3438684e1a3bc62c217a08a0ccba0035bfa0c06d2caa0c715e2a2b8604748aae1b78083164c6601eea42565256055f46cc1983a1c109c11ebff0900e13e7cac9b8df31a9fbe609066a7cdc854c3ac017a038f95c1bc2dcdf4c4cf9f6fcdc49641899a2ec15d87ad5ce72486e435bfc783762b1e688b6e7b64451384a8b50bb7e1426b8c4d8fb58dc5f20be684a0928798e74b21621adfe38294c329cbe458e0ca952af00a42c889003ea391298b83c28d9b0f502def06e6043e0a7c02012342901f2a687025cc0144222a7a335e12c605b44ac05a256216895e43642e41f111b9b0fd6895eb777fa43922c0192dc8170593d20524d1e3480f5a5cfc103e509881b9fbb9f9461a95dcd5795dc0c784df9b9e0dcf0f82707829f0f667fe07fedcf09426206e7f6e7e1186a577355e577031e137e6e78fc1383c14f87b33ff26aef56e783281311db9e06e7911866c3f577604dcfdcf03e02e0fa4059da344001e5b) (bKA 0x2b16972a8a038e033e000af9547fa8020fb0083e01920d8979745491eb058c604041e23a7e8396cb67a3fd1b2f956ea80b18cef587a43a7e8a9f0260e9fb0dd217c14fc09c16548501f2d2c34a4a992be2c754ac43101cf3b4c92be6ed6847d00c065616e0d2a359e4af04afccada9d74004112e68fb053e031292a3000f6c3c49a22ba0b1f9a31e112bb04ae04268b25a14fa818361095898fe0cc2f13b98d45605458d7ff06c015d793e8162616134f5b67e01cc5961b407911c6b37099408c04c6061f09286880b18d6ff280634ca080c41b114c4f0093b4808403dc9c9ca0a0a20b0621cb0100c1ce5428d8ec802e763381849e215312e70e4e2d24d3e090077357ff102c74c027b8fb44a62d260cebb1562822fe883b016d9b178aed87602159496d911d1160d8692f885e9a7b825594d5fcb6c816d9a57925414e541442c7620a01f5631d7730f03501c75981c8079537b562e4d8c98b090f2fb1d244b483e1fb224f0ff40899b5ff564db463b3bc7510a3dd0d4225a06c140d8fab798c0758bf4fc4051f77567b44402e6dbf12ee36731184ecaae0571e7cf5403896383701e542889913fb0cca8f4976c6c096ea2efe08fe8aa27c1eb59e78689ddb53fc83413fb4c7a5b2091c7a493cb2cbd41b0eeef32ded602c8c323680fc4544d9e007fe782817b01449c65c378e726d0ec1a90d4fca240a269f08f809c0378568901638d10e7e151569bdd008fa06b88225d04199318a54063e540612a52a6206b24a210038d22dc8e42a04199abf2197040d790833d063b320cf24a0a515ca641080cd0b2c14f80f424c90203d92ce14b4947271153df570c11e7c4b6f018f5b780b433c8a39322db90475f8c45b771ec5ea22934d6791083028e4f370c6a00c62e19c8b6e12db956337815e0732fa9e0a7c09352649101ec18e01ed393542557d4376407ff131040101d9351d6b686533772abe15aa0361f1b081935523764073d8e710c9aa3da42053e045e9243600f3c7841b49ae810d344e16158c2804208218b39bf601c944c2108831488e810a4d87c8ddc0fc8220caca490d1f51c97e17417ba123cd602dc6d3c2e37c106f8311f4171d058e87ad2e1a1a4a2a135bf289209fedf0436942a26518ebf0a94bec2c2d2d0793b62aa1f4ee15b209dc0ce0fa006806d8d77f500d4036cc19b3d3b8018145fa442a4eac54cd5c3d95fec88e4757fb0aa9b92c6e2ba62dae7a33b83980edb7ffec1a78071102272f1235289ae704f21658dc35fc1afcf99613d63351f15e576b912a1eaed70a91dca5df14b38b8f3e8ce307b5fdb6ffb5c1b9602c440c796276e51479e084116977c37060e2ebccdafeb1a213fdc89e7264b4f04f3951162edbb1b6e04d71e8a9dfc75b61c4f5e09545c38f3f8a2eff14279e888b34ffc45872b7f843fcb2ee084894b35c78e2caf98cf3f58105b0b90a03d6f2a30c8f132a30c22eb72ebf884ac111b3aebf8999c6c211acfc618318608958147eebf812d0053a04dfd3baf54073164c6301ff92516305240491afc563018cd4fe30d101e9200b00900b1d20200d1c1c80f29b292ec84bcf55d784326e3f5f84fc917ebf03f5f99487ca976351fbaf06ebda328f7bf5f82af029fd7053f01ec59117c07da5a104f154b685890bf4029432540600e20461acff103881c4c1567ada1d77487945ca9995abb2b791fcaa814f7241d149e8fe0e179f99aeff783680aa0556235d124e08c2c838618347f31d7ac05198545501e795bf23fe552029fb941f45f7d1d307f6e7bb9aeff7e0dd80a08141625b689f7820a2d07c33b06fef32ffd62bb7f37654ce32290b95190828896e7bdf120398777bfa316983f4639f6478d263cd3ff59cc1a060d6c8f23def8def7c18db60e15df32ce7eb020e6141d00799a722ed5cad4572a546c2863f0a2ed9f88bb6782550de8b413f8f76cc3ca9f026a78e1ec4ff9e550de6f22334fff91183ba0e0c85f7c21fe7f94e0d96016550de3a70a7ccaa1bf58137b0b92e03c85a23820a42c9b690748b76a19e5c84d9b90338e774da9c461c77084e0824b14f9aefe4db41c9b68356e3028fc26cdc040349100b6d321366d40a456487a01ee013acf551f9429a5021283bfc2811f9413cb0959e35dfb79816f30334aa23f280c560ab47d20398d1e2980fe00e0002d104287a6a2c71d1108b3141d1101d11213807a20d57ec4c825c2d0e88816202985e901aa69015007ae4ea92440e931cac863353f9db11c92089849f48070b4605a03c9c4e655adaa1a6005b54eb6ac0350a6cb90f9b9a9fd2d39d6d50466709727a406a1a344601e41)))))
  ⟨⟨⟨⟨⟨⟨d3,⟨j,x⟩⟩,⟨⟨b1,B⟩,⟨N,b5⟩⟩⟩,⟨⟨⟨I,d0⟩,⟨b0,e4⟩⟩,⟨⟨d5,C⟩,⟨g5,p⟩⟩⟩⟩,⟨⟨⟨⟨a2,E⟩,⟨t,q⟩⟩,⟨⟨L,e5⟩,⟨A,Xh⟩⟩⟩,⟨⟨⟨W,c0⟩,⟨M,c2⟩⟩,⟨⟨h,F⟩,⟨c4,d4⟩⟩⟩⟩⟩,⟨⟨⟨⟨J,⟨g7,g0⟩⟩,⟨⟨G,a6⟩,⟨S,V⟩⟩⟩,⟨⟨⟨a3,g8⟩,⟨d2,b6⟩⟩,⟨⟨r5,h6⟩,⟨q9,c3⟩⟩⟩⟩,⟨⟨⟨⟨n,P⟩,⟨j5,k7⟩⟩,⟨⟨k1,v1⟩,⟨j6,u8⟩⟩⟩,⟨⟨⟨x9,y1⟩,⟨l0,ubc⟩⟩,⟨⟨uo6,ulW⟩,⟨ucr,ubW⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨ub3,⟨plush1,plush2⟩⟩,⟨⟨uce,udJ⟩,⟨base73_14,base73_18⟩⟩⟩,⟨⟨⟨base73_19,base73_21⟩,⟨base73_28,base73_30⟩⟩,⟨⟨base73_31,base73_45⟩,⟨base73_52,base73_54⟩⟩⟩⟩,⟨⟨⟨⟨base73_55,base73_64⟩,⟨b73,bn73⟩⟩,⟨⟨z73,f273⟩,⟨f373,t173⟩⟩⟩,⟨⟨⟨t473,q73⟩,⟨m73,sk73⟩⟩,⟨⟨red73,max73⟩,⟨pr73_keep,pr73_r71haX⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨v073,r73loA⟩,⟨r73hiA,r73loB⟩⟩,⟨⟨r73hiB,r73loE⟩,⟨r73hiE,bad62⟩⟩⟩,⟨⟨⟨extra122,extra123⟩,⟨extra124,extra125⟩⟩,⟨⟨extra126,extra127⟩,⟨extra128,extra129⟩⟩⟩⟩,⟨⟨⟨⟨extra130,extra131⟩,⟨extra132,extra133⟩⟩,⟨⟨extra134,extra135⟩,⟨extra136,extra137⟩⟩⟩,⟨⟨⟨extra138,extra139⟩,⟨extra140,extra141⟩⟩,⟨⟨extra142,extra143⟩,⟨extra144,extra145⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 18000000 in
theorem r73haX (r:Cell .ha o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ha k l s a d o i b yy P R H T v)
 (det0:umA .ha false (k+4*H) o l a g yy R T v fee):
 0≤25*k-50*s+23*a+42*d+4*o-23*(a%2)+100*i+74*yy+37*v:=by
 have r0:=r.data.site
 have r3:=r.bs
 have r5:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have r8:=r.data.wronskian
 have r9:=r.data.plane
 have r10:=r.data.plane_upper
 have r11:=r.data.determinant
 have r12:=r.data.companion
 have r13:=r.data.source
 have r15:=r.data.second_source
 have r17:=r.data.denominator
 have r18:=r.data.second_factor
 have r19:=r.data.second_wronskian
 have r20:=r.data.polar
 have r21:=r.data.polar_lower
 have r22:=r.data.leading_odd
 have r23:=r.data.quartic
 have r24:=r.data.fourth
 have r25:=r.data.second_companion
 have r26:=r.data.parity37
 have r27:=r.g0
 have r28:=r.g1
 have r29:=r.node
 have r30:=r.par
 have r31:=r.s0
 have r32:=r.ke
 have r33:=r.boost
 have r34:=r.h0
 have r35:=r.hc
 have r38:=r.tp
 have r39:=r.ro
 have r40:=r.one
 have r41:=r.sharp
 have r42:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain ⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl
 obtain ⟨J,W,je,we,op⟩:=loc_old r.raw rfl
 simp only[Tag.route,Route.point] at op
 obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain ⟨pa,pc⟩:=old₁ true
 obtain ⟨pb,pd⟩:=old₁ false
 simp only[Tag.route,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,uey] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,⟨ng,nh,ni,nj,nk⟩,nl⟩:=he
 subst zd
 have prev67:=r67haX r pr det0
 have det73:=det0
 obtain ⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=det0
 rw[show x₀=xr by lia,show y₀=yr by lia,show u₀=uu by lia,show z₀=zz by lia] at det
 simp only[ujk,Bool.false_eq_true,if_false,if_true] at det
 obtain ⟨a₀,a₁,a₂,a₃⟩:=det
 refine uDxp (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr+uu)%4)) (rD:=((R-T+xr+uu)%4)) (rE:=((xr)%4)) (rF:=((yr)%4)) (fee:=fee) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;lia
 ·clear * - r3;lia
 ·clear * - r0;lia
 ·clear * - r0;lia
 ·clear * - r34;lia
 ·clear * - r35;lia
 ·clear * - r5;lia
 ·clear * - r5;lia
 ·clear * - ;lia
 ·clear * - ;lia
 ·clear * - r9;lia
 ·clear * - r10 r8;lia
 ·clear * - r11;lia
 ·clear * - r15 r18;lia
 ·clear * - r15 r18;lia
 ·clear * - r18 r44 r6 r7;lia
 ·clear * - r27;lia
 ·clear * - r17;lia
 ·clear * - r45;lia
 ·clear * - r38;lia
 ·clear * - r10 r12 r8 r9;lia
 ·clear * - r20 r8;lia
 ·clear * - r18 r25 r43;lia
 ·clear * - r18 r19 r41 r43 r8;lia
 ·clear * - ex;lia
 ·clear * - ex;lia
 ·clear * - ey;lia
 ·clear * - ey;lia
 ·clear * - ez;lia
 ·clear * - ez;lia
 ·clear * - ty;lia
 ·clear * - ex ey je op we;lia
 ·clear * - previous;lia
 ·clear * - pa;lia
 ·clear * - pc;lia
 ·clear * - pe;lia
 ·clear * - na nb nc nd ne nf;lia
 ·clear * - ex ey je op we;lia
 ·clear * - na nb nc nd ne nf;lia
 ·clear * - na nb nc nd ne nf;lia
 ·clear * - nd;lia
 ·clear * - ;lia
 ·clear * - na nb nc nd ne nf;lia
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;lia
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;lia
 ·clear * - na nb nc nd ne nf;lia
 ·clear * - na nb nc nd ne nf;lia
 ·clear * - ;lia
 ·clear * - na nb nc nd ne nf;lia
 ·clear * - ;lia
 ·clear * - na nb nc nd ne nf;lia
 ·clear * - ex ey je na nb nc nd ne nf op we;lia
 ·clear * - ex ey je na nb nc nd ne nf op we;lia
 ·clear * - ex ey je na nb nc nd ne nf op we;lia
 ·clear * - ex ey je na nb nc nd ne nf op we;lia
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;lia
 ·clear * - ex ey je na nb nc nd ne nf op we;lia
 ·clear * - r26 r32 r0 r11;lia
 ·clear * - r26;lia
 ·clear * - r26;lia
 ·clear * - r29 r44 r18 r0;lia
 ·clear * - ;lia
 ·clear * - r0;lia
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;lia
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;lia
 ·clear * - ;lia
 ·clear * - prev67;lia
 ·clear * - r31;lia
 ·clear * - r39;lia
 ·clear * - r24;lia
 ·clear * - r10 r21 r8 r9;lia
 ·clear * - eu;lia
 ·clear * - tz;lia
 ·clear * - tu;lia
 ·clear * - r26;lia
 ·clear * - r23 r6;lia
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;lia
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;lia
 ·clear * - red;lia
 ·clear * - r3;lia
 ·clear * - r3;lia
 ·clear * - ;lia
 ·clear * - eu;lia
 ·clear * - ez;lia
 ·clear * - tx ty tz;lia
 ·clear * - tu tv tw;lia
 ·clear * - r47;lia
 ·clear * - r8 r12;lia
 ·clear * - r18 r25;lia
 ·clear * - hh;lia
 ·clear * - r23 r7 r44 r18;lia
 ·exact uDBu r pr det73
 ·exact r71haX r pr det73
 ·clear * - op;lia
 ·lia
 ·clear * - na nb nc nd ne nf;lia
 ·lia
 ·clear * - na nb nc nd ne nf;lia
 ·lia
 ·clear * - na nb nc nd ne nf;lia
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;lia
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;lia
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;lia
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;lia
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;lia
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;lia
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;lia
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;lia
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;lia
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;lia
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;lia
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;lia
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;lia
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;lia
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;lia
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;lia
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;lia
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;lia
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;lia
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;lia
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;lia
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;lia
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;lia
 ·clear * - r32 r30 r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;lia
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionHaX73
