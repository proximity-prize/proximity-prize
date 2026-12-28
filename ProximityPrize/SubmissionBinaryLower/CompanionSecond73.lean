import ProximityPrize.SubmissionBinaryLower.TableDigits75
import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.CompanionHaX67
import ProximityPrize.SubmissionBinaryLower.CpBoost62
import ProximityPrize.SubmissionBinaryLower.IntSum67
import ProximityPrize.SubmissionBinaryLower.CpNative60
import ProximityPrize.SubmissionBinaryLower.NativeCompanionSite6432
import ProximityPrize.SubmissionBinaryLower.CompanionHaXBase72
import ProximityPrize.SubmissionBinaryLower.CompanionHaXAlt71
import ProximityPrize.SubmissionBinaryLower.IntSum73
import ProximityPrize.SubmissionBinaryLower.CompanionCharge70
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower (n75)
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
local notation "∂" => xmE
local notation "deg" => xdc
attribute [local irreducible] Ndom
private theorem a7 (u:G) (un:u≠0) (e:∀x:L,ord x u%2=0) :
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
 have nonneg:0<=∑ x∈s,ord x m:=by
  apply Finset.sum_nonneg
  intro x _
  unfold m
  rw[ord_div x nd un]
  have l:=ugV x un nd
  rw[e x] at l
  omega
 rw[ujp _ _ Finset.subset_union_left Finset.subset_union_right] at nonneg
 exact (not_lt.mpr nonneg) neg
private theorem a8 (u:G) (un:u≠0) (e:∀ x:L,ord x u%4=0): ∃ v:G,u=v^4:=by
 obtain ⟨v,h⟩:=a7 u un (by intro x;have t:=e x;omega)
 have vn:v≠0:=by intro z;apply un;rw[h,z,zero_pow (by decide)]
 obtain ⟨w,hw⟩:=a7 v vn (by
  intro x
  have t:=e x
  rw[h,ord_pow x vn] at t
  omega)
 exact ⟨w,by rw[h,hw,←pow_mul]⟩
private theorem a9 (u:G) (un:u≠0) (e:∀ x:L,ord x u%8=0): ∃ v:G,u=v^8:=by
 obtain ⟨v,h⟩:=a7 u un (by intro x;have t:=e x;omega)
 have vn:v≠0:=by intro z;apply un;rw[h,z,zero_pow (by decide)]
 obtain ⟨w,hw⟩:=a8 v vn (by
  intro x
  have t:=e x
  rw[h,ord_pow x vn] at t
  omega)
 exact ⟨w,by rw[h,hw,←pow_mul]⟩
private theorem ab (u:G) (un:u≠0) (e:∀ x:L,ord x u%16=0): ∃ v:G,u=v^16:=by
 obtain ⟨v,h⟩:=a7 u un (by intro x;have t:=e x;omega)
 have vn:v≠0:=by intro z;apply un;rw[h,z,zero_pow (by decide)]
 obtain ⟨w,hw⟩:=a9 v vn (by
  intro x
  have t:=e x
  rw[h,ord_pow x vn] at t
  omega)
 exact ⟨w,by rw[h,hw,←pow_mul]⟩
def upC (n g z cost r t u:ℤ):Prop:=
 let w:=u-t-z
 (g-z)%n=0/\g-z-(g-z)%(2*n)+2*z<=cost/\
 w%n=0/\w-w%(2*n)+2*z<=cost/\
 -max 0 (-u)-t-z-(-max 0 (-u)-t-z)%(2*n)+2*z<=cost
def u1V (n:ℤ) (g z cost:G):Prop:=
 ∀ R T:G,R≠0->T≠0->z*R+g*T≠0->(∀ x:L,(ord x R-ord x T)%(2*n)=0)->
 ∀ x:L,upC n (ord x g) (ord x z) (ord x cost) (ord x R) (ord x T) (ord x (z*R+g*T))
theorem z3x (g z v74:G) (gn:g≠0) (zn:z≠0) (eq:g/z=v74^1) (dy:∂ v74≠0):
 u1V 1 g z ((∂ v74)^1*z^2):=by
 intro R T rn tn un ht x
 obtain ⟨p,ep⟩:=a7 (R/T) (div_ne_zero rn tn) (by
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
 clear*-h h0 h1 h2
 omega
theorem z3y (g z v74:G) (gn:g≠0) (zn:z≠0) (eq:g/z=v74^2) (dy:∂ v74≠0):
 u1V 2 g z ((∂ v74)^2*z^2):=by
 intro R T rn tn un ht x
 obtain ⟨p,ep⟩:=a8 (R/T) (div_ne_zero rn tn) (by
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
 clear*-h h0 h1 h2
 omega
theorem z3z (g z v74:G) (gn:g≠0) (zn:z≠0) (eq:g/z=v74^4) (dy:∂ v74≠0):
 u1V 4 g z ((∂ v74)^4*z^2):=by
 intro R T rn tn un ht x
 obtain ⟨p,ep⟩:=a9 (R/T) (div_ne_zero rn tn) (by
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
 clear*-h h0 h1 h2
 omega
theorem z3A (g z v74:G) (gn:g≠0) (zn:z≠0) (eq:g/z=v74^8) (dy:∂ v74≠0):
 u1V 8 g z ((∂ v74)^8*z^2):=by
 intro R T rn tn un ht x
 obtain ⟨p,ep⟩:=ab (R/T) (div_ne_zero rn tn) (by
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
 clear*-h h0 h1 h2
 omega
theorem z3B (g z:G) (gn:g≠0) (zn:z≠0) (nz:∂ (g*z)≠0):
 u1V 1 g z (∂ (g*z)):=by
 have eq:∂ (g*z)=∂ (g/z)*z^2:=by
  rw[show g*z=(g/z)*z^2 by field_simp,ugO,uhJ,mul_zero,add_zero]
 have h:∂ (g/z)≠0:=by intro u;apply nz;rw[eq,u,zero_mul]
 rw[eq]
 simpa using z3x g z (g/z) gn zn (by simp) h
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
 unfold NativeAlphaData.secondG k3u
 calc
  _=u*(inv*C A.gamma)*B.num+v*B.den:=by ring
  _=_:=by rw[unit,mul_one,h]
private theorem uAk8 (x:L) (p q:K[X]) (pn:p≠0) (qn:q≠0)
  (h:IsCoprime p q):ord x (ext (planeMap p))=0\/ord x (ext (planeMap q))=0:=by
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
private theorem ai {R T ν h:G} {b:ℤ}
  (tn:T≠0) (eq:R/T=h^4)
  (td:4*deg T<=b-2097152)
  (rd:R+ν*T=0\/4*deg (R+ν*T)<=b-2097152)
  (low:∃ a:G,deg (ν+a^8)<8) (dn:∂ h≠0) :
  4*deg ((∂ h)^4)<=b-2097152-4*deg T:=by
 obtain ⟨a,ha⟩:=low
 let v:=h+a^2
 have dv:∂ v=∂ h:=by unfold v;rw[ufR,uhJ,add_zero]
 have vn:v≠0:=by
  intro z;apply dn;rw[←dv,z]
  exact (uh9 _).mpr ⟨0,by simp⟩
 have cap:deg (v^4)<=max 7 ((b-2097152-4*deg T)/4):=by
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
private theorem aj {R T ν h:G} {b:ℤ}
  (tn:T≠0) (eq:R/T=h^2)
  (td:4*deg T<=b-2097152)
  (rd:R+ν*T=0\/4*deg (R+ν*T)<=b-2097152)
  (low:∃ a:G,deg (ν+a^4)<4) (dn:∂ h≠0) :
  4*deg ((∂ h)^2)<=b-2097152-4*deg T:=by
 obtain ⟨a,ha⟩:=low
 let v:=h+a^2
 have dv:∂ v=∂ h:=by unfold v;rw[ufR,uhJ,add_zero]
 have vn:v≠0:=by
  intro z;apply dn;rw[←dv,z]
  exact (uh9 _).mpr ⟨0,by simp⟩
 have cap:deg (v^2)<=max 3 ((b-2097152-4*deg T)/4):=by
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
private theorem uw7 (u v:K[X]):(u*v).natDegree<=u.natDegree+v.natDegree:=natDegree_mul_le
private theorem u6E (u v:K[X]):(u+v).natDegree<=max u.natDegree v.natDegree:=natDegree_add_le _ _
private theorem uAGu {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  : ∃ h:G,deg (ext (planeMap A.nu)+h^16)<16:=by
 obtain ⟨l,m,_,bound,_,split⟩:=usP 6 (by decide)
 change l.natDegree<64 at bound
 change Ndom=l+m^64 at split
 let P:=(C A.gamma)^4*((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
 have sd:P.natDegree<=2:=by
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
  simp[xdc]
 rw[uec jK _ (show planeMap (A.nu+m^16)≠0 from fun hz=>z ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using hz))),spatialDegree_algebraMap]
 exact_mod_cast sm
private theorem uAHm {R T ν h:G} {b:ℤ}
  (tn:T≠0) (eq:R/T=h^8)
  (td:4*deg T<=b-2097152)
  (rd:R+ν*T=0\/4*deg (R+ν*T)<=b-2097152)
  (low:∃ a:G,deg (ν+a^16)<16) (dn:∂ h≠0) :
  4*deg ((∂ h)^8)<=b-2097152-4*deg T:=by
 obtain ⟨a,ha⟩:=low
 let v:=h+a^2
 have dv:∂ v=∂ h:=by unfold v;rw[ufR,uhJ,add_zero]
 have vn:v≠0:=by
  intro z;apply dn;rw[←dv,z]
  exact (uh9 _).mpr ⟨0,by simp⟩
 have cap:deg (v^8)<=max 15 ((b-2097152-4*deg T)/4):=by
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
 | two|four|eight|full
def utv (tier:SecTier73) (g z cost:ℤ):Prop:=
 match tier with
 | .two => g%2=0/\z%2=0/\g-g%4<=cost
 | .four => g%4=0/\z%4=0/\g-g%8<=cost
 | .eight => g%8=0/\z%8=0/\g-g%16<=cost
 | .full => g%16=0/\z%16=0
def kYd (flat:Bool) (tier:SecTier73) (g z cost:G):Prop:=
 if flat then match tier with
 | .two => u1V 2 g z cost
 | .four => u1V 4 g z cost
 | .eight => u1V 8 g z cost
 | .full => True
 else u1V 1 g z cost
theorem kYe {D:ubN} {s:ubh D}
 {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
 (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
 (Gnz:A.secondG B≠0):
 ∃ (flat:Bool) (tier:SecTier73) (cost:G),cost≠0/\
   deg cost<=(max B.num.natDegree B.den.natDegree:ℤ)+B.den.natDegree/\
   kYd flat tier (ext (planeMap (A.secondG B))) (ext (planeMap B.den)) cost/\
   ∀ x:L,let g:=ord x (ext (planeMap (A.secondG B)))
         let z:=ord x (ext (planeMap B.den))
         ((g=0\/z=0)/\(if flat then (g-z)%2=0/\g%2=0
          else g-(g-z)%2<=ord x cost/\g-g%2<=ord x cost))/\
         (flat=true->utv tier g z (ord x cost)):=by
 let U:ℤ:=max B.num.natDegree B.den.natDegree
 let xx:=ext (planeMap (A.secondG B))
 let yy:=ext (planeMap B.den)
 let ν:=ext (planeMap A.nu)
 have gn:=Gnz
 have xn:xx≠0:=(_root_.map_ne_zero ext).mpr (nz69 _ gn)
 have yn:yy≠0:=(_root_.map_ne_zero ext).mpr (nz69 _ B.den_ne)
 have rel:xx+ν*yy=ext (planeMap (C A.gamma*B.num)):=by
  unfold xx yy ν NativeAlphaData.secondG k3u
  simp only[map_add,map_mul]
  rw[add_comm (_+_),←add_assoc,CharTwo.add_self_eq_zero,zero_add]
 have red (x:L):ord x xx=0\/ord x yy=0:=uAk8 x _ _ gn B.den_ne (cop69 A B)
 have yd:deg yy=B.den.natDegree:=by
  unfold yy;rw[uec jK _ (nz69 _ B.den_ne),spatialDegree_algebraMap]
 have ud:4*deg yy<=4*U:=by unfold U;omega
 have xd:xx+ν*yy=0\/4*deg (xx+ν*yy)<=4*U:=by
  rw[rel]
  by_cases z:planeMap (C A.gamma*B.num)=0
  ·left;rw[z,map_zero]
  right
  rw[uec jK _ z,spatialDegree_algebraMap]
  have v:natDegree (C A.gamma*B.num)<=(C A.gamma).natDegree+B.num.natDegree:=natDegree_mul_le
  rw[natDegree_C] at v
  unfold U;omega
 by_cases h:∂ (xx*yy)=0
 case neg =>
  have q:=YJP xx yy ν (4*U) yn (ext_deriv (nu_low A)) ud xd h
  refine ⟨false,.two,_,h,by unfold U at q;omega,z3B xx yy xn yn h,?_⟩
  intro x
  have a:=ugV x (mul_ne_zero xn yn) h
  rw[ord_mul x xn yn] at a
  have z:0<=ord x yy:=by unfold yy;rw[ucj];omega
  have r:=red x
  refine ⟨⟨r,?_⟩,by simp⟩
  simp only[Bool.false_eq_true,ite_false]
  unfold xx yy at r a z ⊢
  clear*-r a z
  omega
 have td:4*deg yy<=(4*U+2097152)-2097152:=by omega
 have rd:xx+ν*yy=0\/4*deg (xx+ν*yy)<=(4*U+2097152)-2097152:=by
  simpa only[add_sub_cancel_right] using xd
 obtain ⟨w,sq⟩:=(uh9 (xx*yy)).mp h
 let v2:=w/yy
 have al:xx/yy=v2^2:=by
  unfold v2
  rw[div_pow,←sq]
  field_simp
 have normal (x:L):0<=ord x yy:=by unfold yy;rw[ucj];omega
 have n2:v2≠0:=by
  intro z
  have o:=div_ne_zero xn yn
  rw[al,z,zero_pow (by decide)] at o
  exact o rfl
 have ord2 (x:L):ord x xx-ord x yy=2*ord x v2:=by
  rw[←ord_div x xn yn,al,ord_pow x n2];rfl
 by_cases dv2:∂ v2=0
 case neg =>
  have cap:=aj yn al td rd (YJK A) dv2
  have nc:=pow_ne_zero 2 dv2
  have ny:=pow_ne_zero 2 yn
  refine ⟨true,.two,(∂ v2)^2*yy^2,mul_ne_zero nc ny,?_,z3y xx yy v2 xn yn al dv2,?_⟩
  ·rw[uc8 nc ny,udA yn]
   unfold U at cap;omega
  intro x
  have r:=red x
  have z:=normal x
  have t:=ord2 x
  have l:=ugV x n2 dv2
  simp only[ite_true,utv,true_implies,ord_mul x nc ny,ord_pow x dv2,ord_pow x yn]
  simp only[xx,yy] at r t z ⊢
  clear*-r t z l
  omega
 obtain ⟨v4,sq4⟩:=(uh9 v2).mp dv2
 have am:xx/yy=v4^4:=by rw[al,sq4,←pow_mul]
 have n4:v4≠0:=by
  intro z
  have o:=div_ne_zero xn yn
  rw[am,z,zero_pow (by decide)] at o
  exact o rfl
 have ord4 (x:L):ord x xx-ord x yy=4*ord x v4:=by
  rw[←ord_div x xn yn,am,ord_pow x n4];rfl
 by_cases dv4:∂ v4=0
 case neg =>
  have cap:=ai yn am td rd (YJR A) dv4
  have nc:=pow_ne_zero 4 dv4
  have ny:=pow_ne_zero 2 yn
  refine ⟨true,.four,(∂ v4)^4*yy^2,mul_ne_zero nc ny,?_,z3z xx yy v4 xn yn am dv4,?_⟩
  ·rw[uc8 nc ny,udA yn]
   unfold U at cap;omega
  intro x
  have r:=red x
  have z:=normal x
  have t:=ord4 x
  have l:=ugV x n4 dv4
  simp only[ite_true,utv,true_implies,ord_mul x nc ny,ord_pow x dv4,ord_pow x yn]
  simp only[xx,yy] at r t z ⊢
  clear*-r t z l
  omega
 obtain ⟨v8,av⟩:=(uh9 v4).mp dv4
 have ao:xx/yy=v8^8:=by rw[am,av,←pow_mul]
 have n8:v8≠0:=by
  intro z
  have o:=div_ne_zero xn yn
  rw[ao,z,zero_pow (by decide)] at o
  exact o rfl
 have ord8 (x:L):ord x xx-ord x yy=8*ord x v8:=by
  rw[←ord_div x xn yn,ao,ord_pow x n8];rfl
 by_cases dv8:∂ v8=0
 case neg =>
  have cap:=uAHm yn ao td rd (uAGu A) dv8
  have nc:=pow_ne_zero 8 dv8
  have ny:=pow_ne_zero 2 yn
  refine ⟨true,.eight,(∂ v8)^8*yy^2,mul_ne_zero nc ny,?_,z3A xx yy v8 xn yn ao dv8,?_⟩
  ·rw[uc8 nc ny,udA yn]
   unfold U at cap;omega
  intro x
  have r:=red x
  have z:=normal x
  have t:=ord8 x
  have l:=ugV x n8 dv8
  simp only[ite_true,utv,true_implies,ord_mul x nc ny,ord_pow x dv8,ord_pow x yn]
  simp only[xx,yy] at r t z ⊢
  clear*-r t z l
  omega
 obtain ⟨v16,aq⟩:=(uh9 v8).mp dv8
 have ap:xx/yy=v16^16:=by rw[ao,aq,←pow_mul]
 have aw:v16≠0:=by
  intro z
  have o:=div_ne_zero xn yn
  rw[ap,z,zero_pow (by decide)] at o
  exact o rfl
 refine ⟨true,.full,1,one_ne_zero,by simp[xdc];omega,True.intro,?_⟩
 intro x
 have t:ord x xx-ord x yy=16*ord x v16:=by
  rw[←ord_div x xn yn,ap,ord_pow x aw];rfl
 have r:=red x
 simp only[ite_true,utv,true_implies]
 simp only[xx,yy] at r t ⊢
 clear*-r t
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
private abbrev JA:=nG 0x87887a
private abbrev JB:=WD 52 (jI 2688405 (n75 ["@)1gA0{d<eUg6tE}K","BnA*1#dwup^8dAZvo","f4y^5>>F;{wBBN0@N","'V~9KGh50TI'Do0wJ","Av1L9fyCgw[Gjmo"])) (WD 21 (jI 2418067 (n75 ["%X[qoRXWf4f+0%gb~~",",Z@bS'Y6;:iE}J|)>S","Ok#kK~l%Vi6E1N5WPM","llPp0>${FOP:OD)A9"])) (jI 2557461 (n75 ["<}*kqu*/sEYhG21G:","KQg`356]W}2Xfj+n+",";lA`}2o5;`66Y=^Fu","fsTcf2c+ce]{e,}]E","0EUg`9&Nv@.D=i'"])))
private abbrev JC:=WD 53 (jI 2688405 (n75 ["@)1gA0{d<eUg6tE}K","Bn>'pza1]T|YrAWep","kVK|s9_N:#1[&dE}(","5@Z2X)}wzm}4>L+#[","a(>*?c9{&sv7hyi"])) (WD 21 (nCL (n75 ["4GBTnS7XiL,BWP10WA","*Fel\\K#/;\\~WJ$P}qS","1ZO&%twb5AtG%\\(bxt"])) (jI 2696724 (n75 ["'I:NpnD.`B>.^}W6;","14I]zsmwNL2j'<&.2","jY8pQr=8i~R_rwS#,","$b^7c`5S,\\&R_~{x$","XJiuSxwxIu<9r*"])))
private abbrev JD:=jI 1197197 0xc0ffd17001a2fd17f382b734feb381aff722e22a80ae2bb829f
private abbrev JE:=jI 1210000 0x14f183edd81bba0c785bb931385286abf9430c00c63310e6ec1ec0220195e9
private abbrev JF:=nLk 0x15f1bb4ee78863c544e1181aafe50c940318c2e38dd83d80440295e9
private abbrev JG:=jI 1209999 0x14f183edda2c783bb951385286abf9430c00c63310e6ec1ec0220195e9
set_option maxRecDepth 19000
private def bKA:=tree85 WD (fun i=>[JA,JB,JC,JD,JE,JF,JG].getD i JA) (fun i=>[(nPp),((fun t=>jI (t%268435456) (t >>> 28))),(nCL),(nEQ),(nFt),(nQC),(nG2),(nC2),(nCI),(nRI),(nM5),(nDB),(nEx),(nHh),(nAj),(nBi),(nHd),(nMl),(nJp),(nMY),(nMA),(nAm),(nEe),(nAE),(nMx),(nF9),(nER),(nFN),(nM),(nGt),(nMM),(nFT),(nI3),(nI),(nD7),(nG),(nDn),(nGg),(nQN),(nAS),(nHb),(nOw),(nFQ),(nA9),(nHQ),(nCk),(nDq),(nI1),(nDi),(nIz),(nJW),(nIu),(nAt),(nPF),(nK7),(nCG),(nAu),(nLu),(nCu),(nBz),(nLW),(nOl),(nG4),(nEf),(nDp),(nPf),(nCZ),(nBt),(nK8),(nA5),(nOm),(nKa),(nCJ),(nBE),(nA8),(nFF),(nBK),(nIW),(nBC),(nAf),(nFu),(nN6),(nJD),(nLh),(nDD),(nPZ),(nIq),(nIy),(nPE),(nA7),(nFS),(nJQ),(nKv),(nCK),(nJd),(nEk),(nRG),(nM0),(nHK),(nLi),(nFf),(nMz),(nDz),(nQ2),(nHG),(nLz),(nME),(nJE),(nEw),(nC4),(nJP),(nAJ),(nEU),(nLQ),(nC8),(nAV),(nAA),(nRV),(nIp),(nBr),(nBv),(nAr),(nJG),(nO9),(nQ4),(nQx),(nHR),(nQI),(nK9),(nBa),(nBP),(nLJ),(nD4),(nHN),(nHI),(nEo),(nCf),(nAN),(nJh),(nD2),(nGu),(nCO),(nDJ),(nHH),(nBu),(nJX),(nAW),(nCY),(nAo),(nM4),(nMr),(nCl),(nBJ),(nPg),(nJV),(nHO),(nG1),(nLm),(nP0),(nPT),(nOz),(nLG),(nET),(nBF),(nC9),(nQa),(nCE),(nBg)].getD i (nPp)) (nPp) 7 3 8
set_option maxHeartbeats 140000000 in
private theorem ak {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rD rE rF fee:ℤ}
 (d3:0<=i)
 (j:0<=b)
 (x:0<= -i+e)
 (b1:0<=1-e)
 (B:0<=H)
 (N:0<=1-i-H)
 (b5:0<=a)
 (I:0<=a-z)
 (d0:0<=z)
 (b0:0<=1-z)
 (e4:0<=m)
 (d5:x6B o g m)
 (C:0<=k+2*i-m)
 (g5:0<= -2*d+o)
 (p:0<=1+2*d-o)
 (a2:x9r a d o i)
 (E:0<=g)
 (t:0<=yy)
 (q:0<= -l+2*s-o)
 (L:0<=k+3*i+T)
 (e5:bZm l i m)
 (A:xKv o g m a i R)
 (Xh:bZG s yy R T g)
 (W:bZ7 a d o R g i e m)
 (c0:bZq k a R H xr)
 (M:bZj k a R H xr)
 (c2:bZl l a o R g yr)
 (h:bZh l a o R g yr)
 (F:0<=a-o-yy+R-g+zz)
 (c4:x7y a o yy R g zz)
 (d4:x8R xr yr)
 (J:0<=2+yy+v-g)
 (g7:xfl k s a d o z i b)
 (g0:J4z k l s a d o z i b yy H v)
 (G:J4H k l s a d z i b yy v)
 (a6:J4F k s a d z i b yy v)
 (S:0<=2-rA)
 (V:0<=yy+v-g+rA)
 (a3:0<=2-rE)
 (g8:0<=2-rF)
 (d2:xc1 yr)
 (b6:x8v d)
 (r5:J4k xr rE)
 (h6:J5t k z)
 (q9:x_q k a)
 (c3:xc1 rA)
 (n:J74 yy g rA)
 (P:bZH i)
 (j5:J5f yy g rA)
 (k7:x_n d)
 (k1:xc1 rE)
 (v1:J8V R)
 (j6:J7e R T zz)
 (u8:J7m R T zz)
 (x9:J7D R T)
 (y1:J8F k z)
 (l0:J6S yy g xr rA rE)
 (ubc:bZC a e i m k z)
 (bQ:J4Z a e i m o)
 (ulW:J5c a e i m o)
 (ucr:bZR e g o d)
 (ubW:xvs o d)
 (bN:0<=1-i)
 (bu:0<=v-g+yy+zz-xr+rE)
 (bm:0<=v-g+yy+zz-yr+rF)
 (uce:xev a z)
 (udJ:J62 k s a d o z i b yy H v)
 (am:0<=s)
 (aq:x7U R e π₀)
 (aG:x6X T π₀)
 (aF:x7r a i R m)
 (aD:x7X a o R T g uu)
 (aB:x7Q xr yr)
 (ao:x91 uu zz yr)
 (aw:J7j a e i m)
 (aC:J5x π₀ i a m e)
 (aA:bZS R)
 (av:bZn R)
 (aH:x7Q g yy)
 (bP:0<=i-b)
 (bI:0<=b)
 (bM:0<=1-z)
 (bJ:0<=a-o+2*R-T-2*g+uu)
 (bG:0<= -a+o+yy-R+g-zz)
 (bF:0<=xr-yr\/0<=xr)
 (bH:0<=yr-uu\/0<=yr-zz)
 (q73:0<= -s\/0<= -2*s+l+o)
 (bO:0<= -l+2*i\/0<=2*m+2*i-o-2*g-l)
 (bK:0<= -s\/0<=π₀-4*yy-4*s\/0<=2*d-o-4*T-4*s)
 (bA:0<=e-H)
 (bD:Jdu π₀ i a m e o d)
 (ap:0<=5*k-2*l-6*s+4*a+7*d-4*z+21*i-1*b+14*yy+6*H+7*v)
 (al:0<=59*k-42*l-15*s+20*a+34*d-17*o-5*z+244*i-42*b+52*yy+26*v)
 (bL:0<=v-g+yy+rA)
 (bo:0<=rA)
 (bx:0<=2-rA)
 (bt:0<=rB)
 (bl:0<=2-rB)
 (bq:0<=rE)
 (bj:0<=2-rE)
 (aO:0<=(2)-(k-2*o)\/0<=(k-2*o)-(3))
 (aN:0<=(-4)-(R)\/0<=(R)-(-3))
 (aW:0<=(4)-(g-yy-rA)\/0<=(g-yy-rA)-(8))
 (aY:0<=(32)-(R-T)\/0<=(R-T)-(36))
 (aU:0<=(-3)-(R)\/0<=(R)-(-2))
 (a_:0<=(16)-(xr-rE)\/0<=(xr-rE)-(20))
 (aK:0<=(20)-(xr+uu-rB)\/0<=(xr+uu-rB)-(24))
 (aL:0<=(28)-(R-T)\/0<=(R-T)-(32))
 (aZ:0<=(0)-(a-z)\/0<=(a-z)-(2))
 (b7:0<=(-1)-(k-4*d)\/0<=(k-4*d)-(0))
 (aV:J9X v)
 (bf:0<=(8)-(xr+uu-rB)\/0<=(xr+uu-rB)-(12))
 (aP:0<=(0)-(rB)\/0<=(rB)-(2))
 (aT:0<=(4)-(xr+uu-rB)\/0<=(xr+uu-rB)-(8))
 (be:0<=(0)-(k-4*d)\/0<=(k-4*d)-(1))
 (b9:0<=(3)-(d)\/0<=(d)-(4))
 (aI:0<=(0)-(k-2*o)\/0<=(k-2*o)-(1))
 (aJ:J9X H)
 (aX:0<=(0)-(k+T)\/0<=(k+T)-(1))
 (aR:0<=(4)-(v)\/0<=(v)-(5))
 (aS:0<=(1)-(k-2*o)\/0<=(k-2*o)-(2))
 (ba:0<=(-5)-(R)\/0<=(R)-(-4))
 (aM:0<=(24)-(R-T)\/0<=(R-T)-(28))
 (aQ:0<=(-7)-(R)\/0<=(R)-(-6)):
 0<=25*k-50*s+23*a+42*d+4*o-23*z+100*i+74*yy+37*v:=by
 by_contra! bad62
 exact ugQ.sumFalse
  (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 5 (.branch 4 (.leaf a) (.leaf d)) (.branch 6 (.leaf o) (.leaf z)))) (.branch 10 (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))) (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.leaf v))))) (.branch 21 (.branch 17 (.branch 15 (.leaf w) (.branch 16 (.leaf g) (.leaf e))) (.branch 19 (.branch 18 (.leaf m) (.leaf π₀)) (.branch 20 (.leaf xr) (.leaf yr)))) (.branch 25 (.branch 23 (.branch 22 (.leaf uu) (.leaf zz)) (.branch 24 (.leaf rA) (.leaf rB))) (.branch 27 (.branch 26 (.leaf rD) (.leaf rE)) (.branch 28 (.leaf rF) (.leaf fee))))))
  jNH
  (WD 61 (WD 22 (WD 46 (nPp 0x1080fbed1d068ec0c610c1f33307c87c0070048b729a8ce1fcf56e68edcd476) (jI 1598860 0xb80fbea750e2144753ac22bb39a6c016720eace1fce8ee53adca276)) (WD 22 (bKA (n75 ["$RSWEt|FRJOi+$$5fk$","<hWE1]V[5]_=zhQvo\\G","up/{r`p`o*k''hCqXZz","qXs3^QjN^U@mjz9E3DN",":eifGJFC@u,8:h(hbro","g`fBlyf7]0r%l*sZovX","{$#f6xM7_PDA++}XcFs","gHm>,{(2ZAQWa'*j:I*","aXGs,Dm*,]vlM@CJg,b","Xei^mpJt#xet=YB,Rhy","w#ju,c74fJ?w\\r2+U]V","zbf7KqbPsPra'gx(8E9","]R|OkQ7ONfMP|iz<Y"])) (WD 73 (bKA (n75 [",O'2|ZFtG|^umHk&MFc","x\\lBZldjx?Pf5_BI$g_","C16g/kq:5<[D?rI&[.e","]f:>kQS1O@abb^Gd=|@","gC1i&~L6MERM9/}7bGz","$%$##0^0*1twrC7=Ddy","UK\\\\*:G';c_o:F$HSj8","LQ'gs94qx23C4i}~X9'","@r(DGTSpFaIcy^#dcf1","kg0})2K+l^DgEqgazzI","3XG~=wJ*]$ycx6nl*bR","'t>hR72fFxjvZ;8Au"])) (WD 50 (WD 43 (WD 46 (nC2 0x1718e08be93224c988ac07271a54588368788188dc7d8eba4e49898518f6) (jI 1074576 0x5c63821fa4d588ac05272254588368788188dc7d8eba4e49898518f6)) (WD 45 (bKA (n75 ["+U2b[w_S`Jh{Q4#9tfY/","+V#WhFEr$2,Uz+^eq@)9","HenB+2LK<n4V]H1B@xC$","QM]X9pBHL<|{8r&TSkg(","HSf=5'4.3(|%F{]YpO.N","]__J0M_o>7;{gC%Y<V@7","6jBKk]),YUQB\\^`rtfLs","Ef|:4M^]#QoWn;KvOg$i","`Dro0u0,f'aaRHk7vudr","VysqX'*vvNQ'6;b5#>e[","THgfx*zGM$}Q`:9>ZMa;","M_7`u=?(1zry7b`5yH:k","<~$)o*Lg=qebaw1~ozu0","&lOSzVa~(spQyjDB)8qw","?7&yOWo4A9}tZt6g$'V<","\\0K=X+mIb+,MHymC.26t","dkGmf'_J}1d8VFSvMOF,","6CPgF[xmlvuUUm[|[Jh$","YeYnfTz7_jn_w$/jR{|.",">>PsSL6&p\\Nh,01Qd3jj","`)V0<cVfgoZfKT.gm=Kh","fOsR's0=OgV=4_?xH)o$","lkN]+0t=MrA`8ccU8O?W","CWaU?2a{vl%uG_dqcWZy","Yb8mrk+5`4FC|imhtvWn","%Wc.v4R+v8c_3'{s_E|o","7mA[xR5\\Tet)0;PQP\\R_","6HX@vq<2A^DEZn]:ujY<",":3j7]'}5Xv;($Y^VtPH$","V~wFLD7GL;8~AJN/xL.i","YXKct8fd$shdL>'UkT"])) (bKA (n75 ["6A44e\\(C7;v@`Fx0'f{X","3c`bx#h[w6U<O'06XW{N","HmA`ZLG?BI%5lCyj,HRN","oI<;1pav}:BnP&zR3^}?","MUv56~Kd~5~O^.rK)*GA","AH$mnO+dy;h27K_]yQAf","e]:ac}pN>%O.sd~lSw*W","w[HgubS[60I>8g(7b&3h","?92frQ]=z3y=~s}mB;7Q",".\\Yee,jWXBnQ=T.rD+~~","tj}K:>b>:h_9/*}~A9e'","`a~r+Kf1RqCZm>T4>B)#","%8Tc\\&jQ]>pj/m=AXl[e","[ZYw5uG[ORcmZ{R*e4/o","UFa5,k)8vbKwCtq_p&Yu","5hbN#HO'.wrlyh/Na8u.","K`G.2po[nT'k1DdKuAOI","Yh5[X*C75'#p{zU[6r2p","BL=Wu2WK}TLTiLs+EC{t",":lA(j4Omn&lKVMxMar>f","./P#[@bR#Xn]^mX'6oRR","gpw<y'8?rWY.>X3[_<q3",">)Wx,i&xWyQ~G3IrnSDI","UV\\\\?D;(%V}nW^]9fr|B","*^[PN6kF?K$55$j;hw#$","17fr>gSJiZY)sM([5MlV","a`}K+SqV|*xN:/,\\1E.V","c+^Oa<`F9h`$bE*O}vRZ","XAh35?x&cqpt[U\\LEMR@","S\\xojzj1:y9I0'l7l8d:","}b(K]/TIZ810<,{$$Y?7","<qDLl9]H0c|We.+zcE$z","`t`UbK*.,OKrzMJG*=k;","b&C2jws~s[P>&+#;5GEO","OE8<Mj.M(pPyx?75}*}C","dhakxS8cGRKZ>?K(4{wr","SecGVn9KF:&(r4j)e;%j","H4Pkf*uZCEM[O=uFxj,m","1=7stIQEopag*g?<K\\@&",")EZ/6/NrOXYIGwQ%0/C.","{ipVe'>1a*S,1CDq?]3`","t91xw7persj/~?_G}</U","Y9[MrCi*{\\zwe<d>?)ci","84h?4t)32YQVMB@(zj`1","/9}Ij7ijw:c?l^'{npPZ","Q`C+%J:k2Q,]jwHB7h6&","\\l98N^3~X5jvj#xcaUgP","BUIGPfQa9:xQf?37V9~Y","^O30c5PI0|]%WxV[cR([","UACpS9Lpeo`z'12Se&&D","H{q?f0Bskmn37BSY4]:j","EM~jJHPQH[x5Q>WYt[;'","`6qrPy,nGS,\\57b/JsMj","uND\\N4?3f|eF0IrRFC{.","H<HaMjMRF^e|G;ea{v<j","]CD?s>VkQI;5r2=;o*CN","sHI8ED5(VXT2\\\\|nhvSy",";(~EQK_=]ef/JvhFib%D","ht\\1gLOPA3&y$[}@ry`_","bg9#AxwRzIpGkaBv=>9C","9H3dd'qxSK]4#^r=|@Eg","g4T~Pj2n[hNP,4j9myO4","(;2z,F.Zu=gEwHG,G1Hi","w{<bOA<HjSh)%4%H}WVH","_L:My8yL26)6,;~?hys=","_$:x.WKR<^^r8&Emf1u4",":)]N:xroF$$QPR(4&jWj","`0tYopFAqx2`AN:GHlh:","{&.{{eSeVcVOHze92@nA","nhZk'G=/X'HLK\\6w}J4G","&iEf{GqiW(/vu%2[XI:n","10\\f*W/LI_S[`6iM/Zv&","rgA@~r`O`2Y,}tD:U^(F","HZM#T3&dU}keBO%N,wV_","(qh$zhaVd,[e\\i,pDSE>","f=YH>ia6s/RSqz|p6Ynn","g\\/UT17=|myVZ1[KP3u.","=d(MYUq*{D{vKxE3s7;0","8G%I%&rszM$QH\\7~<]Ch","gh~x<E]'H$LXKgfn\\%;?","VhuY{aQ|E0u+ua8wP.IV","}O[f@=M%ocxo^?VJ^rHs","'3cxEMmZq%|n,LT&0L?^","]%+qDz%yM`C)A0gj6v<v","G\\j9j%O'F$>U#^NxQ;#a","Zl[,+<Te\\[whp[t+3rPF","}U3'CIa3@:3&?f?F<fb>","Il2z0>1#Rh\\0s8'%+Zkx","R==E8''M9*$#HhCRS+0]","L:c~<AqI~ra/mnw}jD2A","N8c;CVSzonWeA@eRkG/@","FHNa(o=#cyZ2RfNjdsPh","i^40g9%|Xl(m{rnv,sRu","HJUbgHk\\0d//0'pis\\^~","R@Yi=8j;5],9bocdACSt","soEE]Z?2=W&)#hid`)$f","kIT5i^CR[DT9TjP_08/:","0$Jp%`ij|Q45Ykthv)g?","cS2fR9K&bX}['t/eR|cS","Hj?O%=ox878c/0=dJd\\R","/T+P&8nP35:#)>Xpv\\8'","@{~J[R*R+]GeK[kn<;Xc","T\\e&@BHp#SWdc+tiWl?G","b5)<G?Dsa(5WmtOp5cnu","XpC$Jb&ee>js\\,'I+R{k","y6h28:h]RKk6Vx[DR~6P","4dOzUlEHe41c@JO<b/D^","D^y}{=)L+pZ&=Dntgb1c","u*i'ALBnk}RqleaMg@A^","d{9_<Ap&W7B%,/66'O0t",">`&ST'wDwcS{@i<*?,C,","%cXUdemDId8}OXG|vEN>","ZrY3%|a/X`DvZJ/ol_/t","z=NjKDW.Mzj9^3;y=V3?",")85NUg.73COl?^dJT6NR","G8n6wD#EJ1VskiF,Z82i","/(54UP$pf3TjX`<>`tV%","]NU8BKygl<_\\^tF[K=X~","smQvH[O|Wt1L)iwCiyNe","O0?+}]yKQFGquOmgDXmZ",">d>H\\o$.d\\P@d:6P'<pg","#$%3w=.GXr&ec/w95=bQ","da36TS|WtB9eZ~~P3JH.","J)=oyJ|jCQ~vzLQ6ml38","3.+Q'_mX`0Os[dkuXUB#","cb^0D`A{Edc*O|zZLNN@",")SqQpCUlR(70gPyO0AZv","`:<7@F"])))) (WD 45 (bKA (n75 ["$4F@g.$Ta[+08(4.;b%1","8;yk3P>;*AT{2dU<lSuA","JZ*^Kbq?r#LV{=F/aj9u","pjcT[a+@?K(bZ6y+qWM5","04J1+38cl$A%_3LHI9(+","'m'|~s}ZuU5<p+*/F,wc","}fzo:I1q=tG*).9RH[<K",")WKA+uUDTar?LVGON;99",";XbtCqVlaqT;R}G&$IJ{","vGK?ygF}@A}A<^LQ[\\s*","8EvHAN'/fs.P2k4%%jbv","oGPgyj{U_|c7|V(kW=B8","5yuBdYI1,~S,Q]:lLPEA",">J:T9z?{`l_m$'+VU@}q","I(E@)CmE07,GXPP1+cmc","RPH{Ohq}ev>$v*=Cm>mX","#fd&9;*d2dLj#'xk=jzv","[5@+A@UtQmn}`)5l+n$4","Daj{IN~MPME19FZY7?5i","35Zh1i)w>Y>sD{SU9si:","XpB]v#S*q6dB].I]WAzR","Kx0SaC$zens`R*h;Nok#","m:\\;l\\9V/[Je^&3oQI(w","UaCbdr1pEoP8Kw}0ot&8","3CxkWL?$HPp|es<aF{dT","pf[pD;K%Vf3'l{g[bVj}","oiU7Jy|k_[FhNzFt=%2&","Y95'eu2AS'WD20p'Sp0T","/5fQL&Gu1~RR6j##=?&g","5jS73=<P^]I@Evnj2h&#","k?<R^N,zt^pTSH&,<mz\\","u*45r[3]2t,fj>DpbdqZ","tJav`YQ\\xM/YcMEQ5^vd","~bD$=lEOD7K8S1j)tQOA","_EJeB?)nBLzYm^[g^Bpv","dxcG]O{zQv:{9LV)Ud@x","ae,PimtY)M`CE\\rumAAF","u<=9j5'}[>Dz:WR7<`)a","FR\\d<I3G&]\\z)cFZqEw|","uYav'37yq=I{y~[$cd0B","d5/M&\\/Pe`Ef8/x1q1%O","q*|3;F{gmKBw)8}<uK&m","[GuJbX0@fXzNvh_;KGR}","&O<&Y,lW0S1/0@@'XpB<","9q;fjy\\BMf^,^)k^`f`U","}K|<*<RfK^z5zhIe,_gV","{/RPTQmH>{fX>`TXf>?L","8`<)6|b9bI4u&qg|r5bJ","(KDyGG+)D5wvd=Dy*&e(","YMv)Da<L"])) (WD 46 (bKA (n75 ["$wC+lrL`_BX.K<O3?`E2","R@Om9948)beqv<1pw*Wy","t{Se@7^08\\H~.C47j0sm","r9Y:,l]%/cV(~>I{xg+u","tJY4~=b64v7kbn)F9ggc","1DXLF3)>UlW~$m\\M#\\wK",".@es%(?WYZUw4(YUkTr_","N05G,@{~]%#:$DOjri#i","B*y&9fnGMQECO=Z0(+Jq","+k@#A\\vqBW}jjuLLFGk&","8vNo}cX&T?}&}Qc`Sc+$","s].7,j29fTxXWjS`/WS(","]Ax2{x%s^Y={[mgOU$t6","XUH#`+_8,F}Z,uWr1a9i","j^KiI*JMo/Z0$6U##BJd","76IO4U{8pY?WjN=^[]GV","Toxz`ULNJ+,ky*%#G'JT",",/)3a&owo@.y6YyKtp)7","ya.N8_}=}eoVh37=H}%A","Iiz7(O/:B,c;&u@)4V7G","$&<?4y~d$1[Ah=~#BcJ:","vjMc`.{^_7?.[e<7nK?p","VKI$1tAn_</7[i=98s#l","xzY87IT3SW{G2JFSdMgu","sNc[*b/RlRjr640%BR7&","jguY4+OjI=t`TBM$W<cs",";e;Z)QVrx?Xs6wN~JIn>",";tzL|[3gmWr?5_jW;@^P","m&3v$^I4r6/]J2C$Jtl#","7)iO}i8816qjM2y/R)z0",")1|x2aPA34oHV;?loZo[","?r6:ez#5RNM0Hy[.UhJk","3brNk=R/G,g9F|'&r/;e","Gs'wQdIGuU0Fgh&vEy`?","w5*oKG4jC[IS>^kK,E+5","GsNL:CHv%,VOFmXQoelT","A)iY+h&27[78F,u2P4d|","mUd,bcLj{$wmY[GkT2ft","VM1Ja|.Zp*"])) (WD 75 (nAt 0xdec00ffd27898e1f7c2319b001d23c0181b6fe0d42dd5b818fb31f6) (WD 75 (WD 87 (nPF 0x3731810fd275311b1838b84c0c600e819800c0d57d89b8cbd873de0c6b31f6) (WD 54 (bKA (n75 ["ZgIf>J|o$'?+gh@*|0(\\","n6q:/<pV:Nm<}9%d3C>=","vNK=F[1ilzI'p~nhFEf[","\\w+XYMpTI9?ntC*3@Y<V","G\\,X`pR&;]CT)Liq#a9/","DL&kO3RMN8j?8+B:EKCZ","\\486NzS6XvJ73z0[~Lzr","*BI:rTAwj[Bf2;:&$NWK","k3Zw+<Jy[~V:,6,NkE2N","#aNqNZLOPxqjJ7xM%YZk","PU7#;|lhBl352Fa\\|3Og","3S:EqlFf*,$2hG6;tzcv","(Rv,]fBu#8iBS77{*S<W","g'XrG@zbsX{JrHV&A%lX","lSJx*L(iij2G(Uzp5q'C","0&X`$@Do/m@,ojIAmj%<",")YDW8`qi0F<kzHJ]F3#f","(fQ53~s)iV3Uc$zVl&Yy","64f)M$~tZ&WIt&vYjVOv","[.c}O2c:#(@L\\Xg(Hk=K","D^VpD~dlbO)f3\\j9]'^B","z1G{NoX*>^MG2dB0CBRD","sUdTKS%3TOn'p}KO64$6","xc,/@B8F]]J$^R|m@m(+","?Sel8AbP{YVc+Vl=^p(k","TMuyd&ngJ041\\z<].aww",")dLGTLW<4JWZe5&?z80I","@{F3\\g$@iS4)bPmg+U1#","N6u>XIMlnk%w`QWRdMi=","#\\N7$~'sBP7L%=dS808{","(]:>()h/\\~hrlr)g6gK_","qRe[hh.LF|_K4Yz1R>Is","y3`OlTYr#_,UF'5(7C~c","?~;s2%xtCm%2U~a,v8dl","mOp//RYDUrzI1(|FB2Yd","_1xlR*Y*6'G{2z'3m6;E","`'Do`Jj?<mB0|w0PTc;n",">tNP~c%1t]bRU0nr,156","wd=DKO@W~'2h_mVM'QTn","xp%Na9_fcQJ^8Q9}<1U@","~p0F9MAg2i6G=L&?#1:n","&1j;sh^Q1l6$%$)dFb]I","^_+57~(uI^?d~NY*Y%gl","zqh:ihL(vwm:yK^0S2v*","BgzKB,R\\+1q5(c68y)wa","v5/lsaj:,gxHf\\o\\YIT.","fr~,#uhH2O[xC^M<Chrn","%G1{|nbTJQ7G*S}.6/6q","poMa,yF]/m5r=xaa=vHb","ybCsgD1Q,kYJqtmr5=6@",")]iju;t<'rD2)n^l~C)\\","8JMriCKjEeC$1b_UUY#N","?~.XO)+Lr)~rnKa*i{@?","f^ha3Rm@nZIVXm216sd<","8..,Wk5_:rxEkemfI,V7","OD(]&pS^0f^Ho4t}kz{F","]Eu$p?hQf;G^v]wRxo`[","$Y$U`&pyWOjf#pFs08U`","4R{o|<VeL_S5|%/Mgk6(","C(yt$#xgH){FPZGZAIjF","~l`F`O_(';>H<`~,fQay","bn+1#1\\A5YNXzqA)M:O0","*Jhl^:o5R}bvU(3)knd:","7MEKk_$u_jg'TLJ/[ZH%","l'W,5?roCY]d^0yC4^@t",".`3RGk9)"])) (bKA (n75 ["&E~*CeCjZ03.k'RPH|{N","BU8M[Xm(*t$)Ya`WJ=jk","JuH$9ti5uaG`k6|*X+bV","B69'0.#Jqu?:K#s1mCB_","i;uI@@cu2xGeWZb:<C\\z","^LsEsH*p^'e^$5Kcq5wl","\\^6'>vIY$DeV?01xJ`4T","jd3SHFcl`.R:WD'$C4}2","\\S{Ija4d(S|x~I~R6vvi","pRU&9q~~0`2R_]vXX{Qg","2Q6jzb}u;)1$RVC1a<|7","3GrQ}xC;fDv:pNF[QZUf","^=PU]EL=$,:A?MszQM~u","{g|>.,>ovHxARk(qp)rc","S>jX}`LS|>LKf{0=9Fz~","U=S\\ABCp$DsAuii7<>dO","Uw@w2gmNL_Z.)Wx5z=>O","DTIdX+SJ@<0#X#6\\{8)8","*yq9G~=G9vaQOT^~P`G|","PuT\\?G]Ai?`/)~OPVR]|","HAOagN>SpBJQ8izsvUsq","rl<=,yuKR;,)0;>mUn[o","A_2]8e8JrY6Y&7?.nM*)","byTq3y4qLK^n8?433oL%","~W%xq~7}S=L7'OSdw%\\B","w1gUgC@<3F4,S?E|Y}Zm","c;E$f+>s+cE'nU7hn;ow","elG~WlzJ{nc7@/Djh/e?","c5;RbFAZ3/I@K9Q$thAH","*R1QV:r3Hq?G^oI+;xDr","&a9o;dEs&w8ZU+y,3E\\/","8OCQ7vvML4j.>bJAe|T_","[ap{DQh<\\a@&{Db@<;#5","\\Pk:[eq0Vz~8q(CPF^P#","#XDF^G@(>Tb.,)/>qy|y","*(hFy=oM#Mp86'|Snr2=","Pg0`(wj`?NsP..as0g.v","nCR8YHsPx+8q}D:DL>dA","FC2r10u.oXB<?F6C~4*/","b;[`:uL,u<C@M,<lr3'=","8naWiv}8,FZK)U}LCBiN","M'vJ}g+=lD)=}1j'mf&g","<J2NgL~sc[$X9osBX/ga","SWH|K#<|x7l#2kLDe8sE","NkBqZ*U*Qd\\kiImE%Mef","k&C=T=ZhZv;:dG2Pv{1'","Lq^4oEk$fqD`tAJzM;B:","p1s..Pr~ij=fEql:gAMV","GfL[stR6@q/=|:\\^Ng%b","H]<0wi|{:nzkr$TqIp7[","i0EngBbFoz{/d>+wM/tY",":[2=@_'f~Lwp&w5>uWyo","}?}?5d8y]v'Bb0bfF%)h","Oz4r~/]@[Ph/0nQEZvy>","w)l<qld}~j}8yy$cF+>S","S4+oL.7d.VdoZFLn=99v","Y1Wu0)%ajN~KAmfk1g%$","[uUcF#:9XIJ}0Uef(*RA","j1WmVyyGy9zzrHQczkpF","w=l(+0q5;&ok@fkBugxO","P,|VIp*~AY<]mt]1ynb6","&Z'iu;)24@IXj^CO#b^A","#X8wbV4zmzFUHZ'{M6IK","$9emz0pto@S7r,=9$&iu","o4@<HgZwY2RuTK|j_Ng,","@3\\fXK`j]Q3h$/WnM,vT","KX1?lW>rGE%Dood;U#.j","H<u6G0/o_qu~vcL*2ECW","kaua[)u+er|tw%#zha&(","vt$kTa3tvoa8WE,{63Xm","zbvGOT+2_V%0vjHTKY&@","e#8BH@+V*Y5#l*[w{fY(","4.`)U<>>VKsbfNn9R$=]","YkFH[3kx^i6cpI6RI?n,","V9|L?p]Tbe#3#@[Z}/x\\",":qwPg2AMb5MqTih1X:zw","0=Xi^cuJfU~z'{[$)k0U","t8fj:oR>+*4\\FoZv$H}%",")K>,YAr{3hvHy2':TtIx","?Vk6S^;#+P(J\\97]|o:#","KF{69JCK]{D9]ML,~f&g","OV`alp(GTOlLc4;9A}{3","%|CF0xhw5W_u5W#w'aC?","ciB2%&q}'H?h(jPG/XlK","/xZ|P{mL&]=j7DE\\G`dH","xZ=6DnXR826`7Sl%I~/.","Lh}_+<7Cd/w?;Jy.k>G*","MrV1'l?OJBHe&J6'^6](","_iw.ZEg?;*'8jT&PH\\eh","~XQ'71qM9Lo'x}HUvEx?","B<`mO#IM/8n*iK*<e:{9","\\GvnR@wQwcee7~*/u2B8","~IE(N54u0W.?<kF.)9Gl","oT=ub;?Qsmt|^%Z>.~kT","XptyG,0T2B8eu[Ow*n$W","*:\\_vsLE'`whY7^Y}<g)","+&T%1pxDvg9nkEJ5vAxR","i@7GGOp8d~78kM..ICJ1","N$6{It`aK+k|kq%lDyUP","](@NuEoB]<sN]:cs2`Nu","Lz+`|ZyA;H9OYpVVPP\\T","@a?%4Nb9KYc)i]M{U;M|",">HjTah)<3=73dS1O,f;A","OiPztY<*`[Bu5_V^C_#3","48~]I{U'DqD}SJ~LWZSx","iO]xdp,F~~kw6WFzexYq","Ao8S?ir?b(m[XH8}&"])))) (jI 1049996 0x7c3007fe933f708c08c485a6efe30d42756818ecc76))))))))) (WD 41 (bKA (n75 ["'%nc@4|YEfB'FXt>]R&S","Z}X>D4UY`G*=W=3F1HO;","l[6~pKJlAl/.v1V7'5dw","rXtH]WA8=BxpB8)[dO.E","mI5nMvD=ZmNY{>mZGd,y","1|Zw$M8V?}e7[uSLd3k8","y;B8t0]ccQ+3[6s3[6yd","J\\A6DyE[pcw%o<By]hd8","k.rVS[t])*LGx'|8$Bba","BY+&uc`JVS;;/V)cc_q;","$_Wd^6JL.74iT.Ma\\D{y","_5mc$r9d]\\R:G?R#@c0y","a3$g0(Z3s/?3g(#Tb'L|","$eagMA?lQU5gYO),h#os","naSaa,KAYsX:jWDf@m+S",">%@sK@~,MC`tEBsCEYD[","b>+H)'M*F]<>Ha9aed*H","|;s:e3{iAz%]2sTzW:vz","A?DdyVP3W$9g8\\?=I<Yx","EBN8<h<;G7J:o71o0Qw+","2lJ<?}f^Elws'AXw@\\|C","h|%kfWr%?9tcz[>`8miT","}|eV[n}7OL|&hQbdIVD^","J9`6q1,#t>kqVF?HsX=&","xr(24OUYGI9T\\N0/hi.}","0vYp2{Hl>v&N~6o)Od\\v",")Cz4X@9rYwVb>EhMD=WH","|irf^&UMA<)2cV|oFL#h","XT>v@8ER}dTK$inQN4z8","/aZJy0<?O;n({Rg6N9+I","FE<N:/k]t$IAw)=\\V*xM","\\'=fM3#/kWXb(y<~y|F8","@<qH/HK6bonqLtR3G[t<","`nS3j)t'x2rAN7$q>`rM",".sDWQ2]_0~,@b?K(5LO~","AJ/}d3tj3f>Z=V|d]&vu","o*TTaI8Bl+>|FE>gE@q^","UzEOBB.jL%XH#uFN7]mv","R{5g$it2+,vgm9P32|ZL","$7)W7=@'m|6:]yg:P+U#","j1@gO7+Op?fSXt,GACw:","0c>F&4VuO"])) (WD 52 (WD 22 (WD 46 (jI 1336716 0xc4cc782afa31046303094633620929393fcce462457722576) (jI 1336715 0xc4cc782afa310b08c633e20929393fcce462457722576)) (WD 22 (bKA (n75 [">r1`YXB1SYu0:j,}?aX\\","gCG<[OkF>`Cars9ouC'.","C:+p}@fTt*Yg|:NobX3w","Jhd#3OPpwL_hsa.]BdUS","P/*a<Yc'+c]|$PB9:7ST","'v9g7OzX[1;D~7]AR{jK","#$iH`J0wPOL7NZBne=y,","]{27dobGOcfKFG6.)*J#",",)tTj9@]h\\Uq.g]nZnV/","Bq$Pa>f&^REzS=<:`%w'","My7ZY>/2[b<lc[MiY$|<","%XC{[D'w_|\\)1|zzWH^9","z2p)_>y*l1(}6jPA_ixH","$#L$oXSm.M$Ih,N=[)ai","VsGM&;4z'>O(7OpVU%+P","U'vFHoGH>E;ke%'D+QUO","J('LY`F%f6rsbSu}%[zt","LY_wAXWO&YXpaiJ0'&)Y","%H~w@iDi5u?{=Gz$7h\\>","qaP}o=zQ(X#uL)('T+&[","miQ0@Z3xD;`LFJ[i)S[T","p'*WfL},5//frhsNx2$h","%OVntwAS}TlGw:QwB/cV","j{ml;~GRsPMgmEvB7;{^","D(AF$$1Ay*AY`9RKPi_1","JHjJ*Fska%^LlDCfS3(+","}4\\_[/a|g{:v8jKD3:rv","TbxX~$}9/Y>4L3:)Ha^R","F?vNO/n`=?8>[#q9ScDE","**dewc,.zgn(2/qo5Q+m","G%sM33\\d`.F\\HB^)I^E#","'IKu{[;4,qWryqMzSgK}","(a76CKVPjPU>9fSdeQhz","@ANlijqVz0fX2?wet.z3","Ha*/x+Xb4*UO+'}ZL=@q","<GH[#Gxw\\g7>KvkBt"])) (WD 46 (bKA (n75 ["$6Z}:#tp@_ZU8p@p|Fqj","LI]G[n*s|78X5vNaRINL","f\\cW3_BOpGP$DeK($Elp","mSl2ysarsHUv^,@P/%RB","*bsvq+5qC$o@AdKcr#Ax","5eB{;;5MTv,v/}1M$hPW","rB(6#&vG2KUFOSvk&v4T","uN+,PW^kUit0.j8Hg~$T","(?*{3Q)l^2N|Yy3Gq6e/","rz~WHS<r03(w8K8}$jj2","`(e&&78k8CUNq#TJUQD[","*_)cP1MO+.CMO8gz.4A<","ZErytLzT,SrZIC~L+tCL",")+{NH||Smi9alfcC&a]*","TH}<r#.,g#|o96a?EdWI","|g{qQm/D`rWg,JSE)Y'{","][+E\\SPQZb#O{NU=>,5w","Qx}j_tE~Q[TQ+{&kttvu","QZvucH|hn{u%9kzck[6|","(m??h7X[lvP#;28d1F,'","wi)f9aG?fSR;%_5a9(82","n#bqn>bQ]^hxbGR<.a9F","tGomj;*&eR^LJA`vAd|Q","1cI7FHss,c6L^EK\\/>h0","]LEEOR<Z@Sx#>qH0?3c'","L8@[%;xN~dF\\)@1wgE28","M>eQi`WUk<(/m]suO%mC","v*'F~d))xrz4V9m]=,3+","N].(I>]Y*Djyh7rR+,v,","%S\\qmU@(cfu=(cv1WEj0","pdv*oPHvoFk^|yqx1x&)",")+CKD>,?zp8?H@J=f%Ag","Mj3h\\$Yt'kAz/A&m(_8*","'FE5,13}q^S[F~XeF9^X","WQ=3U#gz~FkSd9$,e3P@",")^p4$upB(Xfs`s=G^ymN","2lnko):n<U.hgNn2oad7","S/aV#01M]OB0aCj+M5>u","4iNL,07=_{nSw#DNnztb","A.uq@(uV,4]5=LKim@4@",";T`xm.MfjIcCb)q9tl|4","NWPrbFG]]vcskZ_.s\\O=","k[)Z2U38uGv+qnOf|BP|","6/S^DYF($LrB3.)=;ipW","z#~lqqQ+w8ZHAo4\\dQo2","W'0Dvfh[ODPM]|9Bzm9,",".TSw|Wr)=gat]*P2lq'q","{HCJ#uGzG{Yz%_]A{?1o","UC/HsrcOtc$Ev;qKdVFU","4$55:KqD@v1g0FzYf(Vx","/4Cc^QqFA*+HC39B576l","F9?Cb0f.95XdIGN$C)Q\\","@8,7T1JGiVViAi:9^gVB","C?\\6_Dndfb|;}%nGvYc^","LyX%Nrz+2@]v/K?0qQoL","f1JZa@,}\\|D0ihB]0A;:","zWyJn[D<tVGy{E/GnM,\\","aQ.ri5*_3WSk>4Ed5o3=","RuOQCxdyp5w{:'3}^=NE","Ilcg7x,yZ~G3n8}c++pW","E/thA;o+qdXya(%}W?v~","'Hks&Rs\\A`,g}Qm]f,]_","@Hp^x?n3Hd6T\\VaEAz0l","rdNXm`Z7++k^TV8XgD,L","EYXim&3/,Kg>{ea>;P33","}mKXwEmWs2c/0W1&jR[u","+'$_),TGlm{I[=2g2y[8","|x]y,2wHr6,h`#Gb.32+",">w\\l76$Bi{jG@wMXZ%.{","MH>MSt|=EYbQJrdAgGG>","#$ynF&}Xa1?L&}}d}tET","~0chO+bGSxa5+'75Q24^","kfN8*]7ydR)cKbGPs&3[","R;WCQy13:?4B_os_=6#f","d+2U~.2n`P:|gM]K;O`d","En0E<'g^x*Bv/i6;6~HM","[3|h8=d|~=awOt%{k*[l","w2}l5X>/nI_kuWor<n|V","Rc);[LQr~4n,]aQ_g&4K","eGd@]Xro@1nl)~e`,=nz","h{jU$MjHBro,gF(E*:KB","Q]L&Kk)xG$3}Rz'x]5//","~RQ2ZJdMp.,D[wZP|`g)","i>C>/62aKrQ}lW2iMcga","mmo;Pq}SSgBhV_8[iUi^","D|%S'\\8DZaRw5(Xp:9XS","^D{9qN#HH{Ns|)=gpdvv","U]^BVHsnA75NqlkLm2qm","|#/Fvw7_MsJLgv#I_Qaj","q;8GT41a44q_*ylW)hY*","u0~[AX:W]w'VuZ=E@OzH","9|;M^k;A@y,9XSxVXoee","u;i@GSh2yu:N'uy$hd4U","^2adj]pCge(sA?g^U$Q(","2paSBz*6skqF{a}GIagF","6e<q2iSEtto;.LwC}j42","i%xEOq&:..|0]y03oa]P","_L`u(qJK:2l+f#?Hhh%u","8mbAXgm'D`'MYWY*i_#v","R$Gb4N&6,Q~L0]Osbw6^","0p^zGwW$pNb%$]s;lxF:","&o|(}G|)57`.O`nOY*I+","d:=2TQ2O5{v[U_K3E%83","EZWCdZSq3Ny?L#b;M39]","j_r?Y:pv6r(pkiJdcs[(",":5QI<~\\ee$VGp`3O@(u7","(2wL'0`s.U;3fyFEBs@@","4DtMN[oK=Z8K3`M|s.#d","v/p2]=WajN}$ktjeDy1T","a@+}0yi>;u?QsZ/QrxDO","9QT?sc_j*|poKnnqF$Is","LRV)'WW9ov}r4#ZYPl8v","/o;=c0m,pAIqm0])U1T3","ImRu+<Ym.Zu>sU&zlGBF","Ec5/2iM7T[g[Pg+LIlS4","\\le)xkq$8Fll}Y|C*t@5","$Q};PBVFrhSx8jP^IVmJ","BV|ns5Ult_}qE?[?L]Cr","54s=Jvz>dM=#l?`/7Ket",")oX06C1r7&NT6c9mVA$n","D?z*b_P}I/wH;$y~9bb~","M=xF\\@fWaImSusC)E/cz","CaQ4&3@r7X+2p+G#/cPj","r6=n.L%PKo'$HLI8\\OI=","~s1\\U{_#TpmF`m\\75=lP","#cb1J5{~r?9Af8sNV)IT","#5asAE:QSabj?r26]P.F","9IkO5e@:r5qW/)C|qx}.","]?*A%zsIe(2n9|Rcz(,*","U8%xJ_Kv(dAx[>A<}Y7*","1KL@FF8{sHDD~|XN&xI2","MT~*u<hbTKL9b+~YaD&>","#2hmAImZ7_N=o_S_P}KL","CWFMT2q5dafz()CUP{eC","XZP|jBOS1HNJ(@I'DoC6","l*'x4Xw|wH_&4xtoHLZ3","?f.r^[&q2xPNm)Fg:NvM","7Oxrx%6r;PqQ>r4dgYtE","T]qpCK[0]oT@uQNL)jq0","Zp{|SVkaZ(]Q2n7`F+F$","QC6.t#~1Vf9D?DMmv%`O","pvnN6fj':W*#)c0Pq.|]","Luxy:[au^FmW_ecM<lBN","SlFSrARO*Wz%hv~$+Uet","``3"])) (WD 23 (bKA (n75 ["'(m+1B6[9rnEKEuN*r5e","IjrU{)4='$461EMnl^A#",":Q)q]aA:t&d.D)z;{giz","ZWX$T2j~pefHL{%N[|X+","v[5m@89oHP.~[7}}P4((","g'\\z_~7zq5<3V]~N<6'l","+}]Thz%v<(}q,qgMBo3d","9M8W,5k]G,r>&/9Q~pV\\","g(`,aL3ah4+8~?_sK3}_","X0\\>2pkkL>==,]]LH`RP","#AzXYFSm^Q/QS[BkPx/v","O]yQ{|0vF'y~f,1|2&S`","pcoAnsLqw{`jMQ)|nu0C","k\\Z.owF^(IE28K{|/[i'","~*q3cFVJ;z2~Q0aumfoV","6`/7;WsaQ3WMBBQZfW2n","t[C/~1(/$91AnmeCy>Z6","#p0O><?idoYd]^S9KTLz","n6tZNM35@H;/1/g|JTIG","_g<q)G{3emDWB_x$Op)f","m&&y5'}/X}8dZn2PXNJK","JI4fu@=ZNC5jc@_ZB.P.","#d=P>So9PhjY`[6>t|QV","UM]@w4>v{7y;lAP4B6]N","QwHdI2T'qTAdV?],KOg.","E'd,,ZbjV+?C^GF+PG:6","9+v]?JeN/04uT?PFJ]2>","$3~dzoQ(d8@YhR];Cq^g","p\\=?j@ldD+J5(u6+#EMM","*K_LEV[uA(NKrHz:|;Gh","|y^poSD|L,}*);J^>42q","TfTAXUrG;*Bq(>XKljPH","yo$}i;m'\\J2s&+Cg5JKf","kETq{Fx^CB'VBh9*wfR,","3aUR2gRh0{L/l%/*Qh?B","=6yqN.LD/Mpecl_{ZW:x","g@U*?Z?Gg$d^kgp4(2b(","zAZId&AKz,4C'a^IN7qY",";J*beQ.w3uxgJUU0m~@B","J@W$M9>sgG7ZW{hAFM]y","zdT>fKnP[:z[Aj$Nphu(","n5*zzx)*GJ^?nIheP;.)","QA,MXDZ`G>;`IiU.bD.z","<.M.I8]eq,Jw{ip5|vE7","f2:(%mr6LU<0h__G9~5f","k]\\`QUk9\\0)i'1vn+P.:","xGPiXzDWa3[c=^R/J`Um",";PV/2~LsNOy0GY:bfw/B","h_7:et9*alVOc.sVt:hQ","W=5+9jUZd4,qi]j1B=?F","O^^fa>U+D=7d2[d9)j.M","=F]3<bs%q6}S>f0(mPFA","HKSQ[CZ%$DW6N.O]S7Os","EY|;9xI=Z;twD&*Sp'iV","pf8(4w'^\\P>I(bzd]U3)","&wP7ynU5O@uqHB(BN)4k","q$qM2DBYdl?gjf3T.{Dc","$UwLrN>]2Nb&m3}Iou3Q","/VD}yBNTx'A8zZI3A.qj","Ve7;)o}W=Mcve8/fcU[U",";d>}Zms4i7z~om,g{;Gx","HpO;b[B\\HrH3zzelD<)b","qsn)$f(Z068(BxNaaRj$","=st*jA9s&nTu$n<9Q3(&","ksNhDt=KMZ+@g=q]d?DH",":t\\f5%CR*Qg9Y35[9*9H","TzNgJ5s[B,$A/i,4K~YL",",^a$QIhm?cu>pWx/>qNf","XzhBVP:/O;{*#.v$f/7C","Gq,PK~wB?Z{NOX~Nt6eN","E2g?HM`^Cg{~?O@vZ.*S","t_$X|rNfGqKrI/PHv,[Y","KQK8qn^9C?qBEVE@BBoD","}B@,axxqni>CtxfXYCn5","Vgx3G:MP;5FaGjYG"])) (WD 72 (jI 1181073 0x6cd8e0abf3d0860ac721288630ecc48f337452b031c0c7373f4accc659edd8f6) (WD 75 (jI 3634582 (n75 ["$l*gSgv.;IV[KA%e1qH","4Uy]8$l:oaSF(Q~tPSb","w(J2QPY.:0}ZO#S.\\1L","nqoPO_|<=P:cHI['O.V","~/blX[]9@G|xc;nH*(U",";cSU~FK>r{vlo%G"])) (WD 75 (WD 54 (bKA (n75 ["41{V?IT|.r\\uLymLo]x5","eA'Z\\Vt.5,*b9A\\_;n.,","*$*8C}aMPj42:pF69a2@","FS}zuQ=?5\\aMgc~7a\\)t","'v?]vMWOvd>mCs8C3mwY","HIvY=uuUQq_EUicmg*l.","X.e}?c'*34[za~~r\\Od*","2L{JNQqns2;)u%;hf)$%","8>&Fr]~cT9wQL^ceB\\D{","LG?07=Bh9boW&4C{$2*p","v2S*zys{QK4knE_9WU]A","~4tn}MJ0v7BW9[<^lyt_","@apvm.WNc`5Ay%k(LmRD","2p|=)Z%Fi/~+tA&,igbl","}_3+(D=;8LoSeEkO.%~W","$,(Xil_:[4x]zI^kkBe4","NVJMAJ):=L/61A>i2ys,","9#lx@94jVsD)T|,tlVK(","lj'\\~hs,,a;+?NH:vZUO","B&EWR]F_<<|f&`wT[]U1","kwNl\\;vxM&zF,33__/f0","pIA#0P~skm/)o}r>2?;M","K](v?W:ZC$bWPM6F]C4A","zG(\\\\q)4v*N.s;Y2DW3y","LSe6Fr%ny_GU._0t;yx>","N9F@EHa}VHBJ*k.#qhkX","^<EK<3,TvEsBLKF'\\m=b","?#wboYf[(dUNw9k^fdp<","3>(V@jh[&1B?2H\\>ur\\6","8[?FOV,?%ykrVPFW9.|c","FR9=)b8ey^<T00_5(,O0","N=;chC`iNW6]55eI2ykk","\\o>&{>uylBvJB}{\\Xb>x","%xd.Qrhsn#JZ@7'4{DOP","*{*&T%BRm?ZstWpNz\\+i","l<z4A=[+`G]7j*5+PuOd",":[N~UrX;csd9u2rj2Ut7","qtQtFb=uYBJT1A37]HO*","@OiL4Sk@jXL<W4|oJ_^Z","L;k*\\DN+nQmBe>n2>7Pu","0Ny9eM}lg|DZockG\\GN~","w+1n{Ga/W5Y/d5u1rutk","+h5&v_K?$Mnmg+?ITF$r","x~w5809\\c5PWm;_t_A?6",",8];0U5W3kAXT3<^XG$Y","HK(]U55vuO+.[>.m7(JP","gqF[Wlo6/{Hku4z9EKR[","@;C9+<PIP3yKta$P7YCF","uAR=DMO0qykGU6@$Mj'P","4EYFPIuh`1m;Z1Lz(@[Q","Ler6X6KjR#Qp(]9rQGfd","wOX<3F1to:e>?(pm|NIV","n\\1w^tq+c#`v.e>\\L*aH","aOF@'lEvTStQ;}pW:%`w","Zy<_J6zqqi~/`%e;u0P`","nC[bz$a1./P;k79J.|;H","LzPl=|hi[Rm}Ry>ncL<J",":G/g:nK<v<Is*Ug&#]`V","LeJEjs~Z8/b:m<tzfqqr","C\\,[V<XOX=Be;(:6m2ts","hbbI\\k>p(VvXxi;@#t{J","gn2zHIf4[zIRtqr6fNZ`","J7;^`z_~r2s5tdh%*H&B","D5yVR4Fk~0Y$3kJB$.k?","re;6F27ytIE]1^P,H9x^","lKxi6?+T|#c,fYE@{/f\\",":_JnNp7Jp*zSw&AV/xgv","GHQO9L@E\\[kWPm2q[_%z","a\\;^[U5e;JBQKY]ngWH&","*x2:~Iot+^O(n7Q';/.@","@ozxnS\\.@:oZ6f`JHgO\\","^P#&>Koj&}qHihc`gXdh","*S*f`X8DcK,LLW_\\?d;y","Opj9dQK)#ky:Mu5FfgHk","j=<l%uop<p@Y7F[,7vjh","U%eha*b*=Jg/Wz@UL)zg","NR~'gDG@{qyYljY[cKCA","%B#o>=yvG$lHz/eM9k_?",">gTLBH8b5Ak0>O+$u=2(","s|]8BcG=Y&.S|O.2Ao7c","yd$Y&HO4S663e#<7RT#n","JRL(IQ8QZpwa@9kKurX=","3ZyEpfg)Wqh6)X4G~([x","bMIcn<J0|`8{plTs^A~l","#q+'Of|EU&+Ie<vJ2V~g","3\\Uha4HQ}~5MtIKo'0>7","wt$n2Y}biTN*OLq)1gE8","F}H%(Zb&*35u*_I|dj>$","++NWh%xLmCp\\4>Cc,%=T","(6=u5Y5i|YlAbtg2QPD`","2_AT>eBicy<i@:{VAp9K","jr2UHFU=OMYj\\Zf?$e5.","mD0k)CaGJ#awhHO7;Fs}",",+k,2aI3wp[DHnA%MQ_c","(M6[AFpAqjK9aXM05c$=","~7F}XTeAWx+9NZ'a7|io","p`2]Al23'Jm88pGB#Fjy","s%XbO@(zD9]^xRW`9<Ez","kaZ'B{n5_4A_K$K?|S1L","NPGJ&dvcl[^>d~BpBpAo","C.{r,Le#/Xym9FVf[uON","VN[Z/Orpj\\#$,or[9Ojb","vLw<4(9e\\xo~OboKy{0x","}K+@OwL8ZTfiPK/BwFE*","TueN@ASntyuL+xUrIqBi","uGWU~Cid%Ut2?d2D=|9>","P%.6p<R(eRN]z%BG,n~p","c}Q|4_fug|<hcRQ^`Mza","]1qp}M[%EgaTBjH/@Gwd","6^IVzsH0`Wj}x%B???t_","u7]jVzA^iOu\\r?j<xULT","=FJF*gq|TC'IMQ8z?n8&","*u~tVY=MODL.umcHw>Rz","Aq|Uw`5*nSm>_2vk9{zm","f)cAlSa+m[$#e(lLW=>v","T[Fgl^5x}6'0MI%VY{hD","ZMmF'`woG#F8;c6^2^@r","YzC4)zFZ,_d]u{NGYz\\k","Xn3G>+Q8x6s^f$~[Z}Z`","GufFe5mY0B{IrI?)d*_#","\\hV}~>v;*`;>?K~$+J/3","(%u%:]9G4FH`gVZ?4buR",":s@Ppkf@*EztH;y:H0|:",";{N3w/SpwH85;{J>.uiB","rUX3(DWYWwNvG5])&K\\&","6z}G{(?YTBe;7GAS%U5D","3JumR\\;O2SZd=v='b3Rb","j{VF0g+{fS3c1rZhD@#w",")@5#nIp=|7U<Ut72bE'v",";E{A.3]>?mci|%*$*5rV","=zl{+N`8E&rcCl&_Gj>~","6=}MU&eDa2zg'dvo}&q3","5Stf:Ji$1z,S_#[$'H}P","i?<M^S9tMC[l~+{up^Qy","S]]JDpMJ^cq:C3'^*Wvm","?h7x`XH/wOudh\\z^GxgZ","Juv[%(#3Z)wCo$oK@?6=","C|QdY^:e(H{*vTB1`GU:","}Zz'5W\\~k1:eg1CmL3RE","eJxsIW0DF_hV;$pZ/=EM","~.9g$*')`SQL3RcOr'@x","2(FoKyMMqFr]d24xJRoP","<`^`OebuQ[]dr8ftL.o=","8c^f@,:/X/6)A"])) (WD 86 (jI 2098578 (n75 ["<bo{sbxNE438Qboj","g@]A~F]1kT0_h5_G","'Dx?bkv/HzKs2x,B","Y4%q_3(AFlyVj"])) (WD 42 (WD 45 (jI 2696599 (n75 ["g8:w_W\\9\\*e@S,~(u#","nQi/=*dYg7HSK{`Evl","mi^R:?M)Q8,v[FJhPL","Dr4]ZlGT`YC'~R/%1e","4O6ZSchBwNyy1\\j0"])) (WD 21 (jI 1340821 (n75 ["4G[SrF6v}0~0C43L","#CLlf81+oM(iSM.A","3Rcc0;%q9H;c;UwQ"])) (nAA (n75 ["a%_R[b>$GJn*C`n`","Pqa(TSn2FfMRM4#(","'95sVcnV`Y]`oW2W"])))) (WD 57 (jI 1885590 (n75 ["5dXW&]Fe:TVo4n9v","hGTGFL`kg+_D1bR}","uB_[q5z%~Wg>~#,2","N@`gtk`f/]Bs8]."])) (WD 57 (jI 1705366 (n75 ["0Yv{~i%i@GF('}'C","fb20oti3>6a5ovd1","b5]`k:/nm24llJ.s","<v7M)dBkY&Tu96"])) (WD 57 (WD 45 (bKA (n75 ["6xF`6dNfdXM`g9jip.Y#",";'LeVgP;O=U)It'BS$ql","Szid#nX`zhMo/==e}t&p","OJ|RgD@HJ*Bn8(`5|[t3","`vCWW[/D,n<hDX(uye6X","zW8#[Wr#DA~o6@H)6OcP","#]+DjwOFOy&Xe*J,Cbv]",")G|R7m:(?b0m3M2+I&|o","%v>Y7P+BVi2>m@C_`MeB","3{`{zy:%({3LsQ1=I.5z","4W^KdjTfRsUKKB@k?U/i","$8XLf{^CB|gF@E4'HB%D","jh>'R$Wy0EA:RKW3:XEW","bi2LF}H,MN;J$j>q9=/q","TB+DjR{p%dnonjfd|I,f","sU1e).#J%P]X.EwHN;D^",">RS+&_4VLTEfoT(k?lG?","enz|7YsOa0+%3X&Uv,[G","pk>@d^"])) (WD 55 (nIp 0x6f2c01ffa4e7c65c9e2a636f02784868938da7d622b386780741622bde0c6b31f6) (bKA (n75 ["%:}u{i,EGX5GxAdlOAD|","zt,mrA4|5NN2#NLDZM{Q","bOFg#DT)gBP5|$(l8iSO","UJ&se)7.&.Z),}4h?6nU","7^ZiG5P,nF/M,qJ8t:$0","eze?7PzGg[m}uNJa+.,D","5YdwX+atb|ew}fvA~./u","bC.H{aCp9_(R:A:<npB$","@k?(6SwSm<t,ZAG7DgPK","4gvF,RViI,Wmx$?%4x9X","Ap{e]rOPc9F}?ZRCQrz.","CrKn$.1i|8q'lKh|bl>X",")Y\\UI7nL}VWXJz4{n|_@","r6Y*Kia07FwN}N3^l{)[",",gL~D(.l,4XvF}t$sz{1","~mV]o;HgGQQ)[EXk[e#`","+B7.D2^h.6]5UTuR<z=G","e8}PI2WS3wE6&F7@iH@{","I^gLK1+`Sh&+AsW$A\\(D","1fqOs:IyT/@av.@g*PIk","g#*x@lbgi>z=G/4Xg2([","7,BQ&S_MM(Q)tseg'G.Q","c1JI:=T^{=OjHC0RM8P.","=ISiFELR\\&::<Q1n:ei[","Q?aB`@}$j2+UXENRJiPC","M}}=zAF:<*pu||etD6<{","mznZ_sN}M($Vii?K+OD`","rM<2vBFJh|/e`Oj~HeUx","j`wOyX,z,Jw?(}5v?&p3","q^G&Pq?R|oCaTbhM*KC4","N(TV;9Zle9|iSV$FflZ9","*yQ8k'zpI7)OGWE2j2<Q","lsK8j.?,<8T)CggIgDz0","kSCSrdh6EBx%I/'mC?p~","9R0I`=]o:c6/'HTzGPSO","QjR<dph/b2c=]4hh@7_K","&xDKmg,D3a@yp0M*P9Ci","Dmo}m<eNz)hp$hePweiq","_5vv%q?@JhYk4u6Cg%='","j_lGDa4}Q#Qr}X?DTlx\\","R*_SYm*;e:mp?Sl$b%.q","1D[eRHiswXrM)ge+Q^k5","UUN%b%2CVWl$vC*8t>:<",";~1F]e@9RgP|k3`9}=nW","qw#O0Ly;|JdfvMFV~'yS","mz+odjb&[HA6%yy52uHf","v=oaKmqwUiPd$AxC2E,b","_X`kp<d_1(7ceDn*1^oh","kaEH:B708fP]36)\\PXOr","#KoE%P}+>(`]W2T\\j.=K","V`SYzV[@w(T1ESSCe|Eh","avWd/qPEHLJN'i&QC2nv","Huot9^|t9$Cv&:2=8Dh.","QiCZzA$K'nqCAOavF7A?","{/O8Gw3x/zFF1mD#I;*9","[4&fC3_2q,|QbN@$%ZOy","g+/iM:?2vC#A$:z0W_wx","zU\\bm$'^XkHmWBVY>5K/","H4I;%3%o*rIPHJp5cVqU","ddRW/P}MX;YUrT+Umrcn","@23`[/N&6bjhgWiA>_S(","\\:rB9$+9tN@J6`%~g\\1d","\\Jn]VWXm|Dmw6B5`/FN}","FQ_]qnx754o1kj?XOMHZ","*Ccp#H=Md+Z2zZ(78qgn","(nN_wQ686\\tn+P0)Hj:'","09r;d9%Hr>^</PuRZ#D~",":A<~vvQ+N:+&xidU)@?6","TUH=/P7#<PIe$`.17@w)","8+)0#.GYQsVb1=c~Yr_@","/7\\Y>7MXh',5[(Y4|`~)","`LuQ6jKonYAo8kz+B<`k","%mk\\VXPu[')'<7Ll/.]Q","V5^m>@}nC5sey&%$Q=d\\","0E*=ztetP9:OwkGcT^3f","coY$+ffEt)f3+^Cn3/ZK","3dBg7_1|6P;q7uOmtyCZ",",GUU_E>)o]T*@<;y8}3V","uH}<pzlCJVDy6jn1Q:qp","A}T+k]'p4@6.D&/YjYgF","ubSgr#_(6Eg6W$y_I\\l/","U8hWU9rXr9iY}};*v4_'","HcpMq_n0x(s;z5]lK9d,","3Be.fCHvsF}#;k{Q25,g","F,vB6{vx$|lKub@OYuOr","uTK])PK7A>b?+vu|+'?8","yR>xx^w:hbweT=|\\;`k'","s<qql0~hhYPmNUY/c3W]","~TOk$Bq/w7MO')]fe4'5","qn}gqJFdL6>&~^xBcVcq","b]'~dVZO(5`l^[dey/X:","^b~YZr'6L&kK\\dL8x\\`Q","7x]_B_\\Qp,3H9;\\$Mp}0",";vq1#(>>Dly7rI:2lR3>","b#_L~Uy%6g2(JSYrGA3l","i^#Ma*FZw??oL[|sg9yR","^r\\QgwKF6k(HlFej^=#h","eXj]ORZ.~$7A?{KWoKFD","3:_)]a3yoJpNpGs({<;/","_T{/OPUN\\[VOPtK@,Ct/","z2]g2:z:qZysyoJxWy/n","f79EE3:h/&ATjTG(m/|j","%yR45{YX9<k'ya;>;/oL","96I)a,H8ChGY`v&LBx@=","Y:}v(igzEf/8m$+80:^H",";]EN:)stculJ{Nv?$[Vk","CitNyIoI'm+UtKB(yxx4","D;.2V`Z`+)E/U'Lk7<jv","h~>yhl3je'@5#w5PZf[>","}?2Oy6_nsa72(`vgX%mR","m0G6p=#tN4aXwnl=^yYx","U@REIxIkg<HT;/$gC*Fm","l^.`f_6`f}am(L~5?7K.","{B?HSQF7ohLV/E;SUC$>","dCLgR01smqpn$gu%u{l7","PyJsy<J>\\Mc$c(LR$L1{","AhZ#'o5K`8,*p6B2a>'+","8^7;INuw<q~4fE:s61o}","StZ:,U5fjpS{p9qKV6hv","tiQ~A.]2^5G~#>D,J[\\>",")tg1Hgu8(QL5XkdhUpIl","4vGc)GB<ofaeE)P2/^gd","#Cw(I`q<iU@g)ZjXiq?*","\\7E?e`GQ\\3J8f1};6m=.","ZVe%)s8l[?`^93wqxWVI","wPoLmH\\?(94AkHxUJb9P","m1b(:$gGlkMi`v_Y;x=9","ui`%y<:2pPsA8W5}.}wy","(DIegqubQ~='*~4aysxs","#dH);'^_%((FIO]>G8J,","9sr):{Xr}N:_|ltxPwWh","]ERl~/qFlkK|kZ1G2\\Td","6>)R'p^HNyb{m^?z/O=>","],\\POH"])))) (WD 47 (bKA (n75 ["Lam)xd=Wo:_B&{k$?pFF","5U4HrDoU[|%VxVvdvC'+","UuPb7{(2Qr;}|C2H@w/.","{9Zh2eR+i#aK++]1DTy(","F8TONVf.I9#QAT#~|2[{","Ui+vDu4|J@%6)w8[(fHi","s.F43AUieb}.OaVBFbf.","X,l7@gNZLGp6VsKmWqy+","6umq1c`k}Uu/iroU#9#f",".>r,5K53xUZ~*rDx'Sqn","4/+_@=RMn5)XPVnSB3WJ","/1h.l^;j/0Q5r;Dc`aUQ","*GD.^j~zouq'A?%5~1S#",",@ZJAu/BYj;_2;Pa_<j5","X*E0I[)WA=L)IZ**cw?n","aX::K@C:U9RU(?usVVx8","AG*QD_t{Lp~.++P0}*t4","jf4`IN(glVJ3*mOw7eJq","DUcHGW9m_BJo^w[qy;fr","]hq2Zq6K<%3]dAg]0Nlc","#o2?_7(#K=ulTqqf}[6u","oj[O')g*U7UL>NR8_T)=","W(iaDKEt3^8Le,c}h_s?","vU%20OgW~B,<KBrJV+%@","}^z*B]n,DM}WFg|&A8hL",")IWgY]yb<kN:|vgj#nq\\",")b%n7bvk=jow^?}GR07X","^4u{|hWOYT5oDZ4HmJDg","Ee{'{DMdZZQk3@'L:gTP","'GmqVyx;]n/8oIs>$`4M","XWXusqEm)v~)E;E|,SZu","nwT.Z/cVw)Re3bp32CXP","R44Yvx*zK&c\\K['q^Sbr","HT9,g9a^wLpk)0&?&t^n","4I,W(u^FHF(Z10uX2HB_","'L=cPJvb0|;3chI8i@#M","m<sT|9,RPSBR|tk)6S?G",",'uU=,`Jjv9sTU5ir%,`","YwgLZ(N0.;Y{i0OfWd?}","e>{3xKkw3>U_zop=9d8m","/>NXeNp_gXx[MU7]^6CT","VIhO]]`X~d[U/F#lwFmb","ENatWEc6nHmMqwl~F,P(","1z2oV~w,Qff~c4}9STUY","(d'yKrz=31{d5EW/xdZ1","SziOA=%6atg4e5Df?,'/","3vHgnuQ)G(WbqnTbiylU","mY<UTV0D)@F^k,*Fx(ow",",+_\\bYLn?]&h43$+ctX]","e;88~7305NWRAd.\\f@Ow","zm[uR.$L@=je3D@zrtu[","u6X9J#8/9o@/}P2e/48V","+X?df<5N'36JIh7n&#&m","J0(J|^j;CYB=uVh;3vK_","Jm_C13)YlDQ>HSN`~HDp","3weq&S?3.Tzn_/r{N0yL",":m5$CXl\\Si/H4_*Ah(o)","ecG<$QS&S`fP'mz(j|AQ","J#|I'}c'Mz9HNx}.pL=P","fz]w7P9'>o;pq[HTt{da","Gbnr;\\C3PJQS1c4{bt}h","Lit1p\\Rt0zH#OIc;'dU=","R{@0KtP:hg9L$&]_7U1n","lOxlK$Fi/\\A/G:c._L]E","Yke]a>n3T7~Y#zO6XsaS","HA@q,7A,0O/%zTU7D]A3","Lt>[q7K:w&K|H3>,g{AY","]r5nP|v3QwAioT6w^lEb","8=>tGC8^/y]=C2;G:oNJ","e7CP]2$2CbN%.(U0f3zI","A9U]TACc],gddrFg[GZ@","z$eDCu%o</)=r'Zw^xZ,","$y@*5Ityd1'<6ZIE'M99","_.WdOWx]9T]G&_wozvj9","Fc|PbwB&#?0|,@Z<^iAs","?.(Q\\wlbu|15`4[bnEPU","PA?.d`/4\\[U'[7*wshJD","/h</CzmQa3kWjiTZ>&Ok","&30rUO'F*{q,Fn+ogUqP","~9$GZ4V_Q^J2f1_Q9UJ7","9n/x}Inn]&2%*fq:)|*z","f]h\\QaC8$~F~ubQtxT3n","hhXY\\RDtIJ>og41eJ.n{","%q*=X/vjKqVZ]g_.#sFm","r{y]h5H{[x@^)uU>~~,7","h[M\\_r<>W=xPFCe(_FBZ","z3v<0y3nQ(^bx[GACo`<","F`f#u<<SeUX8UW+1?mNK","u5cDE)8sjIMuQH*?<rk0","n#<BAeAU,+\\45=\\Rx&%[","\\Rj4O]oFpTo+s)'JLLwe","sL;X2R*`,*eijfuArS,/","@Y}a@:u>rp)Mr<2?e8Ry","yrR*zt4`XKF(]ly@2O\\Q","EFU|Ag/q#I814N~b9AZp","c#{9>6jU1Dc}j#P;&@e@","|tqL.wyZm90^1"])) (bKA (n75 ["4~0Hj)?kpaAh8h9X*WE+","=b\\aUR8Y(v9;WvTDvVsa","R7+(A0<;h$BWLb*YiT(p","f48=HO':lj&j{3jLD>J:","u<m{|QSvD'~.Yj[su\\#q",";tgvaU65brK{kxglF]t#","x@eoOFL]T;NuS[luXf$)","n']gSV473[:UmZ7P'OT.","v}Ib@pmX36T?JHRq`dFz","1N0'KjM.TqeF4oE9)^i*","]=}sUxc>?`|k'48HENt?","R9>h@^'LIbiuJ(jOdS>R","b}psKBAp*wI)Pp%irJ6M","bX@,9Hkjm@Jx;5@p[ed1","a.9Gqp0o;mPgs+|YOHJ^","yykgg%1dGS~k{P|Gu2tl","3Ek8[`^26w26JpY*ol:U","V&`j)l;t{MU7'.$[YCb6","Bf?Eo%SMej09ZQ#vK/|(","5++eL%(Mm6^xT~0W5`5z","zOo:>BUG?VF5/*q?h^F~","O/Mv%9rh0pA1B,dUAXeb","/jJ)g.LY4Kd[O[aybS,8","iA'tu@U^yQA=rB{uX*i#","K^~zLPtVnRRGKqHD8AE.","}JLvA1)r>.M`Ke&hFU?.","bPNkQ14$D\\u+1XH?~_l:","R`^lbW44.q0;~H>xt*V9","#Vv/L0.eKb_:'p*vCp3:","M0%C@?I)$k=_(<Ds=({`","ixb.$EcXQ&O8Ru218Uy8",",vbFu[J=s:Zotd9)@.lW","T|$u5*Y%Kd(5~dVyln6}","9&jZr{*;$ua,QGP=rGf?","~}Hl<nA1}yP5pzK*#l>)","0Fo>MT_qH>~(NLy)/qRD","xf<_%l7*8=1SRW6@gV(A","'t,]%AHGSX|WfrU8kekI","Haq>F7)z9N{DV|T5gc,3","$>b{+*G3#x$xTzt4\\73i","6>R'deMDUn)udoOih=rd","Q8\\X5oCji)rxiT<YQN>(","QS_OAaH)=4jPZgzYX>89","9XrHd{*E)+EYCVm_i1Pp",";4pwJ+_FI#h5S{mccZk*","^(rw@kZwa5RXXX:qk=iL","%X;~5AGo+V`f#YP#J\\o&","PDo$~TZQ*e9bRq8g(o6j","mWi1y6l9`n,wU];iF4.]","a7&X(UKdTVzr;cQAOV]+","X94(9>5xDH]j13T6s96R","5>J?xV+gD98*A]_yyt}T","9+gnA^p[C/|#7#%@mj#(",".F;ScYutXP_u&4SwHOpC","$0Ha>e\\Ha`743;\\?X+eT","T?)/Nh09nL,NzyX+%a:,","$8vcT%vG,rAZu/xI&P/^","s,l:mqyF)S%f>S}s86DT","P9;]~|7NnJqlt?+A`3Ur","g<g9?jK$zx3zqLbOppia","+LR6,28Hb>V)FIh_&M[Z","5fk|pOLR9b]:}1:.MD@|",".#0KO{PH(q|5+?KAN;R=","{7:VK95M4i,Ic1NpMy:(","e9B~;4yHNy#{L&6Swo9v",")%`n}t/yk/}Ikh/')ne?","/aIvbu{7:x8qL(/CLM,G","O*Y4o>'^kUs539qOb(4}","P'x<=O(cIT.}T5MYmfdm","#|<xOTnr)J_;nOG'SMv3","b);7MTlwVR#lC5Fx@ZRr","$)4,F*1bE??vE#)l#/>o","jU}3Ty3:S\\WyM~|AX['6","A3RO<lI~]=_MzuB1D;+,","g1y&te6A{`%5*<2UO0:B","EGpBpGU6%Dp]>zvX)^(i","RS#FI5R)PK1MKah,Ycz:","|P4`E<x]u7KIXNwu*mzJ","%r;`1tH{7DQ`]rNM[<Uh","UCe2kW{2KSJ)nuR[0IPZ","WkHU6:~7Q#SA(W0N5uB.","hZccC:NT[3\\iY7NGxuu:","p<wA6<Aer(gk1piTj,G3","LULWyj2RWoDMwKR#mf@9",",2wq/HQk~%MI+:@rd.JV","G]gFXO|9{K.#o'>%^CW{","L`T%R(CNCOoS\\~.G8__d","CM{0FsP4zO'=5Q^.$4r_","pOc;C1KD*>e4w$"]))))))))) (jI 3098005 (n75 [">hz>M?lN9nR=(VMQ1'","WG}hIVu_DJJ_NNslvf","8e>H_,u#yuVCTZK_iN","Xpgfk}jy6y6AFr;UzP","`~^ynZ[$p(hSRr'2Wr"]))))))))) (WD 44 (bKA (n75 ["OuSL@?@PIMzT<u]_V*lB","aM>JCTUKc]%csUU$|5xD","/?uM/@j*A:';k16^LM`J","UBMV'=5M@73Z~D>Ge=:.","6D'6=gRtT(&@r*X5[PHR","p{oo[p?.8V94+l+>>0sf",">=r2GFL6tn^~fvlpB<45","8NJ@e(A3(^pE+`lqf%e%","~BQH)YqUkmof+ofkS0Vu","T'N?rN%I>raJR6{|,tYF","@_|>6NCK%mwB'X6=qmLF","(ba`gepC,B]o3&wYe+(p","FVUnfYc>Aj=oYL(>={fn","[F=i0;Z_%Ts(1,UYJzO8","ghlXo@;*Motsu%>)8&<G","i17qHj<](%Y)u5W)Dy>6","4CrliT2G\\OZy']`cbsMu","GbLQ~wd(U6c8~eKjU[,H","JF~3@'I/RUO?F\\:llH0%","$U8~P34/@M4}h}'fL';t","@@|wBt1'u?s1[0`DS9k4","+PHs$vHIp9LZ;Ci/4ETb",",?Lb\\48+5L+t8tU5=aKI","xoEL$QR\\hv/=X7qj9&;S","A[f4ao?K=9vB%(B)aQC5","LH}j/Mt%rk4_kBu}<zYn","f2=:)V0FtG3&l;y)'`T#","|KT&u=]ui&wi6:id_4>=","@lxrZi>vmjShy1m<R%%v","'?NT;yfwelGKpy6T`Oei","w0[GmJKS0K#\\(%`TuaXE","'L%qy6<c#G:4yDIGf,vg","Th;k/M[0F,7fZBy&$N=E","n+E+>DV}B;S[:hBXW.7m","LS86*ag_nsu3mlZ#2p2`","gcFn<6tYE_L1\\wgy1Pxi","E)<pqL%o`Hcvz:gPL9co","fU/n[;dY$}y7iPf|O'[N","RjW^~f_UDYy)ewCD{nYt","j~Q9x0%hFNX./O;aG><1","3V]&.Ru1&7}Al3m[n$6{","iJB1>eWF8=VJtv)0A80q","]c61#do0tKkMYi^iqWyz","Nl{:}}0kJNqdG:(i$k#{","}X}XE^{&Hn[TO[)[=V<J","C:O(/f9*2H{U5#BgUo04","KkRQp(_kmxo']cQ=V^~E","Gn3#^kR|P=mZ1I+2=f>t",":elD$U@f2%m\\U=hx3t']","_`lhw%'R}D_)6h`oUMIO","6(VkY$b\\q'Sw&ogNdpB(","Q2[ue/P)A&kge0@t/h|Q","Rw/p*;z@r4%Pz{rF1BKv","#o['(gCsW4=@#7f{ZnSY","uCxabaVJ1z4fb'#|Tk)N",",&s5sctT)$$&4^wp_aD7","4uFcNRRG@xR@ab?V?>GO","w.e`/+ZX&oVDN%Z{ADAI","H@uU)3y]%,e3BVU5a`6f","o?p>X;u8T]ptzJ2Yr8q6","jO<W?17gopMJXZ['t\\AZ","Ra]`+E8svCbSbVk*QYDz","KV8fae4kK'ZqN$N>2LHb","W:5RG(a4|$B6eR};*T?6","_I0MEYHrq+AA\\))}SS[V",")'CH=DXl]x*,RmwDFh9e","?7'w4.MFvgvLw;Tv?{jl","L]E4Ec5>%'pAJ$dv:\\4?","s\\Slmz&]0Ykd~j[.`o}s","n18qT9pz@N5xJ6x$p.e$","zQyy*ql7?{v?qqv`C{u.","X/vAaPr@hlS][kqB|^85","R?4iu>MDn,,1C4F8rPcw","S:|d6hU}uW$YAtbpXOuC","4;7'L,9I6=X9C\\]S[`|E","d[i4zyBJn75X%cgz%H<<","yGg8V8.[UGg.>[vjAc^D","Fc=E<jK&i|Ny\\_u0qwoe","BeWzk8AG5U4<{8sVzf%m","k%pj6@XSL?U8w|.w,?cq","y3(L'8v<]W#_JzX=U@I=","|%.q,Dt)E8D[VVbF|EyF","x'm_.'O]8Lz]ttj2|<\\m","*WycgQwR6/VmsNQY7|{m","Ve5^+@m\\aC72ZP/S/[5$","\\CJzT)%;w@8:O7Fpbp3y","W^RgxdN|%v@Gh}36h5l,","h8NI`ZUuU=U9P#;%0]zf","tuhz'b_9WO97~Bq8^hm?","F&r[}y{RRLFF63C?nq|I","*DpG\\Oks<zzDQ1vI'`oU","ks*odE2\\)L@DY}:D2{r_","b&kY5}@*wv(p4B2@TL7z","Ee*Hhd6`UUotF>tF%L:0","?cPP?@_/:,&zDHx>#vog","}rz:DSK5yyXvv:/*|N%[","o<]hYE$:S^8w\\q2[<e2%","&Xp&UtoLQ>|C73G6&~J(","O'W5?e?&S|yxNcL=gTkG","5G8Dw"])) (bKA (n75 ["'5Bd'Hm0z'z(NP#RBdTy",";o0qX]$ZYO_qEZS}N%LC","Uq+#Kc_1,|7s1}PnyNfs","Fdw/pI@#oWAL36]>c)mP","@+qw(IE\\yy?k+\\.fN~Pf","8}:)4q^+|S>8ZhhKPsH8","qmym=G<,$yB|q%k@>ihj","7~@ES~rLSh`E#.IUOXUt","<}VE+Y*)4~&kWs^pzkg_","8;DIdi'f/|sKV`iRQ1E|","LA/RSvyfC,#xyz1Kf=G~","EQ9.uiv+SgA4hK:jS@Oq","?`Xo=l[fZi^dHvg`]O,$","+'Plv&^F,[jO8g;y4SGH",",7ol)<.[%[<j3ciG/Oq2","<@w$:usDR\\ImSm$wZ`a^","7OqXRN9h;zKw?)NW:wA$","jh(3K:E)dlPR<QZAvqd+","'.8[N/uHJlM]j|+eLtjt","d3YQ|_)~'A#.Q2PwKsY6","b}rIAQsc8/=V[W@bT?'{","FKU+4K_@,``:qx*i[%DS","Sxw5x6xCof&1ft:eX2#(","ns7B}CYvn*l5I)\\&mGY`","5/7F~I2l]9dN(Mv3b7<o",">/ibULQQi|]0|H3qp^x:","?Db7T/[wz5mQ,iJ9@CO;","QTMbpniJ>JOOT{dL4dHc","KDne.WNjO/,A^D\\U%'/N","uZ&L##U#,^UKDZ%ZwF6{","2iTfNmj(?=x&^xsZJ_6)","DTIg#I8{z%tt7EdM?@*L","+E{^VuQidzxZ?xvIlc)E","]yt/pbn90}hE@\\iFo[u%","7TLW$zBL;_x?TALAm>qx","nIkVug.Py6r~{h,^V~|S","[.A*yn/([vm*(2R`HX?v","=TJ)m>M:_4zR'Ld5$^Ub",";k:W:w.@m{M*~qHeM%^^","u}h0]cRy1}[b;?]oa#bT","ZAv7VRD)[L9O8a.A4_|?","]`1h>jDtuKUUg?{gR.EB","Aw0)I;\\Z|jQa8]iIk5E=","*XCS(t}GeL]c1Mk?5pX3","$;MK2C<S%tzcfVlPdTwN","1b@)RLx`rO5e7;XtVb6{","{E<]Qj9HGKn)+5mtsqJb","?Oq|e\\(wW|bO+;W?T43k",".8\\2hjohl6+^jQGVgv\\F","p..`LaCmr&q5|&,`&jc=","+Ij,\\)lqVg.Rh~)}GvE0","s&XKDu.15i3p:Z9KPH1x","o0]|y}``&XuWJVBd5mPB","g)Z9pDwoIJDGG>+?[@.E","Ed;4?yN(t~./p5TBI0rB","rgjC^:4\\Uo^brLV5.=e;","f,)}?=5HNZUZS]i#N@X?","L0xk'neD#3i;}rJr+(Bo","zFs9hnu7\\^kBe<oxbLfn","uzYQ2{g]}jqJG'%[,:\\t","oROt{B*Qqx9;7UU*u?{=","D>L'g4HB~6Db{W[p_T3p","x9hLa)<aQYkO7zLwT]Zi","\\w\\?q`i_<Ar0YzY[ZDI]","<T#wOw_.:7x_CdS{0uH'","tsd@t'_og%L_+/*g/CRe","8rAC:R_Q8hxmQ<e]eS0o","](RM~mD`p\\oLB?agxg@n","'7|.Cmv#Sp{Jmvp}l7IH","yY<6^:eT37lf>DKO`(D`","(g3D&qe*zK7T]J>[*W\\k","M;U`ig|nyY~lako$}yDE","b7&o_PoP*l^%#J>TH2<\\",",uedK%}2pt<@[c}O.8qZ","|+?rxR44PFw]WL4>HV''","K\\h{fH:g{5Z,kU3fMHmJ","_~Qeo6:M]jADS,:81Qv#","UIkK7t%riGw]K#AYfSDA","IOiH6n9T6;Stf(B1FE.x","M;@Tt7zL^|`J$>a5=iZu","^:T4RmdE\\w/o>1m\\)M</","CypkGZ<nFz{r&11qHU'*","e,2E<A0\\y[^m`BB)hKLI","i5KJxw}$lZt&~l0FCsW+","&+(f{9^Q>9K1B@`x(D2c","t;/jvW:2ar=0U]6EjvvO",".ja(ajPrK`A.4CU#.HZ)","lExg.]5xQ^2WE4E[D*?[","Ho5#<uD?x$Hk(zSt.lS~","2d]ax]QIMj'uhxaRhtu>",")mic~Sj=68bts3zAcg{u","DnF;@dtsxH9K=+O`5X1X","?BF?HW}meW7A:Sc}mOuk","JE|hY%VGK~[C9T@<[9l_","4](5a}J>(+gw/)Pd.XZJ","KKEI`y2zzlcg[S`~+c)k","T/eIZLX.|l4REZZCBvgS","?.sg3Kd9pfsaw+D;vjmi","9Y2X'AIJ)/l0XcO:,4~U","Co3`ld(l%/hSW%.`7cnN","6%#$MG04ziEktFY73I6$","ZVFx3AMIP3&b9spv"]))))))
  ⟨⟨⟨⟨⟨⟨d3,⟨j,x⟩⟩,⟨⟨b1,B⟩,⟨N,b5⟩⟩⟩,⟨⟨⟨I,d0⟩,⟨b0,e4⟩⟩,⟨⟨d5,C⟩,⟨g5,p⟩⟩⟩⟩,⟨⟨⟨⟨a2,E⟩,⟨t,q⟩⟩,⟨⟨L,e5⟩,⟨A,Xh⟩⟩⟩,⟨⟨⟨W,c0⟩,⟨M,c2⟩⟩,⟨⟨h,F⟩,⟨c4,d4⟩⟩⟩⟩⟩,⟨⟨⟨⟨J,⟨g7,g0⟩⟩,⟨⟨G,a6⟩,⟨S,V⟩⟩⟩,⟨⟨⟨a3,g8⟩,⟨d2,b6⟩⟩,⟨⟨r5,h6⟩,⟨q9,c3⟩⟩⟩⟩,⟨⟨⟨⟨n,P⟩,⟨j5,k7⟩⟩,⟨⟨k1,v1⟩,⟨j6,u8⟩⟩⟩,⟨⟨⟨x9,y1⟩,⟨l0,ubc⟩⟩,⟨⟨bQ,ulW⟩,⟨ucr,ubW⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bN,⟨bu,bm⟩⟩,⟨⟨uce,udJ⟩,⟨am,aq⟩⟩⟩,⟨⟨⟨aG,aF⟩,⟨aD,aB⟩⟩,⟨⟨ao,aw⟩,⟨aC,aA⟩⟩⟩⟩,⟨⟨⟨⟨av,aH⟩,⟨bP,bI⟩⟩,⟨⟨bM,bJ⟩,⟨bG,bF⟩⟩⟩,⟨⟨⟨bH,q73⟩,⟨bO,bK⟩⟩,⟨⟨bA,bD⟩,⟨ap,al⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bL,bo⟩,⟨bx,bt⟩⟩,⟨⟨bl,bq⟩,⟨bj,bad62⟩⟩⟩,⟨⟨⟨aO,aN⟩,⟨aW,aY⟩⟩,⟨⟨aU,a_⟩,⟨aK,aL⟩⟩⟩⟩,⟨⟨⟨⟨aZ,b7⟩,⟨aV,bf⟩⟩,⟨⟨aP,aT⟩,⟨be,b9⟩⟩⟩,⟨⟨⟨aI,aJ⟩,⟨aX,aR⟩⟩,⟨⟨aS,ba⟩,⟨aM,aQ⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 18000000 in
theorem kYc (r:Cell .ha o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:klv .ha k l s a d o i b yy P R H T v)
 (ao:umA .ha false (k+4*H) o l a g yy R T v fee):
 0<=25*k-50*s+23*a+42*d+4*o-23*(a%2)+100*i+74*yy+37*v:=by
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
 have av:=r.data.second_source
 have aw:=r.data.denominator
 have r18:=r.data.second_factor
 have aB:=r.data.second_wronskian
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
 have am:=r.par
 have r31:=r.s0
 have al:=r.ke
 have r33:=r.boost
 have aD:=r.h0
 have r35:=r.hc
 have aF:=r.tp
 have aA:=r.ro
 have r40:=r.one
 have r41:=r.sharp
 have r42:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain ⟨r43,r44,aC,r46,r47,dy⟩:=r.ze rfl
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
 have aq:=K0y r pr ao
 have ap:=ao
 obtain ⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=ao
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[ujk,Bool.false_eq_true,if_false,if_true] at det
 obtain ⟨a₀,a₁,a₂,a₃⟩:=det
 refine ak (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr+uu)%4)) (rD:=((R-T+xr+uu)%4)) (rE:=((xr)%4)) (rF:=((yr)%4)) (fee:=fee) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-r0;omega
 ·clear*-r3;omega
 ·clear*-r0;omega
 ·clear*-r0;omega
 ·clear*-aD;omega
 ·clear*-r35;omega
 ·clear*-r5;omega
 ·clear*-r5;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-r9;omega
 ·clear*-r10 r8;omega
 ·clear*-r11;omega
 ·clear*-av r18;omega
 ·clear*-av r18;omega
 ·clear*-r18 r44 r6 r7;omega
 ·clear*-r27;omega
 ·clear*-aw;omega
 ·clear*-aC;omega
 ·clear*-aF;omega
 ·clear*-r10 r12 r8 r9;omega
 ·clear*-r20 r8;omega
 ·clear*-r18 r25 r43;omega
 ·clear*-r18 aB r41 r43 r8;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-ey;omega
 ·clear*-ez;omega
 ·clear*-ez;omega
 ·clear*-ty;omega
 ·clear*-ex ey je op we;omega
 ·clear*-previous;omega
 ·clear*-pa;omega
 ·clear*-pc;omega
 ·clear*-pe;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-nd;omega
 ·clear*-;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear*-eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-r26 al r0 r11;omega
 ·clear*-r26;omega
 ·clear*-r26;omega
 ·clear*-r29 r44 r18 r0;omega
 ·clear*-;omega
 ·clear*-r0;omega
 ·clear*-al am r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear*-al am r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear*-;omega
 ·clear*-aq;omega
 ·clear*-r31;omega
 ·clear*-aA;omega
 ·clear*-r24;omega
 ·clear*-r10 r21 r8 r9;omega
 ·clear*-eu;omega
 ·clear*-tz;omega
 ·clear*-tu;omega
 ·clear*-r26;omega
 ·clear*-r23 r6;omega
 ·clear*-al am r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear*-al am r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear*-red;omega
 ·clear*-r3;omega
 ·clear*-r3;omega
 ·clear*-;omega
 ·clear*-eu;omega
 ·clear*-ez;omega
 ·clear*-tx ty tz;omega
 ·clear*-tu tv tw;omega
 ·clear*-r47;omega
 ·clear*-r8 r12;omega
 ·clear*-r18 r25;omega
 ·clear*-hh;omega
 ·clear*-r23 r7 r44 r18;omega
 ·exact Kd4 r pr ap
 ·exact KaF r pr ap
 ·clear*-op;omega
 ·omega
 ·clear*-na nb nc nd ne nf;omega
 ·omega
 ·clear*-na nb nc nd ne nf;omega
 ·omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-al am r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear*-al am r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear*-al am r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear*-al am r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear*-al am r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear*-al am r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear*-al am r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear*-al am r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear*-al am r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear*-al am r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear*-al am r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear*-al am r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear*-al am r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear*-al am r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear*-al am r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear*-al am r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear*-al am r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear*-al am r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear*-al am r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear*-al am r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear*-al am r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear*-al am r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear*-al am r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
 ·clear*-al am r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionHaX73
