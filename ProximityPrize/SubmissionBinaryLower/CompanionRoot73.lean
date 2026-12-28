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
private theorem a8 {R T ν h:G} {b:ℤ}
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
private theorem ab {R T ν h:G} {b:ℤ}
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
private theorem ai {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  : ∃ h:G,deg (ext (planeMap A.nu)+h^32)<32:=by
 obtain ⟨l,m,_,bound,_,split⟩:=usP 7 (by decide)
 change l.natDegree<128 at bound
 change Ndom=l+m^128 at split
 let P:=(C A.gamma)^4*((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
 have sd:P.natDegree<=2:=by
  have r:=uw7 (C A.gamma^4)
   ((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
  have h:=u6E (Polynomial.X:K[X]) ((C A.eta)^2*Polynomial.X^2)
  have e:=uw7 ((C A.eta)^2) ((Polynomial.X:K[X])^2)
  simp only[natDegree_pow,natDegree_C,natDegree_X,mul_zero,zero_add,mul_one] at r h e
  exact r.trans (h.trans (max_le (by decide) e))
 have form:(A.nu+m^32)^4=l+P:=by
  have h:Ndom=A.nu^4+P:=A.loc
  rw[show (A.nu+m^32)^4=A.nu^4+(m^32)^4 from add_pow_char_pow _ _ 2 2,←pow_mul]
  rw[split] at h
  linear_combination -h+((m^128)-P)*CharTwo.two_eq_zero (R:=K[X])
 have sm:(A.nu+m^32).natDegree<32:=by
  have dc:=natDegree_add_le l P
  rw[← form,natDegree_pow] at dc
  omega
 refine ⟨ext (planeMap m),?_⟩
 rw[←map_pow,←map_add,←map_pow,←map_add]
 by_cases z:A.nu+m^32=0
 ·rw[z,map_zero,map_zero]
  simp[xdc]
 rw[uec jK _ (show planeMap (A.nu+m^32)≠0 from fun hz=>z ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using hz))),spatialDegree_algebraMap]
 exact_mod_cast sm
private theorem aj {R T ν h:G} {b:ℤ}
  (tn:T≠0) (eq:R/T=h^16)
  (td:4*deg T<=b-2097152)
  (rd:R+ν*T=0\/4*deg (R+ν*T)<=b-2097152)
  (low:∃ a:G,deg (ν+a^32)<32) (dn:∂ h≠0) :
  4*deg ((∂ h)^16)<=b-2097152-4*deg T:=by
 obtain ⟨a,ha⟩:=low
 let v:=h+a^2
 have dv:∂ v=∂ h:=by unfold v;rw[ufR,uhJ,add_zero]
 have vn:v≠0:=by
  intro z;apply dn;rw[←dv,z]
  exact (uh9 _).mpr ⟨0,by simp⟩
 have cap:deg (v^16)<=max 31 ((b-2097152-4*deg T)/4):=by
  have form:v^16=(R/T+ν)+(ν+a^32):=by
   unfold v
   rw[show (h+a^2)^16=h^16+(a^2)^16 from add_pow_char_pow _ _ 2 4,
    ←pow_mul,eq,add_assoc,←add_assoc ν,CharTwo.add_self_eq_zero,zero_add]
  have nz:=pow_ne_zero 16 vn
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
private theorem ak {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  : ∃ h:G,deg (ext (planeMap A.nu)+h^64)<64:=by
 obtain ⟨l,m,_,bound,_,split⟩:=usP 8 (by decide)
 change l.natDegree<256 at bound
 change Ndom=l+m^256 at split
 let P:=(C A.gamma)^4*((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
 have sd:P.natDegree<=2:=by
  have r:=uw7 (C A.gamma^4)
   ((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
  have h:=u6E (Polynomial.X:K[X]) ((C A.eta)^2*Polynomial.X^2)
  have e:=uw7 ((C A.eta)^2) ((Polynomial.X:K[X])^2)
  simp only[natDegree_pow,natDegree_C,natDegree_X,mul_zero,zero_add,mul_one] at r h e
  exact r.trans (h.trans (max_le (by decide) e))
 have form:(A.nu+m^64)^4=l+P:=by
  have h:Ndom=A.nu^4+P:=A.loc
  rw[show (A.nu+m^64)^4=A.nu^4+(m^64)^4 from add_pow_char_pow _ _ 2 2,←pow_mul]
  rw[split] at h
  linear_combination -h+((m^256)-P)*CharTwo.two_eq_zero (R:=K[X])
 have sm:(A.nu+m^64).natDegree<64:=by
  have dc:=natDegree_add_le l P
  rw[← form,natDegree_pow] at dc
  omega
 refine ⟨ext (planeMap m),?_⟩
 rw[←map_pow,←map_add,←map_pow,←map_add]
 by_cases z:A.nu+m^64=0
 ·rw[z,map_zero,map_zero]
  simp[xdc]
 rw[uec jK _ (show planeMap (A.nu+m^64)≠0 from fun hz=>z ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using hz))),spatialDegree_algebraMap]
 exact_mod_cast sm
private theorem al {R T ν h:G} {b:ℤ}
  (tn:T≠0) (eq:R/T=h^32)
  (td:4*deg T<=b-2097152)
  (rd:R+ν*T=0\/4*deg (R+ν*T)<=b-2097152)
  (low:∃ a:G,deg (ν+a^64)<64) (dn:∂ h≠0) :
  4*deg ((∂ h)^32)<=b-2097152-4*deg T:=by
 obtain ⟨a,ha⟩:=low
 let v:=h+a^2
 have dv:∂ v=∂ h:=by unfold v;rw[ufR,uhJ,add_zero]
 have vn:v≠0:=by
  intro z;apply dn;rw[←dv,z]
  exact (uh9 _).mpr ⟨0,by simp⟩
 have cap:deg (v^32)<=max 63 ((b-2097152-4*deg T)/4):=by
  have form:v^32=(R/T+ν)+(ν+a^64):=by
   unfold v
   rw[show (h+a^2)^32=h^32+(a^2)^32 from add_pow_char_pow _ _ 2 5,
    ←pow_mul,eq,add_assoc,←add_assoc ν,CharTwo.add_self_eq_zero,zero_add]
  have nz:=pow_ne_zero 32 vn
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
theorem Kdu {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  {r:K[X]} {c:Tag} {v w:G} (j:Pass A r c v w)
  (Rn:R≠0) (Tn:T≠0)
  (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4):
  ∃ (flat pure fine deeper top:Bool) (cost:G),cost≠0/\
    4*deg cost<=NativeAlphaData.kqq D s-2097152-4*deg T/\
    (∀ x:L,u2s c flat (ord x (ext R)) (ord x (ext T)) (ord x cost)/\
      ((c=.nq\/c=.nr)->uwk flat pure fine (ord x (ext R)) (ord x (ext T)) (ord x cost)))/\
    (fine=true-> ∀ x:L,if deeper then (ord x (ext R)-ord x (ext T))%32=0/\
      (if top then (ord x (ext R)-ord x (ext T))%64=0
       else ord x (ext R)-ord x (ext T)-(ord x (ext R)-ord x (ext T))%64<=ord x cost)
      else ord x (ext R)-ord x (ext T)-(ord x (ext R)-ord x (ext T))%32<=ord x cost):=by
 by_cases c0:c=.nq\/c=.nr
 case neg =>
  obtain ⟨flat,cost,nz,bd,loc⟩:=K5b A j Rn Tn norm
  exact ⟨flat,false,false,false,false,cost,nz,bd,(fun x=>⟨loc x,fun e=>False.elim (c0 e)⟩),by simp⟩
 have rn:ext R≠0:=(_root_.map_ne_zero ext).mpr Rn
 have tn:ext T≠0:=(_root_.map_ne_zero ext).mpr Tn
 obtain ⟨td,rd⟩:=A.u2l Tn norm
 have zero:4*deg (1:G)<=NativeAlphaData.kqq D s-2097152-4*deg T:=by
  have z:deg (1:G)=0:=by simp[xdc]
  rw[z];omega
 have even (x:L):ord x (ext R/ext T)%2=0:=by
  rw[ord_div x rn tn]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,pick⟩:=(j.atSite x).atPlace
  have a:=pick.new
  rcases c0 with rfl|rfl <;> exact a.1
 obtain ⟨h,eq⟩:=a7 _ (div_ne_zero rn tn) even
 have hn:h≠0:=by
  intro z;apply div_ne_zero rn tn
  rw[eq,z,zero_pow (by decide)]
 have oroot (x:L):ord x (ext R)-ord x (ext T)=2*ord x h:=by
  rw[←ord_div x rn tn,eq,ord_pow x hn];rfl
 have tl:4*deg (ext T)<=NativeAlphaData.kqq D s-2097152:=by
  rwa [uec jK _ Tn]
 have rl:ext R+ext (planeMap A.nu)*ext T=0\/
   4*deg (ext R+ext (planeMap A.nu)*ext T)<=NativeAlphaData.kqq D s-2097152:=by
  rw[←map_mul,←map_add]
  by_cases z:R+planeMap A.nu*T=0
  ·left;rw[z,map_zero]
  right
  rw[uec jK _ z]
  exact rd.resolve_left z
 by_cases dh:∂ h=0
 case neg =>
  have cap:=ab tn eq tl rl (YJK A) dh
  rw[uec jK _ Tn] at cap
  refine ⟨false,false,false,false,false,_,pow_ne_zero 2 dh,cap,?_,by simp⟩
  intro x
  have h4:ord x (ext R)-ord x (ext T)-(ord x (ext R)-ord x (ext T))%4<=ord x ((∂ h)^2):=by
   rw[oroot,ord_pow x dh]
   have l:=ugV x hn dh
   omega
  exact ⟨fun _=>h4,fun _=>⟨h4,fun z=>False.elim (Bool.false_ne_true z)⟩⟩
 obtain ⟨u,sq⟩:=(uh9 h).mp dh
 have un:u≠0:=by intro z;apply hn;rw[sq,z,zero_pow (by decide)]
 have aw:ext R/ext T=u^4:=by rw[eq,sq,←pow_mul]
 have even4 (x:L):ord x (ext R)-ord x (ext T)=4*ord x u:=by
  rw[←ord_div x rn tn,aw,ord_pow x un];rfl
 by_cases du:∂ u=0
 case neg =>
  have cap:=a8 tn aw tl rl (YJR A) du
  rw[uec jK _ Tn] at cap
  refine ⟨true,false,false,false,false,_,pow_ne_zero 4 du,cap,?_,by simp⟩
  intro x
  have l:=ugV x un du
  have h4:(ord x (ext R)-ord x (ext T))%4=0:=by rw[even4];omega
  refine ⟨fun _=>h4,fun _=>⟨?_,fun _ z=>False.elim (Bool.false_ne_true z)⟩⟩
  simp only[u0s,ite_true,Bool.false_eq_true,ite_false,even4,ord_pow x du]
  omega
 obtain ⟨y,sq'⟩:=(uh9 u).mp du
 have yn:y≠0:=by intro z;apply un;rw[sq',z,zero_pow (by decide)]
 have aA:ext R/ext T=y^8:=by rw[aw,sq',←pow_mul]
 have even8 (x:L):ord x (ext R)-ord x (ext T)=8*ord x y:=by
  rw[←ord_div x rn tn,aA,ord_pow x yn];rfl
 by_cases dy:∂ y=0
 ·obtain ⟨z,ap⟩:=(uh9 y).mp dy
  have zn:z≠0:=by intro hz;apply yn;rw[ap,hz,zero_pow (by decide)]
  have ao:ext R/ext T=z^16:=by rw[aA,ap,←pow_mul]
  have even16 (x:L):ord x (ext R)-ord x (ext T)=16*ord x z:=by
   rw[←ord_div x rn tn,ao,ord_pow x zn];rfl
  have site16 (cost:G) (x:L):u2s c true (ord x (ext R)) (ord x (ext T)) (ord x cost)/\
      ((c=.nq\/c=.nr)->uwk true true true (ord x (ext R)) (ord x (ext T)) (ord x cost)):=by
   have h4:(ord x (ext R)-ord x (ext T))%4=0:=by rw[even16];omega
   refine ⟨fun _=>h4,fun _=>?_⟩
   simp only[uwk,u0s,ite_true,even16,true_implies]
   omega
  by_cases dz:∂ z=0
  ·obtain ⟨r₅,aq⟩:=(uh9 z).mp dz
   have r₅n:r₅≠0:=by intro hz;apply zn;rw[aq,hz,zero_pow (by decide)]
   have av:ext R/ext T=r₅^32:=by rw[ao,aq,←pow_mul]
   have even32 (x:L):ord x (ext R)-ord x (ext T)=32*ord x r₅:=by
    rw[←ord_div x rn tn,av,ord_pow x r₅n];rfl
   by_cases dr:∂ r₅=0
   ·refine ⟨true,true,true,true,true,1,one_ne_zero,zero,site16 1,?_⟩
    intro _ x
    have hz:=flat_order r₅n dr x
    simp only[ite_true,even32]
    omega
   have aB:=al tn av tl rl (ak A) dr
   rw[uec jK _ Tn] at aB
   refine ⟨true,true,true,true,false,_,pow_ne_zero 32 dr,aB,site16 _,?_⟩
   intro _ x
   have hz:=ugV x r₅n dr
   simp only[Bool.false_eq_true,ite_false,ite_true,even32,ord_pow x dr]
   omega
  have dc:=aj tn ao tl rl (ai A) dz
  rw[uec jK _ Tn] at dc
  refine ⟨true,true,true,false,false,_,pow_ne_zero 16 dz,dc,site16 _,?_⟩
  intro _ x
  have hz:=ugV x zn dz
  simp only[Bool.false_eq_true,ite_false,even16,ord_pow x dz]
  omega
 have cap:=uAHm tn aA tl rl (uAGu A) dy
 rw[uec jK _ Tn] at cap
 refine ⟨true,true,false,false,false,_,pow_ne_zero 8 dy,cap,?_,by simp⟩
 intro x
 have l:=ugV x yn dy
 have h4:(ord x (ext R)-ord x (ext T))%4=0:=by rw[even8];omega
 refine ⟨fun _=>h4,fun _=>?_⟩
 simp only[uwk,u0s,ite_true,Bool.false_eq_true,ite_false,even8,ord_pow x dy,true_implies]
 omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionRoot73
section ProofsCompanionPb71
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem am {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (a6:0<=i)
 (u:0<=b)
 (I:0<= -i+e)
 (w:0<=H)
 (h4:0<=a-z)
 (h8:0<=1-z)
 (b0:0<=m)
 (b3:0<=2*o+4*g-m)
 (x:0<=k+2*i-m)
 (V:0<= -2*d+o)
 (c7:0<=1+2*d-o)
 (h:0<= -a-2*d+3*o+i)
 (Q:0<=g)
 (c4:0<=s)
 (f0:0<=yy)
 (M:0<= -l+2*s-o)
 (h6:0<= -d+o-z+i)
 (y:0<=k+3*i+T)
 (b7:0<=1+4*R-e+π₀)
 (aw:0<=a+3*i+2*m-π₀\/0<=4*i-e+4*m-π₀)
 (b9:0<= -2*l+4*i+3*m)
 (N:0<= -k+2*a+4*R-4*H+2*xr)
 (f1:0<=k-2*a-4*R+4*H-2*xr)
 (B:0<=l+2*a-o+4*R-2*g+2*yr)
 (d6:0<=xr-yr\/0<=xr)
 (p:0<= -xr\/0<= -yr)
 (j:0<=1-R-T+v)
 (e4:0<=15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (f4:0<=12*k-l-6*s+4*a-o-z+40*i-3*b+4*v)
 (L:0<=1-rA)
 (a9:0<= -R-T+v+rA)
 (a2:0<= -2-a+o-R+rA\/0<=a-o+R-rA)
 (G:0<= -i\/0<= -1+i)
 (a0:0<= -H\/0<= -1+H)
 (av:0<=3*k+a-2*d+3*o+10*i-3*T+4*v)
 (aC:0<=1-i)
 (ubn:0<=1-b)
 (ubd:0<= -b\/0<=i-1)
 (ueY:0<=k+2*i-2\/0<= -m)
 (aB:0<= -(xr)+(-1)\/0<=(xr)-(0))
 (uiT:0<= -(k)+(2)\/0<=(k)-(4))
 (ugo:0<= -(a-z)+(2)\/0<=(a-z)-(4))
 (plusintz:0<= -z\/0<=z-1)
 (aA:0<=b-2\/0<= -b\/0<=a-2\/0<= -a\/0<=k+1\/0<= -k-3\/0<=R)
 (ubb:0<=1-a\/0<=a-3\/0<= -z)
 (aq:0<=o-2*d-1\/0<=a+R-rA-2\/0<= -a-R+rA)
 (ao:0<=(a+R)-1\/0<=0-(a+R))
 (ap:0<=a+2*R+i-1\/0<=k+a+3*i-2*T+2*v+2*o-4*d):
 0<=7*k+2*s+5*a-18*d+14*o-9*z+34*i-1*b+3*yy+13*H-14*T+15*v:=by
 by_contra! bad62;obtain aw|aw:=aw;rcases p with p|p;obtain a2|a2:=a2;obtain ao|ao:=ao;obtain d6|d6:=d6;obtain ueY|ueY:=ueY;linarith only[B,L,M,N,Q,V,a2,a6,bad62,d6,f0,h6,h8,j,p,ubn,ueY,w,y];linarith only[B,L,M,Q,V,a2,a6,b9,bad62,d6,e4,f0,f1,f4,h6,j,p,ubn,ueY,ao];obtain a0|a0:=a0;obtain ueY|ueY:=ueY;linarith only[L,N,V,a2,a6,bad62,c4,f0,h8,j,p,ubn,ueY,w,y];obtain ubb|ubb|ubb:=ubb;linarith only[L,V,a0,a2,a6,bad62,c4,d6,f0,f1,h6,j,ubn,ubb,ao,y];linarith only[I,L,V,aw,a0,a2,a6,b7,bad62,c4,d6,f0,f1,h8,j,ubn,ueY,ubb,y];obtain ap|ap:=ap;linarith only[L,V,a0,a2,a6,bad62,c4,d6,f0,f1,j,ubn,ubb,ap,y];linarith only[I,L,aw,a2,a6,b7,bad62,c4,d6,f0,f1,j,ubn,ueY,ubb,ao,ap,w,y];linarith only[L,N,V,a0,a2,a6,b0,bad62,c4,f0,h8,j,p,ubn,x,y];obtain ap|ap:=ap;linarith only[L,V,a2,b0,bad62,c4,f0,h4,j,av,ubn,ao,ap,w,x];obtain ubd|ubd:=ubd;linarith only[L,N,a2,b0,bad62,c4,c7,f0,h4,av,p,ubd,ao,ap,w,x];obtain aA|aA|aA|aA|aA|aA|aA:=aA
 linarith only[ubn,aA];linarith only[L,N,a2,bad62,c4,c7,f0,h8,j,av,p,ubd,aA,ap,w];linarith only[I,N,aw,b7,p,aC,aA,ao,w,x];linarith only[L,N,a2,bad62,c4,c7,f0,h4,j,av,p,ubn,ubd,aA,ap,w];linarith only[L,N,a2,bad62,c4,f0,h4,j,p,ubn,ubd,aA,ao,ap,w,y];linarith only[b0,aC,aA,x];linarith only[L,a2,bad62,c4,f0,h4,j,av,ubn,ubd,aA,ao,ap,w];obtain ao|ao:=ao;rcases plusintz with plusintz|plusintz;obtain ubd|ubd:=ubd;linarith only[V,a2,a6,a9,b0,bad62,c4,f0,h,av,ubd,plusintz,w,x];linarith only[V,a2,a9,b0,bad62,c4,f0,h,av,ubn,ubd,plusintz,w,x];rcases G with G|G;obtain ubd|ubd:=ubd;obtain d6|d6:=d6;obtain a0|a0:=a0;obtain ueY|ueY:=ueY;linarith only[B,M,Q,a2,a6,a9,bad62,c7,d6,f0,h,h6,h8,j,p,ubd,ueY,w,y];obtain aB|aB:=aB;linarith only[B,G,M,Q,a0,b9,bad62,c7,d6,f0,f1,h,h6,j,ubd,ueY,aB,plusintz,y];linarith only[B,G,I,M,Q,aw,a0,a2,a9,b7,bad62,c7,d6,f0,f1,h,h6,ubd,ueY,aB,plusintz,y];linarith only[B,M,Q,a0,a2,a6,a9,b0,bad62,d6,f0,f1,h,h6,h8,j,av,p,ubd,x];obtain ueY|ueY:=ueY
 linarith only[a2,a6,a9,bad62,c4,c7,f0,h,h8,ubd,ueY,w,y];obtain a0|a0:=a0;linarith only[G,I,aw,a0,a2,a9,b7,bad62,c4,c7,d6,f0,f1,h,h6,ubd,ueY,plusintz,y];linarith only[V,a0,a2,a6,a9,b0,bad62,c4,f0,h,h8,av,ubd,x];linarith only[G,ubd];obtain d6|d6:=d6;linarith only[B,G,M,Q,a2,a9,b3,b9,bad62,d6,e4,f0,f1,h,h6,h8,av,ubn,w];linarith only[G,I,aw,a2,a9,b7,bad62,c4,d6,f0,f1,h,h8,av,ubn,ao,w,x,y];obtain ubd|ubd:=ubd;linarith only[N,a2,a9,b0,bad62,c4,f0,h,h4,h6,av,p,ubd,ao,w,x];obtain aA|aA|aA|aA|aA|aA|aA:=aA;linarith only[ubn,aA];linarith only[I,aw,a2,a9,b0,b7,bad62,c4,f0,h,h6,h8,av,ubd,aA,ao,w,x];linarith only[I,N,aw,b7,p,aC,aA,ao,w,x];linarith only[V,a2,a9,b0,bad62,c4,f0,h,h4,av,ubn,ubd,aA,w,x];linarith only[N,a2,a9,bad62,c4,f0,h,h4,av,p,ubn,ubd,aA,ao,w,y];linarith only[b0,aC,aA,x];linarith only[V,a2,a9,b0,bad62,c4,f0,h,h4,av,ubn,ubd,aA,ao,w,x];obtain a2|a2:=a2;obtain d6|d6:=d6;obtain ap|ap:=ap;linarith only[B,L,M,Q,V,a2,a6,bad62,d6,e4,f0,f1,f4,h6,h8,j,ubn,ap,w]
 rcases plusintz with plusintz|plusintz;linarith only[B,L,M,a2,a6,b3,b9,bad62,f0,f4,h6,j,p,ubn,plusintz,ap,w];rcases G with G|G;obtain ueY|ueY:=ueY;obtain ao|ao:=ao;obtain ubb|ubb|ubb:=ubb;linarith only[B,M,Q,V,a6,bad62,f0,h6,j,p,ubn,ueY,plusintz,ubb,ao,w,y];obtain aq|aq|aq:=aq;linarith only[B,L,M,Q,a2,a6,b3,b9,bad62,e4,f0,f4,h8,j,p,aq,ao,u,w];linarith only[B,I,L,M,Q,V,aw,a2,a6,b7,bad62,f0,f4,h8,j,p,ubn,aq,w,x];obtain uiT|uiT:=uiT;linarith only[B,G,L,M,Q,V,a2,e4,p,uiT,plusintz,ubb,aq,u];obtain ugo|ugo:=ugo;linarith only[B,M,Q,V,a6,bad62,f0,h6,h8,j,p,ubn,uiT,ugo,ao,w,y];linarith only[B,L,M,V,a6,b3,b9,bad62,e4,f0,f4,h,h8,j,p,ugo,aq,w,x];linarith only[plusintz,ubb];obtain uiT|uiT:=uiT;linarith only[B,G,L,M,Q,a2,e4,h4,h6,p,uiT,plusintz,ao,u];linarith only[B,G,M,Q,b3,b9,bad62,e4,f0,f4,h6,j,p,uiT,plusintz,ao,u,w];linarith only[B,G,L,M,Q,a2,b9,bad62,d6,f0,f1,f4,h4,h6,j,p,ubn,ueY,plusintz,ap];linarith only[B,G,L,M,a2,b3,b9,bad62,e4,f0,h4,h6,h8,j,av,p,ubn,ap,w];obtain ap|ap:=ap
 linarith only[B,L,M,Q,V,a2,a6,bad62,d6,e4,f0,f1,f4,h6,h8,j,p,ubn,ap];obtain ueY|ueY:=ueY;rcases plusintz with plusintz|plusintz;linarith only[B,L,M,a2,a6,b3,b9,bad62,f0,f4,h6,j,p,ubn,plusintz,ap,w];rcases G with G|G;obtain ao|ao:=ao;obtain ubb|ubb|ubb:=ubb;linarith only[B,M,Q,V,a6,bad62,f0,h6,j,p,ubn,ueY,plusintz,ubb,ao,w,y];obtain aq|aq|aq:=aq;linarith only[B,L,M,Q,a2,a6,b3,b9,bad62,e4,f0,f4,h8,j,p,aq,ao,u,w];linarith only[B,I,L,M,Q,V,aw,a2,a6,b7,bad62,f0,f4,h8,j,p,ubn,aq,w,x];obtain uiT|uiT:=uiT;linarith only[B,G,L,M,Q,V,a2,e4,p,uiT,plusintz,ubb,aq,u];obtain ugo|ugo:=ugo;linarith only[B,M,Q,V,a6,bad62,f0,h6,h8,j,p,ubn,uiT,ugo,ao,w,y];linarith only[B,L,M,V,a6,b3,b9,bad62,e4,f0,f4,h,h8,j,p,ugo,aq,w,x];linarith only[plusintz,ubb];obtain uiT|uiT:=uiT;linarith only[B,G,L,M,Q,a2,e4,h4,h6,p,uiT,plusintz,ao,u];linarith only[B,G,M,Q,b3,b9,bad62,e4,f0,f4,h6,j,p,uiT,plusintz,ao,u,w];linarith only[B,G,L,M,a2,b3,b9,bad62,e4,f0,h4,h6,h8,j,av,p,ubn,ap,w];linarith only[B,L,M,Q,V,a2,a6,b9,bad62,d6,f0,f1,f4,h4,h6,j,p,ubn,ueY,ap]
 obtain d6|d6:=d6;rcases plusintz with plusintz|plusintz;linarith only[B,M,Q,a2,a6,a9,bad62,c4,d6,e4,f0,f1,f4,h,av,ubn,plusintz,w];obtain ubd|ubd:=ubd;obtain a0|a0:=a0;obtain ueY|ueY:=ueY;linarith only[B,M,Q,a2,a6,a9,bad62,c7,f0,h,h6,h8,j,p,ubd,ueY,w,y];rcases G with G|G;obtain aB|aB:=aB;linarith only[B,G,M,Q,a0,b9,bad62,c7,d6,f0,f1,h,h6,j,ubd,ueY,aB,plusintz,y];linarith only[B,G,I,M,Q,aw,a0,a2,a9,b7,bad62,c7,d6,f0,f1,h,h6,ubd,ueY,aB,plusintz,y];linarith only[B,G,M,a2,a9,b3,b9,bad62,d6,f0,f1,h,h6,h8,av,ubd,w,x];linarith only[B,M,Q,a0,a2,a6,a9,b0,bad62,d6,f0,f1,h,h6,h8,j,av,p,ubd,x];linarith only[B,M,Q,a2,a9,b3,b9,bad62,d6,e4,f0,f1,h,h6,h8,av,ubn,ubd,w];obtain ueY|ueY:=ueY;linarith only[B,M,Q,a2,a6,a9,bad62,c7,f0,h,h6,h8,j,p,ubn,ueY,w,y];obtain a0|a0:=a0;obtain ao|ao:=ao;obtain ubb|ubb|ubb:=ubb;linarith only[a0,a2,a6,a9,bad62,c4,c7,d6,f0,f1,h,h6,av,ubn,ubb,ao];linarith only[I,aw,a0,a2,a6,a9,b7,bad62,c4,d6,f0,f1,h,h6,j,ubn,ueY,ubb,y];linarith only[B,I,M,Q,aw,a0,a2,a6,a9,b7,bad62,d6,f0,f1,h,av,p,ubn,ueY,ubb,ao]
 linarith only[B,M,a2,a9,b0,b3,b9,bad62,c4,e4,f0,f4,h,h4,av,p,ubn,ao,w];linarith only[B,M,Q,V,a0,a2,a6,a9,b0,bad62,f0,h,h6,h8,j,av,p,ubn,x];rcases p with p|p;obtain a2|a2:=a2;obtain ueY|ueY:=ueY;linarith only[L,N,V,a2,a6,bad62,c4,f0,h8,j,p,ubn,ueY,w,y];obtain ap|ap:=ap;obtain d6|d6:=d6;linarith only[B,L,M,Q,V,a2,a6,b9,bad62,d6,e4,f0,f1,f4,h6,h8,j,ubn,ueY,ap];obtain a0|a0:=a0;linarith only[L,V,a0,a2,a6,bad62,c4,d6,f0,f1,h8,j,ubn,ap,y];linarith only[L,N,V,a0,a2,a6,b0,bad62,c4,f0,h8,j,p,ubn,x,y];rcases plusintz with plusintz|plusintz;obtain ubd|ubd:=ubd;linarith only[L,N,a2,a6,bad62,c4,c7,f0,j,av,p,ubd,plusintz,ap,w];linarith only[L,N,a2,bad62,c4,c7,f0,j,av,p,ubn,ubd,plusintz,ap,w];obtain ao|ao:=ao;obtain d6|d6:=d6;linarith only[B,L,M,Q,V,a2,b9,bad62,d6,f0,f1,f4,h6,j,p,ubn,ueY,plusintz,ao,ap];obtain ubb|ubb|ubb:=ubb;linarith only[L,a2,a6,bad62,c4,d6,f0,f1,h6,h8,j,ubn,ubb,ao,ap,y];linarith only[I,L,V,aw,a2,a6,b7,bad62,c4,d6,f0,f1,h8,j,ubn,ueY,ubb,ap,y];linarith only[plusintz,ubb];linarith only[I,aw,b7,h4,aC,ueY,plusintz,ao]
 rcases plusintz with plusintz|plusintz;obtain ubd|ubd:=ubd;linarith only[V,a2,a6,a9,b0,bad62,c4,f0,h,av,ubd,plusintz,w,x];linarith only[V,a2,a9,b0,bad62,c4,f0,h,av,ubn,ubd,plusintz,w,x];obtain d6|d6:=d6;obtain ueY|ueY:=ueY;linarith only[B,M,N,Q,a2,a6,a9,bad62,d6,f0,h,h6,h8,j,p,ubn,ueY,w,y];rcases G with G|G;linarith only[B,G,I,M,Q,aw,a2,a9,b7,b9,bad62,c7,d6,e4,f0,f1,f4,h6,j,ubn,ueY,plusintz];linarith only[B,G,M,Q,a2,a9,b3,b9,bad62,d6,e4,f0,f1,h,h6,h8,av,ubn,w];obtain ueY|ueY:=ueY;linarith only[a2,a6,a9,bad62,c4,c7,f0,h,h8,ubn,ueY,w,y];linarith only[I,aw,a2,a9,b7,bad62,c4,c7,d6,f0,f1,h,h4,h6,av,ubn,ueY,plusintz,x];obtain a2|a2:=a2;obtain ap|ap:=ap;obtain d6|d6:=d6;linarith only[B,L,M,Q,V,a2,a6,bad62,d6,e4,f0,f1,f4,h6,h8,j,ubn,ap,w];linarith only[B,L,M,Q,V,a2,a6,bad62,d6,e4,f0,f1,f4,h6,h8,j,p,ubn,ap];rcases G with G|G;obtain aB|aB:=aB;linarith only[B,L,M,N,Q,a2,a6,bad62,e4,f0,f4,h4,h8,j,p,ubn,aB,ap,w];rcases plusintz with plusintz|plusintz;linarith only[B,L,M,a2,a6,b3,b9,bad62,f0,f4,h6,j,p,ubn,plusintz,ap,w];obtain ueY|ueY:=ueY
 obtain ao|ao:=ao;obtain ubb|ubb|ubb:=ubb;linarith only[B,M,Q,V,a6,bad62,f0,h6,j,p,ubn,ueY,plusintz,ubb,ao,w,y];obtain aq|aq|aq:=aq;linarith only[B,L,M,Q,a2,a6,b3,b9,bad62,e4,f0,f4,h8,j,p,aq,ao,u,w];linarith only[B,L,M,Q,V,a2,a6,b9,bad62,f0,f4,h,h8,j,p,ubn,aq,w,x];obtain uiT|uiT:=uiT;linarith only[B,G,L,M,Q,V,a2,e4,p,uiT,plusintz,ubb,aq,u];obtain ugo|ugo:=ugo;linarith only[B,M,Q,V,a6,bad62,f0,h6,h8,j,p,ubn,uiT,ugo,ao,w,y];linarith only[B,L,M,V,a6,b3,b9,bad62,e4,f0,f4,h,h8,j,p,ugo,aq,w,x];linarith only[plusintz,ubb];obtain uiT|uiT:=uiT;linarith only[B,G,L,M,Q,a2,e4,h4,h6,p,uiT,plusintz,ao,u];linarith only[B,G,M,Q,b3,b9,bad62,e4,f0,f4,h6,j,p,uiT,plusintz,ao,u,w];linarith only[B,G,L,M,Q,a2,b9,bad62,f0,f1,f4,h4,h6,j,p,ubn,ueY,aB,plusintz,ap];linarith only[B,G,L,M,a2,b3,b9,bad62,e4,f0,h4,h6,h8,j,av,p,ubn,ap,w];obtain d6|d6:=d6;rcases plusintz with plusintz|plusintz;linarith only[B,M,Q,a2,a6,a9,bad62,c4,d6,e4,f0,f1,f4,h,av,ubn,plusintz,w];obtain ueY|ueY:=ueY
 linarith only[B,M,Q,a2,a6,a9,bad62,c7,f0,h,h6,h8,j,p,ubn,ueY,w,y];rcases G with G|G;linarith only[B,G,I,M,Q,aw,a2,a9,b7,b9,bad62,c7,d6,e4,f0,f1,f4,h6,j,ubn,ueY,plusintz];linarith only[B,G,M,Q,a2,a9,b3,b9,bad62,d6,e4,f0,f1,h,h6,h8,av,ubn,w];rcases plusintz with plusintz|plusintz;linarith only[B,M,Q,a2,a6,a9,bad62,c4,d6,e4,f0,f1,f4,h,av,p,ubn,plusintz,w];obtain ueY|ueY:=ueY;linarith only[B,M,Q,a2,a6,a9,bad62,c7,f0,h,h6,h8,j,p,ubn,ueY,w,y];linarith only[B,I,M,aw,a2,a9,b3,b7,bad62,c7,d6,f0,f1,h,h4,h6,av,p,ubn,ueY,plusintz,x]
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem z3s (r:Cell .pb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:klv .pb k l s a d o i b yy P R H T v):
 0<=7*k+2*s+5*a-18*d+14*o-9*(a%2)+34*i-1*b+3*yy+13*H-14*T+15*v:=by
 have ao:=row_b r pr
 simp only[grade] at ao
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
 have ap:=r.data.second_source
 have aw:=r.data.denominator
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
 have av:=r.par
 have r31:=r.s0
 have aq:=r.ke
 have r33:=r.boost
 have aC:=r.h0
 have r35:=r.hc
 have aD:=r.tp
 have aA:=r.ro
 have r40:=r.one
 have r41:=r.sharp
 have r42:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain ⟨r43,r44,aB,r46,r47,dy⟩:=r.ze rfl
 obtain ⟨J,W,je,we,op⟩:=loc_old r.raw rfl
 simp only[Tag.route,Route.point] at op
 obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain ⟨pb,pc⟩:=old₁ true
 obtain ⟨pa,pd⟩:=old₁ false
 simp only[Tag.route,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,uey] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 have na:=he
 subst zd
 refine am (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R+T)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - aC;omega
 ·clear * - r5;omega
 ·clear * -;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - ap r18;omega
 ·clear * - ap r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r31;omega
 ·clear * - aw;omega
 ·clear * - aB;omega
 ·clear * - r0 r13 ap r18 r44 r5 r6 r7;omega
 ·clear * - aD;omega
 ·clear * - aA;omega
 ·clear * - r18 r23 r44 r6 r7 r9;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - tx;omega
 ·clear * - tz;omega
 ·clear * - ex ey je op we;omega
 ·clear * - previous;omega
 ·clear * - pb;omega
 ·clear * -;omega
 ·clear * - ex ey je op we;omega
 ·clear * - eu na;omega
 ·clear * -;omega
 ·clear * -;omega
 ·clear * - ao;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r11;omega
 ·clear * - aq av r18 na;omega
 ·clear * - aq;omega
 ·clear * -;omega
 ·clear * -;omega
 ·clear * - r40;omega
 ·clear * -;omega
 ·clear * - r18 ap eu na;omega
 ·clear * -;omega
 ·exact Or.inr (k_2 r pr)
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionPb71
