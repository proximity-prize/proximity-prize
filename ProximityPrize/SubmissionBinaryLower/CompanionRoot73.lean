import ProximityPrize.SubmissionBinaryLower.CompanionRoot67
import ProximityPrize.SubmissionBinaryLower.CompanionNrRoot67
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

/-- At even orders a derivative cannot drop the order. Summing over the
algebraic closure forces the derivative to vanish. -/
private theorem uDH4 (u:G) (un:u≠0) (e:∀x:L,ord x u%2=0) :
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


private theorem uCb0 {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  : ∃ h:G,deg (ext (planeMap A.nu)+h^32)<32:=by
 obtain ⟨l,m,_,bound,_,split⟩:=usP 7 (by decide)
 change l.natDegree<128 at bound
 change Ndom=l+m^128 at split
 let P:=(C A.gamma)^4*((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
 have sd:P.natDegree≤2:=by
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
  simp[spatialDegree]
 rw[uec jK _ (show planeMap (A.nu+m^32)≠0 from fun hz=>z ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using hz))),spatialDegree_algebraMap]
 exact_mod_cast sm
private theorem uDIE {R T ν h:G} {b:ℤ}
  (tn:T≠0) (eq:R/T=h^16)
  (td:4*deg T≤b-2097152)
  (rd:R+ν*T=0∨4*deg (R+ν*T)≤b-2097152)
  (low:∃ a:G,deg (ν+a^32)<32) (dn:∂ h≠0) :
  4*deg ((∂ h)^16)≤b-2097152-4*deg T:=by
 obtain ⟨a,ha⟩:=low
 let v:=h+a^2
 have dv:∂ v=∂ h:=by unfold v;rw[ufR,uhJ,add_zero]
 have vn:v≠0:=by
  intro z;apply dn;rw[←dv,z]
  exact (uh9 _).mpr ⟨0,by simp⟩
 have cap:deg (v^16)≤max 31 ((b-2097152-4*deg T)/4):=by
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


private theorem uCb1 {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  : ∃ h:G,deg (ext (planeMap A.nu)+h^64)<64:=by
 obtain ⟨l,m,_,bound,_,split⟩:=usP 8 (by decide)
 change l.natDegree<256 at bound
 change Ndom=l+m^256 at split
 let P:=(C A.gamma)^4*((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
 have sd:P.natDegree≤2:=by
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
  simp[spatialDegree]
 rw[uec jK _ (show planeMap (A.nu+m^64)≠0 from fun hz=>z ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using hz))),spatialDegree_algebraMap]
 exact_mod_cast sm
private theorem uDIF {R T ν h:G} {b:ℤ}
  (tn:T≠0) (eq:R/T=h^32)
  (td:4*deg T≤b-2097152)
  (rd:R+ν*T=0∨4*deg (R+ν*T)≤b-2097152)
  (low:∃ a:G,deg (ν+a^64)<64) (dn:∂ h≠0) :
  4*deg ((∂ h)^32)≤b-2097152-4*deg T:=by
 obtain ⟨a,ha⟩:=low
 let v:=h+a^2
 have dv:∂ v=∂ h:=by unfold v;rw[ufR,uhJ,add_zero]
 have vn:v≠0:=by
  intro z;apply dn;rw[←dv,z]
  exact (uh9 _).mpr ⟨0,by simp⟩
 have cap:deg (v^32)≤max 63 ((b-2097152-4*deg T)/4):=by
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


theorem uDIH {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  {r:K[X]} {c:Tag} {v w:G} (j:Pass A r c v w)
  (Rn:R≠0) (Tn:T≠0)
  (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4):
  ∃ (flat pure fine deeper top:Bool) (cost:G),cost≠0 ∧
    4*deg cost≤NativeAlphaData.bound4 D s-2097152-4*deg T ∧
    (∀ x:L,u2s c flat (ord x (ext R)) (ord x (ext T)) (ord x cost) ∧
      ((c=.nq∨c=.nr)→uwk flat pure fine (ord x (ext R)) (ord x (ext T)) (ord x cost))) ∧
    (fine=true → ∀ x:L, if deeper then (ord x (ext R)-ord x (ext T))%32=0 ∧
      (if top then (ord x (ext R)-ord x (ext T))%64=0
       else ord x (ext R)-ord x (ext T)-(ord x (ext R)-ord x (ext T))%64≤ord x cost)
      else ord x (ext R)-ord x (ext T)-(ord x (ext R)-ord x (ext T))%32≤ord x cost):=by
 by_cases c0:c=.nq∨c=.nr
 case neg =>
  obtain ⟨flat,cost,nz,bd,loc⟩:=uDIG A j Rn Tn norm
  exact ⟨flat,false,false,false,false,cost,nz,bd,(fun x=>⟨loc x,fun e=>False.elim (c0 e)⟩),by simp⟩
 have rn:ext R≠0:=(_root_.map_ne_zero ext).mpr Rn
 have tn:ext T≠0:=(_root_.map_ne_zero ext).mpr Tn
 obtain ⟨td,rd⟩:=A.u2l Tn norm
 have zero:4*deg (1:G)≤NativeAlphaData.bound4 D s-2097152-4*deg T:=by
  have z:deg (1:G)=0:=by simp[spatialDegree]
  rw[z];omega
 have even (x:L):ord x (ext R/ext T)%2=0:=by
  rw[ord_div x rn tn]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,pick⟩:=(j.atSite x).atPlace
  have a:=pick.new
  rcases c0 with rfl|rfl <;> exact a.1
 obtain ⟨h,eq⟩:=uDH4 _ (div_ne_zero rn tn) even
 have hn:h≠0:=by
  intro z;apply div_ne_zero rn tn
  rw[eq,z,zero_pow (by decide)]
 have oroot (x:L):ord x (ext R)-ord x (ext T)=2*ord x h:=by
  rw[←ord_div x rn tn,eq,ord_pow x hn];rfl
 have tl:4*deg (ext T)≤NativeAlphaData.bound4 D s-2097152:=by
  rwa [uec jK _ Tn]
 have rl:ext R+ext (planeMap A.nu)*ext T=0 ∨
   4*deg (ext R+ext (planeMap A.nu)*ext T)≤NativeAlphaData.bound4 D s-2097152:=by
  rw[←map_mul,←map_add]
  by_cases z:R+planeMap A.nu*T=0
  ·left;rw[z,map_zero]
  right
  rw[uec jK _ z]
  exact rd.resolve_left z

 by_cases dh:∂ h=0
 case neg =>
  have cap:=uAlN tn eq tl rl (uABQ A) dh
  rw[uec jK _ Tn] at cap
  refine ⟨false,false,false,false,false,_,pow_ne_zero 2 dh,cap,?_,by simp⟩
  intro x
  have h4:ord x (ext R)-ord x (ext T)-(ord x (ext R)-ord x (ext T))%4≤ord x ((∂ h)^2):=by
   rw[oroot,ord_pow x dh]
   have l:=ugV x hn dh
   omega
  exact ⟨fun _=>h4,fun _=>⟨h4,fun z=>False.elim (Bool.false_ne_true z)⟩⟩
 obtain ⟨u,sq⟩:=(uh9 h).mp dh
 have un:u≠0:=by intro z;apply hn;rw[sq,z,zero_pow (by decide)]
 have eq4:ext R/ext T=u^4:=by rw[eq,sq,←pow_mul]
 have even4 (x:L):ord x (ext R)-ord x (ext T)=4*ord x u:=by
  rw[←ord_div x rn tn,eq4,ord_pow x un];rfl
 by_cases du:∂ u=0
 case neg =>
  have cap:=uAlP tn eq4 tl rl (uAVp A) du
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
 have eq8:ext R/ext T=y^8:=by rw[eq4,sq',←pow_mul]
 have even8 (x:L):ord x (ext R)-ord x (ext T)=8*ord x y:=by
  rw[←ord_div x rn tn,eq8,ord_pow x yn];rfl
 by_cases dy:∂ y=0
 ·obtain ⟨z,sq16⟩:=(uh9 y).mp dy
  have zn:z≠0:=by intro hz;apply yn;rw[sq16,hz,zero_pow (by decide)]
  have eq16:ext R/ext T=z^16:=by rw[eq8,sq16,←pow_mul]
  have even16 (x:L):ord x (ext R)-ord x (ext T)=16*ord x z:=by
   rw[←ord_div x rn tn,eq16,ord_pow x zn];rfl
  have site16 (cost:G) (x:L):u2s c true (ord x (ext R)) (ord x (ext T)) (ord x cost) ∧
      ((c=.nq∨c=.nr)→uwk true true true (ord x (ext R)) (ord x (ext T)) (ord x cost)):=by
   have h4:(ord x (ext R)-ord x (ext T))%4=0:=by rw[even16];omega
   refine ⟨fun _=>h4,fun _=>?_⟩
   simp only[uwk,u0s,ite_true,even16,true_implies]
   omega
  by_cases dz:∂ z=0
  ·obtain ⟨r₅,sq32⟩:=(uh9 z).mp dz
   have r₅n:r₅≠0:=by intro hz;apply zn;rw[sq32,hz,zero_pow (by decide)]
   have eq32:ext R/ext T=r₅^32:=by rw[eq16,sq32,←pow_mul]
   have even32 (x:L):ord x (ext R)-ord x (ext T)=32*ord x r₅:=by
    rw[←ord_div x rn tn,eq32,ord_pow x r₅n];rfl
   by_cases dr:∂ r₅=0
   ·refine ⟨true,true,true,true,true,1,one_ne_zero,zero,site16 1,?_⟩
    intro _ x
    have hz:=flat_order r₅n dr x
    simp only[ite_true,even32]
    omega
   have d32:=uDIF tn eq32 tl rl (uCb1 A) dr
   rw[uec jK _ Tn] at d32
   refine ⟨true,true,true,true,false,_,pow_ne_zero 32 dr,d32,site16 _,?_⟩
   intro _ x
   have hz:=ugV x r₅n dr
   simp only[Bool.false_eq_true,ite_false,ite_true,even32,ord_pow x dr]
   omega
  have dc:=uDIE tn eq16 tl rl (uCb0 A) dz
  rw[uec jK _ Tn] at dc
  refine ⟨true,true,true,false,false,_,pow_ne_zero 16 dz,dc,site16 _,?_⟩
  intro _ x
  have hz:=ugV x zn dz
  simp only[Bool.false_eq_true,ite_false,even16,ord_pow x dz]
  omega
 have cap:=uAHm tn eq8 tl rl (uAGu A) dy
 rw[uec jK _ Tn] at cap
 refine ⟨true,true,false,false,false,_,pow_ne_zero 8 dy,cap,?_,by simp⟩
 intro x
 have l:=ugV x yn dy
 have h4:(ord x (ext R)-ord x (ext T))%4=0:=by rw[even8];omega
 refine ⟨fun _=>h4,fun _=>?_⟩
 simp only[uwk,u0s,ite_true,Bool.false_eq_true,ite_false,even8,ord_pow x dy,true_implies]
 omega

theorem uDIH79 {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  {r:K[X]} {c:Tag} {v w:G} (j:Pass A r c v w)
  (Rn:R≠0) (Tn:T≠0)
  (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4):
  ∃ (flat pure fine deeper top:Bool) (cost:G),cost≠0 ∧
    4*deg cost≤NativeAlphaData.bound4 D s-2097152-4*deg T ∧
    (∀ x:L,u2s c flat (ord x (ext R)) (ord x (ext T)) (ord x cost) ∧
      ((c=.nq∨c=.nr)→uwk flat pure fine (ord x (ext R)) (ord x (ext T)) (ord x cost))) ∧
    (fine=true → ∀ x:L, if deeper then (ord x (ext R)-ord x (ext T))%32=0 ∧
      (if top then (ord x (ext R)-ord x (ext T))%64=0
       else ord x (ext R)-ord x (ext T)-(ord x (ext R)-ord x (ext T))%64≤ord x cost)
      else ord x (ext R)-ord x (ext T)-(ord x (ext R)-ord x (ext T))%32≤ord x cost) ∧
    (c=.eight → ∀ x:L,if flat then (ord x (ext R)-ord x (ext T))%16=0
      else ord x (ext R)-ord x (ext T)-(ord x (ext R)-ord x (ext T))%16≤ord x cost):=by
 by_cases c8:c=.eight
 case neg =>
  obtain ⟨f,p',i,d,t,a,na,ca,site,layer⟩:=uDIH A j Rn Tn norm
  exact ⟨f,p',i,d,t,a,na,ca,site,layer,fun h=>False.elim (c8 h)⟩
 subst c
 have rn:ext R≠0:=(_root_.map_ne_zero ext).mpr Rn
 have tn:ext T≠0:=(_root_.map_ne_zero ext).mpr Tn
 obtain ⟨td,rd⟩:=A.u2l Tn norm
 have zero:4*deg (1:G)≤NativeAlphaData.bound4 D s-2097152-4*deg T:=by
  have z:deg (1:G)=0:=by simp[spatialDegree]
  rw[z];omega
 have div8 (x:L):(ord x (ext R)-ord x (ext T))%8=0:=by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,pick⟩:=(j.atSite x).atPlace
  have old:=pick.old rfl
  simp only[Tag.route,Route.point] at old
  exact old.2.2.2.1
 have even (x:L):ord x (ext R/ext T)%2=0:=by
  rw[ord_div x rn tn]
  have h:=div8 x
  omega
 obtain ⟨h,eq⟩:=uDH4 _ (div_ne_zero rn tn) even
 have hn:h≠0:=by
  intro z;apply div_ne_zero rn tn
  rw[eq,z,zero_pow (by decide)]
 have oroot (x:L):ord x (ext R)-ord x (ext T)=2*ord x h:=by
  rw[←ord_div x rn tn,eq,ord_pow x hn];rfl
 have tl:4*deg (ext T)≤NativeAlphaData.bound4 D s-2097152:=by
  rwa [uec jK _ Tn]
 have rl:ext R+ext (planeMap A.nu)*ext T=0 ∨
   4*deg (ext R+ext (planeMap A.nu)*ext T)≤NativeAlphaData.bound4 D s-2097152:=by
  rw[←map_mul,←map_add]
  by_cases z:R+planeMap A.nu*T=0
  ·left;rw[z,map_zero]
  right
  rw[uec jK _ z]
  exact rd.resolve_left z

 have evenH (x:L):ord x h%2=0:=by
  have a:=div8 x
  rw[oroot x] at a
  omega
 obtain ⟨u,sq⟩:=uDH4 _ hn evenH
 have un:u≠0:=by intro z;apply hn;rw[sq,z,zero_pow (by decide)]
 have eq4:ext R/ext T=u^4:=by rw[eq,sq,←pow_mul]
 have evenU (x:L):ord x u%2=0:=by
  have a:=div8 x
  rw[←ord_div x rn tn,eq4,ord_pow x un] at a
  omega
 obtain ⟨y,sq'⟩:=uDH4 _ un evenU
 have yn:y≠0:=by intro z;apply un;rw[sq',z,zero_pow (by decide)]
 have eq8:ext R/ext T=y^8:=by rw[eq4,sq',←pow_mul]
 have even8 (x:L):ord x (ext R)-ord x (ext T)=8*ord x y:=by
  rw[←ord_div x rn tn,eq8,ord_pow x yn];rfl
 by_cases dy:∂ y=0
 ·refine ⟨true,false,false,false,false,1,one_ne_zero,zero,by simp[u2s,uAlR],by simp,?_⟩
  intro _ x
  have k:=flat_order yn dy x
  simp only[ite_true,even8]
  omega
 have cap:=uAHm tn eq8 tl rl (uAGu A) dy
 rw[uec jK _ Tn] at cap
 refine ⟨false,false,false,false,false,_,pow_ne_zero 8 dy,cap,by simp[u2s,uAlR],by simp,?_⟩
 intro _ x
 have l:=ugV x yn dy
 simp only[Bool.false_eq_true,ite_false,even8,ord_pow x dy]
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
