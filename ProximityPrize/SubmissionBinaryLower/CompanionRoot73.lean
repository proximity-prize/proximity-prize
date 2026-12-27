import ProximityPrize.SubmissionBinaryLower.CompanionRoot67
import ProximityPrize.SubmissionBinaryLower.CompanionNrRoot67
import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option linter.all false
set_option Elab.async false
section ProofsCompanionRoot73
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
open Companion32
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
private theorem root67a73 (u:G) (un:u≠0) (e:∀x:L,ord x u%2=0) :
    ∃ h:G,u=h^2:=by
 apply (rational_derivative_eq_zero_iff_square u).mp
 by_contra nd
 let m:=∂ u/u
 have mn:m≠0:=div_ne_zero nd un
 have neg:deg m<0:=by
  unfold m
  rw[spatialDegree_div nd un]
  have l:=rational_derivative_spatial_degree_le _ nd
  omega
 let s:Finset L:=(ratModel m).num.roots.toFinset∪(ratModel m).denom.roots.toFinset
 have nonneg:0≤∑ x∈s,ord x m:=by
  apply Finset.sum_nonneg
  intro x _
  unfold m
  rw[ord_div x nd un]
  have l:=rational_derivative_lower_order x un nd
  rw[e x] at l
  omega
 rw[sum_ord_eq_intDegree _ _ Finset.subset_union_left Finset.subset_union_right] at nonneg
 exact (not_lt.mpr nonneg) neg

private theorem rootFourthCap68a73 {R T ν h:G} {b:ℤ}
  (tn:T≠0) (eq:R/T=h^4)
  (td:4*deg T≤b-2097152)
  (rd:R+ν*T=0∨4*deg (R+ν*T)≤b-2097152)
  (low:∃ a:G,deg (ν+a^8)<8) (dn:∂ h≠0) :
  4*deg ((∂ h)^4)≤b-2097152-4*deg T:=by
 obtain ⟨a,ha⟩:=low
 let v:=h+a^2
 have dv:∂ v=∂ h:=by unfold v;rw[rationalDerivative_add,rationalDerivative_square,add_zero]
 have vn:v≠0:=by
  intro z;apply dn;rw[←dv,z]
  exact (rational_derivative_eq_zero_iff_square _).mpr ⟨0,by simp⟩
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
  rw[spatialDegree_div rt tn]
  have z:=rd.resolve_left rt
  omega
 have bound:=rational_derivative_spatial_degree_le v (dv ▸ dn)
 rw[dv] at bound
 rw[spatialDegree_pow vn] at cap
 rw[spatialDegree_pow dn]
 omega

private theorem rootCap67a73 {R T ν h:G} {b:ℤ}
  (tn:T≠0) (eq:R/T=h^2)
  (td:4*deg T≤b-2097152)
  (rd:R+ν*T=0∨4*deg (R+ν*T)≤b-2097152)
  (low:∃ a:G,deg (ν+a^4)<4) (dn:∂ h≠0) :
  4*deg ((∂ h)^2)≤b-2097152-4*deg T:=by
 obtain ⟨a,ha⟩:=low
 let v:=h+a^2
 have dv:∂ v=∂ h:=by unfold v;rw[rationalDerivative_add,rationalDerivative_square,add_zero]
 have vn:v≠0:=by
  intro z;apply dn;rw[←dv,z]
  exact (rational_derivative_eq_zero_iff_square _).mpr ⟨0,by simp⟩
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
  rw[spatialDegree_div rt tn]
  have z:=rd.resolve_left rt
  omega
 have bound:=rational_derivative_spatial_degree_le v (dv ▸ dn)
 rw[dv] at bound
 rw[spatialDegree_pow vn] at cap
 rw[spatialDegree_pow dn]
 omega

private theorem muldeg69 (u v:K[X]):(u*v).natDegree≤u.natDegree+v.natDegree:=natDegree_mul_le
private theorem adddeg69 (u v:K[X]):(u+v).natDegree≤max u.natDegree v.natDegree:=natDegree_add_le _ _
private theorem nuSplit69 {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  : ∃ h:G,deg (ext (planeMap A.nu)+h^16)<16:=by
 obtain ⟨l,m,_,bound,_,split⟩:=native_locator_power_split 6 (by decide)
 change l.natDegree<64 at bound
 change Ndom=l+m^64 at split
 let P:=(C A.gamma)^4*((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
 have sd:P.natDegree≤2:=by
  have r:=muldeg69 (C A.gamma^4)
   ((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
  have h:=adddeg69 (Polynomial.X:K[X]) ((C A.eta)^2*Polynomial.X^2)
  have e:=muldeg69 ((C A.eta)^2) ((Polynomial.X:K[X])^2)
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
 rw[spatialDegree_extend jK _ (show planeMap (A.nu+m^16)≠0 from fun hz=>z ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using hz))),spatialDegree_algebraMap]
 exact_mod_cast sm
private theorem rootEighthCap69 {R T ν h:G} {b:ℤ}
  (tn:T≠0) (eq:R/T=h^8)
  (td:4*deg T≤b-2097152)
  (rd:R+ν*T=0∨4*deg (R+ν*T)≤b-2097152)
  (low:∃ a:G,deg (ν+a^16)<16) (dn:∂ h≠0) :
  4*deg ((∂ h)^8)≤b-2097152-4*deg T:=by
 obtain ⟨a,ha⟩:=low
 let v:=h+a^2
 have dv:∂ v=∂ h:=by unfold v;rw[rationalDerivative_add,rationalDerivative_square,add_zero]
 have vn:v≠0:=by
  intro z;apply dn;rw[←dv,z]
  exact (rational_derivative_eq_zero_iff_square _).mpr ⟨0,by simp⟩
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
  rw[spatialDegree_div rt tn]
  have z:=rd.resolve_left rt
  omega
 have bound:=rational_derivative_spatial_degree_le v (dv ▸ dn)
 rw[dv] at bound
 rw[spatialDegree_pow vn] at cap
 rw[spatialDegree_pow dn]
 omega


private theorem nuSplit73 {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  : ∃ h:G,deg (ext (planeMap A.nu)+h^32)<32:=by
 obtain ⟨l,m,_,bound,_,split⟩:=native_locator_power_split 7 (by decide)
 change l.natDegree<128 at bound
 change Ndom=l+m^128 at split
 let P:=(C A.gamma)^4*((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
 have sd:P.natDegree≤2:=by
  have r:=muldeg69 (C A.gamma^4)
   ((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
  have h:=adddeg69 (Polynomial.X:K[X]) ((C A.eta)^2*Polynomial.X^2)
  have e:=muldeg69 ((C A.eta)^2) ((Polynomial.X:K[X])^2)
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
 rw[spatialDegree_extend jK _ (show planeMap (A.nu+m^32)≠0 from fun hz=>z ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using hz))),spatialDegree_algebraMap]
 exact_mod_cast sm
private theorem rootSixteenCap73 {R T ν h:G} {b:ℤ}
  (tn:T≠0) (eq:R/T=h^16)
  (td:4*deg T≤b-2097152)
  (rd:R+ν*T=0∨4*deg (R+ν*T)≤b-2097152)
  (low:∃ a:G,deg (ν+a^32)<32) (dn:∂ h≠0) :
  4*deg ((∂ h)^16)≤b-2097152-4*deg T:=by
 obtain ⟨a,ha⟩:=low
 let v:=h+a^2
 have dv:∂ v=∂ h:=by unfold v;rw[rationalDerivative_add,rationalDerivative_square,add_zero]
 have vn:v≠0:=by
  intro z;apply dn;rw[←dv,z]
  exact (rational_derivative_eq_zero_iff_square _).mpr ⟨0,by simp⟩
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
  rw[spatialDegree_div rt tn]
  have z:=rd.resolve_left rt
  omega
 have bound:=rational_derivative_spatial_degree_le v (dv ▸ dn)
 rw[dv] at bound
 rw[spatialDegree_pow vn] at cap
 rw[spatialDegree_pow dn]
 omega


private theorem nuSplit74 {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  : ∃ h:G,deg (ext (planeMap A.nu)+h^64)<64:=by
 obtain ⟨l,m,_,bound,_,split⟩:=native_locator_power_split 8 (by decide)
 change l.natDegree<256 at bound
 change Ndom=l+m^256 at split
 let P:=(C A.gamma)^4*((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
 have sd:P.natDegree≤2:=by
  have r:=muldeg69 (C A.gamma^4)
   ((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
  have h:=adddeg69 (Polynomial.X:K[X]) ((C A.eta)^2*Polynomial.X^2)
  have e:=muldeg69 ((C A.eta)^2) ((Polynomial.X:K[X])^2)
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
 rw[spatialDegree_extend jK _ (show planeMap (A.nu+m^64)≠0 from fun hz=>z ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using hz))),spatialDegree_algebraMap]
 exact_mod_cast sm
private theorem rootThirtyTwoCap73 {R T ν h:G} {b:ℤ}
  (tn:T≠0) (eq:R/T=h^32)
  (td:4*deg T≤b-2097152)
  (rd:R+ν*T=0∨4*deg (R+ν*T)≤b-2097152)
  (low:∃ a:G,deg (ν+a^64)<64) (dn:∂ h≠0) :
  4*deg ((∂ h)^32)≤b-2097152-4*deg T:=by
 obtain ⟨a,ha⟩:=low
 let v:=h+a^2
 have dv:∂ v=∂ h:=by unfold v;rw[rationalDerivative_add,rationalDerivative_square,add_zero]
 have vn:v≠0:=by
  intro z;apply dn;rw[←dv,z]
  exact (rational_derivative_eq_zero_iff_square _).mpr ⟨0,by simp⟩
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
  rw[spatialDegree_div rt tn]
  have z:=rd.resolve_left rt
  omega
 have bound:=rational_derivative_spatial_degree_le v (dv ▸ dn)
 rw[dv] at bound
 rw[spatialDegree_pow vn] at cap
 rw[spatialDegree_pow dn]
 omega


theorem rootWitness73 {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  {r:K[X]} {c:Tag} {v w:G} (j:Pass A r c v w)
  (Rn:R≠0) (Tn:T≠0)
  (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4):
  ∃ (flat pure fine deeper top:Bool) (cost:G),cost≠0 ∧
    4*deg cost≤NativeAlphaData.bound4 D s-2097152-4*deg T ∧
    (∀ x:L,rootSite67 c flat (ord x (ext R)) (ord x (ext T)) (ord x cost) ∧
      ((c=.nq∨c=.nr)→deepSite69 flat pure fine (ord x (ext R)) (ord x (ext T)) (ord x cost))) ∧
    (fine=true → ∀ x:L, if deeper then (ord x (ext R)-ord x (ext T))%32=0 ∧
      (if top then (ord x (ext R)-ord x (ext T))%64=0
       else ord x (ext R)-ord x (ext T)-(ord x (ext R)-ord x (ext T))%64≤ord x cost)
      else ord x (ext R)-ord x (ext T)-(ord x (ext R)-ord x (ext T))%32≤ord x cost):=by
 by_cases c0:c=.nq∨c=.nr
 case neg =>
  obtain ⟨flat,cost,nz,bd,loc⟩:=rootWitness67 A j Rn Tn norm
  exact ⟨flat,false,false,false,false,cost,nz,bd,(fun x=>⟨loc x,fun e=>False.elim (c0 e)⟩),by simp⟩
 have rn:ext R≠0:=(_root_.map_ne_zero ext).mpr Rn
 have tn:ext T≠0:=(_root_.map_ne_zero ext).mpr Tn
 obtain ⟨td,rd⟩:=A.quartic_infinity Tn norm
 have zero:4*deg (1:G)≤NativeAlphaData.bound4 D s-2097152-4*deg T:=by
  have z:deg (1:G)=0:=by simp[spatialDegree]
  rw[z];omega
 have even (x:L):ord x (ext R/ext T)%2=0:=by
  rw[ord_div x rn tn]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,pick⟩:=(j.atSite x).atPlace
  have a:=pick.new
  rcases c0 with rfl|rfl <;> exact a.1
 obtain ⟨h,eq⟩:=root67a73 _ (div_ne_zero rn tn) even
 have hn:h≠0:=by
  intro z;apply div_ne_zero rn tn
  rw[eq,z,zero_pow (by decide)]
 have oroot (x:L):ord x (ext R)-ord x (ext T)=2*ord x h:=by
  rw[←ord_div x rn tn,eq,ord_pow x hn];rfl
 have tl:4*deg (ext T)≤NativeAlphaData.bound4 D s-2097152:=by
  rwa [spatialDegree_extend jK _ Tn]
 have rl:ext R+ext (planeMap A.nu)*ext T=0 ∨
   4*deg (ext R+ext (planeMap A.nu)*ext T)≤NativeAlphaData.bound4 D s-2097152:=by
  rw[←map_mul,←map_add]
  by_cases z:R+planeMap A.nu*T=0
  ·left;rw[z,map_zero]
  right
  rw[spatialDegree_extend jK _ z]
  exact rd.resolve_left z

 by_cases dh:∂ h=0
 case neg =>
  have cap:=rootCap67a73 tn eq tl rl (nu_split39 A) dh
  rw[spatialDegree_extend jK _ Tn] at cap
  refine ⟨false,false,false,false,false,_,pow_ne_zero 2 dh,cap,?_,by simp⟩
  intro x
  have h4:ord x (ext R)-ord x (ext T)-(ord x (ext R)-ord x (ext T))%4≤ord x ((∂ h)^2):=by
   rw[oroot,ord_pow x dh]
   have l:=rational_derivative_lower_order x hn dh
   omega
  exact ⟨fun _=>h4,fun _=>⟨h4,fun z=>False.elim (Bool.false_ne_true z)⟩⟩
 obtain ⟨u,sq⟩:=(rational_derivative_eq_zero_iff_square h).mp dh
 have un:u≠0:=by intro z;apply hn;rw[sq,z,zero_pow (by decide)]
 have eq4:ext R/ext T=u^4:=by rw[eq,sq,←pow_mul]
 have even4 (x:L):ord x (ext R)-ord x (ext T)=4*ord x u:=by
  rw[←ord_div x rn tn,eq4,ord_pow x un];rfl
 by_cases du:∂ u=0
 case neg =>
  have cap:=rootFourthCap68a73 tn eq4 tl rl (nu_split52 A) du
  rw[spatialDegree_extend jK _ Tn] at cap
  refine ⟨true,false,false,false,false,_,pow_ne_zero 4 du,cap,?_,by simp⟩
  intro x
  have l:=rational_derivative_lower_order x un du
  have h4:(ord x (ext R)-ord x (ext T))%4=0:=by rw[even4];omega
  refine ⟨fun _=>h4,fun _=>⟨?_,fun _ z=>False.elim (Bool.false_ne_true z)⟩⟩
  simp only[nqSite68,ite_true,Bool.false_eq_true,ite_false,even4,ord_pow x du]
  omega
 obtain ⟨y,sq'⟩:=(rational_derivative_eq_zero_iff_square u).mp du
 have yn:y≠0:=by intro z;apply un;rw[sq',z,zero_pow (by decide)]
 have eq8:ext R/ext T=y^8:=by rw[eq4,sq',←pow_mul]
 have even8 (x:L):ord x (ext R)-ord x (ext T)=8*ord x y:=by
  rw[←ord_div x rn tn,eq8,ord_pow x yn];rfl
 by_cases dy:∂ y=0
 ·obtain ⟨z,sq16⟩:=(rational_derivative_eq_zero_iff_square y).mp dy
  have zn:z≠0:=by intro hz;apply yn;rw[sq16,hz,zero_pow (by decide)]
  have eq16:ext R/ext T=z^16:=by rw[eq8,sq16,←pow_mul]
  have even16 (x:L):ord x (ext R)-ord x (ext T)=16*ord x z:=by
   rw[←ord_div x rn tn,eq16,ord_pow x zn];rfl
  have site16 (cost:G) (x:L):rootSite67 c true (ord x (ext R)) (ord x (ext T)) (ord x cost) ∧
      ((c=.nq∨c=.nr)→deepSite69 true true true (ord x (ext R)) (ord x (ext T)) (ord x cost)):=by
   have h4:(ord x (ext R)-ord x (ext T))%4=0:=by rw[even16];omega
   refine ⟨fun _=>h4,fun _=>?_⟩
   simp only[deepSite69,nqSite68,ite_true,even16,true_implies]
   omega
  by_cases dz:∂ z=0
  ·obtain ⟨r₅,sq32⟩:=(rational_derivative_eq_zero_iff_square z).mp dz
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
   have d32:=rootThirtyTwoCap73 tn eq32 tl rl (nuSplit74 A) dr
   rw[spatialDegree_extend jK _ Tn] at d32
   refine ⟨true,true,true,true,false,_,pow_ne_zero 32 dr,d32,site16 _,?_⟩
   intro _ x
   have hz:=rational_derivative_lower_order x r₅n dr
   simp only[Bool.false_eq_true,ite_false,ite_true,even32,ord_pow x dr]
   omega
  have dc:=rootSixteenCap73 tn eq16 tl rl (nuSplit73 A) dz
  rw[spatialDegree_extend jK _ Tn] at dc
  refine ⟨true,true,true,false,false,_,pow_ne_zero 16 dz,dc,site16 _,?_⟩
  intro _ x
  have hz:=rational_derivative_lower_order x zn dz
  simp only[Bool.false_eq_true,ite_false,even16,ord_pow x dz]
  omega
 have cap:=rootEighthCap69 tn eq8 tl rl (nuSplit69 A) dy
 rw[spatialDegree_extend jK _ Tn] at cap
 refine ⟨true,true,false,false,false,_,pow_ne_zero 8 dy,cap,?_,by simp⟩
 intro x
 have l:=rational_derivative_lower_order x yn dy
 have h4:(ord x (ext R)-ord x (ext T))%4=0:=by rw[even8];omega
 refine ⟨fun _=>h4,fun _=>?_⟩
 simp only[deepSite69,nqSite68,ite_true,Bool.false_eq_true,ite_false,even8,ord_pow x dy,true_implies]
 omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end ProofsCompanionRoot73

section ProofsCompanionPb71
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree71pb {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (a6:0≤ i)
 (u:0≤ b)
 (I:0≤ -i+e)
 (w:0≤ H)
 (h4:0≤ a-z)
 (h8:0≤ 1-z)
 (b0:0≤ m)
 (b3:0≤ 2*o+4*g-m)
 (x:0≤ k+2*i-m)
 (V:0≤ -2*d+o)
 (c7:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (Q:0≤ g)
 (c4:0≤ s)
 (f0:0≤ yy)
 (M:0≤ -l+2*s-o)
 (h6:0≤ -d+o-z+i)
 (y:0≤ k+3*i+T)
 (b7:0≤ 1+4*R-e+π₀)
 (rowX63:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (b9:0≤ -2*l+4*i+3*m)
 (N:0≤ -k+2*a+4*R-4*H+2*xr)
 (f1:0≤ k-2*a-4*R+4*H-2*xr)
 (B:0≤ l+2*a-o+4*R-2*g+2*yr)
 (d6:0≤ xr-yr∨0≤ xr)
 (p:0≤ -xr∨0≤ -yr)
 (j:0≤ 1-R-T+v)
 (e4:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (f4:0≤ 12*k-l-6*s+4*a-o-z+40*i-3*b+4*v)
 (L:0≤ 1-rA)
 (a9:0≤ -R-T+v+rA)
 (a2:0≤ -2-a+o-R+rA∨0≤ a-o+R-rA)
 (G:0≤ -i∨0≤ -1+i)
 (a0:0≤ -H∨0≤ -1+H)
 (old62:0≤ 3*k+a-2*d+3*o+10*i-3*T+4*v)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug37:0≤ k+2*i-2∨0≤ -m)
 (plusaug43:0≤ -(xr)+(-1)∨0≤ (xr)-(0))
 (plusaug87:0≤ -(k)+(2)∨0≤ (k)-(4))
 (plusaug90:0≤ -(a-z)+(2)∨0≤ (a-z)-(4))
 (plusintz:0≤ -z∨0≤ z-1)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspbc12:0≤ o-2*d-1∨0≤ a+R-rA-2∨0≤ -a-R+rA)
 (pluspbc49:0≤ (a+R)-1∨0≤ 0-(a+R))
 (pluspbc8:0≤ a+2*R+i-1∨0≤ k+a+3*i-2*T+2*v+2*o-4*d):
 0≤7*k+2*s+5*a-18*d+14*o-9*z+34*i-1*b+3*yy+13*H-14*T+15*v:=by
 by_contra! bad62
 rcases rowX63 with rowX63|rowX63
 ·rcases p with p|p
  ·rcases a2 with a2|a2
   ·rcases pluspbc49 with pluspbc49|pluspbc49
    ·rcases d6 with d6|d6
     ·rcases plusaug37 with plusaug37|plusaug37
      ·linarith only[B,L,M,N,Q,V,a2,a6,bad62,d6,f0,h6,h8,j,p,plusaug29,plusaug37,w,y]
      ·linarith only[B,L,M,Q,V,a2,a6,b9,bad62,d6,e4,f0,f1,f4,h6,j,p,plusaug29,plusaug37,pluspbc49]
     ·rcases a0 with a0|a0
      ·rcases plusaug37 with plusaug37|plusaug37
       ·linarith only[L,N,V,a2,a6,bad62,c4,f0,h8,j,p,plusaug29,plusaug37,w,y]
       ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
        ·linarith only[L,V,a0,a2,a6,bad62,c4,d6,f0,f1,h6,j,plusaug29,plusparA2,pluspbc49,y]
        ·linarith only[I,L,V,rowX63,a0,a2,a6,b7,bad62,c4,d6,f0,f1,h8,j,plusaug29,plusaug37,plusparA2,y]
        ·rcases pluspbc8 with pluspbc8|pluspbc8
         ·linarith only[L,V,a0,a2,a6,bad62,c4,d6,f0,f1,j,plusaug29,plusparA2,pluspbc8,y]
         ·linarith only[I,L,rowX63,a2,a6,b7,bad62,c4,d6,f0,f1,j,plusaug29,plusaug37,plusparA2,pluspbc49,pluspbc8,w,y]
      ·linarith only[L,N,V,a0,a2,a6,b0,bad62,c4,f0,h8,j,p,plusaug29,x,y]
    ·rcases pluspbc8 with pluspbc8|pluspbc8
     ·linarith only[L,V,a2,b0,bad62,c4,f0,h4,j,old62,plusaug29,pluspbc49,pluspbc8,w,x]
     ·rcases plusaug30 with plusaug30|plusaug30
      ·linarith only[L,N,a2,b0,bad62,c4,c7,f0,h4,old62,p,plusaug30,pluspbc49,pluspbc8,w,x]
      ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
       ·linarith only[plusaug29,plusone62]
       ·linarith only[L,N,a2,bad62,c4,c7,f0,h8,j,old62,p,plusaug30,plusone62,pluspbc8,w]
       ·linarith only[I,N,rowX63,b7,p,plusaug26,plusone62,pluspbc49,w,x]
       ·linarith only[L,N,a2,bad62,c4,c7,f0,h4,j,old62,p,plusaug29,plusaug30,plusone62,pluspbc8,w]
       ·linarith only[L,N,a2,bad62,c4,f0,h4,j,p,plusaug29,plusaug30,plusone62,pluspbc49,pluspbc8,w,y]
       ·linarith only[b0,plusaug26,plusone62,x]
       ·linarith only[L,a2,bad62,c4,f0,h4,j,old62,plusaug29,plusaug30,plusone62,pluspbc49,pluspbc8,w]
   ·rcases pluspbc49 with pluspbc49|pluspbc49
    ·rcases plusintz with plusintz|plusintz
     ·rcases plusaug30 with plusaug30|plusaug30
      ·linarith only[V,a2,a6,a9,b0,bad62,c4,f0,h,old62,plusaug30,plusintz,w,x]
      ·linarith only[V,a2,a9,b0,bad62,c4,f0,h,old62,plusaug29,plusaug30,plusintz,w,x]
     ·rcases G with G|G
      ·rcases plusaug30 with plusaug30|plusaug30
       ·rcases d6 with d6|d6
        ·rcases a0 with a0|a0
         ·rcases plusaug37 with plusaug37|plusaug37
          ·linarith only[B,M,Q,a2,a6,a9,bad62,c7,d6,f0,h,h6,h8,j,p,plusaug30,plusaug37,w,y]
          ·rcases plusaug43 with plusaug43|plusaug43
           ·linarith only[B,G,M,Q,a0,b9,bad62,c7,d6,f0,f1,h,h6,j,plusaug30,plusaug37,plusaug43,plusintz,y]
           ·linarith only[B,G,I,M,Q,rowX63,a0,a2,a9,b7,bad62,c7,d6,f0,f1,h,h6,plusaug30,plusaug37,plusaug43,plusintz,y]
         ·linarith only[B,M,Q,a0,a2,a6,a9,b0,bad62,d6,f0,f1,h,h6,h8,j,old62,p,plusaug30,x]
        ·rcases plusaug37 with plusaug37|plusaug37
         ·linarith only[a2,a6,a9,bad62,c4,c7,f0,h,h8,plusaug30,plusaug37,w,y]
         ·rcases a0 with a0|a0
          ·linarith only[G,I,rowX63,a0,a2,a9,b7,bad62,c4,c7,d6,f0,f1,h,h6,plusaug30,plusaug37,plusintz,y]
          ·linarith only[V,a0,a2,a6,a9,b0,bad62,c4,f0,h,h8,old62,plusaug30,x]
       ·linarith only[G,plusaug30]
      ·rcases d6 with d6|d6
       ·linarith only[B,G,M,Q,a2,a9,b3,b9,bad62,d6,e4,f0,f1,h,h6,h8,old62,plusaug29,w]
       ·linarith only[G,I,rowX63,a2,a9,b7,bad62,c4,d6,f0,f1,h,h8,old62,plusaug29,pluspbc49,w,x,y]
    ·rcases plusaug30 with plusaug30|plusaug30
     ·linarith only[N,a2,a9,b0,bad62,c4,f0,h,h4,h6,old62,p,plusaug30,pluspbc49,w,x]
     ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
      ·linarith only[plusaug29,plusone62]
      ·linarith only[I,rowX63,a2,a9,b0,b7,bad62,c4,f0,h,h6,h8,old62,plusaug30,plusone62,pluspbc49,w,x]
      ·linarith only[I,N,rowX63,b7,p,plusaug26,plusone62,pluspbc49,w,x]
      ·linarith only[V,a2,a9,b0,bad62,c4,f0,h,h4,old62,plusaug29,plusaug30,plusone62,w,x]
      ·linarith only[N,a2,a9,bad62,c4,f0,h,h4,old62,p,plusaug29,plusaug30,plusone62,pluspbc49,w,y]
      ·linarith only[b0,plusaug26,plusone62,x]
      ·linarith only[V,a2,a9,b0,bad62,c4,f0,h,h4,old62,plusaug29,plusaug30,plusone62,pluspbc49,w,x]
  ·rcases a2 with a2|a2
   ·rcases d6 with d6|d6
    ·rcases pluspbc8 with pluspbc8|pluspbc8
     ·linarith only[B,L,M,Q,V,a2,a6,bad62,d6,e4,f0,f1,f4,h6,h8,j,plusaug29,pluspbc8,w]
     ·rcases plusintz with plusintz|plusintz
      ·linarith only[B,L,M,a2,a6,b3,b9,bad62,f0,f4,h6,j,p,plusaug29,plusintz,pluspbc8,w]
      ·rcases G with G|G
       ·rcases plusaug37 with plusaug37|plusaug37
        ·rcases pluspbc49 with pluspbc49|pluspbc49
         ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
          ·linarith only[B,M,Q,V,a6,bad62,f0,h6,j,p,plusaug29,plusaug37,plusintz,plusparA2,pluspbc49,w,y]
          ·rcases pluspbc12 with pluspbc12|pluspbc12|pluspbc12
           ·linarith only[B,L,M,Q,a2,a6,b3,b9,bad62,e4,f0,f4,h8,j,p,pluspbc12,pluspbc49,u,w]
           ·linarith only[B,I,L,M,Q,V,rowX63,a2,a6,b7,bad62,f0,f4,h8,j,p,plusaug29,pluspbc12,w,x]
           ·rcases plusaug87 with plusaug87|plusaug87
            ·linarith only[B,G,L,M,Q,V,a2,e4,p,plusaug87,plusintz,plusparA2,pluspbc12,u]
            ·rcases plusaug90 with plusaug90|plusaug90
             ·linarith only[B,M,Q,V,a6,bad62,f0,h6,h8,j,p,plusaug29,plusaug87,plusaug90,pluspbc49,w,y]
             ·linarith only[B,L,M,V,a6,b3,b9,bad62,e4,f0,f4,h,h8,j,p,plusaug90,pluspbc12,w,x]
          ·linarith only[plusintz,plusparA2]
         ·rcases plusaug87 with plusaug87|plusaug87
          ·linarith only[B,G,L,M,Q,a2,e4,h4,h6,p,plusaug87,plusintz,pluspbc49,u]
          ·linarith only[B,G,M,Q,b3,b9,bad62,e4,f0,f4,h6,j,p,plusaug87,plusintz,pluspbc49,u,w]
        ·linarith only[B,G,L,M,Q,a2,b9,bad62,d6,f0,f1,f4,h4,h6,j,p,plusaug29,plusaug37,plusintz,pluspbc8]
       ·linarith only[B,G,L,M,a2,b3,b9,bad62,e4,f0,h4,h6,h8,j,old62,p,plusaug29,pluspbc8,w]
    ·rcases pluspbc8 with pluspbc8|pluspbc8
     ·linarith only[B,L,M,Q,V,a2,a6,bad62,d6,e4,f0,f1,f4,h6,h8,j,p,plusaug29,pluspbc8]
     ·rcases plusaug37 with plusaug37|plusaug37
      ·rcases plusintz with plusintz|plusintz
       ·linarith only[B,L,M,a2,a6,b3,b9,bad62,f0,f4,h6,j,p,plusaug29,plusintz,pluspbc8,w]
       ·rcases G with G|G
        ·rcases pluspbc49 with pluspbc49|pluspbc49
         ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
          ·linarith only[B,M,Q,V,a6,bad62,f0,h6,j,p,plusaug29,plusaug37,plusintz,plusparA2,pluspbc49,w,y]
          ·rcases pluspbc12 with pluspbc12|pluspbc12|pluspbc12
           ·linarith only[B,L,M,Q,a2,a6,b3,b9,bad62,e4,f0,f4,h8,j,p,pluspbc12,pluspbc49,u,w]
           ·linarith only[B,I,L,M,Q,V,rowX63,a2,a6,b7,bad62,f0,f4,h8,j,p,plusaug29,pluspbc12,w,x]
           ·rcases plusaug87 with plusaug87|plusaug87
            ·linarith only[B,G,L,M,Q,V,a2,e4,p,plusaug87,plusintz,plusparA2,pluspbc12,u]
            ·rcases plusaug90 with plusaug90|plusaug90
             ·linarith only[B,M,Q,V,a6,bad62,f0,h6,h8,j,p,plusaug29,plusaug87,plusaug90,pluspbc49,w,y]
             ·linarith only[B,L,M,V,a6,b3,b9,bad62,e4,f0,f4,h,h8,j,p,plusaug90,pluspbc12,w,x]
          ·linarith only[plusintz,plusparA2]
         ·rcases plusaug87 with plusaug87|plusaug87
          ·linarith only[B,G,L,M,Q,a2,e4,h4,h6,p,plusaug87,plusintz,pluspbc49,u]
          ·linarith only[B,G,M,Q,b3,b9,bad62,e4,f0,f4,h6,j,p,plusaug87,plusintz,pluspbc49,u,w]
        ·linarith only[B,G,L,M,a2,b3,b9,bad62,e4,f0,h4,h6,h8,j,old62,p,plusaug29,pluspbc8,w]
      ·linarith only[B,L,M,Q,V,a2,a6,b9,bad62,d6,f0,f1,f4,h4,h6,j,p,plusaug29,plusaug37,pluspbc8]
   ·rcases d6 with d6|d6
    ·rcases plusintz with plusintz|plusintz
     ·linarith only[B,M,Q,a2,a6,a9,bad62,c4,d6,e4,f0,f1,f4,h,old62,plusaug29,plusintz,w]
     ·rcases plusaug30 with plusaug30|plusaug30
      ·rcases a0 with a0|a0
       ·rcases plusaug37 with plusaug37|plusaug37
        ·linarith only[B,M,Q,a2,a6,a9,bad62,c7,f0,h,h6,h8,j,p,plusaug30,plusaug37,w,y]
        ·rcases G with G|G
         ·rcases plusaug43 with plusaug43|plusaug43
          ·linarith only[B,G,M,Q,a0,b9,bad62,c7,d6,f0,f1,h,h6,j,plusaug30,plusaug37,plusaug43,plusintz,y]
          ·linarith only[B,G,I,M,Q,rowX63,a0,a2,a9,b7,bad62,c7,d6,f0,f1,h,h6,plusaug30,plusaug37,plusaug43,plusintz,y]
         ·linarith only[B,G,M,a2,a9,b3,b9,bad62,d6,f0,f1,h,h6,h8,old62,plusaug30,w,x]
       ·linarith only[B,M,Q,a0,a2,a6,a9,b0,bad62,d6,f0,f1,h,h6,h8,j,old62,p,plusaug30,x]
      ·linarith only[B,M,Q,a2,a9,b3,b9,bad62,d6,e4,f0,f1,h,h6,h8,old62,plusaug29,plusaug30,w]
    ·rcases plusaug37 with plusaug37|plusaug37
     ·linarith only[B,M,Q,a2,a6,a9,bad62,c7,f0,h,h6,h8,j,p,plusaug29,plusaug37,w,y]
     ·rcases a0 with a0|a0
      ·rcases pluspbc49 with pluspbc49|pluspbc49
       ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
        ·linarith only[a0,a2,a6,a9,bad62,c4,c7,d6,f0,f1,h,h6,old62,plusaug29,plusparA2,pluspbc49]
        ·linarith only[I,rowX63,a0,a2,a6,a9,b7,bad62,c4,d6,f0,f1,h,h6,j,plusaug29,plusaug37,plusparA2,y]
        ·linarith only[B,I,M,Q,rowX63,a0,a2,a6,a9,b7,bad62,d6,f0,f1,h,old62,p,plusaug29,plusaug37,plusparA2,pluspbc49]
       ·linarith only[B,M,a2,a9,b0,b3,b9,bad62,c4,e4,f0,f4,h,h4,old62,p,plusaug29,pluspbc49,w]
      ·linarith only[B,M,Q,V,a0,a2,a6,a9,b0,bad62,f0,h,h6,h8,j,old62,p,plusaug29,x]
 ·rcases p with p|p
  ·rcases a2 with a2|a2
   ·rcases plusaug37 with plusaug37|plusaug37
    ·linarith only[L,N,V,a2,a6,bad62,c4,f0,h8,j,p,plusaug29,plusaug37,w,y]
    ·rcases pluspbc8 with pluspbc8|pluspbc8
     ·rcases d6 with d6|d6
      ·linarith only[B,L,M,Q,V,a2,a6,b9,bad62,d6,e4,f0,f1,f4,h6,h8,j,plusaug29,plusaug37,pluspbc8]
      ·rcases a0 with a0|a0
       ·linarith only[L,V,a0,a2,a6,bad62,c4,d6,f0,f1,h8,j,plusaug29,pluspbc8,y]
       ·linarith only[L,N,V,a0,a2,a6,b0,bad62,c4,f0,h8,j,p,plusaug29,x,y]
     ·rcases plusintz with plusintz|plusintz
      ·rcases plusaug30 with plusaug30|plusaug30
       ·linarith only[L,N,a2,a6,bad62,c4,c7,f0,j,old62,p,plusaug30,plusintz,pluspbc8,w]
       ·linarith only[L,N,a2,bad62,c4,c7,f0,j,old62,p,plusaug29,plusaug30,plusintz,pluspbc8,w]
      ·rcases pluspbc49 with pluspbc49|pluspbc49
       ·rcases d6 with d6|d6
        ·linarith only[B,L,M,Q,V,a2,b9,bad62,d6,f0,f1,f4,h6,j,p,plusaug29,plusaug37,plusintz,pluspbc49,pluspbc8]
        ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
         ·linarith only[L,a2,a6,bad62,c4,d6,f0,f1,h6,h8,j,plusaug29,plusparA2,pluspbc49,pluspbc8,y]
         ·linarith only[I,L,V,rowX63,a2,a6,b7,bad62,c4,d6,f0,f1,h8,j,plusaug29,plusaug37,plusparA2,pluspbc8,y]
         ·linarith only[plusintz,plusparA2]
       ·linarith only[I,rowX63,b7,h4,plusaug26,plusaug37,plusintz,pluspbc49]
   ·rcases plusintz with plusintz|plusintz
    ·rcases plusaug30 with plusaug30|plusaug30
     ·linarith only[V,a2,a6,a9,b0,bad62,c4,f0,h,old62,plusaug30,plusintz,w,x]
     ·linarith only[V,a2,a9,b0,bad62,c4,f0,h,old62,plusaug29,plusaug30,plusintz,w,x]
    ·rcases d6 with d6|d6
     ·rcases plusaug37 with plusaug37|plusaug37
      ·linarith only[B,M,N,Q,a2,a6,a9,bad62,d6,f0,h,h6,h8,j,p,plusaug29,plusaug37,w,y]
      ·rcases G with G|G
       ·linarith only[B,G,I,M,Q,rowX63,a2,a9,b7,b9,bad62,c7,d6,e4,f0,f1,f4,h6,j,plusaug29,plusaug37,plusintz]
       ·linarith only[B,G,M,Q,a2,a9,b3,b9,bad62,d6,e4,f0,f1,h,h6,h8,old62,plusaug29,w]
     ·rcases plusaug37 with plusaug37|plusaug37
      ·linarith only[a2,a6,a9,bad62,c4,c7,f0,h,h8,plusaug29,plusaug37,w,y]
      ·linarith only[I,rowX63,a2,a9,b7,bad62,c4,c7,d6,f0,f1,h,h4,h6,old62,plusaug29,plusaug37,plusintz,x]
  ·rcases a2 with a2|a2
   ·rcases pluspbc8 with pluspbc8|pluspbc8
    ·rcases d6 with d6|d6
     ·linarith only[B,L,M,Q,V,a2,a6,bad62,d6,e4,f0,f1,f4,h6,h8,j,plusaug29,pluspbc8,w]
     ·linarith only[B,L,M,Q,V,a2,a6,bad62,d6,e4,f0,f1,f4,h6,h8,j,p,plusaug29,pluspbc8]
    ·rcases G with G|G
     ·rcases plusaug43 with plusaug43|plusaug43
      ·linarith only[B,L,M,N,Q,a2,a6,bad62,e4,f0,f4,h4,h8,j,p,plusaug29,plusaug43,pluspbc8,w]
      ·rcases plusintz with plusintz|plusintz
       ·linarith only[B,L,M,a2,a6,b3,b9,bad62,f0,f4,h6,j,p,plusaug29,plusintz,pluspbc8,w]
       ·rcases plusaug37 with plusaug37|plusaug37
        ·rcases pluspbc49 with pluspbc49|pluspbc49
         ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
          ·linarith only[B,M,Q,V,a6,bad62,f0,h6,j,p,plusaug29,plusaug37,plusintz,plusparA2,pluspbc49,w,y]
          ·rcases pluspbc12 with pluspbc12|pluspbc12|pluspbc12
           ·linarith only[B,L,M,Q,a2,a6,b3,b9,bad62,e4,f0,f4,h8,j,p,pluspbc12,pluspbc49,u,w]
           ·linarith only[B,L,M,Q,V,a2,a6,b9,bad62,f0,f4,h,h8,j,p,plusaug29,pluspbc12,w,x]
           ·rcases plusaug87 with plusaug87|plusaug87
            ·linarith only[B,G,L,M,Q,V,a2,e4,p,plusaug87,plusintz,plusparA2,pluspbc12,u]
            ·rcases plusaug90 with plusaug90|plusaug90
             ·linarith only[B,M,Q,V,a6,bad62,f0,h6,h8,j,p,plusaug29,plusaug87,plusaug90,pluspbc49,w,y]
             ·linarith only[B,L,M,V,a6,b3,b9,bad62,e4,f0,f4,h,h8,j,p,plusaug90,pluspbc12,w,x]
          ·linarith only[plusintz,plusparA2]
         ·rcases plusaug87 with plusaug87|plusaug87
          ·linarith only[B,G,L,M,Q,a2,e4,h4,h6,p,plusaug87,plusintz,pluspbc49,u]
          ·linarith only[B,G,M,Q,b3,b9,bad62,e4,f0,f4,h6,j,p,plusaug87,plusintz,pluspbc49,u,w]
        ·linarith only[B,G,L,M,Q,a2,b9,bad62,f0,f1,f4,h4,h6,j,p,plusaug29,plusaug37,plusaug43,plusintz,pluspbc8]
     ·linarith only[B,G,L,M,a2,b3,b9,bad62,e4,f0,h4,h6,h8,j,old62,p,plusaug29,pluspbc8,w]
   ·rcases d6 with d6|d6
    ·rcases plusintz with plusintz|plusintz
     ·linarith only[B,M,Q,a2,a6,a9,bad62,c4,d6,e4,f0,f1,f4,h,old62,plusaug29,plusintz,w]
     ·rcases plusaug37 with plusaug37|plusaug37
      ·linarith only[B,M,Q,a2,a6,a9,bad62,c7,f0,h,h6,h8,j,p,plusaug29,plusaug37,w,y]
      ·rcases G with G|G
       ·linarith only[B,G,I,M,Q,rowX63,a2,a9,b7,b9,bad62,c7,d6,e4,f0,f1,f4,h6,j,plusaug29,plusaug37,plusintz]
       ·linarith only[B,G,M,Q,a2,a9,b3,b9,bad62,d6,e4,f0,f1,h,h6,h8,old62,plusaug29,w]
    ·rcases plusintz with plusintz|plusintz
     ·linarith only[B,M,Q,a2,a6,a9,bad62,c4,d6,e4,f0,f1,f4,h,old62,p,plusaug29,plusintz,w]
     ·rcases plusaug37 with plusaug37|plusaug37
      ·linarith only[B,M,Q,a2,a6,a9,bad62,c7,f0,h,h6,h8,j,p,plusaug29,plusaug37,w,y]
      ·linarith only[B,I,M,rowX63,a2,a9,b3,b7,bad62,c7,d6,f0,f1,h,h4,h6,old62,p,plusaug29,plusaug37,plusintz,x]

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r71pb (r:Cell .pb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .pb k l s a d o i b yy P R H T v):
 0≤7*k+2*s+5*a-18*d+14*o-9*(a%2)+34*i-1*b+3*yy+13*H-14*T+15*v:=by
 have old62:=row_b r pr
 simp only[grade] at old62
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
 obtain ⟨pb,pc⟩:=old₁ true
 obtain ⟨pa,pd⟩:=old₁ false
 simp only[Tag.route,score,bonus43,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,extra53] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 have na:=he
 subst zd
 refine tree71pb (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R+T)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r31;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r38;omega
 ·clear * - r39;omega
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
 ·clear * - ;omega
 ·clear * - ex ey je op we;omega
 ·clear * - eu na;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - old62;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r11;omega
 ·clear * - r32 r30 r18 na;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r40;omega
 ·clear * - ;omega
 ·clear * - r18 r15 eu na;omega
 ·clear * - ;omega
 ·exact Or.inr (r64pb r pr)
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end ProofsCompanionPb71
