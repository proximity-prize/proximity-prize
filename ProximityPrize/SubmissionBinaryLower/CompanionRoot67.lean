import ProximityPrize.SubmissionBinaryLower.CpNative60
set_option Elab.async false

set_option linter.all false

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
private theorem root67 (u:G) (un:u≠0) (e:∀x:L,ord x u%2=0) :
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

private theorem rootFourthCap68 {R T ν h:G} {b:ℤ}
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

private theorem rootCap67 {R T ν h:G} {b:ℤ}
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

def rootTag67 (c:Tag):Bool:=match c with
 | .qa | .nr => true
 | _ => false

def rootSite67 (c:Tag) (flat:Bool) (R T cost:ℤ):Prop:=
 rootTag67 c=true → if flat then (R-T)%4=0 else R-T-(R-T)%4≤cost

theorem rootWitness67 {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  {r:K[X]} {c:Tag} {v w:G} (j:Pass A r c v w)
  (Rn:R≠0) (Tn:T≠0)
  (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4):
  ∃ (flat:Bool) (cost:G),cost≠0 ∧
    4*deg cost≤NativeAlphaData.bound4 D s-2097152-4*deg T ∧
    ∀ x:L,rootSite67 c flat (ord x (ext R)) (ord x (ext T)) (ord x cost):=by
 have rn:ext R≠0:=(_root_.map_ne_zero ext).mpr Rn
 have tn:ext T≠0:=(_root_.map_ne_zero ext).mpr Tn
 obtain ⟨td,rd⟩:=A.quartic_infinity Tn norm
 have zero:4*deg (1:G)≤NativeAlphaData.bound4 D s-2097152-4*deg T:=by
  have z:deg (1:G)=0:=by simp[spatialDegree]
  rw[z];omega
 by_cases hc:rootTag67 c=true
 case neg=>
  exact ⟨true,1,one_ne_zero,zero,fun _ h=>False.elim (hc h)⟩
 have even (x:L):ord x (ext R/ext T)%2=0:=by
  rw[ord_div x rn tn]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,pick⟩:=(j.atSite x).atPlace
  have a:=pick.new
  cases c <;> simp only [rootTag67,Bool.false_eq_true] at hc
  all_goals exact a.1
 obtain ⟨h,eq⟩:=root67 _ (div_ne_zero rn tn) even
 have hn:h≠0:=by
  intro z;apply div_ne_zero rn tn
  rw[eq,z,zero_pow (by decide)]
 have oroot (x:L):ord x (ext R)-ord x (ext T)=2*ord x h:=by
  rw[←ord_div x rn tn,eq,ord_pow x hn];rfl
 by_cases dh:∂ h=0
 ·refine ⟨true,1,one_ne_zero,zero,?_⟩
  intro x _
  change (ord x (ext R)-ord x (ext T))%4=0
  have l:=flat_order hn dh x
  rw[oroot]
  omega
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
 have cap:=rootCap67 tn eq tl rl (nu_split39 A) dh
 rw[spatialDegree_extend jK _ Tn] at cap
 refine ⟨false,_,pow_ne_zero 2 dh,cap,?_⟩
 intro x _
 change ord x (ext R)-ord x (ext T)-(ord x (ext R)-ord x (ext T))%4≤ord x ((∂ h)^2)
 rw[oroot,ord_pow x dh]
 have l:=rational_derivative_lower_order x hn dh
 omega


/-- In the nonzero logarithmic case the square root of R/T may itself
be a square.  Charge the fourth power of the derivative of its root.
If both derivatives vanish the local order differences are multiples of eight. -/
def nqSite68 (flat pure:Bool) (R T pay:ℤ):Prop:=
 if flat then ((R-T)%4=0 ∧ (if pure then (R-T)%8=0 else R-T-(R-T)%8≤pay))
 else R-T-(R-T)%4≤pay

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


/-- The same root controls both nonzero cases. If its fourth power
has zero differential, use the derivative of the eighth root. -/
def deepSite69 (flat pure fine:Bool) (R T cost:ℤ):Prop:=
 nqSite68 flat pure R T cost ∧
 (flat=true→pure=true→if fine then (R-T)%16=0 else R-T-(R-T)%16≤cost)

theorem rootWitness69 {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  {r:K[X]} {c:Tag} {v w:G} (j:Pass A r c v w)
  (Rn:R≠0) (Tn:T≠0)
  (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4):
  ∃ (flat pure fine:Bool) (cost:G),cost≠0 ∧
    4*deg cost≤NativeAlphaData.bound4 D s-2097152-4*deg T ∧
    ∀ x:L,rootSite67 c flat (ord x (ext R)) (ord x (ext T)) (ord x cost) ∧
      ((c=.nq∨c=.nr)→deepSite69 flat pure fine (ord x (ext R)) (ord x (ext T)) (ord x cost)):=by
 by_cases c0:c=.nq∨c=.nr
 case neg =>
  obtain ⟨flat,cost,nz,bd,loc⟩:=rootWitness67 A j Rn Tn norm
  exact ⟨flat,false,false,cost,nz,bd,fun x=>⟨loc x,fun e=>False.elim (c0 e)⟩⟩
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
 obtain ⟨h,eq⟩:=root67 _ (div_ne_zero rn tn) even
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
  have cap:=rootCap67 tn eq tl rl (nu_split39 A) dh
  rw[spatialDegree_extend jK _ Tn] at cap
  refine ⟨false,false,false,_,pow_ne_zero 2 dh,cap,?_⟩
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
  have cap:=rootFourthCap68 tn eq4 tl rl (nu_split52 A) du
  rw[spatialDegree_extend jK _ Tn] at cap
  refine ⟨true,false,false,_,pow_ne_zero 4 du,cap,?_⟩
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
 ·refine ⟨true,true,true,1,one_ne_zero,zero,?_⟩
  intro x
  have l:=flat_order yn dy x
  have h4:(ord x (ext R)-ord x (ext T))%4=0:=by rw[even8];omega
  refine ⟨fun _=>h4,fun _=>?_⟩
  simp only[deepSite69,nqSite68,ite_true,even8,true_implies]
  omega
 have cap:=rootEighthCap69 tn eq8 tl rl (nuSplit69 A) dy
 rw[spatialDegree_extend jK _ Tn] at cap
 refine ⟨true,true,false,_,pow_ne_zero 8 dy,cap,?_⟩
 intro x
 have l:=rational_derivative_lower_order x yn dy
 have h4:(ord x (ext R)-ord x (ext T))%4=0:=by rw[even8];omega
 refine ⟨fun _=>h4,fun _=>?_⟩
 simp only[deepSite69,nqSite68,ite_true,Bool.false_eq_true,ite_false,even8,ord_pow x dy,true_implies]
 omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
