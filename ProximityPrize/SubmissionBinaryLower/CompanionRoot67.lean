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

/-- At even orders a derivative cannot drop the order. Summing over the
algebraic closure forces the derivative to vanish. -/
private theorem root67 (u:G) (un:u≠0) (e:∀x:L,ord x u%2=0) :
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

private theorem uDH8 {R T ν h:G} {b:ℤ}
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

private theorem uBE2 {R T ν h:G} {b:ℤ}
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

def uAlR (c:Tag):Bool:=match c with
 | .qa | .nr => true
 | _ => false

def u2s (c:Tag) (flat:Bool) (R T cost:ℤ):Prop:=
 uAlR c=true → if flat then (R-T)%4=0 else R-T-(R-T)%4≤cost

theorem uDIG {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  {r:K[X]} {c:Tag} {v w:G} (j:Pass A r c v w)
  (Rn:R≠0) (Tn:T≠0)
  (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4):
  ∃ (flat:Bool) (cost:G),cost≠0 ∧
    4*deg cost≤NativeAlphaData.bound4 D s-2097152-4*deg T ∧
    ∀ x:L,u2s c flat (ord x (ext R)) (ord x (ext T)) (ord x cost):=by
 have rn:ext R≠0:=(_root_.map_ne_zero ext).mpr Rn
 have tn:ext T≠0:=(_root_.map_ne_zero ext).mpr Tn
 obtain ⟨td,rd⟩:=A.u2l Tn norm
 have zero:4*deg (1:G)≤NativeAlphaData.bound4 D s-2097152-4*deg T:=by
  have z:deg (1:G)=0:=by simp[spatialDegree]
  rw[z];omega
 by_cases hc:uAlR c=true
 case neg=>
  exact ⟨true,1,one_ne_zero,zero,fun _ h=>False.elim (hc h)⟩
 have even (x:L):ord x (ext R/ext T)%2=0:=by
  rw[ord_div x rn tn]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,pick⟩:=(j.atSite x).atPlace
  have a:=pick.new
  cases c <;> simp only [uAlR,Bool.false_eq_true] at hc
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
  rwa [uec jK _ Tn]
 have rl:ext R+ext (planeMap A.nu)*ext T=0 ∨
   4*deg (ext R+ext (planeMap A.nu)*ext T)≤NativeAlphaData.bound4 D s-2097152:=by
  rw[←map_mul,←map_add]
  by_cases z:R+planeMap A.nu*T=0
  ·left;rw[z,map_zero]
  right
  rw[uec jK _ z]
  exact rd.resolve_left z
 have cap:=uBE2 tn eq tl rl (uABQ A) dh
 rw[uec jK _ Tn] at cap
 refine ⟨false,_,pow_ne_zero 2 dh,cap,?_⟩
 intro x _
 change ord x (ext R)-ord x (ext T)-(ord x (ext R)-ord x (ext T))%4≤ord x ((∂ h)^2)
 rw[oroot,ord_pow x dh]
 have l:=ugV x hn dh
 omega


/-- In the nonzero logarithmic case the square root of R/T may itself
be a square.  Charge the fourth power of the derivative of its root.
If both derivatives vanish the local order differences are multiples of eight. -/
def u0s (flat pure:Bool) (R T pay:ℤ):Prop:=
 if flat then ((R-T)%4=0 ∧ (if pure then (R-T)%8=0 else R-T-(R-T)%8≤pay))
 else R-T-(R-T)%4≤pay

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


/-- The same root controls both nonzero cases. If its fourth power
has zero differential, use the derivative of the eighth root. -/
def uwk (flat pure fine:Bool) (R T cost:ℤ):Prop:=
 u0s flat pure R T cost ∧
 (flat=true→pure=true→if fine then (R-T)%16=0 else R-T-(R-T)%16≤cost)


end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
