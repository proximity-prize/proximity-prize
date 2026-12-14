import ProximityPrize.SubmissionBinaryLower.NativeCompanionRatios6432
import ProximityPrize.SubmissionBinaryLower.NativePlaceBetaZeroLevel6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaCompanionFinite6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaSecondInfinity6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option autoImplicit false
set_option maxHeartbeats 1600000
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

private theorem nz (p : K[X]) (pn : p≠0) : planeMap p≠0 :=
  fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))


theorem ext_deriv {v : E} {m : ℤ} (h : ∂ v ≠ 0 → deg (∂ v) ≤ m)
    (n : ∂ (ext v) ≠ 0) : deg (∂ (ext v)) ≤ m := by
  rw [rationalDerivative_extend] at n ⊢
  have dn := (_root_.map_ne_zero ext).mp n
  rw [spatialDegree_extend jK _ dn]
  exact h dn

private theorem muldeg (u v : K[X]) : (u*v).natDegree ≤ u.natDegree+v.natDegree := natDegree_mul_le
private theorem adddeg (u v : K[X]) : (u+v).natDegree ≤ max u.natDegree v.natDegree := natDegree_add_le _ _

theorem nu_low {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (n : ∂ (planeMap A.nu) ≠ 0) : deg (∂ (planeMap A.nu)) ≤ 0 := by
  obtain ⟨l,m,_,low,_,split⟩ := native_locator_eighth_split
  let P := (C A.gamma)^4 * ((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
  have sd : P.natDegree ≤ 2 := by
    have r := muldeg (C A.gamma ^ 4)
      ((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
    have h := adddeg (Polynomial.X:K[X]) ((C A.eta)^2*Polynomial.X^2)
    have e := muldeg ((C A.eta)^2) ((Polynomial.X:K[X])^2)
    simp only [natDegree_pow,natDegree_C,natDegree_X,mul_zero,zero_add,mul_one] at r h e
    exact r.trans (h.trans (max_le (by decide) e))
  have form : (planeMap A.nu)^4 + planeMap Ndom = planeMap P := by
    have q : A.nu^4 + Ndom = P := by
      have h : Ndom = A.nu^4 + P := A.loc
      rw [h,←add_assoc,CharTwo.add_self_eq_zero,zero_add]
    rw [←map_pow,←map_add,q]
  have spl : planeMap Ndom=planeMap l + (planeMap m)^8 := by rw [split,map_add,map_pow]
  have lo : deg (planeMap l) < 8 := by rw [spatialDegree_algebraMap]; omega
  have hi : deg ((planeMap A.nu)^4 + planeMap Ndom) ≤ 2 := by
    rw [form,spatialDegree_algebraMap]
    exact_mod_cast sd
  have c := g_degree (by decide : (0:ℤ)≤2) lo spl hi n
  omega

theorem nu_split39 {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    : ∃ h : G, deg (ext (planeMap A.nu)+h^4) < 4 := by
  obtain ⟨l,m,_,bound,_,split⟩ := native_locator_power_split 4 (by decide)
  change l.natDegree<16 at bound
  change Ndom=l+m^16 at split
  let P := (C A.gamma)^4 * ((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
  have sd : P.natDegree ≤ 2 := by
    have r := muldeg (C A.gamma ^ 4)
      ((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
    have h := adddeg (Polynomial.X:K[X]) ((C A.eta)^2*Polynomial.X^2)
    have e := muldeg ((C A.eta)^2) ((Polynomial.X:K[X])^2)
    simp only [natDegree_pow,natDegree_C,natDegree_X,mul_zero,zero_add,mul_one] at r h e
    exact r.trans (h.trans (max_le (by decide) e))
  have form : (A.nu+m^4)^4=l+P := by
    have h : Ndom=A.nu^4+P := A.loc
    rw [show (A.nu+m^4)^4=A.nu^4+(m^4)^4 from add_pow_char_pow _ _ 2 2,←pow_mul]
    rw [split] at h
    linear_combination -h+((m^16)-P)*CharTwo.two_eq_zero (R:=K[X])
  have sm : (A.nu+m^4).natDegree < 4 := by
    have dc := natDegree_add_le l P
    rw [← form,natDegree_pow] at dc
    omega
  refine ⟨ext (planeMap m),?_⟩
  rw [←map_pow,←map_add,←map_pow,←map_add]
  by_cases z : A.nu+m^4=0
  · rw [z,map_zero,map_zero]
    simp [spatialDegree]
  rw [spatialDegree_extend jK _ (nz _ z),spatialDegree_algebraMap]
  exact_mod_cast sm

private theorem g_low {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (Pzero : A.P=0)
    (n : ∂ (planeMap A.G / planeMap A.layer.den) ≠ 0) :
    deg (∂ (planeMap A.G / planeMap A.layer.den)) ≤
      (max B.num.natDegree B.den.natDegree:ℤ) - A.layer.den.natDegree := by
  obtain ⟨c,cn,dd,nn,_,_,_⟩ := A.cross_zero_proportional B Pzero
  have mult (p : K[X]) : (C c*p).natDegree=p.natDegree := by
    by_cases h : p = 0
    · rw [h,mul_zero]
    rw [natDegree_mul (C_ne_zero.mpr cn) h,natDegree_C,zero_add]
  rw [nn,dd,mult,mult]
  have dn := nz _ A.layer.den_ne
  have form : planeMap A.G / planeMap A.layer.den =
      planeMap A.nu + planeMap (C A.gamma*A.layer.num) / planeMap A.layer.den := by
    simp only [NativeAlphaData.G,alphaG,map_add,map_mul]
    field_simp
  rw [form,rationalDerivative_add] at n ⊢
  refine cap_add ?_ ?_ n
  · intro h
    have l := nu_low A h
    omega
  · intro h
    have nl : planeMap (C A.gamma*A.layer.num) ≠ 0 := by
      intro z
      apply h
      exact (rational_derivative_eq_zero_iff_square _).mpr ⟨0,by rw [z,zero_div]; simp⟩
    have d := rational_derivative_spatial_degree_le _ h
    rw [spatialDegree_div nl dn,spatialDegree_algebraMap,spatialDegree_algebraMap] at d
    have m := muldeg (C A.gamma) A.layer.num
    rw [natDegree_C,zero_add] at m
    omega

theorem normalized
    {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0) (r : K[X])
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Rn : R≠0) (Tn : T≠0) (Φn : A.secondPhi B≠0)
    (norm : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (Pzero : A.P=0) :
    ∃ (t : Route) (v : G), v≠0 ∧
      deg v ≤ t.cap ((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)
        ((max B.num.natDegree B.den.natDegree:ℤ)-A.layer.den.natDegree) (spatialDegree R) ∧
      ∀ x : L,
        let o := ord x (ext A.layer.next)
        let l := -ord x (ext (nativeShiftedQuotient s q r))
        let a := ord x (ext (planeMap (D.gj 2)))
        let g := ord x (ext (planeMap A.G))
        let z := ord x (ext (planeMap B.den))
        let H := ord x (ext (nativeDeterminantValue p q r))
        ∃ J W : ℤ, 2*J=o-l+2*z-2*a ∧ 2*W=H-2*a ∧
          t.point (g-z) J W (ord x (ext R)) (ord x (ext T)) (ord x v) := by
  let a := planeMap (D.gj 2)
  let f := A.layer.next
  let d := planeMap A.layer.den
  let e := planeMap A.G
  let c := planeMap (C A.gamma)
  let g := e/d
  let J := f*A.phi*d/a
  let w := (c*R)^2 + g*J
  have an : a≠0 := nz _ D.g2_ne_zero
  have fn : f≠0 := A.layer.next_ne
  have dn : d≠0 := nz _ A.layer.den_ne
  have qe : planeMap q=f*e^2 := A.layer.wronskian
  have en : e≠0 := fun z => nz _ qn (by rw [qe,z,zero_pow (by decide),mul_zero])
  have pn := A.phi_ne r p0 p2 q2 r2 norm
  have gn : g≠0 := div_ne_zero en dn
  have jn : J≠0 := div_ne_zero (mul_ne_zero (mul_ne_zero fn pn) dn) an
  have rel := native_shifted_main_polar_relation s p q r p2 q2 r2 R T norm
  have he : planeMap (C (Ndom.coeff 1)) = c^4 := by
    unfold c
    rw [←A.gamma_eq,map_pow,map_pow]
  have ue : nativeShiftedQuotient s q r=f*A.phi^2 := A.shifted_eq r p2 q2 r2 norm
  rw [qe,ue,he] at rel
  have we : nativeDeterminantValue p q r = w^2*a^2 := by
    have term : g*J = f*A.phi*e/a := by unfold g J; field_simp
    unfold w
    rw [term,add_pow_char _ _ 2,div_pow]
    field_simp
    linear_combination -rel-c^4*R^4*a^2*CharTwo.two_eq_zero (R:=E)
  have wn : w≠0 := fun z => native_determinant_nonzero s p q r p2 q2 r2
    (by rw [we,z,zero_pow (by decide),zero_mul])
  have ne (v : E) (n : v≠0) : ext v ≠ 0 := (_root_.map_ne_zero ext).mpr n
  obtain ⟨td,rd⟩ := A.quartic_infinity Tn norm
  have tl : 4*deg (ext T) ≤ NativeAlphaData.bound4 D s-2097152 := by
    rwa [spatialDegree_extend jK _ Tn]
  have rl : ext R+ext (planeMap A.nu)*ext T=0 ∨
      4*deg (ext R+ext (planeMap A.nu)*ext T) ≤ NativeAlphaData.bound4 D s-2097152 := by
    rw [←map_mul,←map_add]
    by_cases zero : R+planeMap A.nu*T=0
    · left; rw [zero,map_zero]
    right
    rw [spatialDegree_extend jK _ zero]
    exact rd.resolve_left zero
  have eq : ext w = (ext (c*R))^2 + ext g*ext J := by unfold w; simp only [map_add,map_pow,map_mul]
  have cn : c≠0 := nz _ (C_ne_zero.mpr A.gamma_ne)
  obtain ⟨u0,cn0,dd,nn,_,_,_⟩ := A.cross_zero_proportional B Pzero
  have mult (p : K[X]) : (C u0*p).natDegree=p.natDegree := by
    by_cases h : p = 0
    · rw [h,mul_zero]
    rw [natDegree_mul (C_ne_zero.mpr cn0) h,natDegree_C,zero_add]
  have gu : ext g+ext (planeMap A.nu)≠0 →
      deg (ext g+ext (planeMap A.nu))≤
        (max B.num.natDegree B.den.natDegree:ℤ)-A.layer.den.natDegree := by
    rw [←map_add,nn,dd,mult,mult]
    have form : g+planeMap A.nu=planeMap (C A.gamma*A.layer.num)/planeMap A.layer.den := by
      unfold g e d
      simp only [NativeAlphaData.G,alphaG,map_add,map_mul]
      field_simp [show planeMap A.layer.den≠0 from dn]
      linear_combination (planeMap A.nu*planeMap A.layer.den)*CharTwo.two_eq_zero (R:=E)
    rw [form]
    intro n
    have vn := (_root_.map_ne_zero ext).mp n
    have nl : planeMap (C A.gamma*A.layer.num) ≠ 0 :=
      fun z => vn (by rw [z,zero_div])
    rw [spatialDegree_extend jK _ vn,spatialDegree_div nl dn,
        spatialDegree_algebraMap,spatialDegree_algebraMap]
    have m := muldeg (C A.gamma) A.layer.num
    rw [natDegree_C,zero_add] at m
    omega
  have rord (x : L) : ord x (ext (c*R))=ord x (ext R) := by
    rw [map_mul,ord_mul x (ne _ cn) (ne _ Rn)]
    unfold c
    rw [extended_constant_order,zero_add]
  obtain ⟨t,v,vn,cap,pt⟩ := geometry (ext R) (ext T) (ext (planeMap A.nu)) (ext g)
    (ext J) (ext (c*R)) (ext w) _ _ (ne _ Rn) (ne _ Tn) (ne _ gn) (ne _ jn) (ne _ wn)
    eq (ext_deriv (nu_low A)) (ext_deriv (g_low A B Pzero)) tl rl (nu_split39 A) gu
      (by rw [dd,mult]; omega) (ne _ (mul_ne_zero cn Rn)) rord
  rw [spatialDegree_extend jK _ Tn,spatialDegree_extend jK _ Rn] at cap
  refine ⟨t,v,vn,cap,?_⟩
  intro x
  obtain ⟨u,un,hd,_⟩ := A.cross_zero_proportional B Pzero
  have z : ord x (ext (planeMap B.den))=ord x (ext d) := by
    rw [hd,map_mul,map_mul,ord_mul x (ne _ (nz _ (C_ne_zero.mpr un))) (ne _ dn),
      extended_constant_order,zero_add]
  have uo := congrArg (fun a => ord x (ext a)) ue
  have wo := congrArg (fun a => ord x (ext a)) we
  simp only [map_mul,map_pow] at uo wo
  rw [ord_mul x (ne _ fn) (pow_ne_zero _ (ne _ pn)),ord_pow x (ne _ pn)] at uo
  rw [ord_mul x (pow_ne_zero _ (ne _ wn)) (pow_ne_zero _ (ne _ an)),ord_pow x (ne _ wn),
    ord_pow x (ne _ an)] at wo
  have ge : ord x (ext g)=ord x (ext e)-ord x (ext d) := by
    unfold g
    rw [map_div₀,ord_div x (ne _ en) (ne _ dn)]
  have je : ord x (ext J)=ord x (ext f)+ord x (ext A.phi)+ord x (ext d)-ord x (ext a) := by
    unfold J
    simp only [map_mul,map_div₀]
    rw [ord_div x (mul_ne_zero (mul_ne_zero (ne _ fn) (ne _ pn)) (ne _ dn)) (ne _ an),
      ord_mul x (mul_ne_zero (ne _ fn) (ne _ pn)) (ne _ dn),ord_mul x (ne _ fn) (ne _ pn)]
  refine ⟨ord x (ext J),ord x (ext w),?_,?_,?_⟩
  · change 2*ord x (ext J)=ord x (ext f)- -ord x (ext (nativeShiftedQuotient s q r))+
      2*ord x (ext (planeMap B.den))-2*ord x (ext a)
    omega
  · change 2*ord x (ext w)=ord x (ext (nativeDeterminantValue p q r))-2*ord x (ext a)
    omega
  · have site := pt x
    rw [ge,←z] at site
    exact site

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
