import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNormalized6432
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion35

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


inductive Case where
  | product
  | flat
  | logarithm

def Case.cap (route : Case) (n : ℤ) : ℤ :=
  match route with
  | .product => n/2
  | _ => 0

def Case.point (route : Case) (k θ a g R T V : ℤ) : Prop :=
  match route with
  | .product => R+T-(R+T)%2 ≤ V
  | .flat => (R+T)%2=0 ∧ (θ+T-a)%2=0
  | .logarithm => (R+T)%2=0 ∧ -((θ+T-a)%2) ≤ V ∧
      min (k/2-a-(k/2-a)%2) (θ+R-a-g-(θ+R-a-g)%2) - (θ+T-a) ≤ V

private def evenPart (x : ℤ) := x-x%2

private theorem bound (x : L) (v : G) (vn : v≠0) :
    ∂ v=0 ∨ evenPart (ord x v) ≤ ord x (∂ v) := by
  by_cases flat : ∂ v = 0
  · exact Or.inl flat
  exact Or.inr (rational_derivative_lower_order x vn flat)

/-- Differentiating the two nonsquare summands of the normalized
    determinant controls the logarithmic derivative of q*T/a. -/
theorem log_bound (w c u v : G) (wn : w≠0) (un : u≠0) (vn : v≠0)
    (du : ∂ u ≠ 0) (eq : w=c^2+(u+v)) (x : L) :
    -(ord x u%2) ≤ ord x (∂ u/u) ∧
    min (evenPart (ord x w)) (evenPart (ord x v))-ord x u ≤ ord x (∂ u/u) := by
  have h : ∂ w+∂ v=∂ u := by
    rw [eq,rationalDerivative_add,rationalDerivative_square,zero_add,rationalDerivative_add,
      add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have low := general_ord_add_lower x (show ∂ w+∂ v ≠ 0 by rwa [h]) (bound x w wn) (bound x v vn)
  rw [h] at low
  have self := rational_derivative_lower_order x un du
  rw [ord_div x du un]
  exact ⟨by omega,by omega⟩

theorem normalized35
    {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (p0 : s.P0≠0) (qn : q≠0) (r : K[X])
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Rn : R≠0) (Tn : T≠0)
    (norm : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    : ∃ (t : Case) (v : G), v≠0 ∧ (t=.logarithm → ∂ (ext R*ext T)=0) ∧
      deg v ≤ t.cap (NativeAlphaData.bound4 D s-2097152) ∧
      ∀ x : L,
        let k := ord x (ext (nativeDeterminantValue p q r))-4*alphaThreeCredit D x
        let θ := ord x (ext (planeMap q))
        let a := ord x (ext (planeMap (D.gj 2)))
        let g := ord x (ext (planeMap A.G))
        k%2=0 ∧ t.point k θ a g (ord x (ext R)) (ord x (ext T)) (ord x v) := by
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

  let u := planeMap q*T/a
  let y := f*e*d*R/a
  have uu : u≠0 := div_ne_zero (mul_ne_zero (nz _ qn) Tn) an
  have yy : y≠0 := div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero fn en) dn) Rn) an
  have split : w=(c*R)^2+(u+y) := by
    have ph : A.phi=d*R+e*T := rfl
    unfold w g J u y
    rw [qe,ph]
    field_simp
    ring
  have wo (x : L) : ord x (ext (nativeDeterminantValue p q r))=
      2*ord x (ext w)+2*ord x (ext a) := by
    rw [we,map_mul,map_pow,map_pow,ord_mul x (pow_ne_zero _ (ne _ wn)) (pow_ne_zero _ (ne _ an)),
      ord_pow x (ne _ wn),ord_pow x (ne _ an)]
    rfl
  have ke (x : L) : (ord x (ext (nativeDeterminantValue p q r))-4*alphaThreeCredit D x)%2=0 := by
    have k := wo x
    clear * - k
    omega
  by_cases prod : ∂ (ext R*ext T)=0
  · have rt (x : L) : (ord x (ext R)+ord x (ext T))%2=0 := by
      rw [←ord_mul x (ne _ Rn) (ne _ Tn)]
      exact Companion32.flat_order (mul_ne_zero (ne _ Rn) (ne _ Tn)) prod x
    have uo (x : L) : ord x (ext u)=ord x (ext (planeMap q))+ord x (ext T)-ord x (ext a) := by
      unfold u
      rw [map_div₀,map_mul,ord_div x (mul_ne_zero (ne _ (nz _ qn)) (ne _ Tn)) (ne _ an),
        ord_mul x (ne _ (nz _ qn)) (ne _ Tn)]
    by_cases flat : ∂ (ext u)=0
    · refine ⟨.flat,1,one_ne_zero,(by intro hx; cases hx),by simp [Case.cap,spatialDegree],fun x => ⟨ke x,rt x,?_⟩⟩
      rw [←uo x]
      exact Companion32.flat_order (ne _ uu) flat x
    refine ⟨.logarithm,∂ (ext u)/ext u,div_ne_zero flat (ne _ uu),fun _ => prod,?_,?_⟩
    · rw [spatialDegree_div flat (ne _ uu)]
      change _ ≤ (0:ℤ)
      have c := rational_derivative_spatial_degree_le _ flat
      clear * - c
      omega
    intro x
    have sx : ext w = (ext (c*R))^2 + (ext u + ext y) := by rw [split,map_add,map_pow,map_add]
    have log := log_bound _ _ _ _ (ne _ wn) (ne _ uu) (ne _ yy) flat sx x
    rw [uo] at log
    refine ⟨ke x,rt x,log.1,?_⟩
    have kd := wo x
    have ht : 0 ≤ alphaThreeCredit D x := by unfold alphaThreeCredit; split <;> decide
    have yt : ord x (ext (planeMap q))+ord x (ext R)-ord x (ext a)-ord x (ext e) ≤
        ord x (ext y) := by
      have dn0 : 0 ≤ ord x (ext d) := by unfold d; rw [extended_polynomial_order]; positivity
      unfold y
      rw [qe,map_div₀,map_mul,map_pow,map_mul,map_mul,map_mul,
        ord_mul x (ne _ fn) (pow_ne_zero _ (ne _ en)),ord_pow x (ne _ en),
        ord_div x (mul_ne_zero (mul_ne_zero (mul_ne_zero (ne _ fn) (ne _ en)) (ne _ dn)) (ne _ Rn)) (ne _ an),
        ord_mul x (mul_ne_zero (mul_ne_zero (ne _ fn) (ne _ en)) (ne _ dn)) (ne _ Rn),
        ord_mul x (mul_ne_zero (ne _ fn) (ne _ en)) (ne _ dn), ord_mul x (ne _ fn) (ne _ en)]
      clear * - dn0
      omega
    refine le_trans (sub_le_sub (min_le_min ?_ ?_) (le_refl _)) log.2
    · unfold evenPart
      unfold a at kd
      clear * - kd ht
      omega
    · unfold evenPart
      unfold a e at yt
      clear * - yt
      omega
  · have cap := Companion32.product_degree (ext R) (ext T) (ext (planeMap A.nu))
      _ (ne _ Tn) (Companion32.ext_deriv (Companion32.nu_low A)) tl rl prod
    refine ⟨.product,∂ (ext R*ext T),prod,(by intro hx; cases hx),by change _ ≤ (NativeAlphaData.bound4 D s-2097152)/2; omega,?_⟩
    intro x
    have h := rational_derivative_lower_order x (mul_ne_zero (ne _ Rn) (ne _ Tn)) prod
    rw [ord_mul x (ne _ Rn) (ne _ Tn)] at h
    exact ⟨ke x,h⟩

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion35
