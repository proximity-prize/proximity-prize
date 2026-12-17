import ProximityPrize.SubmissionLower.AxisLift89

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 260000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Research6966.AxisWitness89
open Finset Polynomial Module
open K1_14 (Shape Equation L Jet FX Seeds)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField SeedClosure Surface Parent ProjectedProduct OnSeedFibre OrderAt fibreRow)
open PadeNativeQuotient (Native axis axis_le axis_mul)
open KoalaRect (axisDegree axisDegree_le_iff axisDegree_mul axisDegree_pow)
open scoped Classical
variable {q : Surface} {H F : Equation} {P Q : Jet}
open K1_14_2_2_2_1 (jetDegree jetDegree_le jetDegree_mul jetDegree_C)
open KoalaRect (rectPower rectEvaluated)

variable {G:Pade.Row SeedField} {A B:Equation}

theorem primitive_row (a b:Polynomial SeedField) (an:a≠0) :
    ∃ G:Pade.Row SeedField,G.primitive ∧
       ∃ g:Polynomial SeedField, g*G.a=a ∧ g*G.b=b := by
  let g:=gcd a b
  have gn:g≠0:=gcd_ne_zero_of_left an
  let G:Pade.Row SeedField:=⟨a/g,b/g⟩
  have aa : g*G.a=a:=EuclideanDomain.mul_div_cancel' gn (gcd_dvd_left ..)
  have bb : g*G.b=b:=EuclideanDomain.mul_div_cancel' gn (gcd_dvd_right ..)
  have ga:G.a≠0:=by intro h;apply an;rw [←aa,h,mul_zero]
  exact ⟨G,⟨ga,isCoprime_div_gcd_div_gcd_of_gcd_ne_zero gn⟩,g,aa,bb⟩

private theorem mapS {R T:Type} [CommRing R] [CommRing T] (f:R→+*T) (a b:Polynomial R) :
    (C a * Polynomial.X - C b).map (Polynomial.mapRingHom f) =
     C (a.map f)*Polynomial.X-C (b.map f) := by
  rw [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_C,Polynomial.map_X]
  rfl

private theorem mapSP (A B:Equation) :
    fibreRow (slopePoly A B) =
      C (A.map K1_14_3.seedGeneric)*Polynomial.X - C (B.map K1_14_3.seedGeneric) := by
  exact mapS K1_14_3.seedGeneric A B

private theorem eqSP {R:Type} [CommRing R] (a b d:R) :
    C (d*a)*Polynomial.X-C (d*b)=(C a*Polynomial.X-C b)*C d:=by
  simp only [map_mul];ring

theorem native_slope (an:A≠0) (B:Equation) :
    ∃ G:Pade.Row SeedField, G.primitive ∧ ∃ N:Native G,N.poly∣slopePoly A B := by
  let f:=algebraMap Seeds SeedField
  let u:=algebraMap SeedField SeedClosure
  have a:(A.map f)≠0:=(Polynomial.map_ne_zero_iff (IsFractionRing.injective Seeds SeedField)).mpr an
  obtain ⟨G,gp,g,ga,gb⟩:=primitive_row (A.map f) (B.map f) a
  obtain ⟨N⟩:=PadeNativeQuotient.exists_native gp
  refine ⟨G,gp,N,?_⟩
  suffices power:N.poly^1∣slopePoly A B by simpa using power
  apply N.divides
  change (G.map u).polynomial ^ 1 ∣ fibreRow (slopePoly A B)
  have xa:A.map K1_14_3.seedGeneric=g.map u * G.a.map u:=by
    rw [←Polynomial.map_mul,ga,Polynomial.map_map]
    rfl
  have xb:B.map K1_14_3.seedGeneric=g.map u * G.b.map u:=by
    rw [←Polynomial.map_mul,gb,Polynomial.map_map]
    rfl
  refine ⟨C (g.map u),?_⟩
  rw [pow_one]
  rw [mapSP,xa,xb]
  exact eqSP (G.a.map u) (G.b.map u) (g.map u)

theorem compressed (geo:Parent q) (whole:ProjectedProduct {q} H)
    (N:Native G) (gp:G.primitive) (owner:N.poly∈q.asIdeal)
    (hz:2100≤axisDegree H 1) :
    ∃ G':Pade.Row SeedField,G'.primitive ∧
       ∃ N':Native G',N'.poly∈q.asIdeal ∧ 2*axis N'.poly 1≤axisDegree H 1 := by
  obtain ⟨A,B,an,atq,cap⟩:=checked_slope geo whole N gp owner hz
  obtain ⟨G',pp,N',R,eq⟩:=native_slope an B
  have en:=slope_one an B
  have nz:slopePoly A B≠0:=by intro n;rw [n,natDegree_zero] at en;omega
  have rn:=right_ne_zero_of_mul (eq ▸ nz)
  rw [eq,axis_mul N'.primitive.ne_zero rn] at cap
  rw [eq,natDegree_mul N'.primitive.ne_zero rn,NativeGraphMarks.slope_degree N' pp] at en
  refine ⟨G',pp,N',?_,by omega⟩
  rw [eq] at atq
  refine (q.isPrime.mem_or_mem atq).resolve_right ?_
  intro rr
  have R0:R=C (R.coeff 0):=(eq_C_of_natDegree_eq_zero (by omega))
  rw [R0,axis_C] at cap
  have zero:=small_ground whole (F:=R.coeff 0) (by rwa [←R0]) (by omega)
  exact rn (by rw [R0,zero,map_zero])

end Research6966.AxisWitness89
end

