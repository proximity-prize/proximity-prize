import ProximityPrize.SubmissionLower.AxisOwn89
import ProximityPrize.SubmissionLower.AxisInterp89

section MergedAxisLift89

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 250000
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

open NativeGraphExceptional (den rhs)
open NativeProjectedWitness (graph_eq)
variable {G:Pade.Row SeedField} {A B:Equation} {d:ℕ}

def slopePoly (A B:Equation) : Jet := C A*Polynomial.X-C B

theorem owns (geo:Parent q) (whole:ProjectedProduct {q} H)
    (N:Native G) (gp:G.primitive) (owner:N.poly∈q.asIdeal)
    (rel:H∣(A*rhs N - B*den N)) : slopePoly A B ∈ q.asIdeal := by
  obtain ⟨R,fac⟩:=rel
  have eq:C (den N)*slopePoly A B = C A*N.poly + C H*C R := by
    rw [←graph_eq N gp,←C_mul,←fac,slopePoly,map_sub,map_mul,map_mul]
    ring
  have m:C (den N)*slopePoly A B ∈ q.asIdeal:=by
    rw [eq]
    exact q.asIdeal.add_mem (Ideal.mul_mem_left _ _ owner)
      (Ideal.mul_mem_right _ _ (whole.vanishes q (mem_singleton_self _)))
  exact (q.isPrime.mem_or_mem m).resolve_left (den_out geo N gp owner)

private theorem cnt {R:Type} [CommRing R] (a b:R) (j:ℕ) :
    (C a * Polynomial.X - C b).coeff j =
       if j=0 then -b else if j=1 then a else 0 := by
  cases j with
  | zero=>simp [coeff_sub,coeff_C_mul]
  | succ j=>cases j <;>simp [coeff_sub,coeff_C_mul]

theorem slope_cap (a:axisDegree A 1 ≤ d) (b:axisDegree B 1 ≤ d) :
    axis (slopePoly A B) 1 ≤ d := by
  apply (axis_le ..).mpr
  intro j i
  have eq:(slopePoly A B).coeff j = if j=0 then -B else if j=1 then A else 0 := cnt A B j
  rw [eq]
  split_ifs
  · simpa only [coeff_neg,MvPolynomial.degreeOf_neg] using (axisDegree_le_iff ..).mp b i
  · exact (axisDegree_le_iff ..).mp a i
  · simp

theorem slope_one (an:A≠0) (B:Equation) : (slopePoly A B).natDegree=1 := by
  apply le_antisymm
  · exact natDegree_sub_le .. |>.trans (by simp [an])
  · apply le_natDegree_of_ne_zero
    have eq:(slopePoly A B).coeff 1 = A := by exact (cnt A B 1).trans (by simp)
    rwa [eq]

theorem checked_slope (geo:Parent q) (whole:ProjectedProduct {q} H)
    (N:Native G) (gp:G.primitive) (owner:N.poly∈q.asIdeal)
    (hz:1370≤axisDegree H 1) :
    ∃ A B:Equation,A≠0 ∧ slopePoly A B ∈ q.asIdeal ∧
       axis (slopePoly A B) 1 ≤ axisDegree H 1/2 := by
  let W:=H.natDegree + axisDegree H 0 + axisDegree H 1 +
    (rhs N).natDegree + axisDegree (rhs N) 0 + axisDegree (rhs N) 1 +
    (den N).natDegree + axisDegree (den N) 0 + axisDegree (den N) 1
  have broad:axisDegree H 1≤W:=by unfold W;omega
  have r:Fits (rhs N) W W W:=by constructor <;>unfold W <;>omega
  have s:Fits (den N) W W W:=by constructor <;>unfold W <;>omega
  have eq:Fits H W W (axisDegree H 1):=by refine ⟨?_,?_,le_rfl⟩ <;>unfold W <;>omega
  obtain ⟨P,Q,a,b,rel,ne⟩:=null_pair (d:=axisDegree H 1/2) whole.primitive.ne_zero broad
    (by omega) r s eq
  have own:=owns geo whole N gp owner rel
  refine ⟨P,Q,?_,own,slope_cap a b⟩
  intro pn
  have qin:C Q∈q.asIdeal:=by simpa [pn,slopePoly] using own
  exact ne.elim (fun h=>h pn) (fun h=>h (small_ground whole qin (by omega)))

end Research6966.AxisWitness89
end


end MergedAxisLift89

section MergedAxisRoot89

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
    (hz:1370≤axisDegree H 1) :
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


end MergedAxisRoot89
