import ProximityPrize.SubmissionBinaryLower.NativeAlphaSecondInfinity6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaCrossZeroInfinity6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.NativeAlphaData

open Polynomial B6401Params B6407Table4Common B6407ExteriorNative B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
attribute [local irreducible] Ndom

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q : K[X]} {R T : E}

private theorem high_degree (A : NativeAlphaData s p q R T) : 524288 ≤ A.nu.natDegree := by
  let L := ((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
  have right : ((C A.gamma)^4*L).natDegree ≤ 2 := by
    have t : L.natDegree ≤ 2 := by
      have a := natDegree_add_le (Polynomial.X:K[X]) ((C A.eta)^2*Polynomial.X^2)
      have b := natDegree_mul_le (p:=(C A.eta)^2) (q:=(Polynomial.X:K[X])^2)
      simp only [natDegree_pow,natDegree_C,natDegree_X,mul_zero,zero_add,mul_one] at a b
      exact a.trans (max_le (by decide) b)
    have d := natDegree_mul_le (p:=(C A.gamma)^4) (q:=L)
    rw [natDegree_pow,natDegree_C,mul_zero,zero_add] at d
    exact d.trans t
  have form : Ndom=A.nu^4+(C A.gamma)^4*L := A.loc
  have d := natDegree_add_le (A.nu^4) ((C A.gamma)^4*L)
  rw [←form,locator_degree,natDegree_pow] at d
  omega

/-- Treat the denominator and numerator contributions separately in the second
companion. The latter is controlled by the signed degree of R. -/
theorem split_infinity_6434 (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (Rn : R ≠ 0) (Tn : T ≠ 0) (phi : A.secondPhi B≠0)
    (normal : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (large : bound4 D s-2097152 < 4*spatialDegree R) :
    2097152-bound4 D s-4*(B.den.natDegree:ℤ) ≤ -4*spatialDegree (A.secondPhi B) ∨
    524288-spatialDegree R-(max B.num.natDegree B.den.natDegree:ℤ) ≤ -spatialDegree (A.secondPhi B) := by
  let u := R+planeMap A.nu*T
  let d := planeMap B.den
  let n := planeMap B.num
  let g := planeMap (C A.gamma)
  let dz : ℤ := max B.num.natDegree B.den.natDegree
  have pair := A.quartic_infinity Tn normal
  have ts : spatialDegree T+524288 ≤ spatialDegree R := by
    have h := high_degree A
    have nu : A.nu ≠ 0 := fun z => by rw [z,natDegree_zero] at h; omega
    have nn : planeMap A.nu ≠ 0 :=
      fun z => nu ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
    by_contra bad
    have hi : spatialDegree R < spatialDegree (planeMap A.nu*T) := by
      rw [spatialDegree_mul nn Tn,spatialDegree_algebraMap]
      omega
    obtain ⟨un,eq⟩ := spatialDegree_add_of_lt Rn (mul_ne_zero nn Tn) hi
    have low := pair.2.resolve_left un
    omega
  have eq : A.secondPhi B=d*u+g*n*T := by
    unfold secondPhi secondG alphaG
    rw [map_add,map_mul,map_mul]
    unfold d u g n
    ring
  have first (hn : d*u≠0) : 4*spatialDegree (d*u)≤bound4 D s-2097152+4*(B.den.natDegree:ℤ) := by
    have un := right_ne_zero_of_mul hn
    rw [spatialDegree_mul (left_ne_zero_of_mul hn) un]
    change 4*(spatialDegree (planeMap B.den)+spatialDegree u)≤_
    rw [spatialDegree_algebraMap]
    have b := pair.2.resolve_left un
    change 4*spatialDegree u≤bound4 D s-2097152 at b
    omega
  have second (hn : g*n*T≠0) : spatialDegree (g*n*T)≤spatialDegree R+dz-524288 := by
    have gn' := left_ne_zero_of_mul hn
    rw [spatialDegree_mul gn' Tn,spatialDegree_mul (left_ne_zero_of_mul gn') (right_ne_zero_of_mul gn')]
    change spatialDegree (planeMap (C A.gamma))+spatialDegree (planeMap B.num)+spatialDegree T≤_
    rw [spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C]
    have m : (B.num.natDegree:ℤ)≤dz := le_max_left _ _
    omega
  rw [eq] at phi ⊢
  by_cases l : d*u=0
  · rw [l,zero_add] at phi ⊢
    have hb := second phi
    change _ ∨ 524288-spatialDegree R-dz ≤ _
    omega
  by_cases r : g*n*T=0
  · rw [r,add_zero] at phi ⊢
    have hb := first phi
    omega
  rcases le_max_iff.mp (spatialDegree_add_le phi) with z|z
  · have hb := first l
    omega
  · have hb := second r
    change _ ∨ 524288-spatialDegree R-dz ≤ _
    omega

private theorem nz_inf (p : K[X]) (pn : p≠0) : planeMap p≠0 :=
  fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))

private theorem Mn_inf : planeMap Ndom≠0 := nz_inf _ (fun z => by
  have h := locator_degree
  rw [z,natDegree_zero] at h
  omega)

/-- First-layer degree identity relating the leading/middle degrees to the first reduced slope and Y. -/
theorem first_layer_degree_eq_6438 (A : NativeAlphaData s p q R T) (bn : D.gj 1≠0) :
    ((D.gj 2).natDegree:ℤ)+(D.gj 1).natDegree-2097152 =
      2*spatialDegree A.layer.next+(A.Y.natDegree:ℤ) := by
  have yN : A.Y≠0 := (alphaY_separable A.layer.coprime).ne_zero
  have fdeg : spatialDegree (nativeBetaCoefficient D)=
      ((D.gj 2).natDegree:ℤ)+(D.gj 1).natDegree-2097152 := by
    unfold nativeBetaCoefficient
    rw [spatialDegree_div (nz_inf _ (mul_ne_zero D.g2_ne_zero bn)) Mn_inf,
      spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_mul D.g2_ne_zero bn,locator_degree]
    push_cast
    ring
  have eq := congrArg spatialDegree A.layer.factor
  change spatialDegree (nativeBetaCoefficient D) = spatialDegree (A.layer.next ^ 2 * planeMap A.Y) at eq
  rw [fdeg,spatialDegree_mul (pow_ne_zero 2 A.layer.next_ne) (nz_inf _ yN),
    spatialDegree_pow A.layer.next_ne,spatialDegree_algebraMap] at eq
  push_cast at eq
  exact eq

/-- First-layer degree lower bound from alphaY_degree_lower (4*max(num,den) + 2*d1 <= a + h). -/
theorem first_layer_degree_lower_6438 (A : NativeAlphaData s p q R T) (bn : D.gj 1≠0) :
    4*(max A.layer.num.natDegree A.layer.den.natDegree:ℤ)+2*spatialDegree A.layer.next ≤
      ((D.gj 2).natDegree:ℤ)+(D.gj 1).natDegree-2097152 := by
  have eq := A.first_layer_degree_eq_6438 bn
  have b := alphaY_degree_lower (C A.eta) A.layer.num A.layer.den (natDegree_C _) A.layer.den_ne
  have b' : 4*(max A.layer.num.natDegree A.layer.den.natDegree:ℤ) ≤ (A.Y.natDegree:ℤ) := by
    exact_mod_cast b
  omega

/-- Exact middle-degree relation on the cross-zero branch (a + h + 2*d2 = 3*d1). -/
theorem cross_zero_middle_degree_eq_6438 (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (bn : D.gj 1≠0) (Pzero : A.P=0) :
    ((D.gj 2).natDegree:ℤ)+(D.gj 1).natDegree-2097152+2*spatialDegree B.next =
      3*spatialDegree A.layer.next := by
  obtain ⟨u,un,_,_,_,Yprop,_⟩ := A.cross_zero_proportional B Pzero
  have yN : A.Y≠0 := (alphaY_separable A.layer.coprime).ne_zero
  have ydeg : (alphaY (C A.eta) B.num B.den).natDegree = A.Y.natDegree := by
    rw [Yprop,natDegree_mul (pow_ne_zero 4 (C_ne_zero.mpr un)) yN,natDegree_pow,natDegree_C,mul_zero,zero_add]
  have e1 := A.first_layer_degree_eq_6438 bn
  have e2 := A.second_layer_degree_eq B
  rw [ydeg] at e2
  omega

/-- Shifted main polar degree bound 2*e <= 2*q.natDegree + a + h + bound4 - 2097152 (i.e. 2*e <= 2*phi + a + h + b). -/
theorem shifted_e_degree_cap_6438 (A : NativeAlphaData s p q R T)
    (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0) (r : K[X])
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Tn : T≠0)
    (normal : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4) :
    2*spatialDegree (planeMap q*nativeShiftedQuotient s q r) ≤
      2*(q.natDegree:ℤ)+((D.gj 2).natDegree:ℤ)+(D.gj 1).natDegree-2097152+
        bound4 D s-2097152 := by
  let u := R+planeMap A.nu*T
  let d := planeMap A.layer.den
  let n := planeMap A.layer.num
  let g := planeMap (C A.gamma)
  let dz : ℤ := max A.layer.num.natDegree A.layer.den.natDegree
  have phin := A.phi_ne r p0 p2 q2 r2 normal
  have pair := A.quartic_infinity Tn normal
  have eq : A.phi = d*u + g*n*T := by
    unfold phi G alphaG
    rw [map_add,map_mul,map_mul]
    unfold d u g n
    ring
  have first (hn : d*u≠0) : 4*spatialDegree (d*u) ≤ bound4 D s-2097152+4*dz := by
    have un := right_ne_zero_of_mul hn
    rw [spatialDegree_mul (left_ne_zero_of_mul hn) un]
    change 4*(spatialDegree (planeMap A.layer.den)+spatialDegree u) ≤ _
    rw [spatialDegree_algebraMap]
    have b := pair.2.resolve_left un
    have m : (A.layer.den.natDegree:ℤ) ≤ dz := le_max_right _ _
    unfold u
    linarith only [m,b]
  have second (hn : g*n*T≠0) : 4*spatialDegree (g*n*T) ≤ bound4 D s-2097152+4*dz := by
    have gn' := left_ne_zero_of_mul hn
    rw [spatialDegree_mul gn' Tn,spatialDegree_mul (left_ne_zero_of_mul gn') (right_ne_zero_of_mul gn')]
    change 4*(spatialDegree (planeMap (C A.gamma))+spatialDegree (planeMap A.layer.num)+spatialDegree T) ≤ _
    rw [spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C]
    have m : (A.layer.num.natDegree:ℤ) ≤ dz := le_max_left _ _
    have t4 := pair.1
    omega
  have phiCap : 4*spatialDegree A.phi ≤ bound4 D s-2097152+4*dz := by
    rw [eq] at phin ⊢
    by_cases l : d*u=0
    · rw [l,zero_add] at phin ⊢; exact second phin
    by_cases r' : g*n*T=0
    · rw [r',add_zero] at phin ⊢; exact first phin
    rcases le_max_iff.mp (spatialDegree_add_le phin) with z|z
    · have hb := first l; omega
    · have hb := second r'; omega
  have uN := native_shifted_quotient_nonzero s p0 q r q2 r2
  have sq := A.shifted_eq r p2 q2 r2 normal
  have degE : spatialDegree (planeMap q*nativeShiftedQuotient s q r) =
      (q.natDegree:ℤ)+spatialDegree A.layer.next+2*spatialDegree A.phi := by
    rw [spatialDegree_mul (nz_inf _ qn) uN,spatialDegree_algebraMap,sq,
      spatialDegree_mul A.layer.next_ne (pow_ne_zero 2 phin),spatialDegree_pow phin]
    push_cast
    ring
  have low := A.first_layer_degree_lower_6438 bn
  change 4*dz+2*spatialDegree A.layer.next ≤ _ at low
  linarith only [degE,low,phiCap]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.NativeAlphaData
