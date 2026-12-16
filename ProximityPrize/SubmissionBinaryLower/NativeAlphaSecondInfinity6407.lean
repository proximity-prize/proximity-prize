import ProximityPrize.SubmissionBinaryLower.NativeAlphaCompanion6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaFirstDegrees6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralRdegree6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407ExteriorNative B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5800

local notation (priority := high) "X" => Polynomial.X

universe u
variable {F : Type u} [Field F] [CharP F 2]
local notation "EF" => FractionRing F[X]
local notation "ι" => algebraMap F[X] EF

private theorem mapped_nonzero (a : F[X]) (h : a≠0) : ι a≠0 :=
  fun z => h ((IsFractionRing.injective F[X] EF) (by simpa using z))

private theorem low_degree (c : F[X]) (hc : c.natDegree=0) :
    (X+c^2*X^2 : F[X]).natDegree=1 ∨ (X+c^2*X^2 : F[X]).natDegree=2 := by
  by_cases z : c=0
  · left
    simp [z,natDegree_X]
  · right
    have d : (c^2*(X:F[X])^2).natDegree=2 := by
      rw [natDegree_mul (pow_ne_zero _ z) (pow_ne_zero _ X_ne_zero),natDegree_pow,natDegree_pow,hc,natDegree_X]
    rw [natDegree_add_eq_right_of_natDegree_lt (by rw [d,natDegree_X]; decide),d]

private theorem low_nonzero (c : F[X]) (hc : c.natDegree=0) : (X+c^2*X^2 : F[X])≠0 := by
  intro z
  have h := low_degree c hc
  rw [z,natDegree_zero] at h
  omega

/-- Distinct residues of degrees modulo four preclude cancellation. -/
private theorem fourth_degree_separation (u v L : EF) (vn : v≠0) (Ln : L≠0)
    (ldeg : spatialDegree L=1 ∨ spatialDegree L=2) :
    u^4+L*v^4≠0 ∧
      4*spatialDegree v≤spatialDegree (u^4+L*v^4) ∧
      (u=0 ∨ 4*spatialDegree u≤spatialDegree (u^4+L*v^4)) := by
  have lv := mul_ne_zero Ln (pow_ne_zero 4 vn)
  have d : spatialDegree (L*v^4)=spatialDegree L+4*spatialDegree v := by
    rw [spatialDegree_mul Ln (pow_ne_zero 4 vn),spatialDegree_pow vn]
    omega
  by_cases h : u=0
  · rw [h,zero_pow (by decide),zero_add]
    rcases ldeg with h|h <;> exact ⟨lv,by omega,Or.inl rfl⟩
  have uu := pow_ne_zero 4 h
  have e : spatialDegree (u^4)=4*spatialDegree u := by rw [spatialDegree_pow h]; omega
  have unequal : spatialDegree (u^4)≠spatialDegree (L*v^4) := by
    rw [d,e]
    rcases ldeg with z|z <;> omega
  rcases lt_or_gt_of_ne unequal with small|large
  · obtain ⟨n,eq⟩ := spatialDegree_add_of_lt uu lv small
    exact ⟨n,by omega,Or.inr (by omega)⟩
  · obtain ⟨n,eq⟩ := spatialDegree_add_of_lt lv uu large
    rw [add_comm] at n eq
    exact ⟨n,by omega,Or.inr (by omega)⟩

theorem alphaY_degree_lower (c n d : F[X]) (hc : c.natDegree=0) (dn : d≠0) :
    4*max n.natDegree d.natDegree≤(alphaY c n d).natDegree := by
  have e := fourth_degree_separation (ι n) (ι d) (ι (X+c^2*X^2))
    (mapped_nonzero d dn) (mapped_nonzero _ (low_nonzero c hc)) (by
      rw [spatialDegree_algebraMap]
      rcases low_degree c hc with h|h <;> simp [h])
  have form : ι (alphaY c n d)=(ι n)^4+ι (X+c^2*X^2)*(ι d)^4 := by
    simp only [alphaY,map_add,map_mul,map_pow]
    ring
  have a := e.2.1
  have b := e.2.2
  rw [←form,spatialDegree_algebraMap,spatialDegree_algebraMap] at a
  have bd : (4*n.natDegree:ℤ)≤(alphaY c n d).natDegree := by
    rcases b with z|z
    · have nn : n=0 := (IsFractionRing.injective F[X] EF) (by simpa using z)
      rw [nn,natDegree_zero]
      positivity
    · rw [←form,spatialDegree_algebraMap,spatialDegree_algebraMap] at z
      exact z
  rcases le_total n.natDegree d.natDegree with h|h
  · rw [max_eq_right h]
    exact_mod_cast a
  · rw [max_eq_left h]
    exact_mod_cast bd

local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
attribute [local irreducible] Ndom

namespace NativeAlphaData

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q : K[X]} {R T : E}

theorem second_layer_degree_eq (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q) :
    spatialDegree A.layer.next=2*spatialDegree B.next+(alphaY (C A.eta) B.num B.den).natDegree := by
  have nn := mapped_nonzero _ (alphaY_separable (c:=C A.eta) B.coprime).ne_zero
  have eq := congrArg spatialDegree B.factor
  rw [spatialDegree_mul (pow_ne_zero 2 B.next_ne) nn,spatialDegree_pow B.next_ne,
    spatialDegree_algebraMap] at eq
  omega

theorem second_layer_degree_lower (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q) :
    4*(max B.num.natDegree B.den.natDegree:ℤ)+2*spatialDegree B.next≤
      spatialDegree A.layer.next := by
  have b := alphaY_degree_lower (C A.eta) B.num B.den (natDegree_C _) B.den_ne
  have b' : 4*(max B.num.natDegree B.den.natDegree:ℤ)≤(alphaY (C A.eta) B.num B.den).natDegree := by
    exact_mod_cast b
  have eq := A.second_layer_degree_eq B
  omega

noncomputable def bound4 (D : KerD45Data) (s : KerD45Syzygy D) : ℤ :=
  let t := (D.W_F:ℤ)-5242874
  let a := ((D.gj 2).natDegree:ℤ)
  let h := ((D.gj 1).natDegree:ℤ)-2097152
  let e := max 0 (spatialDegree (planeValue s)-wY)
  max (t-a-4) (max (4*e-4) (h-a+2*e-2))

private theorem quartic_split_degree (A : NativeAlphaData s p q R T) (Tn : T≠0) :
    let V := R^4+planeMap Ndom*T^4
    V≠0 ∧ 4*spatialDegree T≤spatialDegree V ∧
      (R+planeMap A.nu*T=0 ∨ 4*spatialDegree (R+planeMap A.nu*T)≤spatialDegree V) := by
  let m := planeMap Ndom
  let u := R+planeMap A.nu*T
  let L := (X+(C A.eta)^2*X^2 : K[X])
  let γ := planeMap (C A.gamma)
  let V := R^4+m*T^4
  have gn : γ≠0 := mapped_nonzero _ (C_ne_zero.mpr A.gamma_ne)
  have Ln : planeMap L≠0 := mapped_nonzero _ (low_nonzero (C A.eta) (natDegree_C _))
  have ld : spatialDegree (γ^4*planeMap L)=1 ∨ spatialDegree (γ^4*planeMap L)=2 := by
    rw [spatialDegree_mul (pow_ne_zero _ gn) Ln,spatialDegree_pow gn]
    dsimp only [γ]
    rw [spatialDegree_algebraMap,natDegree_C,Nat.cast_zero,mul_zero,zero_add,spatialDegree_algebraMap]
    rcases low_degree (C A.eta) (natDegree_C _) with h|h
    · left; change (L.natDegree:ℤ)=1; exact_mod_cast h
    · right; change (L.natDegree:ℤ)=2; exact_mod_cast h
  have split : V=u^4+(γ^4*planeMap L)*T^4 := by
    have pre : Ndom=A.nu^4+(C A.gamma)^4*L := A.loc
    have eq : m=(planeMap A.nu)^4+γ^4*planeMap L := by
      change planeMap Ndom=_
      exact (congrArg planeMap pre).trans (by simp only [map_add,map_pow,map_mul,γ])
    unfold V u
    have four (x y : E) : (x+y)^4=x^4+y^4 := by
      simp only [show 4=2*2 by decide,pow_mul,add_pow_char _ _ 2]
    rw [four,mul_pow,eq]
    ring
  have sep := fourth_degree_separation u T (γ^4*planeMap L) Tn (mul_ne_zero (pow_ne_zero _ gn) Ln) ld
  rw [←split] at sep
  exact sep

private theorem quartic_spatial_cap (V : E) (Vn : V≠0)
    (factored : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*V) :
    spatialDegree V≤bound4 D s-2097152 := by
  let a := planeMap (D.gj 2)
  let b := planeMap (D.gj 1)
  let c := planeMap (D.gj 0)
  let v := planeValue s
  let m := planeMap Ndom
  have An : a≠0 := mapped_nonzero _ D.g2_ne_zero
  have Mn : m≠0 := mapped_nonzero _ (fun z => by have h := locator_degree; rw [z,natDegree_zero] at h; omega)
  have form : a*v^4+b*v^2+c=a*(m^3*V) := by
    have e : (D.f1.map planeMap).eval (planeValue s)=a*v^4+b*v^2+c := by
      rw [(mapped_native_contact_forms s).1]
      simp only [quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C,a,b,c,v]
    rw [e] at factored
    exact ((div_eq_iff An).1 factored).trans (mul_comm _ _)
  have non : a*(m^3*V)≠0 := mul_ne_zero An (mul_ne_zero (pow_ne_zero 3 Mn) Vn)
  have dn : a*v^4+b*v^2+c≠0 := fun zero => non (form.symm.trans zero)
  let t : ℤ := (D.W_F:ℤ)-5242874
  let ad : ℤ := (D.gj 2).natDegree
  let h : ℤ := ((D.gj 1).natDegree:ℤ)-2097152
  let e := max 0 (spatialDegree v-wY)
  have capv : spatialDegree v≤1048575+e := by
    have w := le_max_right 0 (spatialDegree v-wY)
    change spatialDegree v-1048575≤e at w
    omega
  have pa : a*v^4=0 ∨ spatialDegree (a*v^4)≤ad+4194300+4*e := by
    by_cases z : v=0
    · exact Or.inl (by rw [z,zero_pow (by decide),mul_zero])
    right
    rw [spatialDegree_mul An (pow_ne_zero _ z),spatialDegree_pow z]
    change spatialDegree (planeMap (D.gj 2))+_≤_
    rw [spatialDegree_algebraMap]
    omega
  have pb : b*v^2=0 ∨ spatialDegree (b*v^2)≤4194302+h+2*e := by
    by_cases z : v=0
    · exact Or.inl (by rw [z,zero_pow (by decide),mul_zero])
    by_cases z' : b=0
    · exact Or.inl (by rw [z',zero_mul])
    right
    rw [spatialDegree_mul z' (pow_ne_zero _ z),spatialDegree_pow z]
    change spatialDegree (planeMap (D.gj 1))+_≤_
    rw [spatialDegree_algebraMap]
    unfold h
    omega
  have pc : c=0 ∨ spatialDegree c≤4194300+t := by
    right
    change spatialDegree (planeMap (D.gj 0))≤_
    rw [spatialDegree_algebraMap]
    have cap := D.natDegree_gj_le 0
    have lo := D.hWF_lo
    change (D.gj 0).natDegree≤D.W_F+1-1048575 at cap
    change 5242875≤D.W_F+1 at lo
    unfold t
    omega
  have upper := three_term_degree pa pb pc dn
  rw [form,spatialDegree_mul An (mul_ne_zero (pow_ne_zero _ Mn) Vn),
    spatialDegree_mul (pow_ne_zero _ Mn) Vn,spatialDegree_pow Mn] at upper
  change spatialDegree (planeMap (D.gj 2))+(3*spatialDegree (planeMap Ndom)+spatialDegree V)≤_ at upper
  rw [spatialDegree_algebraMap,spatialDegree_algebraMap,locator_degree] at upper
  change ad+(3*2097152+spatialDegree V)≤_ at upper
  unfold bound4
  change spatialDegree V≤max (t-ad-4) (max (4*e-4) (h-ad+2*e-2))-2097152
  rcases le_max_iff.mp upper with ab|c
  · rcases le_max_iff.mp ab with a|b
    · have q := le_max_left (4*e-4) (h-ad+2*e-2)
      have q' := le_max_right (t-ad-4) (max (4*e-4) (h-ad+2*e-2))
      omega
    · have q := le_max_right (4*e-4) (h-ad+2*e-2)
      have q' := le_max_right (t-ad-4) (max (4*e-4) (h-ad+2*e-2))
      omega
  · have q := le_max_left (t-ad-4) (max (4*e-4) (h-ad+2*e-2))
    omega

theorem quartic_infinity (A : NativeAlphaData s p q R T) (Tn : T≠0)
    (normal : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4) :
    4*spatialDegree T≤bound4 D s-2097152 ∧
      (R+planeMap A.nu*T=0 ∨ 4*spatialDegree (R+planeMap A.nu*T)≤bound4 D s-2097152) := by
  let V := R^4+planeMap Ndom*T^4
  obtain ⟨vn,tc,uc⟩ := A.quartic_split_degree Tn
  have factored : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=(planeMap Ndom)^3*V := by
    rw [normal]
    unfold V
    ring
  have vc := quartic_spatial_cap V vn factored
  exact ⟨tc.trans vc,uc.imp_right (fun b => b.trans vc)⟩

theorem second_phi_infinity (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (Tn : T≠0) (phi : A.secondPhi B≠0)
    (normal : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4) :
    2097152-bound4 D s-4*(max B.num.natDegree B.den.natDegree:ℤ)≤
      -4*spatialDegree (A.secondPhi B) := by
  let u := R+planeMap A.nu*T
  let d := planeMap B.den
  let n := planeMap B.num
  let g := planeMap (C A.gamma)
  let dz : ℤ := max B.num.natDegree B.den.natDegree
  have pair := A.quartic_infinity Tn normal
  have eq : A.secondPhi B=d*u+g*n*T := by
    unfold secondPhi secondG alphaG
    rw [map_add,map_mul,map_mul]
    unfold d u g n
    ring
  have first (hn : d*u≠0) : 4*spatialDegree (d*u)≤bound4 D s-2097152+4*dz := by
    have un := right_ne_zero_of_mul hn
    rw [spatialDegree_mul (left_ne_zero_of_mul hn) un]
    change 4*(spatialDegree (planeMap B.den)+spatialDegree u)≤_
    rw [spatialDegree_algebraMap]
    have b := pair.2.resolve_left un
    change 4*spatialDegree u≤bound4 D s-2097152 at b
    have m : (B.den.natDegree:ℤ)≤dz := le_max_right _ _
    omega
  have second (hn : g*n*T≠0) : 4*spatialDegree (g*n*T)≤bound4 D s-2097152+4*dz := by
    have gn' := left_ne_zero_of_mul hn
    rw [spatialDegree_mul gn' Tn,spatialDegree_mul (left_ne_zero_of_mul gn') (right_ne_zero_of_mul gn')]
    change 4*(spatialDegree (planeMap (C A.gamma))+spatialDegree (planeMap B.num)+spatialDegree T)≤_
    rw [spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C]
    have m : (B.num.natDegree:ℤ)≤dz := le_max_left _ _
    have b := pair.1
    omega
  have nn : d*u+g*n*T≠0 := eq ▸ phi
  have b : 4*spatialDegree (d*u+g*n*T)≤bound4 D s-2097152+4*dz := by
    by_cases l : d*u=0
    · rw [l,zero_add]
      exact second (fun r => nn (by rw [l,r,zero_add]))
    by_cases r : g*n*T=0
    · rw [r,add_zero]
      exact first l
    rcases le_max_iff.mp (spatialDegree_add_le nn) with z|z
    · have t := first l
      omega
    · have t := second r
      omega
  rw [←eq] at b
  omega

end NativeAlphaData

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
