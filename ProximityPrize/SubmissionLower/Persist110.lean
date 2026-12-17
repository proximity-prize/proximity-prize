import ProximityPrize.SubmissionLower.Local110
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
set_option maxSynthPendingDepth 24
namespace Oct86.Physical110
noncomputable section
open Finset Polynomial
open K1 (I)
open K1_14 (L FX Jet Seeds Shape)
open K1_14_1
open Research6966
open Research6966.PhysicalPrimitiveCoeffs (phys)
open scoped Polynomial
local notation (priority := high) "X" => Polynomial.X
open Research6966.SourceW110 (encode order_iff)

theorem constant_dvd (k : ℕ) {A : S} (ha : (X : S)^k ∣ A) :
    (Polynomial.X : Plane[X])^k ∣ encode 2 0 (jetConstant A) := by
  apply (order_iff 2 0 k _).mp
  intro j b a hj
  change (((C (C A) : Source).coeff j).coeff b).coeff a = 0
  by_cases h : j=0
  · subst j
    rw [coeff_C_zero]
    by_cases g : b=0
    · subst b
      rw [coeff_C_zero]
      exact Polynomial.X_pow_dvd_iff.mp ha a (by omega)
    simp [coeff_C, g]
  simp [coeff_C,h]

theorem keep_back (s : Shape) (word : I → L) (P : Source)
    (div : ∀ i, (X : Plane[X])^s.m ∣ encode (k:=SeedPoly) 2 0 (atPhysical (nodeL i) (word i) P)) :
    P ∈ physical word s := by
  intro i a b j e hw
  have v := (order_iff 2 0 s.m (atPhysical (nodeL i) (word i) P)).mpr (div i)
  unfold coeffAt
  rw [v j b a (by omega)]
  rw [MvPolynomial.coeff_zero]
  rfl

theorem keep_physical {P Q : Source} (s : Shape) (word : I → L)
    (bd : ∀ j i : ℕ, P.natDegree < i+j → (P.coeff j).coeff i = 0)
    (mem : P*Q ∈ physical word s)
    (u : Fin 2 → L) (extra : S) :
    jetConstant ((phys (((P.coeff P.natDegree).coeff 0).map (MvPolynomial.eval u)))^2 * extra) * Q
      ∈ physical word s := by
  refine keep_back s word _ ?_
  intro i
  let x := nodeL i
  let r := word i
  let E := (encode (k:=SeedPoly) 2 0).comp (atPhysical x r).toRingHom
  have div : (X : Plane[X])^s.m ∣ E (P*Q) := by
    refine (order_iff 2 0 s.m (atPhysical x r (P*Q))).mp ?_
    intro y z w hl
    apply MvPolynomial.ext
    intro f
    rw [MvPolynomial.coeff_zero]
    exact mem i w z y f (by omega)
  rw [map_mul] at div
  obtain ⟨k,l,kl,d1,d2⟩ := pow_split Polynomial.prime_X div
  have van := (order_iff 2 0 k (atPhysical x r P)).mpr d1
  have dv := order_top bd u x r k (by intro j b a h;exact van j b a (by omega))
  let p := ((P.coeff P.natDegree).coeff 0).map (MvPolynomial.eval u)
  have pdv : (X : S)^k ∣ shift x ((phys p)^2 * extra) := by
    rw [map_mul,map_pow]
    apply dvd_mul_of_dvd_left
    apply dvd_trans (pow_dvd_pow _ (show k≤((k+1)/2)*2 by omega))
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd dv _
  have cdv : (X : Plane[X])^k ∣ encode (k:=SeedPoly) 2 0 (atPhysical x r (jetConstant ((phys p)^2 * extra))) := by
    rw [physicalScalar]
    exact constant_dvd _ pdv
  have final : (X : Plane[X])^s.m ∣ E (jetConstant ((phys p)^2 * extra) * Q) := by
    rw [map_mul,←kl,pow_add]
    exact mul_dvd_mul cdv d2
  exact final

end
end Oct86.Physical110

