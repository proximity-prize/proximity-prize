import ProximityPrize.SubmissionLower.Coprime90

/-! Reduction along the head keeps the seed resultant nonzero when the
coefficient minors have total degree below the degree of the head. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala6990
open Polynomial Module
open scoped Polynomial

section Fields
variable {R E:Type} [CommRing R] [IsDomain R] [Field E]

theorem minorTest (F G:R[X]) (φ:R →+* E)
    (fp:Prime F) (hn:¬F∣G) (hf:0<F.natDegree) (bound:G.natDegree≤F.natDegree)
    (fl:φ F.leadingCoeff ≠ 0) (gl:φ G.leadingCoeff ≠ 0)
    (fir:Irreducible (F.map φ))
    (cross:∀ i,φ (G.coeff i*F.leadingCoeff - F.coeff i*G.leadingCoeff)=0 →
      G.coeff i*F.leadingCoeff - F.coeff i*G.leadingCoeff = 0):
    φ (F.resultant G F.natDegree G.natDegree) ≠ 0 := by
  have fd : (F.map φ).natDegree=F.natDegree :=
    natDegree_map_of_leadingCoeff_ne_zero φ fl
  have gd : (G.map φ).natDegree=G.natDegree :=
    natDegree_map_of_leadingCoeff_ne_zero φ gl
  rw [← resultant_map_map,← fd,← gd]
  apply resultant_ne_zero
  apply fir.coprime_iff_not_dvd.mpr
  rintro ⟨U,hu⟩
  have gn : G.map φ ≠ 0 := by
    intro he
    apply gl
    rw [←coeff_natDegree,←coeff_map,he,coeff_zero]
  have un:U≠0:=right_ne_zero_of_mul (hu ▸ gn : F.map φ * U ≠ 0)
  have uz:U.natDegree=0:=by
    rw [hu,natDegree_mul fir.ne_zero un] at gd
    omega
  rw [eq_C_of_natDegree_eq_zero uz] at hu
  have coeff (k:ℕ) : φ (G.coeff k) = φ (F.coeff k) * U.coeff 0 := by
    rw [←coeff_map,hu,coeff_mul_C,coeff_map]
  have deg : G.natDegree = F.natDegree := by
    rw [hu,natDegree_mul fir.ne_zero] at gd
    · rw [natDegree_C] at gd;omega
    · rwa [←eq_C_of_natDegree_eq_zero uz]
  have line : φ G.leadingCoeff = φ F.leadingCoeff * U.coeff 0 := by
    rw [←coeff_natDegree,deg,coeff,coeff_natDegree]
  have h : G * C F.leadingCoeff = F * C G.leadingCoeff := by
    ext i
    rw [coeff_mul_C,coeff_mul_C]
    apply sub_eq_zero.mp
    apply cross
    rw [map_sub,map_mul,map_mul,coeff,line]
    ring
  have hd := (fp.dvd_or_dvd (show F ∣ G * C F.leadingCoeff from ⟨_,h⟩)).resolve_left hn
  have bad:=natDegree_le_of_dvd hd (show C F.leadingCoeff ≠ 0 by simp [fp.ne_zero])
  rw [natDegree_C] at bad
  omega

end Fields
end Koala6990
end
