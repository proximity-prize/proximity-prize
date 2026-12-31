import ProximityPrize.SubmissionLower.QuadFineNorm
import ProximityPrize.SubmissionLower.QuadStableFactors

set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2100000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular
namespace Fine
open FormalFlow Polynomial Vertical

variable {k K : Type} [Field k] [Field K]
local notation "Frm" => MvPolynomial (Fin 4) (Polynomial k)
variable {H : MvPolynomial (Fin 4) (Polynomial k)} {P Q : Form k}

open MvPolynomial (eval₂Hom pderiv degreeOf weightedTotalDegree)


theorem quartic_two (a b r s W : K[X])
    (ha : a.natDegree ≤ 6) (hb : b.natDegree ≤ 8) (hr : r.natDegree ≤ 2) (hs : s.natDegree ≤ 4)
    (he : (W^2+r*W+s)^2+4*(a*W+b)=0) : W.natDegree ≤ 2 := by
  by_contra! h
  have h₁ : (r*W).natDegree < (W^2).natDegree := by
    apply lt_of_le_of_lt (natDegree_mul_le ..)
    rw [natDegree_pow];omega
  have h₂ : s.natDegree < (W^2+r*W).natDegree := by
    rw [natDegree_add_eq_left_of_natDegree_lt h₁,natDegree_pow];omega
  have h₃ : (4*(a*W+b)).natDegree < (W^2+r*W+s).natDegree*2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt h₂,natDegree_add_eq_left_of_natDegree_lt h₁,natDegree_pow]
    rw [← map_ofNat C 4]
    apply lt_of_le_of_lt (natDegree_C_mul_le ..)
    apply lt_of_le_of_lt (natDegree_add_le ..)
    have := natDegree_mul_le (p:=a) (q:=W)
    omega
  rw [← neg_eq_iff_add_eq_zero.mpr he,natDegree_neg,natDegree_pow] at h₃
  omega

structure Roots (c : Coef K[X]) where
  w : K[X]
  D : K[X]
  g : K[X]
  ww : w.natDegree ≤ 2
  dw : D.natDegree ≤ 2
  gw : g.natDegree ≤ 4
  ne : g ≠ 0
  exactEq : (X^2+C ((normal c).u 1)*X+C ((normal c).w 1))^2+
     4*(C ((normal c).a 1)*X+C ((normal c).b 1)) =
      (X-C w)^2*((X-C D)^2-4*C g)

theorem roots_of_repeated [CharP K 2130706433] (a b r s : K[X])
    (ha : a.natDegree ≤ 6) (hb : b.natDegree ≤ 8) (hr : r.natDegree ≤ 2) (hs : s.natDegree ≤ 4)
    (hab : a ≠ 0 ∨ b ≠ 0) (w : K[X])
    (he : (w^2+r*w+s)^2+4*(a*w+b)=0)
    (hd : 2*(w^2+r*w+s)*(2*w+r)+4*a=0) :
    ∃ D g : K[X], w.natDegree ≤ 2 ∧ D.natDegree ≤ 2 ∧ g.natDegree ≤ 4 ∧ g ≠ 0 ∧
      (X^2+C r*X+C s)^2+4*(C a*X+C b)=(X-C w)^2*((X-C D)^2-4*C g) := by
  have h2 : (2:K) ≠ 0 := by
    simpa using (mt (CharP.cast_eq_zero_iff K 2130706433 2).mp (by decide))
  have h4 : (4:K[X]) ≠ 0 := by
    have : (4:K) ≠ 0 := by
      simpa using (mt (CharP.cast_eq_zero_iff K 2130706433 4).mp (by decide))
    simpa only [map_ofNat] using C_ne_zero.mpr this
  let g := C ((2:K)⁻¹) * (-(w^2+r*w+s))
  have hg : 2*g = -(w^2+r*w+s) := by
    have : (2:K[X])*C ((2:K)⁻¹) = 1 := by rw [←map_ofNat C 2,←map_mul,mul_inv_cancel₀ h2,map_one]
    unfold g;rw [←mul_assoc,this,one_mul]
  obtain ⟨ha',hb'⟩ := quartic_gp w r s a b g h4 hg he hd
  have hw := quartic_two a b r s w ha hb hr hs he
  refine ⟨-r-w,g,hw,(natDegree_sub_le ..).trans (max_le (by rwa [natDegree_neg]) hw),?_,?_,
    quartic_split w r s a b g hg ha' hb'⟩
  · apply (natDegree_C_mul_le ..).trans
    rw [natDegree_neg]
    refine (natDegree_add_le ..).trans (max_le ((natDegree_add_le ..).trans (max_le ?_
      ((natDegree_mul_le ..).trans (Nat.add_le_add hr hw)))) hs)
    rw [natDegree_pow]; omega
  · intro h
    rw [h,zero_mul] at ha'
    rw [ha',h] at hb'
    simp at hb'
    exact hab.elim (fun h' => h' ha') (fun h' => h' hb')

local notation "L" => RatFunc K
local notation "M" => RatFunc (RatFunc K)
local notation "ι₀" => (algebraMap K[X] L)

def Varied (c : Coef K[X]) : Prop :=
  ∃ N J : M, ¬ IsAlgebraic L N ∧ N.num.natDegree ≤ 359 ∧ N.denom.natDegree ≤ 359 ∧
    ((normal c).map (Vertical.extend K)).eqn 1 N J

theorem obtain_roots [CharP K 2130706433] {c : Coef K[X]} (hc : Low c)
    (hab : c.A ≠ 0 ∨ c.B ≠ 0) (hE : c.E ≠ 0) (hv : Varied c) : Nonempty (Roots c) := by
  obtain ⟨ha,hb,hr,hs⟩ := width hc
  have hh := nondegenerate c hab hE
  have hn : ι₀ ((normal c).a 1) ≠ 0 ∨ ι₀ ((normal c).b 1) ≠ 0 :=
    hh.imp RatFunc.algebraMap_ne_zero RatFunc.algebraMap_ne_zero
  letI : CharP L 2130706433 := charP_of_injective_ringHom (algebraMap K L).injective _
  obtain ⟨N,J,htr,hf,hg,h⟩ := hv
  obtain ⟨w,hw,hd⟩ := quartic_ratroot _ _ (ι₀ ((normal c).u 1)) (ι₀ ((normal c).w 1)) hn N
     (((normal c).map (Vertical.extend K)).spectral 1 N J) htr (by omega) (by omega) (by
       have h₁ := (normal c).discr_map (Vertical.extend K) (x:=1) N J (by rwa [map_one])
       simpa only [map_add,map_mul,map_pow,map_ofNat,map_one,one_pow,mul_one,aeval_X,aeval_C,
          Vertical.extend,RingHom.comp_apply] using h₁)
  obtain ⟨W,hW,hD⟩ := quartic_integral _ _ _ _ w hw hd
  obtain ⟨D,g,hww,hdw,hgw,hng,hg⟩ := roots_of_repeated _ _ _ _ ha hb hr hs hh W hW hD
  exact ⟨W,D,g,hww,hdw,hgw,hng,hg⟩

end Fine

end Aster71.Plane.QuadTaylor.Singular
end
