-- Ported from Harry0597 (65f503b22)
import ProximityPrize.SubmissionLower.ContactSites
import ProximityPrize.SubmissionLower.ContactRational
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1450000
set_option maxRecDepth 15000
noncomputable section
namespace Koala29.Contact
open Polynomial Finset
open scoped Classical Polynomial
variable {K I J R : Type} [Field K] [Fintype I] [Fintype J] [Fintype R]
variable {F : Global K} {h H q : ℕ} {s : I → ℕ} {z : Sites K I J R h}

theorem Chart.ordinary_center (β r : K) :
    (Chart.ordinary β r).center = Rational.ordinaryCenter β r := by
  simp [Chart.ordinary,Chart.center,Chart.bind,Chart.lift,Rational.ordinaryCenter,taylor_X]

theorem Sites.atOrder.rows (ho : z.atOrder F H s)
    (hz : MvPolynomial.degreeOf 2 F=1) (i : I) (v : Polar.R (Rational.Param K)) :
    Polar.t _ ^ (s i) ∣ Polar.sample 1
      (Rational.shift (z.x i) (z.r i) (Rational.bi K (layer 0 F)))
      (Rational.shift (z.x i) (z.r i) (Rational.bi K (layer 1 F))) v := by
  have hd := (ho i).1
  rw [Chart.ordinary_center] at hd
  simpa only [Polar.sample,Polar.t,Polar.dilate,Nat.sub_self,pow_zero,one_mul,pow_one,
    Rational.dilate_apply] using Rational.local_divides hz hd v

theorem Sites.atOrder.upper [Infinite K] (ho : z.atOrder F (q+1) s)
    (hz : MvPolynomial.degreeOf 2 F=1) (hF : Prime F)
    (hq : F.support.sup jet=q) (i : I) : s i ≤ q+1 := by
  have hjet : ∀ j ∈ F.support, j 1+j 2 ≤ q :=
    fun _ hj => (le_sup (f:=jet) hj).trans hq.le
  have hpos : 0 < q := by
    have h : MvPolynomial.degreeOf 2 F ≤ q := MvPolynomial.degreeOf_le_iff.mpr <|
      fun j hj => (Nat.le_add_left _ _).trans (hjet j hj)
    omega
  have hwhole : Within (q+1) 1 (MvPolynomial.degreeOf 3 F) (MvPolynomial.degreeOf 4 F) F := by
    intro j hj
    have hz' := (MvPolynomial.monomial_le_degreeOf 2 hj).trans hz.le
    have := hjet j hj
    exact ⟨by omega,hz',MvPolynomial.monomial_le_degreeOf 3 hj,
      MvPolynomial.monomial_le_degreeOf 4 hj⟩
  have d : Window F q (q+1) 1 (q+1) 0 (MvPolynomial.degreeOf 3 F) (MvPolynomial.degreeOf 4 F)
      (MvPolynomial.degreeOf 3 F) (MvPolynomial.degreeOf 4 F) :=
    ⟨horizontal hF hz,hpos,by simp,le_rfl,le_rfl,hwhole,hjet⟩
  have e := z.data d i
  simpa only [one_mul] using e.ready.order e.prim (ho i).1

end Koala29.Contact
end
