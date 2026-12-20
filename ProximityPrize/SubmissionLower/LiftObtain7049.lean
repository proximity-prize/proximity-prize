import ProximityPrize.SubmissionLower.LiftTotal7049
import ProximityPrize.SubmissionLower.LiftSlice7049
import ProximityPrize.SubmissionLower.ProjectionRule7039

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

namespace Koala7049.Lift

open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000 jetPoint)
open Koala7000.Bezout3Cap (DimLE4 pointKer4)
open Koala7014.Bezout4Cap
open Koala7044.Five
open Koala7044.Seed
open scoped Classical BigOperators ENat

noncomputable section

local instance ringLiftObtain7049 : CommRing Poly5 := inferInstance

open K1 (K)
open Koala7014.CascadePair (mixedDeg4_surf_indep sum_surfs_mixedDeg4_le_I4 minimalPrime_pair_dim2
  minimalPrime_surfCut_dim1)
open Koala7014.CascadePair.Surface (md md_add md_scale md_mono md_strip swap nn)
open Koala7000.StaticDiff (vertical_prime_count one_le_mixedDeg4_J0J0_of_vertical_surf
  algY_equation one_le_curveDeg4_J0_of_vertical one_le_curveDeg4_U_of_domZ)
variable {S : Ideal Poly4} {A B C : Class4} {D : ℕ}

variable {p q : Poly4} {x y : Class4} {T R : Finset (Ideal Poly4)}

variable {h : Class4} {m : ℕ} {e e' : Entry}

variable {u del} {M : P1.ModelAt 35289 u del} {Γ : Finset K} {F : P1.FamilyAt 178963 M Γ}
  {Δ A₀ : Finset K} {z : ℤ}

open Koala7039.Projection (Device seen sample proved collectDevice)
open Koala7000.FloorBeforeFrob (specFrob hasseZ5 hasseZ4 coeff_hasseZ5 hasseZ4_zero specFrob_hasCap4)
open Koala7014.CascadePair (pairL0)
variable {s : Device}

def setup (x : Class4) (s : Device) : Entry :=
  let k : Cap4 := (s.r.D,s.r.t,s.r.u,s.r.w)
  ⟨(k,s.A),s.r.A,pairL0 x.1 x.1 k⟩

def opposite (x : Class4) : Class4 := (x.1,p7000*x.2)
def width (x : Class4) := x.1.1+x.2
def volume (s : Device) := s.r.D+s.A+s.r.A

def Climbs (s : Device) : Prop :=
  s.r.u ≤ s.m ∧ s.r.u ≤ s.r.g ∧ s.r.w ≤ s.m+s.r.g

lemma test_eq (x : Class4) (s : Device) :
    (setup x s).test = ((s.r.D,s.r.t,s.r.u,s.r.w),s.A+s.r.A*p7000) := by
  simp only [setup,Entry.test,mul_comm p7000]

lemma starting (hp : Irreducible p) (hc : HasCap4 p x)
    (he : 0 < p.degreeOf 2) (hz : 0 < p.degreeOf 3)
    (hch : Chamber4 x.1) (hn : width x * width x < p7000) : PairBound p (imageP p) x (opposite x) := by
  refine ⟨hp,proper_image hp hc he hz hn,hch,hch,hc,?_⟩
  rw [opposite,mul_comm p7000]
  exact image_cap hc

lemma last_device (b : PairBound p (imageP p) x (opposite x)) (sup : seen s (sample M F))
    (hsmall : width x * width x * volume s < p7000) (hlt : volume s < p7000)
    (hup : Climbs s) : Finishes M F Γ p (imageP p) (setup x s) := by
  intro S hm ha
  obtain ⟨H,hn,hd,hc,hv⟩ := sup.witness
  have hf : Size H ((s.r.D,s.r.t,s.r.u,s.r.w),s.A) s.r.A := ⟨hd,hc⟩
  obtain ⟨i,hi,j,hj,hs⟩ := ha.escape hm.isPrime (minimalPrime_pair_dim2 b.irr b.nd hm) b.hp
    hf hn hsmall hlt hup.1 hup.2.1 hup.2.2
  have hc' := box_slice hf i j
  refine ⟨_,?_,?_,hs⟩
  · rw [test_eq]
    exact specFrob_hasCap4 hc'.deg hc'.cap
  · exact fun γ hγ => RingHom.mem_ker.mpr (hv _ ⟨γ,hγ,rfl⟩ i hi j hj)

lemma early_device (b : PairBound p (imageP p) x (opposite x)) (sup : seen s (sample M F))
    (he : 0 < p.degreeOf 2) (hl : s.A < (s.m+1) * p.degreeOf 3)
    (hsmall : width x * volume s < p7000) (hch : Chamber4 (setup x s).c.1)
    (h3 : width x * width x * width x < p7000) (hN : width x * width x * volume s < p7000)
    (hg : s.r.g < p7000) :
    ∃ g, PairBound p g x (setup x s).test ∧
      Detect M F Γ p (imageP p) (setup x s) g (s.r.g+1) := by
  obtain ⟨H,hn,hd,hc,hv⟩ := sup.witness
  have hf : Size H ((s.r.D,s.r.t,s.r.u,s.r.w),s.A) s.r.A := ⟨hd,hc⟩
  have hz : 0 < p.degreeOf 3 := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at hl
    omega
  have hdeg : p.degreeOf 3 < p7000 := by
    have h : p.degreeOf 3 ≤ width x := (cap_z b.hp).trans (Nat.le_add_left _ _)
    have hx := hz.trans_le h
    exact lt_of_le_of_lt (h.trans ((Nat.le_mul_of_pos_right _ hx).trans
      (Nat.le_mul_of_pos_right _ hx))) h3
  obtain ⟨i,hi,hi'⟩ := free_section b.irr he hz hdeg b.hp hf hn hsmall hl
  have hiH := z_slice hf i
  refine ⟨specFrob (hasseZ5 i H),⟨b.irr,hi',b.hx,hch,b.hp,?_⟩,?_⟩
  · rw [test_eq]
    exact specFrob_hasCap4 hiH.deg hiH.cap
  · intro S hm ha hlow
    have h : ∃ j ≤ s.r.g, specFrob (Polynomial.hasseDeriv j (hasseZ5 i H)) ∉ S := by
      by_contra! hall
      apply hlow
      have h0 := hall 0 (Nat.zero_le _)
      rw [Polynomial.hasseDeriv_zero] at h0
      refine ⟨h0,fun hs => ?_⟩
      exact ha.multiplicity hs (shape_dim hs (minimalPrime_pair_dim2 b.irr b.nd hm))
        (hm.le (Ideal.subset_span (by simp))) (hm.le (Ideal.subset_span (by simp))) b.hp hiH h3 hN hg hall
    obtain ⟨j,hj,hs⟩ := h
    refine ⟨_,?_,?_,hs⟩
    · rw [test_eq]
      have hc' := box_slice hf i j
      exact specFrob_hasCap4 hc'.deg hc'.cap
    · intro γ hγ
      exact RingHom.mem_ker.mpr (hv _ ⟨γ,hγ,rfl⟩ i hi j hj)


end
end Koala7049.Lift
