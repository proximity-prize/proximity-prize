import ProximityPrize.SubmissionBinaryLower.FourthAb47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthShiftPrimalPark47
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxEven51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxWr51
set_option autoImplicit false
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D:KerD45Data}

attribute [local irreducible] Ndom
namespace Twin.Cool.Link.Root
noncomputable section

section
variable {S:KerD45Syzygy D} {f:Twin S} {k:Cool f}

end
section
open ProximityPrize.SubmissionBinaryLower.Darboux51 (Raw proportional Wform)
variable {S:KerD45Syzygy D} {f:Twin S} {k:Cool f} {v:Link k}

private theorem content51 (f:Twin S) {C0:K[X]}
    (ca:C0∣D.gj 2) (cb:C0∣D.gj 1) (cc:C0∣D.gj 0):
    C0^3 ∣ loc (highPlaneSites S)^4*f.E:=by
  rw [←f.oe,OpSite]
  obtain ⟨A,a⟩:=ca
  obtain ⟨J,j⟩:=dvd_mul_of_dvd_right
    (dvd_add (dvd_mul_of_dvd_left cb (S.R^2))
       (dvd_mul_of_dvd_left cc ((S.p.comp (X^2))^2))) Ndom
  rw [a,j,B6407ZeroMiddle.op_common_factor]
  exact dvd_mul_right _ _

private theorem localContent51 {F:Type*} [Field F] (i:K →+* F) (x:F)
    (f:Twin S) {C0:K[X]}
    (ca:C0∣D.gj 2) (cb:C0∣D.gj 1) (cc:C0∣D.gj 0):
    3*v4 i x C0≤4*(if x∈marked47 i D then 1 else 0)+v4 i x f.E:=by
  have cn:=ne_zero_of_dvd_ne_zero D.g2_ne_zero ca
  have av:=vdvd i x D.g2_ne_zero ca
  have n:=loc_nonzero (highPlaneSites S)
  have ex:=vdvd i x (mul_ne_zero (pow_ne_zero 4 n) f.en) (content51 f ca cb cc)
  rw [vpow i x cn,vmul i x (pow_ne_zero _ n) f.en,vpow i x n] at ex
  have vs:=vsplit i x S
  have vl:=vnn i x (loc (low D))
  have vo:=vnn i x (loc (off S))
  have ve:=vnn i x f.E
  have no:=vnode i x
  by_cases sm:3*v4 i x C0≤ v4 i x f.E
  · split <;> omega
  rw [ite_eq_left (marked_site i x (by omega) (by omega) (by omega))]
  omega

theorem contentHeight51 (f:Twin S) {C0:K[X]}
    (ca:C0∣D.gj 2) (cb:C0∣D.gj 1) (cc:C0∣D.gj 0):
    3*C0.natDegree≤4*(tags47 D).card+f.E.natDegree:=by
  let i:=algebraMap K (AlgebraicClosure K)
  let G:=(C0.map i).roots.toFinset
  have e:=Finset.sum_le_sum (s:=G) (fun x _=> localContent51 i x f ca cb cc)
  rw [←Finset.mul_sum,vFull i C0 G (by exact Finset.Subset.refl _),Finset.sum_add_distrib,
      ←Finset.mul_sum] at e
  have hi:(∑ x∈G,if x∈marked47 i D then 1 else 0:ℤ)≤(tags47 D).card:=by
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    exact Int.ofNat_le.mpr ((Finset.card_le_card (show G.filter (fun x=> x∈marked47 i D) ⊆ marked47 i D from
      fun _ h=> (Finset.mem_filter.mp h).2)).trans Finset.card_image_le)
  have:=vSum i f.E G
  omega

end
end
end Twin.Cool.Link.Root
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
