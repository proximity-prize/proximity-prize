import ProximityPrize.SubmissionLower.Order2OctInsert87
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false

namespace Koala6971.Order2

noncomputable section

open K1 (I K)
open K1_14 (L FX triangle)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct crtPolynomial rawBlock otherBlock
  seedWeight)
open K1_14_1_7 (Seed SeedFrac Exponent residue SimplePoles Parameter GenericField
  specialPoint genericPoint liftAt RegularDeformation SeedWindow seedWindow_read
  specialization_rank_le)
open P0_10_1_1 (regular_deformation)
open K1_13_4_2_3 (canonical canonicalJet)
open K1_13_4_2_3_1 (canonical_C canonical_X canonical_support probe grade_probe_iff)
open scoped Polynomial BigOperators

open Oct86 Koala6974.Order2Peel
open ProximityPrize.SubmissionLower.PeelRankLB

theorem evaluated2_sum_ge_clip87 {h : ℕ} (hpos : 0 < h) (hchar : h < K1.p) (hhi : h ≤ 131069)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L) {m B J U W x : ℕ}
    (hx : x ≤ U) (hw : rawWidthCond2 h B J W) :
    area3 U x x * rawSlotVolume2 h B J W ≤
      Fintype.card I * (area3 U x x * peelLB 2 m B J) +
      2 * h * (area3 U x x * extra91 B J + (x + 1) * moment89 B J) +
      ∑ k ∈ Finset.range (W + 1), Module.finrank FX (evaluated2 Crt word m B J U k) := by
  let A := contacted2 h word m B J 0 W
  let V := (insertSeeds (h:=h) (m:=m) (B:=B) (J:=J) (U:=U) (W:=W) (x:=x) (word:=word)).range
  haveI : Module.Finite L A := contacted2_finite h word m B J 0 W
  have hdim : Module.finrank L V = area3 U x x * Module.finrank L A := by
    unfold V
    rw [LinearMap.finrank_range_of_inj (insertSeeds_inj h m B J U W x word)]
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,idx_card,nsmul_eq_mul]
    rfl
  have hav : V ≤ contacted2 h word m B J U W := by
    rintro _ ⟨Q,rfl⟩
    exact (insertSeeds_mem U x Q).1
  have hv : ∀ P∈V, Clipped2 x P := by
    rintro _ ⟨Q,rfl⟩
    exact (insertSeeds_mem U x Q).2
  haveI : Module.Finite L (contacted2 h word m B J U W) := contacted2_finite h word m B J U W
  haveI : IsNoetherian L (contacted2 h word m B J U W) := isNoetherian_of_isNoetherianRing_of_finite L _
  haveI : Module.Finite L V :=
    Module.Finite.of_injective (Submodule.inclusion hav) (Submodule.inclusion_injective hav)
  have hpole := pole_clip87 hpos hchar Crt word m B J U W x hx V hav hv
  rw [hdim] at hpole
  have hamb := finrank_ambient2 (U:=0) (by omega) hw
  have hphys := physical_codim_le2_peel (h:=h) (m:=m) (B:=B) (J:=J) (U:=0) (W:=W) word
  rw [←hamb] at hphys
  simp only [rawVolume2,poleCredit2,show triangle 0=1 from rfl,one_mul] at hphys
  have t := Nat.mul_le_mul_left (area3 U x x) hphys
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm _ (Fintype.card I),Nat.mul_comm _ (2*h*poleRows2 B J)] at t
  have htel := telescope2 hhi Crt word m B J U W
  unfold A at hpole
  omega

end
end Koala6971.Order2

