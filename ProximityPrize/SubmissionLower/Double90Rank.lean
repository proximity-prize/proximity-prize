import ProximityPrize.SubmissionLower.Double90Target
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
namespace Koala6978.Jet4.Row4Bank24000.Double90
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 300000
noncomputable section
open K1_13 K1_13_2 K1_13_2_2 MvPolynomial
open Contact83AnchorPivot82180 (poly src3 src6 spec3 spec6 mon)

def cross (F:Flag) (r s:ℕ) : LinearMap.ker (output F r s) →ₗ[Geom] JetPoly where
  toFun x := x.val.val.2.1.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem eq_cross {F:Flag} {r s:ℕ} (x:LinearMap.ker (output F r s)) :
    P^r*x.val.val.1.val=Q^s*x.val.val.2.1.val:=by
  apply sub_eq_zero.mp
  exact congrArg (fun z:LinearMap.ker (flagContact F)=>z.val.val)
    (LinearMap.mem_ker.mp x.property)

theorem cross_injective (F:Flag) (r s:ℕ) : Function.Injective (cross F r s):=by
  intro x y he
  change x.val.val.2.1.val=y.val.val.2.1.val at he
  have ha:=eq_cross x
  rw [he,←eq_cross y] at ha
  have hz:=mul_left_cancel₀ (pow_ne_zero _ pn) ha
  have h1:=secondCut x.val
  have h2:=secondCut y.val
  rw [he] at h1
  have hd:coordinateChange (P^r)*(x.val.val.2.2.val-y.val.val.2.2.val)∈
      restrictWeightedOrder contactWeight (rem F 0 s).order.toNat:=by
    convert sub_mem h2 h1 using 1
    ring
  have ht:=sub_mem x.val.val.2.2.property y.val.val.2.2.property
  have h0:=noTrunc F ht ((weightedTruncation_eq_zero_iff _ _ _).mpr hd)
  exact Subtype.ext (Subtype.ext (Prod.ext (Subtype.ext hz)
    (Prod.ext (Subtype.ext he) (Subtype.ext (sub_eq_zero.mp h0)))))

theorem cross_rank (F:Flag) (r s:ℕ):
    Module.finrank Geom (LinearMap.ker (output F r s)) ≤
      Module.finrank Geom (oldSpace (rem F r s)):=by
  let L:oldSpace (rem F r s) →ₗ[Geom] JetPoly :=
    (LinearMap.mulLeft Geom (P^r)).comp (oldSpace (rem F r s)).subtype
  have inc : LinearMap.range (cross F r s) ≤ LinearMap.range L:=by
    rintro z ⟨x,rfl⟩
    have dv : P^r ∣ Q^s*x.val.val.2.1.val:=⟨_,(eq_cross x).symm⟩
    obtain ⟨w,hw⟩:=pq.pow.dvd_of_dvd_mul_left dv
    have hm:=x.val.val.2.1.property
    rw [hw] at hm
    exact ⟨⟨w,pQuot F hm⟩,hw.symm⟩
  rw [← LinearMap.finrank_range_of_inj (cross_injective F r s)]
  exact (Submodule.finrank_mono inc).trans (LinearMap.finrank_range_le _)

def K (F:Flag):ℤ:=oldCount F-targetCount F

theorem paired (F:Flag) (r s:ℕ):
    (Module.finrank Geom (LinearMap.range (flagContact F)):ℤ) ≤
      oldCount F - (K (rem F r 0)+K (rem F 0 s)-K (rem F r s)):=by
  have h₁:=
    (mapPair F r s).finrank_range_add_finrank_ker
  have h₂:=(LinearMap.range (mapPair F r s)).finrank_le
  have h₃:=LinearMap.finrank_range_add_finrank_ker (K:=Geom) (V:=LinearMap.ker (mapPair F r s)) (V₂:=LinearMap.ker (flagContact F)) (output F r s)
  have h₄:=(LinearMap.range (output F r s)).finrank_le
  have h₅:=cross_rank F r s
  have h₆:=(flagContact F).finrank_range_add_finrank_ker
  have h₇ : Module.finrank Geom (LinearMap.ker (mapPair F r s)) ≤
      Module.finrank Geom (LinearMap.ker (flagContact F)) + Module.finrank Geom (oldSpace (rem F r s)) :=
    h₃.symm.le.trans (Nat.add_le_add h₄ h₅)
  clear h₃ h₄ h₅
  simp only [Inputs,Targets,Module.finrank_prod,finrank_oldSpace,finrank_targetSpace] at h₁ h₂ h₇ h₆
  have old := K1_13_2_2_3.proof K1_13_2_2_2.proof
  have t := K1_13_2_2_4.proof K1_13_2_2_2.proof
  unfold K
  rw [← old,← old,← old,← old,←t,←t,←t]
  omega

theorem paired_bound (k:ℕ) (i:BlockIndex24000) (r s:ℕ):
    (Module.finrank Geom (LinearMap.range (originBlock24000 k i)):ℤ) ≤
    let F:=initialFlag24000 k i
    oldCount F - (K (rem F r 0)+K (rem F 0 s)-K (rem F r s)):=by
  exact (Int.ofNat_le.mpr ((origin_block_rank24000 k i).trans
    (Submodule.finrank_mono (taper_active_range_le24000 k i)))).trans (paired _ r s)
end
end Koala6978.Jet4.Row4Bank24000.Double90

