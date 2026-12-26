/- Private 64.70 positive soundness proof. Apache-2.0, Proximity Prize Contributors; #913 4456876687b36f168dbb89ba3944d5de01f152f1 and previous own #910-derived original proof. -/
/- Binary 64.69: new rank-surplus proof for middle interval quadratics through the actual agreement set.
Uses the GoodmanHighWeightQuadratic6470 generic primary and resultant lemmas. -/
import ProximityPrize.SubmissionBinaryLower.BinaryQuadCore6470
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.BinaryQuadMiddle6470
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6401KerDOrders
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402QuotientSpace
open B6402DimensionBudget B6402LocalMoments B6402Moments
open P64Caps.Weighted P64LineOrder BCHKSSubstitutionVanish
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N)
open B6407HybridP64 (linePow linePow_natDegree_le eval_linePow BadOn6407)
open B6401PointSurplus B6402FibreSlice B6401ListAndMCA
open BinaryQuadCore6470
open scoped BigOperators Classical
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
local notation "Poly" => ContactPoly (Polynomial Fld)

theorem source_dim:Fintype.card (Slots wY 17727599 4 1 100000)=29177134580346:=by
 have z:=sourceSize_eq wY 17727599 4 1 100000 (by decide) (by decide)
 have eq:sourceSize wY 17727599 4 1 100000=29177134580346:=by
  unfold sourceSize
  rw[fmE_eq,fmG_eq]
  decide +kernel
 exact_mod_cast z.trans eq
theorem row_dim:Fintype.card (Seeds 6 4 1 100000)=13899444:=by
 have z:=localSize_eq 6 4 1 100000 (by decide)
 have eq:localSize 6 4 1 100000=13899444:=by
  unfold localSize
  rw[fmR_eq,fmL_eq]
  decide +kernel
 exact_mod_cast z.trans eq
theorem fee0:Fintype.card (Slots wY 2547599 2 1 100000)=344850898123:=by
 have z:=sourceSize_eq wY 2547599 2 1 100000 (by decide) (by decide)
 have eq:sourceSize wY 2547599 2 1 100000=344850898123:=by
  unfold sourceSize
  rw[fmE_eq,fmG_eq]
  decide +kernel
 exact_mod_cast z.trans eq
theorem fee1:Fintype.card (Slots wY 2545986 2 1 100000)=344367099736:=by
 have z:=sourceSize_eq wY 2545986 2 1 100000 (by decide) (by decide)
 have eq:sourceSize wY 2545986 2 1 100000=344367099736:=by
  unfold sourceSize
  rw[fmE_eq,fmG_eq]
  decide +kernel
 exact_mod_cast z.trans eq
theorem fee2:Fintype.card (Slots wY 2542754 2 1 100000)=343397502968:=by
 have z:=sourceSize_eq wY 2542754 2 1 100000 (by decide) (by decide)
 have eq:sourceSize wY 2542754 2 1 100000=343397502968:=by
  unfold sourceSize
  rw[fmE_eq,fmG_eq]
  decide +kernel
 exact_mod_cast z.trans eq
theorem fee3:Fintype.card (Slots wY 2536277 2 1 100000)=341454309445:=by
 have z:=sourceSize_eq wY 2536277 2 1 100000 (by decide) (by decide)
 have eq:sourceSize wY 2536277 2 1 100000=341454309445:=by
  unfold sourceSize
  rw[fmE_eq,fmG_eq]
  decide +kernel
 exact_mod_cast z.trans eq
theorem fee4:Fintype.card (Slots wY 2523297 2 1 100000)=337560322425:=by
 have z:=sourceSize_eq wY 2523297 2 1 100000 (by decide) (by decide)
 have eq:sourceSize wY 2523297 2 1 100000=337560322425:=by
  unfold sourceSize
  rw[fmE_eq,fmG_eq]
  decide +kernel
 exact_mod_cast z.trans eq
theorem fee5:Fintype.card (Slots wY 2497286 2 1 100000)=329757148436:=by
 have z:=sourceSize_eq wY 2497286 2 1 100000 (by decide) (by decide)
 have eq:sourceSize wY 2497286 2 1 100000=329757148436:=by
  unfold sourceSize
  rw[fmE_eq,fmG_eq]
  decide +kernel
 exact_mod_cast z.trans eq
theorem fee6:Fintype.card (Slots wY 2445162 2 1 100000)=314120000560:=by
 have z:=sourceSize_eq wY 2445162 2 1 100000 (by decide) (by decide)
 have eq:sourceSize wY 2445162 2 1 100000=314120000560:=by
  unfold sourceSize
  rw[fmE_eq,fmG_eq]
  decide +kernel
 exact_mod_cast z.trans eq
theorem fee7:Fintype.card (Slots wY 2340709 2 1 100000)=282784105013:=by
 have z:=sourceSize_eq wY 2340709 2 1 100000 (by decide) (by decide)
 have eq:sourceSize wY 2340709 2 1 100000=282784105013:=by
  unfold sourceSize
  rw[fmE_eq,fmG_eq]
  decide +kernel
 exact_mod_cast z.trans eq
theorem fee8:Fintype.card (Slots wY 2131392 2 1 100000)=219989314330:=by
 have z:=sourceSize_eq wY 2131392 2 1 100000 (by decide) (by decide)
 have eq:sourceSize wY 2131392 2 1 100000=219989314330:=by
  unfold sourceSize
  rw[fmE_eq,fmG_eq]
  decide +kernel
 exact_mod_cast z.trans eq
theorem fee9:Fintype.card (Slots wY 1711935 2 1 100000)=151933855968:=by
 have z:=sourceSize_eq wY 1711935 2 1 100000 (by decide) (by decide)
 have eq:sourceSize wY 1711935 2 1 100000=151933855968:=by
  unfold sourceSize
  rw[fmE_eq,fmG_eq]
  decide +kernel
 exact_mod_cast z.trans eq
theorem fee10:Fintype.card (Slots wY 1257338 2 1 100000)=83744128670:=by
 have z:=sourceSize_eq wY 1257338 2 1 100000 (by decide) (by decide)
 have eq:sourceSize wY 1257338 2 1 100000=83744128670:=by
  unfold sourceSize
  rw[fmE_eq,fmG_eq]
  decide +kernel
 exact_mod_cast z.trans eq
theorem fee11:Fintype.card (Slots wY 801844 2 1 100000)=40092700923:=by
 have z:=sourceSize_eq wY 801844 2 1 100000 (by decide) (by decide)
 have eq:sourceSize wY 801844 2 1 100000=40092700923:=by
  unfold sourceSize
  rw[fmE_eq,fmG_eq]
  decide +kernel
 exact_mod_cast z.trans eq
theorem aux0:Fintype.card (Seeds 6 2 1 99803)=8782384:=by
 have z:=localSize_eq 6 2 1 99803 (by decide)
 have eq:localSize 6 2 1 99803=8782384:=by
  unfold localSize
  rw[fmR_eq,fmL_eq]
  decide +kernel
 exact_mod_cast z.trans eq
theorem aux1:Fintype.card (Seeds 5 2 1 99803)=6087829:=by
 have z:=localSize_eq 5 2 1 99803 (by decide)
 have eq:localSize 5 2 1 99803=6087829:=by
  unfold localSize
  rw[fmR_eq,fmL_eq]
  decide +kernel
 exact_mod_cast z.trans eq
theorem aux2:Fintype.card (Seeds 4 2 1 99803)=3892244:=by
 have z:=localSize_eq 4 2 1 99803 (by decide)
 have eq:localSize 4 2 1 99803=3892244:=by
  unfold localSize
  rw[fmR_eq,fmL_eq]
  decide +kernel
 exact_mod_cast z.trans eq
theorem aux3:Fintype.card (Seeds 3 2 1 99803)=2195639:=by
 have z:=localSize_eq 3 2 1 99803 (by decide)
 have eq:localSize 3 2 1 99803=2195639:=by
  unfold localSize
  rw[fmR_eq,fmL_eq]
  decide +kernel
 exact_mod_cast z.trans eq
theorem aux4:Fintype.card (Seeds 2 2 1 99803)=998024:=by
 have z:=localSize_eq 2 2 1 99803 (by decide)
 have eq:localSize 2 2 1 99803=998024:=by
  unfold localSize
  rw[fmR_eq,fmL_eq]
  decide +kernel
 exact_mod_cast z.trans eq
theorem aux5:Fintype.card (Seeds 1 2 1 99803)=299409:=by
 have z:=localSize_eq 1 2 1 99803 (by decide)
 have eq:localSize 1 2 1 99803=299409:=by
  unfold localSize
  rw[fmR_eq,fmL_eq]
  decide +kernel
 exact_mod_cast z.trans eq
theorem local_pay (k:ℕ):1646754≤Fintype.card (Seeds (6-k) 2 1 99803)+149705*(2*k-1):=by
 by_cases K:k=0
 ·subst k
  exact (show 1646754≤8782384+149705*(2*0-1) by decide).trans_eq (congrArg (fun n:ℕ=>n+149705*(2*0-1)) aux0.symm)
 by_cases K:k=1
 ·subst k
  exact (show 1646754≤6087829+149705*(2*1-1) by decide).trans_eq (congrArg (fun n:ℕ=>n+149705*(2*1-1)) aux1.symm)
 by_cases K:k=2
 ·subst k
  exact (show 1646754≤3892244+149705*(2*2-1) by decide).trans_eq (congrArg (fun n:ℕ=>n+149705*(2*2-1)) aux2.symm)
 by_cases K:k=3
 ·subst k
  exact (show 1646754≤2195639+149705*(2*3-1) by decide).trans_eq (congrArg (fun n:ℕ=>n+149705*(2*3-1)) aux3.symm)
 by_cases K:k=4
 ·subst k
  exact (show 1646754≤998024+149705*(2*4-1) by decide).trans_eq (congrArg (fun n:ℕ=>n+149705*(2*4-1)) aux4.symm)
 by_cases K:k=5
 ·subst k
  exact (show 1646754≤299409+149705*(2*5-1) by decide).trans_eq (congrArg (fun n:ℕ=>n+149705*(2*5-1)) aux5.symm)
 have stop:6≤k:=by omega
 exact (show 1646754≤149705*(2*k-1) by omega).trans (Nat.le_add_left _ _)
end ProximityPrize.SubmissionBinaryLower.BinaryQuadMiddle6470
