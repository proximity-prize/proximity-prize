import ProximityPrize.SubmissionLower.MidGlue

/-!
Ten seed intervals for the first exceptional divisor at heights 2659 through 3062.
There are two quadratic intervals, four cubic intervals and one for each
degree from four through seven. Each pair of avoiding banks charges the loss
at the lower seed endpoint. The first bank has reserve zero. The order of
the second bank is one more than its stated reserve.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false

namespace Koala6980.Link08
noncomputable section
open P1_7 (Bank debit)
open P3_7_1 (BankOK checked)
open K1_14 (triangle)
open Part29 (fullVolume withSeeds withSeeds_ok)
open Lower6960.HelperSource (WidthGuard cutoffCount)
open Join04 (Avoid avoid_of_loss)

private def receipt1:Bank:= ⟨⟨800,1112,247,0⟩,15731371540480,43057040695⟩
private theorem receipt1_ok:BankOK receipt1:=
  checked receipt1 rfl rfl rfl rfl rfl (by decide) (by decide) (by decide +kernel)
    (by decide) (MiscMom.moment_of_fast _ _ _ (by decide +kernel))

private def receipt2:Bank:= ⟨⟨1402,1946,438,0⟩,85216029310976,406684298886⟩
private theorem receipt2_ok:BankOK receipt2:=
  checked receipt2 rfl rfl rfl rfl rfl (by decide) (by decide) (by decide +kernel)
    (by decide) (MiscMom.moment_of_fast _ _ _ (by decide +kernel))

private def receipt3:Bank:= ⟨⟨600,834,186,0⟩,6669934526464,13700217391⟩
private theorem receipt3_ok:BankOK receipt3:=
  checked receipt3 rfl rfl rfl rfl rfl (by decide) (by decide) (by decide +kernel)
    (by decide) (MiscMom.moment_of_fast _ _ _ (by decide +kernel))

private def receipt4:Bank:= ⟨⟨990,1376,306,0⟩,29804138594304,100895626174⟩
private theorem receipt4_ok:BankOK receipt4:=
  checked receipt4 rfl rfl rfl rfl rfl (by decide) (by decide) (by decide +kernel)
    (by decide) (MiscMom.moment_of_fast _ _ _ (by decide +kernel))

private def receipt5:Bank:= ⟨⟨1802,2503,559,0⟩,179845097062400,1105339755092⟩
private theorem receipt5_ok:BankOK receipt5:=
  checked receipt5 rfl rfl rfl rfl rfl (by decide) (by decide) (by decide +kernel)
    (by decide) (MiscMom.moment_of_fast _ _ _ (by decide +kernel))

private def receipt6:Bank:= ⟨⟨1402,1947,436,0⟩,84921623511040,405914617316⟩
private theorem receipt6_ok:BankOK receipt6:=
  checked receipt6 rfl rfl rfl rfl rfl (by decide) (by decide) (by decide +kernel)
    (by decide) (MiscMom.moment_of_fast _ _ _ (by decide +kernel))

private def receipt7:Bank:= ⟨⟨817,1133,258,0⟩,17041108238336,47297777408⟩
private theorem receipt7_ok:BankOK receipt7:=
  checked receipt7 rfl rfl rfl rfl rfl (by decide) (by decide) (by decide +kernel)
    (by decide) (MiscMom.moment_of_fast _ _ _ (by decide +kernel))

private def receipt8:Bank:= ⟨⟨1400,1946,430,0⟩,83766949969920,400908217820⟩
private theorem receipt8_ok:BankOK receipt8:=
  checked receipt8 rfl rfl rfl rfl rfl (by decide) (by decide) (by decide +kernel)
    (by decide) (MiscMom.moment_of_fast _ _ _ (by decide +kernel))

theorem q39:Avoid 2 38 (withSeeds receipt1 8108) 0:=by
  refine avoid_of_loss 416050110385079 (withSeeds_ok receipt1_ok _) (by decide)
    (by decide +kernel) ?_
  intro h lo hi
  norm_num [withSeeds,receipt1,WidthGuard,cutoffCount,debit,triangle,fullVolume] <;> omega

theorem t39:Avoid 2 38 (withSeeds receipt2 15198) 8:=by
  refine avoid_of_loss 8333673209833860 (withSeeds_ok receipt2_ok _) (by decide)
    (by decide +kernel) ?_
  intro h lo hi
  norm_num [withSeeds,receipt2,WidthGuard,cutoffCount,debit,triangle,fullVolume] <;> omega

theorem q56:Avoid 2 56 (withSeeds receipt3 4111) 0:=by
  refine avoid_of_loss 24420807467220 (withSeeds_ok receipt3_ok _) (by decide)
    (by decide +kernel) ?_
  intro h lo hi
  norm_num [withSeeds,receipt3,WidthGuard,cutoffCount,debit,triangle,fullVolume] <;> omega

theorem t56:Avoid 2 56 (withSeeds receipt3 6531) 8:=by
  refine avoid_of_loss 90597892472372 (withSeeds_ok receipt3_ok _) (by decide)
    (by decide +kernel) ?_
  intro h lo hi
  norm_num [withSeeds,receipt3,WidthGuard,cutoffCount,debit,triangle,fullVolume] <;> omega

theorem q31:Avoid 3 29 (withSeeds receipt4 14853) 0:=by
  refine avoid_of_loss 3505072326285285 (withSeeds_ok receipt4_ok _) (by decide)
    (by decide +kernel) ?_
  intro h lo hi
  norm_num [withSeeds,receipt4,WidthGuard,cutoffCount,debit,triangle,fullVolume] <;> omega

theorem t31:Avoid 3 29 (withSeeds receipt5 28452) 8:=by
  refine avoid_of_loss 79274677626870180 (withSeeds_ok receipt5_ok _) (by decide)
    (by decide +kernel) ?_
  intro h lo hi
  norm_num [withSeeds,receipt5,WidthGuard,cutoffCount,debit,triangle,fullVolume] <;> omega

theorem q32:Avoid 3 32 (withSeeds receipt1 12506) 0:=by
  refine avoid_of_loss 1281723261438672 (withSeeds_ok receipt1_ok _) (by decide)
    (by decide +kernel) ?_
  intro h lo hi
  norm_num [withSeeds,receipt1,WidthGuard,cutoffCount,debit,triangle,fullVolume] <;> omega

theorem t32:Avoid 3 32 (withSeeds receipt6 22124) 7:=by
  refine avoid_of_loss 21844023210252830 (withSeeds_ok receipt6_ok _) (by decide)
    (by decide +kernel) ?_
  intro h lo hi
  norm_num [withSeeds,receipt6,WidthGuard,cutoffCount,debit,triangle,fullVolume] <;> omega

theorem q38:Avoid 3 38 (withSeeds receipt3 6339) 0:=by
  refine avoid_of_loss 105110906547856 (withSeeds_ok receipt3_ok _) (by decide)
    (by decide +kernel) ?_
  intro h lo hi
  norm_num [withSeeds,receipt3,WidthGuard,cutoffCount,debit,triangle,fullVolume] <;> omega

theorem t38:Avoid 3 38 (withSeeds receipt6 16667) 14:=by
  refine avoid_of_loss 9993792504688565 (withSeeds_ok receipt6_ok _) (by decide)
    (by decide +kernel) ?_
  intro h lo hi
  norm_num [withSeeds,receipt6,WidthGuard,cutoffCount,debit,triangle,fullVolume] <;> omega

theorem q47:Avoid 3 47 (withSeeds receipt3 4564) 0:=by
  refine avoid_of_loss 36987977015087 (withSeeds_ok receipt3_ok _) (by decide)
    (by decide +kernel) ?_
  intro h lo hi
  norm_num [withSeeds,receipt3,WidthGuard,cutoffCount,debit,triangle,fullVolume] <;> omega

theorem t47:Avoid 3 47 (withSeeds receipt7 9510) 11:=by
  refine avoid_of_loss 564521027645400 (withSeeds_ok receipt7_ok _) (by decide)
    (by decide +kernel) ?_
  intro h lo hi
  norm_num [withSeeds,receipt7,WidthGuard,cutoffCount,debit,triangle,fullVolume] <;> omega

theorem q23:Avoid 4 22 (withSeeds receipt3 18345) 0:=by
  refine avoid_of_loss 1355941251267911 (withSeeds_ok receipt3_ok _) (by decide)
    (by decide +kernel) ?_
  intro h lo hi
  norm_num [withSeeds,receipt3,WidthGuard,cutoffCount,debit,triangle,fullVolume] <;> omega

theorem t23:Avoid 4 22 (withSeeds receipt8 41210) 12:=by
  refine avoid_of_loss 85378452980721588 (withSeeds_ok receipt8_ok _) (by decide)
    (by decide +kernel) ?_
  intro h lo hi
  norm_num [withSeeds,receipt8,WidthGuard,cutoffCount,debit,triangle,fullVolume] <;> omega

theorem q20:Avoid 5 19 (withSeeds receipt3 9692) 0:=by
  refine avoid_of_loss 315893857575678 (withSeeds_ok receipt3_ok _) (by decide)
    (by decide +kernel) ?_
  intro h lo hi
  norm_num [withSeeds,receipt3,WidthGuard,cutoffCount,debit,triangle,fullVolume] <;> omega

theorem t20:Avoid 5 19 (withSeeds receipt1 21119) 9:=by
  refine avoid_of_loss 3788381449145310 (withSeeds_ok receipt1_ok _) (by decide)
    (by decide +kernel) ?_
  intro h lo hi
  norm_num [withSeeds,receipt1,WidthGuard,cutoffCount,debit,triangle,fullVolume] <;> omega

theorem q17:Avoid 6 16 (withSeeds receipt3 7697) 0:=by
  refine avoid_of_loss 177542531030434 (withSeeds_ok receipt3_ok _) (by decide)
    (by decide +kernel) ?_
  intro h lo hi
  norm_num [withSeeds,receipt3,WidthGuard,cutoffCount,debit,triangle,fullVolume] <;> omega

theorem t17:Avoid 6 16 (withSeeds receipt3 15114) 9:=by
  refine avoid_of_loss 741274302482668 (withSeeds_ok receipt3_ok _) (by decide)
    (by decide +kernel) ?_
  intro h lo hi
  norm_num [withSeeds,receipt3,WidthGuard,cutoffCount,debit,triangle,fullVolume] <;> omega

theorem q15:Avoid 7 14 (withSeeds receipt3 6603) 0:=by
  refine avoid_of_loss 117810474567024 (withSeeds_ok receipt3_ok _) (by decide)
    (by decide +kernel) ?_
  intro h lo hi
  norm_num [withSeeds,receipt3,WidthGuard,cutoffCount,debit,triangle,fullVolume] <;> omega

theorem t15:Avoid 7 14 (withSeeds receipt3 13195) 12:=by
  refine avoid_of_loss 505803131652720 (withSeeds_ok receipt3_ok _) (by decide)
    (by decide +kernel) ?_
  intro h lo hi
  norm_num [withSeeds,receipt3,WidthGuard,cutoffCount,debit,triangle,fullVolume] <;> omega

end
end Koala6980.Link08
