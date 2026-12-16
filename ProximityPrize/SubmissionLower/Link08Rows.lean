import ProximityPrize.SubmissionLower.MidGlue

/-!
Nine seed intervals for the first exceptional divisor at heights 2560 through 2934.
There are two quadratic intervals, three cubic intervals and one for each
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

def r600:Bank:= ⟨⟨600,835,182,0⟩,6561258536960,13523494720⟩
def r800:Bank:= ⟨⟨800,1113,243,0⟩,15538148868096,42638292041⟩
def r1000:Bank:= ⟨⟨1000,1391,304,0⟩,30330999275520,103947228761⟩
def r1400:Bank:= ⟨⟨1400,1947,426,0⟩,83175119519744,398665002784⟩
def r1800:Bank:= ⟨⟨1800,2504,547,0⟩,176469644410880,1088249494952⟩

private theorem ok600:BankOK r600:=
  checked r600 rfl rfl rfl rfl rfl (by decide) (by decide) (by decide +kernel)
    (by decide) (MiscMom.moment_of_fast _ _ _ (by decide +kernel))
private theorem ok800:BankOK r800:=
  checked r800 rfl rfl rfl rfl rfl (by decide) (by decide) (by decide +kernel)
    (by decide) (MiscMom.moment_of_fast _ _ _ (by decide +kernel))
private theorem ok1000:BankOK r1000:=
  checked r1000 rfl rfl rfl rfl rfl (by decide) (by decide) (by decide +kernel)
    (by decide) (MiscMom.moment_of_fast _ _ _ (by decide +kernel))
private theorem ok1400:BankOK r1400:=
  checked r1400 rfl rfl rfl rfl rfl (by decide) (by decide) (by decide +kernel)
    (by decide) (MiscMom.moment_of_fast _ _ _ (by decide +kernel))
private theorem ok1800:BankOK r1800:=
  checked r1800 rfl rfl rfl rfl rfl (by decide) (by decide) (by decide +kernel)
    (by decide) (MiscMom.moment_of_fast _ _ _ (by decide +kernel))

theorem q39:Avoid 2 39 (withSeeds r1800 13371) 0:=by
  refine avoid_of_loss 9947544194091744 (withSeeds_ok ok1800 _) (by decide)
    (by decide +kernel) ?_
  intro h lo hi
  norm_num [withSeeds,r1800,WidthGuard,cutoffCount,debit,triangle,fullVolume] <;> omega

theorem t39:Avoid 2 39 (withSeeds r1400 14700) 8:=by
  refine avoid_of_loss 7269514783626588 (withSeeds_ok ok1400 _) (by decide)
    (by decide +kernel) ?_
  intro h lo hi
  norm_num [withSeeds,r1400,WidthGuard,cutoffCount,debit,triangle,fullVolume] <;> omega

theorem q56:Avoid 2 56 (withSeeds r1400 8371) 0:=by
  refine avoid_of_loss 1131875261793430 (withSeeds_ok ok1400 _) (by decide)
    (by decide +kernel) ?_
  intro h lo hi
  norm_num [withSeeds,r1400,WidthGuard,cutoffCount,debit,triangle,fullVolume] <;> omega

theorem t56:Avoid 2 56 (withSeeds r600 6600) 7:=by
  refine avoid_of_loss 91313217442629 (withSeeds_ok ok600 _) (by decide)
    (by decide +kernel) ?_
  intro h lo hi
  norm_num [withSeeds,r600,WidthGuard,cutoffCount,debit,triangle,fullVolume] <;> omega

def r990:Bank:= ⟨⟨990,1376,306,0⟩,29804138594304,100895626174⟩
private theorem ok990:BankOK r990:=
  checked r990 rfl rfl rfl rfl rfl (by decide) (by decide) (by decide +kernel)
    (by decide) (MiscMom.moment_of_fast _ _ _ (by decide +kernel))

def r1920:Bank:= ⟨⟨1920,2666,595,0⟩,217337359237120,1421597134697⟩
private theorem ok1920:BankOK r1920:=
  checked r1920 rfl rfl rfl rfl rfl (by decide) (by decide) (by decide +kernel)
    (by decide) (MiscMom.moment_of_fast _ _ _ (by decide +kernel))

theorem q30:Avoid 3 28 (withSeeds r990 16974) 0:=by
  refine avoid_of_loss 4842261337281102 (withSeeds_ok ok990 _) (by decide)
    (by decide +kernel) ?_
  intro h lo hi
  norm_num [withSeeds,r990,WidthGuard,cutoffCount,debit,triangle,fullVolume] <;> omega

theorem t30:Avoid 3 28 (withSeeds r1920 33402) 9:=by
  refine avoid_of_loss 137650036460121990 (withSeeds_ok ok1920 _) (by decide)
    (by decide +kernel) ?_
  intro h lo hi
  norm_num [withSeeds,r1920,WidthGuard,cutoffCount,debit,triangle,fullVolume] <;> omega

theorem q31:Avoid 3 31 (withSeeds r1000 13599) 0:=by
  refine avoid_of_loss 2782421068770580 (withSeeds_ok ok1000 _) (by decide)
    (by decide +kernel) ?_
  intro h lo hi
  norm_num [withSeeds,r1000,WidthGuard,cutoffCount,debit,triangle,fullVolume] <;> omega

theorem t31:Avoid 3 31 (withSeeds r1800 31500) 10:=by
  refine avoid_of_loss 95591752201438615 (withSeeds_ok ok1800 _) (by decide)
    (by decide +kernel) ?_
  intro h lo hi
  norm_num [withSeeds,r1800,WidthGuard,cutoffCount,debit,triangle,fullVolume] <;> omega

theorem q47:Avoid 3 47 (withSeeds r800 5752) 0:=by
  refine avoid_of_loss 130967933373200 (withSeeds_ok ok800 _) (by decide)
    (by decide +kernel) ?_
  intro h lo hi
  norm_num [withSeeds,r800,WidthGuard,cutoffCount,debit,triangle,fullVolume] <;> omega

theorem t47:Avoid 3 47 (withSeeds r800 10400) 10:=by
  refine avoid_of_loss 654920349313230 (withSeeds_ok ok800 _) (by decide)
    (by decide +kernel) ?_
  intro h lo hi
  norm_num [withSeeds,r800,WidthGuard,cutoffCount,debit,triangle,fullVolume] <;> omega

theorem q23:Avoid 4 23 (withSeeds r600 19473) 0:=by
  refine avoid_of_loss 1489323923356269 (withSeeds_ok ok600 _) (by decide)
    (by decide +kernel) ?_
  intro h lo hi
  norm_num [withSeeds,r600,WidthGuard,cutoffCount,debit,triangle,fullVolume] <;> omega

theorem t23:Avoid 4 23 (withSeeds r1400 35000) 11:=by
  refine avoid_of_loss 59138144251193469 (withSeeds_ok ok1400 _) (by decide)
    (by decide +kernel) ?_
  intro h lo hi
  norm_num [withSeeds,r1400,WidthGuard,cutoffCount,debit,triangle,fullVolume] <;> omega

theorem q20:Avoid 5 19 (withSeeds r600 10039) 0:=by
  refine avoid_of_loss 333072768900326 (withSeeds_ok ok600 _) (by decide)
    (by decide +kernel) ?_
  intro h lo hi
  norm_num [withSeeds,r600,WidthGuard,cutoffCount,debit,triangle,fullVolume] <;> omega

theorem t20:Avoid 5 19 (withSeeds r800 24800) 10:=by
  refine avoid_of_loss 5212491311829186 (withSeeds_ok ok800 _) (by decide)
    (by decide +kernel) ?_
  intro h lo hi
  norm_num [withSeeds,r800,WidthGuard,cutoffCount,debit,triangle,fullVolume] <;> omega

theorem q17:Avoid 6 17 (withSeeds r600 7935) 0:=by
  refine avoid_of_loss 183761644529421 (withSeeds_ok ok600 _) (by decide)
    (by decide +kernel) ?_
  intro h lo hi
  norm_num [withSeeds,r600,WidthGuard,cutoffCount,debit,triangle,fullVolume] <;> omega

theorem t17:Avoid 6 17 (withSeeds r600 16350) 9:=by
  refine avoid_of_loss 850095757049211 (withSeeds_ok ok600 _) (by decide)
    (by decide +kernel) ?_
  intro h lo hi
  norm_num [withSeeds,r600,WidthGuard,cutoffCount,debit,triangle,fullVolume] <;> omega

theorem q15:Avoid 7 15 (withSeeds r600 6793) 0:=by
  refine avoid_of_loss 121458495714825 (withSeeds_ok ok600 _) (by decide)
    (by decide +kernel) ?_
  intro h lo hi
  norm_num [withSeeds,r600,WidthGuard,cutoffCount,debit,triangle,fullVolume] <;> omega

theorem t15:Avoid 7 15 (withSeeds r600 15600) 13:=by
  refine avoid_of_loss 697505259192535 (withSeeds_ok ok600 _) (by decide)
    (by decide +kernel) ?_
  intro h lo hi
  norm_num [withSeeds,r600,WidthGuard,cutoffCount,debit,triangle,fullVolume] <;> omega

end
end Koala6980.Link08
