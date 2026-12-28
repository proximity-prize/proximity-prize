import ProximityPrize.SubmissionBinaryLower.Bare69
import ProximityPrize.SubmissionBinaryLower.PriceApply85x0
import ProximityPrize.SubmissionBinaryLower.PriceApply85x2
import ProximityPrize.SubmissionBinaryLower.PriceApply85x4
import ProximityPrize.SubmissionBinaryLower.PriceApply85x6
import ProximityPrize.SubmissionBinaryLower.PriceApply85x8
import ProximityPrize.SubmissionBinaryLower.PriceApply85x9
import ProximityPrize.SubmissionBinaryLower.PriceApply85x10
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ucl
open ube ube.ubf BetaKernel.Table uga.Frame
set_option maxRecDepth 16000
set_option maxHeartbeats 90000000
theorem K9Q {x:ℕ->ℚ} {z back:ℚ} (base:Core48 x z) (geo:Geo74 x) (gate:StableGuard63 x z)
 (pr:K4v x z 0 0 back 0):Fits60 x z:=by
 have b:=base.uii
 rcases or_comm.mp pr with ⟨ri,le,w|w⟩|pr
 ·exact kQL geo gate b ri le w
 ·exact kYE geo gate b ri le w
 rcases pr with ⟨ri,le,⟨_,w⟩|⟨m,P,ne,lev,_,g,_,other⟩⟩|⟨ri,le,P,lev,⟨_,aux⟩,w⟩
 ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
  cases sel with
  | psi => exact kTy geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
  | aux => exact kTw geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
  | skip => exact kUp geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
 ·cases m with
  | even => exact False.elim (ne rfl)
  | g =>
   have w:=(g rfl).2
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact kUH geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux => exact kUF geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact kUJ geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact k_Y geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux => exact k_W geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact kYF geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact kTs geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux => exact kTq geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact kTu geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact kUB geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux => exact kUz geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact kUD geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact k_S geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux => exact k_Q geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact k_U geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact kTm geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux => exact kTk geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact kTo geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact kUv geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | aux => exact kUt geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact kUx geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
  | a =>
   have w:=other (by decide)
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   ·exact kRn geo gate b ri le w
   ·exact kRo geo gate b ri le w
   ·exact kRe geo gate b ri le w
   ·exact kRj geo gate b ri le w
   ·exact kRl geo gate b ri le w
   ·exact kRp geo gate b ri le w
   ·exact kRs geo gate b ri le w
  | p =>
   have w:=other (by decide)
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   ·exact kYp geo gate b ri le w
   ·exact kYq geo gate b ri le w
   ·exact kYC geo gate b ri le w
   ·exact kYb geo gate b ri le w
   ·exact kYn geo gate b ri le w
   ·exact kYH geo gate b ri le w
   ·exact kYK geo gate b ri le w
  | f =>
   have w:=other (by decide)
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   ·exact kQM geo gate b ri le w
   ·exact kTi geo gate b ri le w
   ·exact kPW geo gate b ri le w
   ·exact kQI geo gate b ri le w
   ·exact kTg geo gate b ri le w
   ·exact kQV geo gate b ri le w
   ·exact kQX geo gate b ri le w
 ·rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  ·exact kQP geo gate b ri le aux w
  ·exact kQT geo gate b ri le w
  ·exact kRy geo gate b ri le w
  ·exact kQN geo gate b ri le w
  ·exact kQR geo gate b ri le w
  ·exact kRw geo gate b ri le w
  ·exact kRA geo gate b ri le w
theorem K9R {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ}
 (geo:Geo74 x) (gate:StableGuard63 x z) (fit:Fits60 x z) (low:x 4+x 5<=19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<282447000000) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db)
  (a7:0<=boost) (boostT:boost<=50*dt)
 (pr:K4v x z db (2*dt+du) back dt boost):
   Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 rcases or_comm.mp pr with ⟨ri,le,w|w⟩|pr
 ·exact kQH geo gate fit mv bound a7 boostT ri le w
 ·exact kYD geo gate fit mv bound a7 boostT ri le w
 rcases pr with ⟨ri,le,⟨_,w⟩|⟨m,P,ne,lev,_,g,_,other⟩⟩|⟨ri,le,P,lev,⟨_,aux⟩,w⟩
 ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
  cases sel with
  | psi => exact kTz geo gate fit mv bound a7 boostT ri le joint cr xr sr mix band prices rebate spduo duo
  | aux => exact kTx geo gate fit mv bound a7 boostT ri le joint cr xr sr mix band prices rebate spduo duo
  | skip => exact kUs geo gate fit mv bound a7 boostT ri le joint cr xr sr mix band prices rebate spduo duo
 ·cases m with
  | even => exact False.elim (ne rfl)
  | g =>
   have w:=(g rfl).2
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact kUI geo gate fit mv bound a7 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux => exact kUG geo gate fit mv bound a7 boostT ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact kUK geo gate fit mv bound a7 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact k_Z geo gate fit mv bound a7 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux => exact k_X geo gate fit mv bound a7 boostT ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact kYG geo gate fit mv bound a7 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact kTt geo gate fit mv bound a7 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux => exact kTr geo gate fit mv bound a7 boostT ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact kTv geo gate fit mv bound a7 boostT ri le joint cr xr sr mix band prices rebate spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact kUC geo gate fit mv bound a7 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux => exact kUA geo gate fit mv bound a7 boostT ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact kUE geo gate fit mv bound a7 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact k_T geo gate fit mv bound a7 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux => exact k_R geo gate fit mv bound a7 boostT ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact k_V geo gate fit mv bound a7 boostT ri le joint cr xr sr mix band prices rebate spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact kTn geo gate fit mv bound a7 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux => exact kTl geo gate fit mv bound a7 boostT ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact kTp geo gate fit mv bound a7 boostT ri le joint cr xr sr mix band prices rebate spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact kUw geo gate fit mv bound a7 boostT ri le joint cr xr sr mix band prices rebate spduo duo
    | aux => exact kUu geo gate fit mv bound a7 boostT ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact kUy geo gate fit mv bound a7 boostT ri le joint cr xr sr mix band prices rebate spduo duo
  | a =>
   have w:=other (by decide)
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   ·exact kRk geo gate fit mv bound a7 boostT ri le w
   ·exact kRm geo gate fit mv bound a7 boostT ri le w
   ·exact kRr geo gate fit mv bound a7 boostT ri le w
   ·exact kRu geo gate fit mv bound a7 boostT ri le w
   ·exact kRv geo gate fit mv bound a7 boostT ri le w
   ·exact kRq geo gate fit mv bound a7 boostT ri le w
   ·exact kRt geo gate fit mv bound a7 boostT ri le w
  | p =>
   have w:=other (by decide)
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   ·exact kYm geo gate fit mv bound a7 boostT ri le w
   ·exact kYo geo gate fit mv bound a7 boostT ri le w
   ·exact kYJ geo gate fit mv bound a7 boostT ri le w
   ·exact kYr geo gate fit mv bound a7 boostT ri le w
   ·exact kYs geo gate fit mv bound a7 boostT ri le w
   ·exact kYI geo gate fit mv bound a7 boostT ri le w
   ·exact kYL geo gate fit mv bound a7 boostT ri le w
  | f =>
   have w:=other (by decide)
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   ·exact kQJ geo gate fit mv bound a7 boostT ri le w
   ·exact kTh geo gate fit mv bound a7 boostT ri le w
   ·exact kQK geo gate mv bound a7 boostT ri le w
   ·exact kQZ geo gate fit mv bound a7 boostT ri le w
   ·exact kTj geo gate fit mv bound a7 boostT ri le w
   ·exact kQW geo gate fit mv bound a7 boostT ri le w
   ·exact kQY geo gate fit mv bound a7 boostT ri le w
 ·rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  ·exact kQQ geo gate fit mv bound a7 boostT ri le w
  ·exact kQU geo gate fit mv bound a7 boostT ri le w
  ·exact kRz geo gate fit mv bound a7 boostT ri le w
  ·exact kQO geo gate fit mv bound a7 boostT ri le w
  ·exact kQS geo gate fit mv bound a7 boostT ri le w
  ·exact kRx geo gate fit mv bound a7 boostT ri le w
  ·exact kRB geo gate fit mv bound a7 boostT ri le w
variable {x:ℕ->ℚ} {z back:ℚ}
theorem K9S {P:ℤ} (hp:128<=P) (level:uwV P) (a7:Geo74 x) (gate:StableGuard63 x z) (b:Plain53 x z) (ri:ufj x) (le:J4M x)
  (ep73:P=128) (w:uiR .f P 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):FitsBare69 x z:=by
 subst P
 exact (kPW a7 gate b ri le w).uBPO
end ProximityPrize.SubmissionBinaryLower.ucl
