import ProximityPrize.SubmissionBinaryLower.Bare69
import ProximityPrize.SubmissionBinaryLower.PriceApply85x0
import ProximityPrize.SubmissionBinaryLower.PriceApply85x1
import ProximityPrize.SubmissionBinaryLower.PriceApply85x2
import ProximityPrize.SubmissionBinaryLower.PriceApply85x3
import ProximityPrize.SubmissionBinaryLower.PriceApply85x4
import ProximityPrize.SubmissionBinaryLower.PriceApply85x5
import ProximityPrize.SubmissionBinaryLower.PriceApply85x6
import ProximityPrize.SubmissionBinaryLower.PriceApply85x7
import ProximityPrize.SubmissionBinaryLower.PriceApply85x8
import ProximityPrize.SubmissionBinaryLower.PriceApply85x9
import ProximityPrize.SubmissionBinaryLower.PriceApply85x10
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ucl
open ube ube.ubf BetaKernel.Table uga.Frame
set_option maxRecDepth 16000
set_option maxHeartbeats 90000000
theorem uDeF {x:ℕ->ℚ} {z back:ℚ} (base:Core48 x z) (geo:Geo74 x) (gate:StableGuard63 x z)
 (pr:uAZH x z 0 0 back 0):Fits60 x z:=by
 have b:=base.uii
 rcases or_comm.mp pr with ⟨ri,le,w|w⟩|pr
 ·exact stf16 geo gate b ri le w
 ·exact stp16 geo gate b ri le w
 rcases pr with ⟨ri,le,⟨_,w⟩|⟨m,P,ne,lev,_,g,_,other⟩⟩|⟨ri,le,P,lev,⟨_,aux⟩,w⟩
 ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
  cases sel with
  | psi => exact uDfe geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
  | aux => exact uDfd geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
  | skip => exact uDff geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
 ·cases m with
  | even => exact False.elim (ne rfl)
  | g =>
   have w:=(g rfl).2
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact uDfn geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux => exact uDfm geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact uDfo geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact uDft geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux => exact uDfs geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact uDfu geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact uDfb geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux => exact uDfa geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact uDfc geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact uDfk geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | aux => exact uDfj geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact uDfl geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact uDfq geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | aux => exact uDfp geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact uDfr geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact uDfY geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | aux => exact uDfX geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact uDfZ geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact uDfh geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | aux => exact uDfg geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact uDfi geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
  | a =>
   have w:=other (by decide)
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   ·exact sta32 geo gate b ri le w
   ·exact sta64 geo gate b ri le w
   ·exact sta128 geo gate b ri le w
   ·exact sta256 geo gate b ri le w
   ·exact sta512 geo gate b ri le w
   ·exact uDdx geo gate b ri le w
   ·exact uDdy geo gate b ri le w
  | p =>
   have w:=other (by decide)
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   ·exact stp32 geo gate b ri le w
   ·exact stp64 geo gate b ri le w
   ·exact stp128 geo gate b ri le w
   ·exact stp256 geo gate b ri le w
   ·exact stp512 geo gate b ri le w
   ·exact uDgk geo gate b ri le w
   ·exact uDgl geo gate b ri le w
  | f =>
   have w:=other (by decide)
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   ·exact stf32 geo gate b ri le w
   ·exact stf64 geo gate b ri le w
   ·exact stf128 geo gate b ri le w
   ·exact stf256 geo gate b ri le w
   ·exact stf512 geo gate b ri le w
   ·exact uDfV geo gate b ri le w
   ·exact uDfW geo gate b ri le w
 ·rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  ·exact uDfS geo gate b ri le aux w
  ·exact uDfU geo gate b ri le w
  ·exact uDfP geo gate b ri le w
  ·exact uDfR geo gate b ri le w
  ·exact uDfT geo gate b ri le w
  ·exact uDfO geo gate b ri le w
  ·exact uDfQ geo gate b ri le w
theorem uDdD {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ}
 (geo:Geo74 x) (gate:StableGuard63 x z) (fit:Fits60 x z) (low:x 4+x 5<=19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281988000000) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db)
  (boost0:0<=boost) (boostT:boost<=50*dt)
 (pr:uAZH x z db (2*dt+du) back dt boost):
   Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 rcases or_comm.mp pr with ⟨ri,le,w|w⟩|pr
 ·exact movf16 geo gate fit mv bound boost0 boostT ri le w
 ·exact movp16 geo gate fit mv bound boost0 boostT ri le w
 rcases pr with ⟨ri,le,⟨_,w⟩|⟨m,P,ne,lev,_,g,_,other⟩⟩|⟨ri,le,P,lev,⟨_,aux⟩,w⟩
 ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
  cases sel with
  | psi => exact uCYR geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
  | aux => exact uCYQ geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
  | skip => exact uCYS geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
 ·cases m with
  | even => exact False.elim (ne rfl)
  | g =>
   have w:=(g rfl).2
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact uCYa geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux => exact uCYZ geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact uCYb geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact uCYg geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux => exact uCYf geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact uCYh geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact uCYO geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux => exact uCYN geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact uCYP geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact uCYX geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
    | aux => exact uCYW geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact uCYY geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact uCYd geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
    | aux => exact uCYc geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact uCYe geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact uCYL geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
    | aux => exact uCYK geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact uCYM geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact uCYU geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
    | aux => exact uCYT geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact uCYV geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
  | a =>
   have w:=other (by decide)
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   ·exact mova32 geo gate fit mv bound boost0 boostT ri le w
   ·exact mova64 geo gate fit mv bound boost0 boostT ri le w
   ·exact uCXq geo gate fit mv bound boost0 boostT ri le w
   ·exact uCXs geo gate fit mv bound boost0 boostT ri le w
   ·exact uCXt geo gate fit mv bound boost0 boostT ri le w
   ·exact uCXp geo gate fit mv bound boost0 boostT ri le w
   ·exact uCXr geo gate fit mv bound boost0 boostT ri le w
  | p =>
   have w:=other (by decide)
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   ·exact movp32 geo gate fit mv bound boost0 boostT ri le w
   ·exact movp64 geo gate fit mv bound boost0 boostT ri le w
   ·exact uCYt geo gate fit mv bound boost0 boostT ri le w
   ·exact uCYv geo gate fit mv bound boost0 boostT ri le w
   ·exact uCYw geo gate fit mv bound boost0 boostT ri le w
   ·exact uCYs geo gate fit mv bound boost0 boostT ri le w
   ·exact uCYu geo gate fit mv bound boost0 boostT ri le w
  | f =>
   have w:=other (by decide)
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   ·exact movf32 geo gate fit mv bound boost0 boostT ri le w
   ·exact movf64 geo gate fit mv bound boost0 boostT ri le w
   ·exact uCYG geo gate fit mv bound boost0 boostT ri le w
   ·exact uCYI geo gate fit mv bound boost0 boostT ri le w
   ·exact uCYJ geo gate fit mv bound boost0 boostT ri le w
   ·exact uCYF geo gate fit mv bound boost0 boostT ri le w
   ·exact uCYH geo gate fit mv bound boost0 boostT ri le w
 ·rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  ·exact uCYC geo gate fit mv bound boost0 boostT ri le w
  ·exact uCYE geo gate fit mv bound boost0 boostT ri le w
  ·exact uCX9 geo gate fit mv bound boost0 boostT ri le w
  ·exact uCYB geo gate fit mv bound boost0 boostT ri le w
  ·exact uCYD geo gate fit mv bound boost0 boostT ri le w
  ·exact uCX8 geo gate fit mv bound boost0 boostT ri le w
  ·exact uCYA geo gate fit mv bound boost0 boostT ri le w
variable {x:ℕ->ℚ} {z back:ℚ}
theorem uBXe {P:ℤ} (hp:128<=P) (level:uwV P) (geo74:Geo74 x) (gate:StableGuard63 x z) (b:Plain53 x z) (ri:ufj x) (le:lossE x)
  (ep73:P=128) (w:uiR .f P 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):FitsBare69 x z:=by
 subst P
 exact (stf128 geo74 gate b ri le w).uBPO
end ProximityPrize.SubmissionBinaryLower.ucl
