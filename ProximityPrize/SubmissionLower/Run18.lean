import ProximityPrize.SubmissionLower.MeanFive18
import ProximityPrize.SubmissionLower.DiscNine18
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 60000
noncomputable section
namespace Aster71.Swell.Flux18
open Contact
open Reach18 Contact.High18 Contact.DiscDone18
private theorem npd2:High 7 5 38000000000000000 1972674:=by
 refine⟨by decide,by decide+kernel,[⟨12619,8051,12776,302,1976213,1386549945862115⟩,⟨13776,8686,13939,328,1984215,1925832891455507⟩,⟨11699,7483,11886,281,2000885,1035864788451573⟩,⟨12879,8262,13149,311,2018401,1543352888707896⟩,⟨13302,8775,13696,327,2044627,1875889233769161⟩,⟨12078,8046,12537,300,2082724,1317236711790569⟩,⟨13489,9224,10957,78,2139540,2177589141959036⟩],?_⟩
 decide+kernel
theorem nc7O:Bound18 7 5 38000:=
 certify5 (by decide) npd2 (by decide) ⟨20000,8000,14830,158263063074959,1530345190427772⟩ (by decide+kernel)
private theorem npe0:High 8 5 38000000000000000 2029621:=by
 refine⟨by decide,by decide+kernel,[⟨12154,7673,12375,289,2029935,1190822277416631⟩,⟨11352,7171,11560,270,2032522,907517124516029⟩,⟨10439,6574,10634,248,2038699,645826821684141⟩,⟨11829,7426,12064,281,2050051,1061044677446862⟩,⟨11611,7540,11928,281,2069346,1061818946932149⟩,⟨12013,7759,12391,291,2089370,1214271499590228⟩,⟨11012,7189,11222,252,2117590,884142991746983⟩,⟨10510,6981,10819,244,2165984,771565776055521⟩,⟨10265,6953,10731,243,2243132,748693473270507⟩,⟨11098,7751,9674,109,2317835,1106196863412039⟩],?_⟩
 decide+kernel
theorem nc7R:Bound18 8 5 38000:=
 certify5 (by decide) npe0 (by decide) ⟨20000,8000,14829,158248848852070,1530415261123954⟩ (by decide+kernel)
end Aster71.Swell.Flux18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
namespace Aster71.Swell.Run18
open Contact
def prices:List (ℕ×ℕ×ℕ):=[(7,5,38000),(8,5,38000),(9,6,54600)]
theorem settled:Settled18 prices:=
 naa1 Flux18.nc7O (
  naa1 Flux18.nc7R (
  naa1 DiscDone18.nc7U (nae2)))
end Aster71.Swell.Run18
end
