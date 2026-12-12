import ProximityPrize.SubmissionLower.Jet4_Low77Powers00
import ProximityPrize.SubmissionLower.Jet4_Low77Store

set_option Elab.async false

namespace Koala6977.Low.Fixed
def powers : Store Entry (fun v => entryOK v=true) :=
  (Store.join 48 (Store.join 16 (Store.ofList Data.fixed0 Data.fixed0_ok) (Store.join 16 (Store.ofList Data.fixed1 Data.fixed1_ok) (Store.ofList Data.fixed2 Data.fixed2_ok))) (Store.join 16 (Store.ofList Data.fixed3 Data.fixed3_ok) (Store.join 16 (Store.ofList Data.fixed4 Data.fixed4_ok) (Store.ofList Data.fixed5 Data.fixed5_ok))))
end Koala6977.Low.Fixed
