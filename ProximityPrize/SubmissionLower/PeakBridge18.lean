import ProximityPrize.SubmissionLower.ShelfPrices18
import ProximityPrize.SubmissionLower.PeakLots7114
import ProximityPrize.SubmissionLower.RevisedGuide
set_option linter.all false
set_option Elab.async false
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Atlas71.Multi Iris71 Iris71.Geo Iris71.Geo.Radial.Quintic
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Auction
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable{g f:Decoders}{w:K}{t:Finset K}{r:I→K}
variable{B V:Polynomial K}{a h m:ℕ}
open Atlas71.Lift.Mixed7112
open Koala73.Slices.Orbit.Paired7101 (extAt extdeg)
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
def nb1G:Prop:=
 ∃(g:Decoders) (w:K) (t:Finset K) (h m:ℕ),
  Iris71.Geo.Ruling.Tuned.Agreement g w t h∧264940000000000000=t.card ∧
  1075≤h∧h≤1256∧801≤ m∧m≤h ∧
  Catalog.Coast5 g w t h m∧Iris71.Geo.Radial.Sextic.Uniform.Catalog.Coast6 g w t h m ∧
  (∀C τ:ℕ,2*h+m≤C→ C≤τ→47226+h≤τ+2*m→ Atlas71.Lift.HasMixedLift g w t h τ C) ∧
  View.PeakPicked g w t h naL7
theorem nm0q(c:Chord r g t B V f a w)
  (hn:264940000000000000=t.card)
  (agree:∀z∈t,178295≤(marks r (g z)).card)
  (lo:a+953≤B.natDegree)(htop:1075≤B.natDegree+a)
  (ht:B.natDegree+a≤1256)(large:801≤distinctRoots B):nb1G:=by
 let k:=B.natDegree+a
 let n:=B.natDegree
 have hk:1075≤k:=htop
 have hu:k≤1256:=ht
 have hn₀:801≤n:=by unfold n;omega
 have hnk:n≤k:=by unfold n k;omega
 have hab:B.natDegree+k≤a+2*n:=by unfold n k;omega
 have he:(a+953≤B.natDegree∧1075≤B.natDegree+a) ∧
   k≤B.natDegree+a∧B.natDegree≤a+k:=by unfold k;omega
 obtain⟨J,hJ,hD,hB,hroots⟩:=trim_distinct (extAt 0 B) n (by rw[extdeg])
 obtain⟨_,_,_,_,_,_,hp,lp⟩:=lift_with_distinct_trim (h:=k) c J hJ hD hB
  (by omega) hnk (by omega) hab (by omega)
 let v:=J.roots.toFinset.card
 have hv:801≤v:=by unfold v;unfold distinctRoots at large;rw[hroots];omega
 have hm:v≤k:=hp.trans hnk
 have lift:∀C τ:ℕ,2*k+v≤C→ C≤τ→47226+k≤τ+2*v →
   Atlas71.Lift.HasMixedLift g w t k τ C:=by
  intro C τ hC hτ ht'
  exact lp C τ (by unfold v at *;omega) (by unfold v at *;omega) hτ ht'
 obtain⟨h5,h6⟩:=coast_prices hk hu hm hv c agree he lift
 obtain⟨j,hj,ok,layer⟩:=naL7.select
  (lift:=fun C τ=>Atlas71.Lift.HasMixedLift g w t k τ C) hk hu hv hm lift
 obtain⟨nh,U,u⟩:=Panel.obtain_layer ne8u ok hj c agree he layer
 have view:View naL7 k j nh:=⟨ne8u,ok,Donor.hi u⟩
 exact⟨g,w,t,k,v,⟨r,B,V,f,a,c,agree,he⟩,hn,hk,hu,hv,hm,h5,h6,lift,view.selectPeak u⟩
end Atlas71.Physical.Mixed.Numeric
end
