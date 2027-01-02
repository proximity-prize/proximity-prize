import ProximityPrize.SubmissionLower.ShelfPrices18
import ProximityPrize.SubmissionLower.RevisedStone
set_option linter.all false
set_option Elab.async false
noncomputable section
namespace baw.avW.Mixed.dQE
set_option backward.isDefEq.respectTransparency false
open baw.baA ahk ahk.Geo ahk.Geo.ahm.ahl
open ahk.Certificate.a9e ahk.Certificate.a9e.a9c
open abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
variable{g f:a5j}{w:K}{t:Finset K}{r:I→K}
variable{B V:Polynomial K}{a h m:ℕ}
open baw.Lift.d3g
open abk.a5m.Orbit.mVV (mVZ mV2)
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
def j8U:Prop:=
 ∃(g:a5j) (w:K) (t:Finset K) (h m:ℕ),
  ahk.Geo.baE.gip.Agreement g w t h∧264940000000000000=t.card ∧
  1145≤h∧h≤1336∧801≤ m∧m≤h ∧
  dQA.nUA g w t h m∧ahk.Geo.ahm.dRh.Uniform.dQA.nUB g w t h m ∧
  (∀C τ:ℕ,2*h+m≤C→ C≤τ→47226+h≤τ+2*m→ baw.Lift.dQC g w t h τ C) ∧
  View.nXt g w t h nXx
theorem j8Y(c:Chord r g t B V f a w)
  (hn:264940000000000000=t.card)
  (agree:∀z∈t,178276≤(marks r (g z)).card)
  (lo:a+891≤B.natDegree)(htop:1145≤B.natDegree+a)
  (ht:B.natDegree+a≤1336)(aaS:801≤d3i B):j8U:=by
 let k:=B.natDegree+a
 let n:=B.natDegree
 have hk:1145≤k:=htop
 have hu:k≤1336:=ht
 have hn₀:801≤n:=by unfold n;omega
 have hnk:n≤k:=by unfold n k;omega
 have hab:B.natDegree+k≤a+2*n:=by unfold n k;omega
 have he:(a+891≤B.natDegree∧1145≤B.natDegree+a) ∧
   k≤B.natDegree+a∧B.natDegree≤a+k:=by unfold k;omega
 obtain⟨J,hJ,hD,hB,hroots⟩:=nhX (mVZ 0 B) n (by rw[mV2])
 obtain⟨_,_,_,_,_,_,hp,lp⟩:=nXv (h:=k) c J hJ hD hB
  (by omega) hnk (by omega) hab (by omega)
 let v:=J.roots.toFinset.card
 have hv:801≤v:=by unfold v;unfold d3i at aaS;rw[hroots];omega
 have hm:v≤k:=hp.trans hnk
 have lift:∀C τ:ℕ,2*k+v≤C→ C≤τ→47226+k≤τ+2*v →
   baw.Lift.dQC g w t k τ C:=by
  intro C τ hC hτ ht'
  exact lp C τ (by unfold v at *;omega) (by unfold v at *;omega) hτ ht'
 obtain⟨h5,h6⟩:=nXu hk hu hm hv c agree he lift
 obtain⟨j,hj,ok,axa⟩:=nXx.select
  (lift:=fun C τ=>baw.Lift.dQC g w t k τ C) hk hu hv hm lift
 obtain⟨nh,U,u⟩:=Panel.nXw nXy ok hj c agree he axa
 have view:View nXx k j nh:=⟨nXy,ok,dZU.hi u⟩
 exact⟨g,w,t,k,v,⟨r,B,V,f,a,c,agree,⟨⟨he.1.1,Or.inl he.1.2⟩,he.2⟩⟩,hn,hk,hu,hv,hm,h5,h6,lift,view.nXz u⟩
end baw.avW.Mixed.dQE
end
