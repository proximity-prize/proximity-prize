import ProximityPrize.SubmissionLower.PeakBridge18
import ProximityPrize.SubmissionLower.SparseRootLane
import ProximityPrize.SubmissionLower.PeakLedger7114
import ProximityPrize.SubmissionLower.PeakLots7114
import ProximityPrize.SubmissionLower.RevisedEnrol
import ProximityPrize.SubmissionLower.RevisedCredit
import ProximityPrize.SubmissionLower.RevisedToll
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable{N:Net Ω (Fin 5)}{G C M d b₁:ℕ}{E z b t:ℚ}{rows:Layers (value M)}
variable{g:Decoders}{w₀:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}{P:Ideal R}
variable{r:I→K}{B₁ V₁:Polynomial K}{a:ℕ}{F:R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R
variable{τ:ℚ}{z₀:K}{J:Ideal R}
open Settlement Auction
variable{i j:Bin}{h e f k:ℕ}{L:Layers (value M)}
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
def remain(price:ℚ)(N:Net Ω (Fin 5))(C:ℕ)(i:Bin)(Γ:Finset K)(cut:K→Ideal R)(count:ℚ):Prop:=
 ((keepOnly N C i Γ cut).card:ℚ)≤count*scale+(jobs N C i Γ cut+price*scale)
variable{ls:List Bin}{limit:ℕ}
theorem Assignment.balance(sel:Assignment N C (gateTime j) g w₀ Γ cut)
  (s:Selection N G C ((e:ℚ)/1000) L f ls i j)
  (hs:(mkFrame M e i j).safe limit)(ok:checkList ls M e=true)
  (u:Ruling.Tuned.Agreement g w₀ Γ h)(hh:Span72 h)(hn:264940000000000000=Γ.card)
  {count price:ℚ}(short:remain price N C i Γ cut count)
  (hp:price≤(mkFrame M e i j).fixedCharge):
  (Γ.card:ℚ)/scale≤count+spill Γ cut (e/1000)+(mkFrame M e i j).bill ∨
   (TagShadow N C (gateTime j) (304/100) ∧
    (Γ.card:ℚ)/scale≤count+spill Γ cut (e/1000)+Auction.wide (mkFrame M e i j)):=by
 let d:=mkFrame M e i j
 have h₁:=sel.lines s.survey hs u hh
 have h₂:=sel.surfaces s hs ok u hh hn
 have summary (r:ℚ) (hr:d.trim≤r) (ht:TagShadow N C (gateTime j) (304/100)→ceilingFee d≤r):
   (Γ.card:ℚ)/scale≤count+spill Γ cut (e/1000)+(d.bill-d.trim+r):=by
  have charge:=cost_bound s hs ok sel u hh hn r hr ht
  have cover:=sel.cover i
  change _≤paid d+r at charge
  rw[div_le_iff₀ Frame.scale_pos] at charge ⊢
  rw[add_mul,add_mul]
  unfold remain at short
  unfold paid at charge
  unfold Frame.bill
  change _≤(spill Γ cut (e/1000)+d.irregular)*scale at h₂
  have hx:price*scale≤d.fixedCharge*scale:=mul_le_mul_of_nonneg_right hp Frame.scale_pos.le
  linarith only[charge,short,cover,h₁,h₂,hx]
 by_cases h₀:TagShadow N C (gateTime j) (304/100)
 · exact Or.inr ⟨h₀,summary _ (le_max_left _ _) (fun _=>le_rfl)⟩
 have hl:=summary d.trim le_rfl (fun ht=>(h₀ ht).elim)
 rw[sub_add_cancel] at hl
 exact Or.inl hl
structure Report(N:Net Ω (Fin 5)) (C e k:ℕ) (i j:Bin) (Γ:Finset K) (cut:K→Ideal R) where
 kept:Finset K
 sub:kept⊆keepOnly N C i Γ cut
 pick:Ideal R→Dual.Family
 debit:remain (940/1000) N C i Γ cut (∑P∈sponsors N C i kept cut,(registerRow N C i (e/1000) kept cut pick P).N)
 grid:∀a∈(fees k i).lots,GridBound (sponsors N C i kept cut) (registerRow N C i (e/1000) kept cut pick) a
 quotes:∀P∈sponsors N C i kept cut, ∃x:Quote,
  x.Applies (registerRow N C i (e/1000) kept cut pick P)∧10000000000000000≤x.score (fees k i)
 trim:TagShadow N C (gateTime j) (304/100)→ ∀a∈(fees k i).lots,
  a.Trim (group k i) (sponsors N C i kept cut) (registerRow N C i (e/1000) kept cut pick)
theorem Report.bound(r:Report N C e k i j Γ cut)(sel:Assignment N C (gateTime j) g w₀ Γ cut)
  (s:Selection N G C ((e:ℚ)/1000) L f (lane k) i j)
  (hs:(mkFrame M e i j).safe (price k i))(ok:check k M e=true)
  (hk:k≤4)(hw:testWindow k M e=true)
  (u:Ruling.Tuned.Agreement g w₀ Γ h)(hh:Span72 h)(hn:264940000000000000=Γ.card):False:=by
 have ht:median<value i.stop:=lt_of_eq_of_lt
  (show median=mid by norm_num[median,mid,value,rat]) hs.2.2.1
 have keep:=sel.keep ht
 have reg:Regular N C i j g w₀ Γ r.kept cut:=
  ⟨sel,ht,r.sub.trans keep.sub,fun z hz=>keep.ok z (r.sub hz)⟩
 have hv:=verified k hk i s.located.row
 have cover:(fees k i).Covers (sponsors N C i r.kept cut) (registerRow N C i (e/1000) r.kept cut r.pick):=by
  constructor
  · intro b hb
    obtain⟨n,w,ℓ,lo,hi,hg,hm,hc⟩:=r.grid b hb
    exact Lot.of_grid hg hm hc
  intro b hb
  obtain⟨x,hx,hc⟩:=r.quotes b hb
  exact Quote.charge hx hv hc
 obtain⟨hx,hq⟩:=reg.net_credit s
 rw[←reg.credit_total _ r.pick] at hq
 apply hn.le.not_gt
 apply weighted hk s.located.row s.located.chosen s.located.adjacent hs hw cover hx hq.le
 rcases sel.balance s hs ok u hh hn r.debit
  (by unfold Frame.fixedCharge;split<;>norm_num) with h|⟨tag,h⟩
 · exact Or.inl h
 exact Or.inr ⟨h,r.trim tag⟩
end Iris71.Certificate.Corridor.Section
end
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Atlas71.Multi Iris71 Iris71.Geo Iris71.Geo.Radial.Quintic
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Auction
open Iris71.Certificate.Corridor.Section
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable{g f:Decoders}{w:K}{t:Finset K}{r:I→K}
variable{B V:Polynomial K}{a h m:ℕ}
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
def na60:Prop:=
 ∀{g w t h m N rows i j},Scene g w t h m N rows i j →
  ∀cut,Assignment N ((panel h m).cost h*1000) (gateTime j) g w t cut →
  Nonempty (Report N ((panel h m).cost h*1000) (panel h m).slope (band h m) i j t cut)
theorem exclude_reported_at(hcol:na60)(c:Chord r g t B V f a w)
  (hn:264940000000000000=t.card)
  (agree:∀z∈t,178295≤(marks r (g z)).card)
  (hl:1075≤h)(hu:h≤5547)(he:(a+953≤B.natDegree∧1075≤B.natDegree+a)∧h≤B.natDegree+a∧B.natDegree≤a+h)
  (hm:m≤h)(pr:Catalog.Price5 g w t h m∧CommonLift g w t h m):False:=by
 have hd:=passage_at (by omega) hu c agree he hm pr.2
 obtain⟨hk,N,L,i,j,hw,hf,hz⟩:=open_five hd
 have scene:Scene g w t h m N L i j:=
  ⟨⟨r,B,V,f,a,c,agree,he⟩,hn,by omega,hu,hm,pr,hw,hz⟩
 obtain⟨cut,sel⟩:=scene.assignment
 obtain⟨ledger⟩:=hcol scene cut sel
 exact ledger.bound sel hw hf (certified h m) hk (adjusted h m (by omega)) scene.data ⟨by omega,hu⟩ hn
open Atlas71.Lift.Mixed7112
open Koala73.Slices.Orbit.Paired7101 (extAt extdeg)
theorem nmS2(hcol:na60)(c:Chord r g t B V f a w)
  (hn:264940000000000000=t.card)
  (agree:∀z∈t,178295≤(marks r (g z)).card)
  (lo:a+953≤B.natDegree)(htop:1075≤B.natDegree+a)
  (hi:B.natDegree≤a+5547):B.natDegree+a≤1256∧801≤distinctRoots B:=by
 by_cases far:1257≤B.natDegree+a
 · let h:=max 1257 (B.natDegree-a)
   have hl:1257≤h:=by unfold h;omega
   have hu:h≤5547:=by unfold h;omega
   have he:(a+953≤B.natDegree∧1075≤B.natDegree+a) ∧
     h≤B.natDegree+a∧B.natDegree≤a+h:=by unfold h;omega
   obtain⟨m,hm,h5,lift⟩:=quintic_prices (h:=h) (by omega) hu c agree he
   exact(exclude_reported_at hcol c hn agree (by omega) hu he hm ⟨h5,.inl hl,lift⟩).elim
 refine⟨by omega,?_⟩
 by_contra! small
 let k:=B.natDegree+a
 let n:=B.natDegree
 have hk:1075≤k:=htop
 have ht:k≤1256:=by unfold k;omega
 have ek:(a+953≤B.natDegree∧1075≤B.natDegree+a) ∧
   k≤B.natDegree+a∧B.natDegree≤a+k:=by unfold k;omega
 have hnk:n≤k:=by unfold n k;omega
 have hab:B.natDegree+k≤a+2*n:=by unfold n k;omega
 obtain⟨J,hJ,hD,hB,hroots⟩:=trim_distinct (extAt 0 B) n (by rw[extdeg])
 obtain⟨_,_,_,_,_,_,hp,lp⟩:=lift_with_distinct_trim (h:=k) c J hJ hD hB
  (by omega) hnk (by unfold n;omega) hab (by omega)
 let l:=J.roots.toFinset.card
 let j:=n+2*l-2*k
 have htight:l≤distinctRoots B:=by unfold l distinctRoots;rw[hroots];exact min_le_right ..
 have hjl:j≤l:=by have:l≤n:=hp;unfold j;omega
 have hj:j+384≤k:=by unfold j;omega
 have fit:j<793:=by unfold j;omega
 have lift:∀C τ:ℕ,2*k+j≤C→ C≤τ→47284+k≤τ+2*j →
   Atlas71.Lift.HasMixedLift g w t k τ C:=by
  intro C τ hC ht' he'
  have hcalc:n+2*l≤2*k+j:=by unfold j;omega
  exact lp C τ (by omega) (hcalc.trans hC) ht' (by change 47226+k≤τ+2*l;omega)
 have pr:Catalog.Price5 g w t k j:=
  Catalog.Low.root_price hk ht fit hj c agree ek lift
 exact exclude_reported_at (m:=j) hcol c hn agree hk (by omega) ek (by omega) ⟨pr,.inr ⟨fit,hj⟩,lift⟩
end Atlas71.Physical.Mixed.Numeric
end
