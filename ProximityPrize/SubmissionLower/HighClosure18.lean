import ProximityPrize.SubmissionLower.PriceAtlas7112
import ProximityPrize.SubmissionLower.PortVotes1
import ProximityPrize.SubmissionLower.Sky027
import ProximityPrize.SubmissionLower.FarePoint7112
import ProximityPrize.SubmissionLower.Sky020
import ProximityPrize.SubmissionLower.RevisedGates
import ProximityPrize.SubmissionLower.RibbonParents
import ProximityPrize.SubmissionLower.PriceLeaves0
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import ProximityPrize.SubmissionLower.Sky057
import ProximityPrize.SubmissionLower.CramerOde
import ProximityPrize.SubmissionLower.RevisedPick
import ProximityPrize.SubmissionLower.ShelfPrices18
import ProximityPrize.SubmissionLower.PeakSupport7114
import ProximityPrize.SubmissionLower.PeakAllocation7114
import ProximityPrize.SubmissionLower.PeakCoupons7114
import ProximityPrize.SubmissionLower.AxisJoint
import ProximityPrize.SubmissionLower.PeakPrices7114
import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.RibbonCues
import ProximityPrize.SubmissionLower.RibbonCues2
import ProximityPrize.SubmissionLower.RibbonCues3
import ProximityPrize.SubmissionLower.RibbonCues4
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Dual
namespace Edge72
open Iris71.Census (scale p p_pos scale_pos)
variable{d r x y:ℚ}{f:Tax}{i:ℕ}{q:Tariff}{C:Dual.Sheet}
def touch:ℕ→ℚ
 | 1=>13/33
 | 2=>18/43
 | 3=>77/177
 | 4=>4/9
 | 5=>83/183
 | 6=>17/37
 | 7=>22/47
 | 8=>91/191
 | 9=>47/97
 | _=>97/197
def Checks(f:Tax):=
 f.L≤55775∧1670000000≤f.loss∧f.A 0≤5221135959472 ∧
 ∀j:Fin 10,let i:=j.val+1;let v:=touch i
        val (f.A i)*val 101000000*p≤(2*v-2*v^2)/(4001/1000)*scale ∧
        (2*v-v^2)*f.L*val 101000000/274860000/(4001/1000)*scale≤val (f.U i)*val 101000000*p
instance (f:Tax):Decidable (Checks f):=by unfold Checks;infer_instance
theorem tangent(e v:ℚ)(he:0≤e):
  ((2*v-v^2)*e-v^2)/(4001/1000)≤e^2/(4001/1000*(1+e)):=by
 rw[div_le_div_iff₀ (by norm_num) (by positivity)]
 linarith only[sq_nonneg (e-v*(1+e))]
theorem support(hd:0<d)(h:Checks f)(hi:1≤ i)(hj:i≤10):
  min (val (f.A 0)-val (f.U 0)*d) (val (f.A i)-val (f.U i)*d)*val 101000000*p ≤
   reciprocal (f.L*(val 101000000*d))*scale:=by
 let e:=max 0 (1-f.L*(val 101000000*d)/274860000)
 change _≤ min (10/89) (e^2/(4001/1000*(1+e)))*scale
 rw[min_mul_of_nonneg _ _ scale_pos.le,min_mul_of_nonneg _ _ (val_nn _),
  min_mul_of_nonneg _ _ p_pos.le]
 apply le_min
 · apply min_le_of_left_le
   apply(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((sub_le_self _ (mul_nonneg (val_nn _) hd.le)).trans (val_le.mpr h.2.2.1)) (val_nn _)) p_pos.le).trans
   norm_num[val,unit,Certificate.rat,p,scale]
 apply min_le_of_right_le
 apply le_trans _ (mul_le_mul_of_nonneg_right (tangent e (touch i) (le_max_left _ _)) scale_pos.le)
 have ht:=h.2.2.2 ⟨i-1,by omega⟩
 dsimp only at ht
 rw[Nat.sub_add_cancel hi] at ht
 have h₀:0≤2*touch i-(touch i)^2:=by
  unfold touch
  split<;>norm_num
 have he:1-f.L*(val 101000000*d)/274860000≤e:=le_max_right _ _
 linarith only[ht.1,mul_le_mul_of_nonneg_right ht.2 hd.le,
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he h₀) scale_pos.le]
theorem ramp(hd:0<d)(hc:d*r≤val f.C)(hl:f.L≤68998)(hv:f.C≤1960000000):
  (52152-max 0 (209/10-280*r)*d)*val 101000000*p ≤
   reciprocal (f.L*(val 101000000*d))*scale:=by
 let e:=max 0 (1-f.L*(val 101000000*d)/274860000)
 have he:0≤e:=le_max_left _ _
 have hh:1-(68998:ℚ)*(101/100*d)/274860000≤e:=by
  apply le_trans _ (le_max_right _ _)
  have hb:(f.L:ℚ)≤68998:=by exact_mod_cast hl
  norm_num[val,unit,Certificate.rat]
  linarith only[mul_le_mul_of_nonneg_right hb hd.le]
 have ht:d*r≤196/10:=hc.trans ((val_le.mpr hv).trans (by norm_num[val,unit,Certificate.rat]))
 have h₁:=mul_le_mul_of_nonneg_right (le_max_right (0:ℚ) (209/10-280*r)) hd.le
 change _≤ min (10/89) (e^2/(4001/1000*(1+e)))*scale
 rw[min_mul_of_nonneg _ _ scale_pos.le]
 apply le_min
 · have h₀:=mul_nonneg (le_max_left (0:ℚ) (209/10-280*r)) hd.le
   norm_num[val,unit,Certificate.rat,p,scale]
   linarith only[h₀]
 refine le_trans ?_ (mul_le_mul_of_nonneg_right (tangent e (46/100) he) scale_pos.le)
 norm_num[val,unit,Certificate.rat,p,scale]
 linarith only[hh,ht,h₁,hd]
theorem adjusted(hd:0<d)(hc:d*r≤val f.C)(h:Checks f):
  (52152-f.lossAt r*d)*val 101000000*p≤reciprocal (f.L*(val 101000000*d))*scale:=by
 have old:(52152-val f.loss*d)*val 101000000*p≤reciprocal (f.L*(val 101000000*d))*scale:=by
  apply le_trans _ (mul_le_mul_of_nonneg_right (reciprocal_tangent
   (mul_nonneg (Nat.cast_nonneg f.L) (mul_nonneg (val_nn 101000000) hd.le))) scale_pos.le)
  have h₁:=mul_le_mul_of_nonneg_right (val_le.mpr h.2.1) hd.le
  have h₂:=mul_le_mul_of_nonneg_right (show(f.L:ℚ)≤55775 by exact_mod_cast h.1) hd.le
  norm_num[val,Certificate.rat,unit,p,scale] at h₁ ⊢
  linarith only[hd,h₁,h₂]
 unfold Tax.lossAt
 split
 · rename_i hcfg
   rcases min_choice (val f.loss) (max 0 (209/10-280*r)) with he|he
   · rw[he];exact old
   rw[he];exact ramp hd hc hcfg.1 hcfg.2
 exact old
open Sheets
variable{e:Entry}{b:Bounds}{E z f' u:ℚ}
theorem cost(hd:0<d)(hr:0<r)(hs:C.Span q.phase (val 101000000*d))
  (ht:(x-y*d)*val 101000000*p≤reciprocal (q.tax.L*(val 101000000*d))*scale)
  (hn:f'*max 0 (d-b.tick)≤C.n)(hz:z≤C.N)(hz':0≤z)
  (hx:val b.z*z≤Lines.B*f'):
  max 0 (axisCost x (val b.z) b.tick r d-y*r)*z≤r*(Card.mass C):=by
 have hc:(x/d-y)*C.N≤C.H:=by
  apply le_of_mul_le_mul_right _ (mul_pos (val_pos (show 0<101000000 by decide)) p_pos)
  apply le_of_mul_le_mul_right _ hd
  change reciprocal (q.tax.L*(val 101000000*d))*C.N*scale≤val 101000000*d*p*C.H at hs
  field_simp
  linarith only[hs,mul_le_mul_of_nonneg_right ht C.samples]
 have hm:(x/d-y)*z≤C.H:=by
  rcases le_total 0 (x/d-y) with ha|ha
  · exact(mul_le_mul_of_nonneg_left hz ha).trans hc
  exact(mul_nonpos_of_nonpos_of_nonneg ha hz').trans C.height
 rw[max_mul_of_nonneg _ _ hz',zero_mul]
 apply max_le (mul_nonneg hr.le (mass_nn C))
 unfold axisCost Card.mass
 rw[←div_mul_eq_mul_div]
 have h₁:=mul_le_mul_of_nonneg_right hx (le_max_left 0 (d-b.tick))
 have h₂:=mul_le_mul_of_nonneg_left hn Sheets.B_pos.le
 linarith only[mul_le_mul_of_nonneg_left hm hr.le,mul_le_mul_of_nonneg_left h₁ hr.le,
  mul_le_mul_of_nonneg_left h₂ hr.le]
theorem lowerCost(hd:0<d)(hc:d*r≤val q.tax.C)(hs:C.Span q.phase (val 101000000*d))
  (hn:f'*max 0 (d-b.tick)≤C.n)(hz:z≤C.N)(hz':0≤z)
  (hx:val b.z*z≤Lines.B*f')(hf:Sheets.Frame q.phase E)(ha:OpenAt e r)
  (h:Checks q.tax)(hi:1≤ i)(hj:i≤10)(hu:u≤q.lower b i r d):
  u*z≤Card.q C E e.t:=by
 apply(mul_le_mul_of_nonneg_right hu hz').trans
 unfold Tariff.lower
 rw[mul_assoc]
 have h₁:val q.tax.axis*(r*Card.mass C)≤Card.q C E e.t:=by
  apply(le_div_iff₀ (Sheets.norm_pos hf.positive)).mpr
  apply le_trans _ (mul_le_mul_of_nonneg_right ha.2.2 (mass_nn C))
  have hf':val q.tax.axis*Sheets.norm E≤1:=hf.axis
  linarith only[mul_le_mul_of_nonneg_right hf' (mul_nonneg ha.2.1.le (mass_nn C))]
 apply le_trans _ h₁
 apply mul_le_mul_of_nonneg_left _ (val_nn _)
 rw[max_mul_of_nonneg _ _ hz',min_mul_of_nonneg _ _ hz']
 refine max_le ?_ (cost hd ha.2.1 hs (adjusted hd hc h) hn hz hz' hx)
 have hs':=support hd h hi hj
 rcases min_choice (val (q.tax.A 0)-val (q.tax.U 0)*d) (val (q.tax.A i)-val (q.tax.U i)*d) with h₀|h₀
 · rw[h₀] at hs'
   exact min_le_of_left_le (cost hd ha.2.1 hs hs' hn hz hz' hx)
 rw[h₀] at hs'
 exact min_le_of_right_le (cost hd ha.2.1 hs hs' hn hz hz' hx)
open Plane
def narrow(j f:ℚ):=j/f+f/θ+1
variable{j:ℚ}
theorem room(hxy:y≤x)(hy:1≤y)(hj:0≤j)(hf:f'=fee θ x y):
  Room θ x y j (narrow j f'):=by
 have hy':0≤y:=by linarith only[hy]
 have hx:=hy'.trans hxy
 have hp:0<f':=by linarith only[hy,hf,slope.le_fee hxy]
 have h₀:=div_nonneg hj hp.le
 have hu:x≤f'/θ:=by
  apply(le_div_iff₀ θ_pos).mpr
  rw[hf]
  unfold fee θ
  linarith only[hy']
 have hw:y≤θ*(f'/θ):=by
  rw[mul_div_cancel₀ _ θ_pos.ne',hf]
  exact slope.le_fee hxy
 refine⟨by unfold narrow;linarith only[hu,h₀],?_,?_,?_⟩
 · unfold narrow
   linarith only[hw,mul_nonneg θ_pos.le h₀,θ_pos]
 · have h₃:area x y≤f'/θ*f':=by
    apply le_of_mul_le_mul_right _ θ_pos
    rw[mul_right_comm,div_mul_cancel₀ _ θ_pos.ne',hf]
    unfold fee area θ
    linarith only[sq_nonneg (x-y),sq_nonneg y]
   rw[←hf]
   unfold narrow
   linarith only[h₃,hx,hy',hp,div_mul_cancel₀ j hp.ne']
 · intro _
   have h₄:=hf.le.trans (slope.fee_le hxy)
   unfold narrow
   linarith only[hx,div_mul_cancel₀ j hp.ne',mul_le_mul_of_nonneg_left h₄ h₀,
    mul_le_mul_of_nonneg_right hu hx]
theorem sheet(hs:C.Reads q.phase x y j)(hf:Sheets.Frame q.phase E)
  (hc:Card.Cartesian C q.phase E e.t)(ha:OpenAt e r)
  (hxy:y≤x)(hy:1≤y)(hj:0≤j)(hn:j≤C.n)
  (he:f'=fee θ x y)(h₆:f'/θ+1≤b.tick)
  (hz:z≤C.N)(hz':0≤z)(hx:val b.z*z≤Lines.B*f')
  (h:Checks q.tax)(hi:1≤ i)(hi':i≤10)
  (hu:∀d,0<d→d*r≤val q.tax.C→u≤q.lower b i r d):
  u*z≤Card.q C E e.t:=by
 let D:=(E+2)/(e.t-val 215000)
 let d:=min D (narrow j f')
 have hd:0<D:=div_pos (by linarith only[hf.positive]) (Sheets.available ha)
 have hp:0<f':=by linarith only[hy,he,slope.le_fee hxy]
 have hw:=room hxy hy hj he
 have hv:0<narrow j f':=by linarith only[hw.horizontal,hxy,hy]
 have ht:d*r≤val q.tax.C:=by
  have h₁:d*r≤D*(e.t-val 215000):=mul_le_mul (min_le_left _ _) ha.2.2 ha.2.1.le hd.le
  unfold D at h₁
  rw[div_mul_cancel₀ _ (Sheets.available ha).ne'] at h₁
  have h₂:1≤val 101000000:=by norm_num[val,unit,Certificate.rat]
  exact h₁.trans ((le_mul_of_one_le_left (by linarith only[hf.positive]) h₂).trans hf.cart)
 have hn':f'*max 0 (d-b.tick)≤C.n:=by
  have h₂:d≤narrow j f':=min_le_right _ _
  unfold narrow at h₂
  have h₃:d-b.tick≤j/f':=by linarith only[h₆,h₂]
  rw[mul_max_of_nonneg _ _ hp.le,mul_zero]
  exact max_le C.degree ((mul_le_mul_of_nonneg_left h₃ hp.le).trans
   ((mul_div_cancel₀ j hp.ne').le.trans hn))
 have hd':0<d:=lt_min hd hv
 refine lowerCost hd' ht ?_ hn' hz hz' hx hf ha h hi hi' (hu d hd' ht)
 rcases min_choice D (narrow j f') with h₁|h₁
 · change d=D at h₁
   rw[h₁]
   exact hc.1
 · change d=narrow j f' at h₁
   rw[h₁]
   exact hs _ hw
end Edge72
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo
open scoped Classical
variable{M G C f h height:ℕ}{N:Net Ω (Fin 5)}{L:Layers (value M)}
variable{laneNo:ℕ}{i j:Bin}{p:QuotePanel}{base:Scheme}
variable{J:Ideal R}{τ E r:ℚ}{g:Decoders}{w:K}{t Γ:Finset K}
variable{e:Entry}{c:Children N C i j}{a:Bounds}
theorem capCount{I:Finset (Ideal R)}{x:Ideal R→ℚ}{z:ℚ}
  (hz:0≤z)(hn:∀J∈I,0≤x J)(hu:z≤ ∑J∈I,x J):
  z≤ ∑J∈I,min z (x J):=by
 by_cases h:∀J∈I,x J≤z
 · exact hu.trans (sum_le_sum fun J hj=>le_min (h J hj) le_rfl)
 push Not at h
 obtain⟨J,hj,hm⟩:=h
 exact(le_min le_rfl hm.le).trans (single_le_sum (f:=fun J=>min z (x J))
  (fun K hk=>le_min hz (hn K hk)) hj)
theorem Batch.axisPay(u:Batch c g w t E e)(q:Service g w t N C i j E p)
  (he:0≤e.N)
  (hx:∀J∈u.nodes,c.dim J=1→ ∀r,OpenAt e r→ ∀m,1≤ m→m≤10 →
   ∀z,(∀d,0<d→d*r≤val p.sheet.law.tax.C→z≤p.sheet.law.lower a m r d) →
   z*min e.N (c.samples J (u.fibre J))≤c.pay E J):
  p.sheet.law.AxisPaid a e:=by
 intro r hr m hm hm' z hz
 have hl:0≤p.sheet.law.limit r:=by
  unfold Tariff.limit
  exact div_nonneg (by positivity) (le_trans (by positivity) (le_max_left ..))
 have hp:0≤p.sheet.law.receipt z r:=
  le_min hl (le_max_of_le_left (p.sheet.law.phase.cart_nn hr.2.1.le))
 have ht:=capCount he (fun _ _=>le_max_left ..) (u.count hr.1)
 apply(mul_le_mul_of_nonneg_left ht hp).trans
 apply le_trans _ u.price
 rw[mul_sum]
 apply sum_le_sum
 intro J hj
 have hn:0≤c.samples J (u.fibre J):=le_max_left ..
 have hle:=mul_le_mul_of_nonneg_left (min_le_right e.N (c.samples J (u.fibre J))) hp
 rcases c.valid J (u.some hj) with ⟨hd,_⟩|⟨hd,_⟩
 · apply hle.trans
   apply(mul_le_mul_of_nonneg_right (min_le_left _ _) hn).trans
   have hh:value 900000≤c.hours J+value 215000:=by rw[u.time J hj,sub_add_cancel];exact hr.1.le
   have hh':r≤c.hours J:=by rw[u.time J hj];exact hr.2.2
   have hx':=q.lines c J (u.some hj) hd _ (u.subset J hj) (u.onCurve J hj) hh r hr.2.1 hh'
   simpa only[Children.samples,Children.loss,Children.pay,hd,zero_ne_one,if_false,
    Lines.adjusted,Lines.due] using hx'
 · apply(mul_le_mul_of_nonneg_right (min_le_right _ _) (le_min he hn)).trans
   rw[max_mul_of_nonneg _ _ (le_min he hn)]
   exact max_le ((mul_le_mul_of_nonneg_left (min_le_right _ _) (p.sheet.law.phase.cart_nn hr.2.1.le)).trans
    (q.face c J (u.some hj) hd _ (u.subset J hj) (u.onCurve J hj) e r hr (u.time J hj)))
    (hx J hj hd r hr m hm hm' z hz)
end Iris71.Certificate.Corridor.Auction
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
section
set_option autoImplicit false
section
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Dual
open scoped Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
variable{M G C f h height:ℕ}{N:Net Ω (Fin 5)}{L:Layers (value M)}
variable{laneNo:ℕ}{i j:Bin}{p:QuotePanel}{base:Scheme}
variable{P:Ideal R}{F:R}{d:ℕ}{E:ℚ}{g:Decoders}{w:K}{t:Finset K}
variable{e:Entry}{c:Children N C i j}{a:Bounds}
theorem Batch.payPlane(u:Batch c g w t E e)(s:Selection N G C E L f (Settlement.lane laneNo) i j)
  (ok:Qualified p E height)(hh:h≤height)(lo:1075≤h)(hi:h≤5547)
  (pk:nae0 g w t h)(fit:Fitted p i base E)(hM:5411000≤M)
  (hc:Edge72.Checks p.sheet.law.tax)(he:0≤e.N)
  (through:∀J∈u.nodes,P≤J)(pl:PlaneLaw P F d)(hy:1≤planeY F)
  (hq:Plane.fee θ (planeX F) (planeY F)/θ+1≤a.tick)
  (hx:val a.z*e.N≤Lines.B*Plane.fee θ (planeX F) (planeY F)):
  p.sheet.law.AxisPaid a e:=by
 apply u.axisPay (ok.service lo hi hh pk s fit hM) he
 intro J hj hd r hr m hm hm' z hz
 have π:=u.panel s ok hh lo hi pk fit hM hj hd hr.1
 have hvalid:=c.valid J (u.some hj)
 rw[hd] at hvalid
 have hp:Surface J:=(hvalid.resolve_left (by simp)).2
 obtain⟨hf,hm₀,h₁,h₂,h₃⟩:=ok
 have hjc:=na55 hh
 have hjFrame:=na56 hh
 have tune:Tuning72 p.sheet.law.phase h:=⟨lo,hi,by omega,by omega,by omega⟩
 have frame:=Sheets.frame hf
 have ht:i.hi≤8420:=fit.1.symm.trans_le (hm₀.trans (by decide))
 have cart:=Sheets.cartesian (p:=p) s c (u.some hj) hd hp ht hM hr.1 (u.time J hj) pk tune frame
  (u.subset J hj) (u.onCurve J hj)
 have h₀:=π.reads pl.prime (through J hj pl.mem) pl.free hy
 let B:=surfaceSheet J π.size.le (u.fibre J).card
 have hq':=Edge72.sheet (z:=min e.N B.N) h₀ frame cart hr (by exact_mod_cast pl.xy)
  (by exact_mod_cast hy) (surfaceN_nn (projected_dimension π.prime π.size π.seeds true).le)
  (projected_N π.prime π.size π.seeds true) rfl hq (min_le_right _ _) (le_min he B.samples)
  ((mul_le_mul_of_nonneg_left (min_le_left _ _) (val_nn a.z)).trans hx) hc hm hm' hz
 unfold Sheets.Card.q at hq'
 unfold Children.samples Children.loss Children.pay
 rw[hd,if_pos rfl,u.time J hj]
 change _≤(e.t-value 215000)*((surfaceH J+Lines.B*surfaceN J)/Sheets.norm E)
 rw[←mul_div_assoc]
 exact hq'
end Iris71.Certificate.Corridor.Auction
end
/- AtlasAxisMix71 -/
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open scoped Classical Pointwise
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:Decoders}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:Catalog}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→Dual.Sheet}{cv:κ→ Curve}
theorem axis_zero{A:System}(hp:Parent P true)(ha:Good A):mixed P [T,A,T]=0:=by
 let:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
 have hs:=seed_other hp.seeds
 have hm:=generic_dimension slotsT hp.prime (independent_slotsT hp.prime hs)
 rw[hp.size,Fintype.card_fin] at hm
 have hj:dim (P.map (generic slotsT Ω))≤2:=by omega
 have h₁:=ha.change_system (Generic 1) (generic slotsT Ω)
 have he:=mixed_pow (l:=[liftSystem (Generic 1) (generic slotsT Ω) A])
  (by simpa[ProperList] using h₁) hj (standard_good (Fin 4) (Generic 1)) 0
 rw[pow_zero,Nat.cast_zero,zero_mul] at he
 rw[rotate3 hp.size.le T_good ha T_good,rotate3 hp.size.le ha T_good T_good,
  mixed_slotsT hp.prime hs ((proper1 ha).cons T_good)
   (by simp[hp.size]),List.map_cons,List.map_cons,List.map_nil,T_image,he]
theorem axis_cross(hp:Parent P true):
  mixed P [«Y»,T,S] = mixed P [«Y»,S,T] :=
 mixed_perm ((repeat_pair T_good S_good).cons jet_good) hp.size.le
  ((List.Perm.swap S T []).cons _)
theorem axis_seed_s(hp:Parent P true):
  mixed P [S,stageBox,stageBox]=88024^2*(degreeI P+2*Lines.B*degreeG P):=by
 have hv:=jet_good.mul (T_good.pow 276800)
 rw[other_face,full_seed S_good hv S_good hp.size,
  rotate3 hp.size.le hv S_good S_good,rotate3 hp.size.le S_good S_good hv,
  edge_square hp.prime hp.size (seed_first hp.seeds) hv,
  edge_square hp.prime hp.size (seed_first hp.seeds) S_good,
  rotate3 hp.size.le hv hv S_good,rotate3 hp.size.le hv S_good hv,
  full_seed S_good jet_good T_good hp.size,seeds_right hp.prime hp.size hp.seeds,
  degreeI,degreeG,Lines.B]
 push_cast
 ring
theorem axis_seed_t(hp:Parent P true):
  mixed P [T,stageBox,stageBox]=88024^2*(degreeJ P+2*Lines.A*degreeG P):=by
 have hv:=jet_good.mul (S_good.pow 3120000)
 rw[Iris71.Certificate.Corridor.Section.full_face,full_seed T_good hv T_good hp.size,
  rotate3 hp.size.le hv T_good T_good,rotate3 hp.size.le T_good T_good hv,
  axis_zero hp hv,axis_zero hp T_good,
  rotate3 hp.size.le hv hv T_good,rotate3 hp.size.le hv T_good hv,
  full_seed T_good jet_good S_good hp.size,
  rotate3 hp.size.le S_good T_good S_good,rotate3 hp.size.le T_good S_good S_good,
  seeds_left hp.prime hp.size hp.seeds,axis_cross hp,
  degreeJ,degreeG,Lines.A]
 push_cast
 ring
end Iris71.Geo
end
end
/- AtlasAxisIndex71 -/
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open scoped Classical Pointwise
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:Decoders}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:Catalog}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→Dual.Sheet}{cv:κ→ Curve}
theorem axis_subset : «Y» ≤ stageBox := by
 intro f hf
 obtain⟨h₁,h₂,h₃⟩:=(box_mem slots).mp hf
 apply(box_mem slots).mpr
 exact⟨h₁,h₂,fun i=>(h₃ i).trans (by fin_cases i<;>exact Nat.zero_le _)⟩
theorem axis_double(hp:Parent P true):
  2*88024*degreeG P≤ mixed P [S*T,S*T,stageBox]:=by
 have hd:=hp.size.le
 have hg:=S_good.mul T_good
 have he:=mixed_mono (repeat_pair hg hg) hd jet_good (show Good stageBox from padded_good ..)
  axis_subset
 rw[rotate3 hd jet_good hg hg,rotate3 hd (show Good stageBox from padded_good ..) hg hg] at he
 apply le_trans _ he
 rw[mixed_mul (repeat_pair hg jet_good) hd S_good T_good,rotate3 hd S_good hg jet_good,
  rotate3 hd T_good hg jet_good,mixed_mul (repeat_pair jet_good S_good) hd S_good T_good,
  mixed_mul (repeat_pair jet_good T_good) hd S_good T_good,
  rotate3 hd T_good jet_good S_good,rotate3 hd S_good jet_good T_good,axis_cross hp,degreeG]
 linarith only[mixed_nonneg (I:=P) ((repeat_pair jet_good S_good).cons S_good) hd,
  mixed_nonneg (I:=P) ((repeat_pair jet_good T_good).cons T_good) hd]
def thirdJet (P : Ideal R) : ℚ := mixed P [«Y»,«Y»,«Y»]/88024^3
theorem axis_index(hp:Parent P true)(h:0≤degreeG P):
  thirdJet P*(2*degreeG P) ≤
   (degreeI P+degreeJ P+2*(Lines.A+Lines.B)*degreeG P)^2:=by
 have hv:Good stageBox:=padded_good ..
 have he:=prime_index hp.prime hv (S_good.mul T_good) (padded_coords slots Ω Atlas71.Physical.Revised.limits)
  (n:=1) hp.size
 change mixed P [stageBox,stageBox,stageBox]*mixed P [S*T,S*T,stageBox] ≤
  mixed P [S*T,stageBox,stageBox]^2 at he
 rw[mixed_mul (repeat_pair hv hv) hp.size.le S_good T_good,
  axis_seed_s hp,axis_seed_t hp] at he
 have hm:=deg_mono P jet_good hv axis_subset
 rw[deg,deg,hp.size] at hm
 have hl:=mul_le_mul hm (axis_double hp) (by positivity)
  (mixed_nonneg ((repeat_pair hv hv).cons hv) hp.size.le)
 change mixed P [«Y»,«Y»,«Y»] * _ ≤ mixed P [stageBox,stageBox,stageBox] * _ at hl
 unfold thirdJet
 linarith only[he,hl]
end Iris71.Geo
end
end
/- AtlasAxisSeed71 -/
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open scoped Classical Pointwise
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:Decoders}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:Catalog}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→Dual.Sheet}{cv:κ→ Curve}
theorem axis_dependent(hp:P.IsPrime)(hd:dim P=2)(hi:seedIdeal P≠ ⊥):
  surfaceN P=0:=by
 let π:MvPolynomial (Fin 2) Ω →ₐ[Ω] R:=MvPolynomial.rename (seedSlot slots)
 let W (i:Fin 2):=varied Ω (MvPolynomial.X i:MvPolynomial (Fin 2) Ω)
 have hw (i:Fin 2):Good (W i):=varied_good _
 have ht:(seedIdeal P).IsPrime:=hp.comap _
 have hv:=dim_strict (show(⊥ : Ideal (MvPolynomial (Fin 2) Ω)).IsPrime from inferInstance)
  (bot_lt_iff_ne_bot.mpr hi) ht.ne_top
 rw[dim_zero_ideal,Fintype.card_fin] at hv
 have hl:ProperList [W 0,W 1]:=
  ((show ProperList [] from by simp[ProperList]).cons (hw 1)).cons (hw 0)
 have he:=projection_drop hp π _ hl hd.le hv
 have eq (i:Fin 2):carry π (W i)=varied Ω (MvPolynomial.X (seedSlot slots i):R):=by
  unfold carry W varied π
  rw[Submodule.map_span]
  simp only[Set.image_insert_eq,Set.image_singleton,AlgHom.toLinearMap_apply,
   map_one,MvPolynomial.rename_X]
 simp only[List.map_cons,List.map_nil,eq] at he
 rw[surfaceN,S_varied,T_varied]
 exact he
theorem axis_edges(hp:P.IsPrime)(hd:dim P=2)(hi:seedIdeal P≠ ⊥):
  edgeCost S P 1=surfaceH P∧edgeCost T P 1=surfaceJ P:=by
 have hs:mixed P [S,S]=0:=by rw[S_varied,square_null hp hd.le]
 have ht:mixed P [T,T]=0:=by rw[T_varied,square_null hp hd.le]
 have hn:mixed P [S,T]=0:=axis_dependent hp hd hi
 have hn':mixed P [T,S]=0:=
  (mixed_perm (repeat_pair T_good S_good) hd.le (List.Perm.swap _ _ _)).trans hn
 simp only[edgeCost,List.replicate_succ,List.replicate_zero,pow_one,surfaceH,surfaceJ]
 constructor
 · rw[other_face,single_seed S_good (jet_good.mul (T_good.pow _)) S_good hd,
    mixed_plus (proper1 S_good) hd.le jet_good T_good,hs,hn',mul_zero,mul_zero,add_zero,add_zero]
 rw[Iris71.Certificate.Corridor.Section.full_face,single_seed T_good (jet_good.mul (S_good.pow _)) T_good hd,
  mixed_plus (proper1 T_good) hd.le jet_good S_good,ht,hn,mul_zero,mul_zero,add_zero,add_zero]
end Iris71.Geo
end
end
/- AtlasAxisArea71 -/
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open scoped Classical Pointwise
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:Decoders}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:Catalog}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→Dual.Sheet}{cv:κ→ Curve}
def secondJet (P : Ideal R) : ℚ := mixed P [«Y»,«Y»]/88024^2
theorem secondJet_nn(hd:dim P=2):0≤ secondJet P:=
 div_nonneg (mixed_nonneg (repeat_pair jet_good jet_good) hd.le) (by positivity)
theorem axis_area(hp:P.IsPrime)(hd:dim P=2)(hi:seedIdeal P≠ ⊥):
  Iris71.Certificate.Corridor.Section.area5 P 2=secondJet P+2*Lines.A*surfaceH P+2*Lines.B*surfaceJ P:=by
 have hw:Good stageBox:=padded_good ..
 have h₁:=(axis_edges hp hd hi).1
 have h₂:=(axis_edges hp hd hi).2
 simp only[edgeCost,List.replicate_succ,List.replicate_zero,pow_one,surfaceH,surfaceJ] at h₁ h₂
 have he : mixed P [stageBox,stageBox] = mixed P [«Y»,stageBox]+
   3120000*mixed P [S,stageBox]+276800*mixed P [T,stageBox]:=by
  conv_lhs=>arg 2;lhs;rw[Iris71.Certificate.Corridor.Section.full_face]
  rw[mixed_plus (proper1 hw) hd.le (jet_good.mul (S_good.pow _)) T_good,
   mixed_plus (proper1 hw) hd.le jet_good S_good]
  push_cast
  rfl
 have ht : mixed P [«Y»,stageBox] = mixed P [«Y»,«Y»]+3120000*mixed P [«Y»,S]+276800*mixed P [«Y»,T] := by
  rw[Iris71.Certificate.Corridor.Section.full_face,single_seed jet_good (jet_good.mul (S_good.pow _)) T_good hd,
   mixed_plus (proper1 jet_good) hd.le jet_good S_good,
   mixed_perm (repeat_pair S_good jet_good) hd.le (List.Perm.swap _ _ _)]
  push_cast
  rfl
 rw[Iris71.Certificate.Corridor.Section.area5,deg,hd,secondJet,surfaceH,surfaceJ,Lines.A,Lines.B]
 simp only[List.replicate_succ,List.replicate_zero]
 linarith only[he,ht,h₁,h₂]
end Iris71.Geo
end
end
/- AtlasAxisThin71 -/
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open scoped Classical Pointwise
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:Decoders}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:Catalog}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→Dual.Sheet}{cv:κ→ Curve}
def axisBill(u:ℚ)(P:Ideal R):=
 u*Census.p*surfaceH P+surfaceN P+800000*surfaceJ P+38*secondJet P
theorem bill_loss{u:ℚ}(hd:dim P=2)(hu:0≤u):
  surfaceLoss P≤axisBill u P:=by
 have hl:=mul_nonneg (mul_nonneg hu (show 0≤Census.p by norm_num[Census.p])) (surfaceH_nn hd.le)
 rw[surfaceLoss,axisBill]
 linarith only[hl,secondJet_nn hd]
theorem axis_thin{u:ℚ}(hu:7≤u)(hp:P.IsPrime)(hd:dim P=2)
  (hi:seedIdeal P≠ ⊥)(hj:surfaceJ P≤3490000)(hz:On g s P Γ):
  (Γ.card:ℚ)≤axisBill u P:=by
 have h₀:0≤axisBill u P:=
  (surfaceLoss_nn hd.le).trans (bill_loss hd (by linarith only[hu]))
 have e:=axis_edges hp hd hi
 have h₁:=surfaceH_nn hd.le
 have h₂:=surfaceJ_nn hd.le
 have h₃:=secondJet_nn hd
 have h₄:=surfaceN_nn hd.le
 have h₅:=mul_le_mul_of_nonneg_right hu h₁
 unfold axisBill Census.p
 by_cases hn:Nonconstant P 3
 · by_cases ht:pEquation∈P
   · rcases Γ.eq_empty_or_nonempty with rfl|⟨v,hv⟩
     · simp only[Finset.card_empty,Nat.cast_zero];exact h₀
     have hm:P≤ stamp g s v:=fun _ hh=>hz v hv _ hh
     have he:=graph_minimum hp (d:=1) hd hn ht hm
     rw[e.2,pow_one] at he
     norm_num[p7000] at he
     linarith only[he,hj]
   have he:=edge_charge hp (d:=1) hd hi ht hz
   rw[e.1,e.2,pow_one] at he
   norm_num[p7000] at he
   linarith only[he,h₁,h₂,h₃,h₄,h₅]
 have hh:=area5_floor hp hd
 rw[axis_area hp hd hi,Lines.A,Lines.B] at hh
 linarith only[hh,single_s hz hn,h₁,h₂,h₃,h₄,h₅]
end Iris71.Geo
end
end
/- AtlasAxisRead71 -/
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open scoped Classical Pointwise
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:Decoders}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:Catalog}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→Dual.Sheet}{cv:κ→ Curve}
variable{J:Ideal R}{Q N D₀:R}
def AxisRead(P:Ideal R)(F:R)(w:ℚ):Prop:=
 ∀Q N D₀,Flow.Probe P F Q N D₀→Q∉P →
  ∀J:Ideal R,J.IsPrime→dim J=2→ P≤J→Q∈J→seedIdeal J= ⊥ →
   ∃k:Bool,Reading (projected k J) w
theorem axis_read_low(hp:Parent P true)(p:PlaneLaw P F d)
  (hx:planeX F≤5)(hy:planeY F=1):
  AxisRead P F (2*degreeG P/θ):=by
 intro Q N D₀ r hn J hj hJ hl hm hi
 have hr:=p.proper hp.prime hp.size hp.seeds r.polar hn hj hJ hl hm (projected_N hj hJ hi false)
 have he:=(p.exactG hp.size).ge
 rw[hy,Nat.cast_one] at hr he
 have h₀:=p.one_le hp.size (by omega)
 have h₁:=hr.low_degree Dual.slope (by exact_mod_cast (show planeX F≤6 by omega)) he
 refine⟨false,reading_value ?_ (h₁.trans (le_add_of_nonneg_right zero_le_one))⟩
 unfold θ
 linarith only[h₀]
theorem axis_read_high(hp:Parent P true)(p:PlaneLaw P F d)(hy:1≤planeY F)
  (hy':2≤planeY F∨4≤planeX F):
  AxisRead P F (degreeG P/Plane.a θ):=by
 intro Q N D₀ r hn J hj hJ hl hm hi
 have hr:=p.proper hp.prime hp.size hp.seeds r.polar hn hj hJ hl hm (projected_N hj hJ hi true)
 refine⟨true,plane_reading hi p.prime (hl p.mem) p.free hy (hr.high Dual.slope ?_ (p.exactG hp.size).ge)⟩
 exact_mod_cast (show 2≤planeY F∨4≤planeX F by omega)
end Iris71.Geo
end
end
/- AtlasAxisRate71 -/
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open scoped Classical Pointwise
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:Decoders}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:Catalog}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→Dual.Sheet}{cv:κ→ Curve}
variable{J:Ideal R}{w u v a b r:ℚ}
structure AxisRate(w u:ℚ):Prop where
 positive:0<101/100*w
 ceiling:101/100*w≤3252
 seven:7≤u
 pay:101/100*w≤reciprocal (72936*(101/100*w))*u
theorem axis_rate(hv:1≤v)(ha:v≤a)(hb:0<b)(hr:7≤r)
  (h₁:101/100*b*a≤3252)
  (h₂:101/100*b≤reciprocal (72936*(101/100*b*a))*r):
  AxisRate (b*v) (r*v):=by
 have h₀:0<v:=by linarith only[hv]
 have hr':0<r:=by linarith only[hr]
 have hl:=mul_le_mul_of_nonneg_left ha (show(0:ℚ)≤101/100*b by positivity)
 rw[mul_assoc (101/100:ℚ) b v] at hl
 refine⟨by positivity,hl.trans h₁,hr.trans (le_mul_of_one_le_right hr'.le hv),?_⟩
 have he:=reciprocal_anti (mul_le_mul_of_nonneg_left hl (by norm_num:(0:ℚ)≤72936))
 rw[←mul_assoc,←mul_assoc _ r]
 rw[←mul_assoc (101/100:ℚ) b v] at he
 exact mul_le_mul_of_nonneg_right (h₂.trans (mul_le_mul_of_nonneg_right he hr'.le)) h₀.le
theorem axis_rate_tall(hv:1≤v)(ha:v≤185):
  AxisRate (v/Plane.a θ) (40*v):=by
 rw[show v/Plane.a θ=1/Plane.a θ*v by ring]
 apply axis_rate hv ha<;>norm_num[Plane.a,θ,reciprocal,max_def,min_def]
theorem axis_rate_low(hv:1≤v)(ha:v≤228):
  AxisRate (2*v/θ) (105*v):=by
 rw[show 2*v/θ=2/θ*v by ring]
 apply axis_rate hv ha<;>norm_num[θ,reciprocal,max_def,min_def]
theorem axis_rate_front(hv:1≤v)(ha:v≤93):
  AxisRate (2*v/θ) (64*v):=by
 rw[show 2*v/θ=2/θ*v by ring]
 apply axis_rate hv ha<;>norm_num[θ,reciprocal,max_def,min_def]
theorem axis_rate_full(hv:1≤v)(ha:v≤82):
  AxisRate (v/Plane.a θ) (34*v):=by
 rw[show v/Plane.a θ=1/Plane.a θ*v by ring]
 apply axis_rate hv ha<;>norm_num[Plane.a,θ,reciprocal,max_def,min_def]
theorem AxisRate.price(r:AxisRate w u)(hc:c.L≤72936)
  {D:Dual.Sheet}(hd:D.Span c (val 101000000*w)):
  D.N*Census.scale≤u*Census.p*D.H:=by
 rw[Dual.Sheet.Span,show val 101000000=101/100 by norm_num[val,Certificate.rat,unit]] at hd
 have hw:=r.positive
 have hp:=r.pay
 have hL:(c.L:ℚ)≤72936:=by exact_mod_cast hc
 have h₁:=reciprocal_anti (mul_le_mul_of_nonneg_right hL hw.le)
 have hu:0≤u:=by linarith only[r.seven]
 have h₂:=hp.trans (mul_le_mul_of_nonneg_right h₁ hu)
 have h₃:0<reciprocal (↑c.L*(101/100*w)):=by
  by_contra! hh
  exact(not_lt_of_ge (h₂.trans (mul_nonpos_of_nonpos_of_nonneg hh hu))) hw
 apply le_of_mul_le_mul_left _ h₃
 rw[←mul_assoc _ D.N _,←mul_assoc _ (u*Census.p) _,←mul_assoc _ u Census.p]
 exact hd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ Census.p_pos.le) D.height)
end Iris71.Geo
end
end
/- AtlasAxisFlat71 -/
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open scoped Classical Pointwise
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:Decoders}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:Catalog}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→Dual.Sheet}{cv:κ→ Curve}
variable{J:Ideal R}{w u:ℚ}{Q N D₀:R}
theorem axis_piece(pk:nae0 g s t h)(tc:Tuning72 c h)(pr:c.L≤72936)(sub:Γ⊆t)
  (hr:AxisRead P F w)(r:AxisRate w u)
  (p:Flow.Probe P F Q N D₀)(hn:Q∉P)
  (hj:J.IsPrime)(hJ:dim J=2)(hl:P≤J)(hm:Q∈J)
  (hj':surfaceJ J≤3490000)(hn':surfaceN J<p7000)
  (Δ:Finset K)(hΔ:Δ⊆Γ)(hz:On g s J Δ):(Δ.card:ℚ)≤axisBill u J:=by
 by_cases hi:seedIdeal J= ⊥
 · obtain⟨k,hk⟩:=hr Q N D₀ p hn J hj hJ hl hm hi
   have hq:=r.price pr
    (hk.flat72 hj hJ hi hj' hn' hz pk tc (hΔ.trans sub) pr r.ceiling)
   change _≤u*Census.p*surfaceH J at hq
   apply(sheet_count J hJ.le Δ.card).trans
   rw[surfaceLoss,axisBill]
   linarith only[hq,secondJet_nn hJ]
 exact axis_thin r.seven hj hJ hi hj' hz
def axisPairSum(L:List (Ideal R))(A B:System):=
 (L.map (fun J=>mixed J [A,B])).sum
theorem axis_list(L:List (Ideal R))(u:ℚ):
  (L.map (axisBill u)).sum =
   u*Census.p*(axisPairSum L «Y» S/88024) + axisPairSum L S T +
    800000*(axisPairSum L «Y» T/88024)+38*(axisPairSum L «Y» «Y»/88024^2) := by
 induction L with
 | nil=>simp[axisPairSum]
 | cons J L ih=>
  simp only[List.map_cons,List.sum_cons,ih]
  simp only[axisBill,axisPairSum,surfaceN,surfaceH,surfaceJ,secondJet,List.map_cons,List.sum_cons]
  ring
end Iris71.Geo
end
end
/- AtlasAxisCuts71 -/
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open scoped Classical Pointwise
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:Decoders}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:Catalog}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→Dual.Sheet}{cv:κ→ Curve}
variable{Q N D₀:R}{k:ℚ}{L:List (Ideal R)}
structure AxisSums(L:List (Ideal R)) (P:Ideal R) (F:R) (k:ℚ):Prop where
 count:axisPairSum L S T≤k*degreeG P
 front : axisPairSum L «Y» S/88024 ≤ k*degreeI P+planeB F*degreeG P
 reverse : axisPairSum L «Y» T/88024 ≤ k*degreeJ P+planeA F*degreeG P
 jets : axisPairSum L «Y» «Y»/88024^2 ≤ k*thirdJet P+planeA F*degreeI P+planeB F*degreeJ P
theorem axis_sums(hp:Parent P true)(r:Flow.Probe P F Q N D₀)(q:Divisor P Q 2 L)
  {v:ℚ}(hx:θ*(planeX F:ℚ)≤v)(hy:(planeY F:ℚ)+1≤v):
  AxisSums L P F (v/θ):=by
 have hd:=hp.size.le
 have hy':(↑(planeY F+1):ℚ)≤v:=by simpa using hy
 have ht (A B:System) (ha:Good A) (hb:Good B):
   axisPairSum L A B ≤ v/θ*(mixed P [«Y»,A,B]/88024)+
    ((planeA F:ℚ)*mixed P [S,A,B]+(planeB F:ℚ)*mixed P [T,A,B]):=
  (q.globals _ _ (repeat_pair ha hb) rfl (budget_good ..) r.polar.budget).trans
   (budget_bound (repeat_pair ha hb) hd hx hy' _ _)
 constructor
 · have hq:=ht S T S_good T_good
   rw[seeds_left hp.prime hp.size hp.seeds,seeds_right hp.prime hp.size hp.seeds,
    mul_zero,mul_zero,zero_add,add_zero] at hq
   exact hq
 · have hq := ht «Y» S jet_good S_good
   rw[edge_square hp.prime hp.size (seed_first hp.seeds) jet_good,rotate3 hd T_good jet_good S_good] at hq
   rw[degreeI,degreeG]
   linarith only[hq]
 · have hq := ht «Y» T jet_good T_good
   rw[axis_zero hp jet_good,rotate3 hd S_good jet_good T_good,axis_cross hp] at hq
   rw[degreeJ,degreeG]
   linarith only[hq]
 have hq := ht «Y» «Y» jet_good jet_good
 rw[rotate3 hd S_good jet_good jet_good,rotate3 hd T_good jet_good jet_good] at hq
 rw[thirdJet,degreeI,degreeJ]
 linarith only[hq]
end Iris71.Geo
end
end
/- AtlasAxisBound71 -/
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open scoped Classical Pointwise
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:Decoders}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:Catalog}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→Dual.Sheet}{cv:κ→ Curve}
structure AxisBounds(P:Ideal R) (F:R):Prop where
 one:1≤degreeG P
 width:degreeG P≤228
 front:0≤degreeI P
 reverse:0≤degreeJ P
 maxI:degreeI P≤1270
 maxJ:degreeJ P≤16480
 seedA:(planeA F:ℚ)≤11800
 paired:(planeA F:ℚ)*degreeG P≤11800*93
 seedB:(planeB F:ℚ)≤183/100*degreeI P
theorem height_axis{b:ℕ}{y:ℚ}(hd:1≤d)
  (h:(2*θ-θ^2)*((d:ℚ)*b)≤y):(b:ℚ)≤183/100*y:=by
 have hb:=Nat.cast_nonneg (α:=ℚ) b
 have hk:=le_mul_of_one_le_left hb (show(1:ℚ)≤d by exact_mod_cast hd)
 unfold θ at h
 linarith only[h,hb,hk]
end Iris71.Geo
end
end
/- AtlasAxisExtra71 -/
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open scoped Classical Pointwise
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:Decoders}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:Catalog}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→Dual.Sheet}{cv:κ→ Curve}
variable{k u:ℚ}{L:List (Ideal R)}
theorem AxisBounds.jets(b:AxisBounds P F)(hp:Parent P true):
  thirdJet P≤161000000:=by
 have h₀:=degreeG_nn hp
 have hl:0≤degreeI P+degreeJ P+2*(Lines.A+Lines.B)*degreeG P:=
  add_nonneg (add_nonneg b.front b.reverse) (mul_nonneg
   (by norm_num[Lines.A,Lines.B]) h₀)
 have hu:degreeI P+degreeJ P+2*(Lines.A+Lines.B)*degreeG P≤17750+89*degreeG P:=by
  rw[Lines.A,Lines.B];linarith only[b.maxI,b.maxJ,h₀,b.width]
 have hh:=(axis_index hp h₀).trans (sq_le_sq' (by linarith only[hl,hu]) hu)
 apply le_of_mul_le_mul_right _ (show 0<2*degreeG P by linarith only[b.one])
 linarith only[hh,mul_le_mul_of_nonneg_right b.width h₀,b.one]
theorem AxisBounds.jets_high(b:AxisBounds P F)(hp:Parent P true)(ht:20≤degreeG P):
  thirdJet P≤90000000:=by
 have h₀:=degreeG_nn hp
 have hl:0≤degreeI P+degreeJ P+2*(Lines.A+Lines.B)*degreeG P:=
  add_nonneg (add_nonneg b.front b.reverse) (mul_nonneg
   (by norm_num[Lines.A,Lines.B]) h₀)
 have hu:degreeI P+degreeJ P+2*(Lines.A+Lines.B)*degreeG P≤17750+89*degreeG P:=by
  rw[Lines.A,Lines.B];linarith only[b.maxI,b.maxJ,h₀,b.width]
 have hh:=(axis_index hp h₀).trans (sq_le_sq' (by linarith only[hl,hu]) hu)
 apply le_of_mul_le_mul_right _ (show 0<2*degreeG P by linarith only[b.one])
 linarith only[hh,mul_le_mul_of_nonneg_right b.width h₀,b.one,ht]
structure AxisExtra(L:List (Ideal R)):Prop where
 count:axisPairSum L S T≤20520
 reverse : axisPairSum L «Y» T/88024 ≤ 3490000
 jets : axisPairSum L «Y» «Y»/88024^2 ≤ 14700000000
theorem AxisSums.extra(h:AxisSums L P F k)(b:AxisBounds P F)
  (hp:Parent P true)(hk:0≤k)(hr:k≤90∨k≤144∧20≤degreeG P∧degreeG P≤46):AxisExtra L:=by
 have hs:(planeB F:ℚ)≤2330:=by linarith only[b.seedB,b.maxI]
 rcases hr with hk'|⟨hk',ht,hw⟩
 · constructor
   · exact h.count.trans ((mul_le_mul hk' b.width (degreeG_nn hp) (by norm_num)).trans (by norm_num))
   · linarith only[h.reverse,mul_le_mul hk' b.maxJ b.reverse (by norm_num),
      b.paired]
   linarith only[h.jets,mul_le_mul hk' (b.jets hp)
    (show 0≤thirdJet P from div_nonneg
     (mixed_nonneg ((repeat_pair jet_good jet_good).cons jet_good) hp.size.le) (by norm_num)) (by norm_num),
    mul_le_mul b.seedA b.maxI b.front (by norm_num),mul_le_mul hs b.maxJ b.reverse (by norm_num)]
 · constructor
   · exact h.count.trans ((mul_le_mul hk' hw (degreeG_nn hp) (by norm_num)).trans (by norm_num))
   · linarith only[h.reverse,mul_le_mul hk' b.maxJ b.reverse (by norm_num),
      b.paired]
   linarith only[h.jets,mul_le_mul hk' (b.jets_high hp ht)
    (show 0≤thirdJet P from div_nonneg
     (mixed_nonneg ((repeat_pair jet_good jet_good).cons jet_good) hp.size.le) (by norm_num)) (by norm_num),
    mul_le_mul b.seedA b.maxI b.front (by norm_num),mul_le_mul hs b.maxJ b.reverse (by norm_num)]
theorem AxisExtra.total(e:AxisExtra L)(h:AxisSums L P F k)(hu:0≤u):
  (L.map (axisBill u)).sum ≤
   u*Census.p*(k*degreeI P+planeB F*degreeG P)+3500000000000:=by
 rw[axis_list]
 linarith only[e.count,e.reverse,e.jets,
  mul_le_mul_of_nonneg_left h.front (mul_nonneg hu Census.p_pos.le)]
end Iris71.Geo
end
end
/- AtlasAxisSum71 -/
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open scoped Classical Pointwise
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:Decoders}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:Catalog}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→Dual.Sheet}{cv:κ→ Curve}
variable{w u v:ℚ}{L:List (Ideal R)}{J:Ideal R}
theorem AxisExtra.piece(a:AxisExtra L)(hd:∀J∈L,dim J=2)(hj:J∈L):
  surfaceJ J≤3490000∧surfaceN J<p7000:=by
 constructor
 · have h₀ := list_bound (f:=fun C => mixed C [«Y»,T]) hj
    (fun C hc=>mixed_nonneg (repeat_pair jet_good T_good) (hd C hc).le)
   exact(div_le_div_of_nonneg_right h₀ (by norm_num:(0:ℚ)≤88024)).trans a.reverse
 have h₀:=list_bound (f:=fun C=>mixed C [S,T]) hj
  (fun C hc=>mixed_nonneg (repeat_pair S_good T_good) (hd C hc).le)
 exact(h₀.trans a.count).trans_lt (by norm_num[p7000])
theorem axis_sum(hp:Parent P true)(pk:nae0 g s t h)(tc:Tuning72 c h)
  (pr:c.L≤72936)(sub:Γ⊆t)(onP:On g s P Γ)
  (p:PlaneLaw P F d)(hy:1≤planeY F)(hn:ParentProbe P F)
  (b:AxisBounds P F)(hr:AxisRead P F w)(r:AxisRate w u)
  (hx:θ*(planeX F:ℚ)≤v)(hy':(planeY F:ℚ)+1≤v)(hv:v/θ≤90∨v/θ≤144∧20≤degreeG P∧degreeG P≤46):
  (Γ.card:ℚ)≤u*Census.p*(v/θ*degreeI P+planeB F*degreeG P)+3500000000000:=by
 obtain⟨Q,N,D₀,a,hn⟩:=hn hy
 obtain⟨L,hL⟩:=proper_cut hp.prime hn (show dim P=2+1 from hp.size)
 have hs:=axis_sums hp a hL hx hy'
 have h₀:0≤v:=by linarith only[hy',Nat.cast_nonneg (α:=ℚ) (planeY F)]
 have he:=hs.extra b hp (div_nonneg h₀ θ_pos.le) hv
 apply le_trans _ (he.total hs (by linarith only[r.seven]))
 have hl:=div_sum hL hp.prime hp.size hn onP
  (fun x hx'=>a.eval p.free g s x (onP x hx' _ p.mem)) (x:=1) zero_le_one
  (price:=axisBill u)
 rw[one_mul] at hl
 apply hl
 intro J hJ Δ hΔ hz
 obtain⟨hj,hj₁,hj₂,hj₃⟩:=hL.has J hJ
 obtain⟨ht,hk⟩:=he.piece (fun M hM=>(hL.has M hM).2.2.2) hJ
 rw[one_mul]
 exact axis_piece pk tc pr sub hr r a hn hj hj₃ hj₁ hj₂ ht hk Δ hΔ hz
end Iris71.Geo
end
end
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual
open scoped Classical
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}{E:ℚ}
structure Fence72(r:Entry) (P:Ideal R) (E:ℚ):Prop where
 par:Parent P true
 size:10751/1000≤E
 degree:r.G=E*degreeG P
 front:E*degreeI P=4*Lines.B*(r.H-r.G/2)
 back:E*degreeJ P=4*Lines.A*(r.J-r.G/2)
 left:r.H≤1460
 right:r.J≤1460
 wide:1595/100≤E∨(r.H≤207∧r.J≤207 ∧
  (Iris71.Geo.Classified .full P→ r.G≤75)∧(Iris71.Geo.Classified .front P→ r.H≤64))
 full:Iris71.Geo.Classified .full P→ r.G≤365
 first:Iris71.Geo.Classified .front P→ r.H≤640
 second:Iris71.Geo.Classified .back P→ r.J≤640
namespace Fence72
variable(a:Fence72 r P E)
include a
theorem bound(hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d)(hy:1≤planeY F):
  AxisBounds P F∧planeA F≤11000∧planeB F≤2000∧degreeG P≤185:=by
 have ha:=height_axis p.pos (p.lowerJ a.par.prime a.par.size hv)
 have hb:=height_axis p.pos (p.lowerI a.par.prime a.par.size hv)
 have hi:0≤degreeI P:=by linarith only[hb,Nat.cast_nonneg (α:=ℚ) (planeB F)]
 have hj:0≤degreeJ P:=by linarith only[ha,Nat.cast_nonneg (α:=ℚ) (planeA F)]
 have hg:=p.one_le a.par.size hy
 have h₀:0≤degreeG P:=by linarith only[hg]
 have hd:=a.degree
 have h₁:=a.front
 have h₂:=a.back
 norm_num[Lines.A,Lines.B] at h₁ h₂
 have hl:degreeG P≤185∧degreeI P≤1270∧degreeJ P≤16480:=by
  rcases a.wide with he|⟨hh,hj',_⟩
  · have hs:=mul_le_mul_of_nonneg_right he h₀
    have ht:=mul_le_mul_of_nonneg_right he hi
    have hu:=mul_le_mul_of_nonneg_right he hj
    constructor
    · linarith only[ht,h₁,a.left,hd,hs,hi]
    constructor
    · linarith only[ht,h₁,a.left,hd,hs,h₀]
    linarith only[hu,h₂,a.right,hd,hs,h₀]
  have hs:=mul_le_mul_of_nonneg_right a.size h₀
  have ht:=mul_le_mul_of_nonneg_right a.size hi
  have hu:=mul_le_mul_of_nonneg_right a.size hj
  constructor
  · linarith only[ht,h₁,hh,hd,hs,hi]
  constructor
  · linarith only[ht,h₁,hh,hd,hs,h₀]
  linarith only[hu,h₂,hj',hd,hs,h₀]
 have hm:(planeA F:ℚ)≤11000∧(planeA F:ℚ)*degreeG P≤11800*93:=by
  by_cases h:500≤planeA F
  · have hx:(planeA F:ℚ)≤11000∧degreeG P≤93:=by
     rcases a.wide with he|⟨_,hj',_⟩
     · have hs:=mul_le_mul_of_nonneg_right he h₀
       have hu:=mul_le_mul_of_nonneg_right he hj
       constructor<;>linarith only[hu,h₂,a.second (p.back h),hd,hs,h₀,hj,ha]
     have hs:=mul_le_mul_of_nonneg_right a.size h₀
     have hu:=mul_le_mul_of_nonneg_right a.size hj
     constructor<;>linarith only[hu,h₂,hj',hd,hs,h₀,hj,ha]
    exact⟨hx.1,(mul_le_mul hx.1 hx.2 h₀ (by norm_num)).trans (by norm_num)⟩
  have hz:(planeA F:ℚ)≤500:=by exact_mod_cast (show planeA F≤500 by omega)
  exact⟨hz.trans (by norm_num),(mul_le_mul hz hl.1 h₀ (by norm_num)).trans (by norm_num)⟩
 refine⟨⟨hg,hl.1.trans (by norm_num),hi,hj,hl.2.1,hl.2.2,hm.1.trans (by norm_num),hm.2,hb⟩,
  by exact_mod_cast hm.1,?_,hl.1⟩
 by_cases h:18≤planeB F
 · have hs:=mul_le_mul_of_nonneg_right a.size h₀
   have ht:=mul_le_mul_of_nonneg_right a.size hi
   have hf:=a.first (p.front hy (.inl ⟨hy.trans p.xy,h⟩))
   have hu:(planeB F:ℚ)≤2000:=by linarith only[hb,hf,h₁,ht,hd,hs,h₀]
   exact_mod_cast hu
 omega
end Fence72
end Iris71.Certificate.Corridor.Section
end
end
/- AtlasAxisRoom71 -/
section
set_option maxHeartbeats 1320000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:Decoders}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:Catalog}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→ Sheet}{cv:κ→ Curve}
variable{a b v u k i y:ℚ}
structure AxisRoom(v i y:ℚ):Prop where
 one:1≤v
 front:0≤ i
 spare:149/20*v≤y
 price:i≤17/20*(y-149/20*v)
theorem AxisRoom.low(q:AxisRoom v i y):7≤y:=
 by linarith only[q.one,q.spare]
theorem AxisRoom.prod(q:AxisRoom v i y):v*i≤29/1000*y^2:=by
 have hv:0≤v:=by linarith only[q.one]
 linarith only[mul_le_mul_of_nonneg_left q.price hv,sq_nonneg (y-149/10*v),sq_nonneg y]
theorem axis_base(hv:1≤v)(hy:10751/2000*v≤y)
  (hi:i≤1171/1000*(y-10751/2000*v))(hb:b≤18)
  (h:u*Census.scale≤40*v*Census.p*(2/θ*i+b*v)+3500000000000):
  u≤val 8400*(y+35)*y:=by
 have hv':0≤v:=by linarith only[hv]
 have hy':0≤y:=by linarith only[hv,hy]
 have hm:2/θ*i+b*v≤714/100*y-203/10*v:=by
  rw[θ];linarith only[mul_le_mul_of_nonneg_right hb hv',hy,hi,hv']
 have hp:=mul_le_mul_of_nonneg_left hm hv'
 norm_num[val,Certificate.rat,unit,Census.p,Census.scale] at h ⊢
 linarith only[h,hp,sq_nonneg (714*y-4060*v),hy,hv,(show(50:ℚ)≤2*y^2 by nlinarith only[hv,hy])]
theorem axis_short(hv:1≤v)(hv':v≤12)(hy:10751/2000*v≤y)
  (hi:i≤1171/1000*(y-10751/2000*v))(hn:0≤ i)(hb:b≤183/100*i)(hk:k≤25)
  (h:u*Census.scale≤34*v*Census.p*(k*i+b*v)+3500000000000):
  u≤val 6000000*y:=by
 have hv₀:0≤v:=by linarith only[hv]
 have hm:k*i+b*v≤47*i:=by
  have h₀:=mul_le_mul_of_nonneg_right hb hv₀
  linarith only[mul_le_mul_of_nonneg_right hk hn,h₀,mul_le_mul_of_nonneg_right hv' hn,hn]
 have hp:=mul_le_mul hm hv' hv₀ (by linarith only[hn])
 norm_num[val,Certificate.rat,unit,Census.p,Census.scale] at h ⊢
 linarith only[h,hp,hy,hi,hv]
end Iris71.Geo
end
end
/- AtlasAxisHeavy71 -/
section
set_option maxHeartbeats 1320000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:Decoders}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:Catalog}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→ Sheet}{cv:κ→ Curve}
variable{a b v u k i y n x:ℚ}
theorem axis_heavy(q:AxisRoom v i y)(hx:y≤x)
  (h:n*Census.scale≤u*v*Census.p*(k*i+b*v)+3500000000000)
  (h₁:u*(k*i+b*v)≤(380+167*v)*i):
  n≤val 157*(x+38)^2*y:=by
 have hv:0≤v:=by linarith only[q.one]
 have hy:0≤y:=by linarith only[q.low]
 have ht:380+167*v≤45/2*(x+38)-470:=by linarith only[q.spare,hx,hv]
 have hp:=mul_le_mul_of_nonneg_left h₁ hv
 have h₂:=mul_le_mul ht q.prod (mul_nonneg hv q.front) (by linarith only[hx,hy])
 have h₃:y^2≤(x+38)*y:=by
  linarith only[mul_le_mul_of_nonneg_right hx hy,hy]
 have h₄:=mul_le_mul_of_nonneg_left h₃ (by linarith only[hx,hy]:0≤x+38)
 have h₅:14175≤(x+38)^2*y:=by
  have hh:(45:ℚ)≤x+38:=by linarith only[q.low,hx]
  have he:(45:ℚ)^2≤(x+38)^2:=sq_le_sq' (by linarith only[hh]) hh
  exact(show(14175:ℚ)≤45^2*7 by norm_num).trans
   (mul_le_mul he q.low (by norm_num) (sq_nonneg _))
 norm_num[val,Certificate.rat,unit,Census.p,Census.scale] at h ⊢
 linarith only[h,hp,h₂,h₄,h₅,show(49:ℚ)≤y^2 by nlinarith only[q.low]]
theorem AxisRoom.medium(q:AxisRoom v i y)(hb:b≤183/100*i)
  (h:n*Census.scale≤34*v*Census.p*(2/θ*i+b*v)+3500000000000)(hx:y≤x):
  n≤val 157*(x+38)^2*y:=by
 apply axis_heavy q hx h
 have hv:0≤v:=by linarith only[q.one]
 rw[θ]
 linarith only[q.front,mul_le_mul_of_nonneg_right q.one q.front,mul_le_mul_of_nonneg_right hb hv,mul_nonneg hv q.front]
theorem AxisRoom.large(q:AxisRoom v i y)(hb:b≤183/100*i)
  (h:n*Census.scale≤34*v*Census.p*((v+1)/θ*i+b*v)+3500000000000)(hx:y≤x):
  n≤val 157*(x+38)^2*y:=by
 apply axis_heavy q hx h
 have hv:0≤v:=by linarith only[q.one]
 rw[θ]
 linarith only[q.front,mul_le_mul_of_nonneg_right hb hv,mul_nonneg hv q.front]
end Iris71.Geo
end
end
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section.Fence72
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual
open scoped Classical
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}{E:ℚ}
variable{g:Decoders}{w:K}{t Γ:Finset K}{h:ℕ}{φ:Phase}
theorem proper(a:Fence72 r P E)(hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d)
  (hy:1≤planeY F)(hx:planeY F=1→4≤planeX F)(hn:ParentProbe P F)
  (pk:nae0 g w t h)(tc:Tuning72 φ h)(pr:φ.L≤72936)
  (sub:Γ⊆t)(hon:On g w P Γ)(cnt:r.N*Census.scale≤Γ.card)
  (high:val 6000000*r.H<r.N):
  (r.N≤val 8400*(r.H+35)*r.H) ∨
  ((Iris71.Geo.Classified .full P∨Iris71.Geo.Classified .front P) ∧
   ∀x≥r.H,r.N≤val 157*(x+38)^2*r.H):=by
 obtain⟨b,_,_,ht⟩:=a.bound hv p hy
 have hf:=a.front
 norm_num[Lines.B] at hf
 have hg:=a.degree
 have h₀:0≤degreeG P:=by linarith only[b.one]
 have h₁:=mul_le_mul_of_nonneg_right a.size h₀
 have h₂:=mul_le_mul_of_nonneg_right a.size b.front
 have hm:10751/2000*degreeG P≤r.H:=by linarith only[hf,hg,h₁,h₂,b.front]
 have he:degreeI P≤1171/1000*(r.H-10751/2000*degreeG P):=by
  linarith only[hf,hg,h₁,h₂,b.front]
 have room' (h:1595/100≤E):AxisRoom (degreeG P) (degreeI P) r.H:=by
  have hs:=mul_le_mul_of_nonneg_right h h₀
  have hu:=mul_le_mul_of_nonneg_right h b.front
  refine⟨b.one,b.front,?_,?_⟩<;>linarith only[hf,hg,hs,hu,h₀,b.front]
 have rd:=axis_read_high a.par p hy (by by_cases hf:planeY F=1<;>[exact .inr (hx hf);omega])
 by_cases h:2≤planeY F∨6≤planeX F
 · have hc:=p.full (h.imp_right fun u=>Or.inl ⟨hy,u⟩)
   have hv':degreeG P≤23:=by
    rcases a.wide with he'|hs
    · linarith only[mul_le_mul_of_nonneg_right he' h₀,a.full hc,hg]
    linarith only[h₁,hg,hs.2.2.1 hc]
   have hfc:=p.fee_le a.par.size
   have hy':=(Dual.slope.le_fee (by exact_mod_cast p.xy)).trans hfc
   have hx':θ*(planeX F:ℚ)≤degreeG P+1:=by
    unfold Plane.fee at hfc
    linarith only[hfc,mul_nonneg (sub_nonneg.mpr Dual.slope.lt.le) (Nat.cast_nonneg (α:=ℚ) (planeY F))]
   have hk:(degreeG P+1)/θ≤90:=by rw[θ];linarith only[hv']
   have hs:=cnt.trans (axis_sum a.par pk tc pr sub hon p hy hn b rd (axis_rate_full b.one (hv'.trans (by norm_num))) hx' (add_le_add hy' le_rfl) (Or.inl hk))
   rcases a.wide with h₃|h₃
   · exact .inr ⟨.inl hc,fun _ h=>(room' h₃).large b.seedB hs h⟩
   have hu:degreeG P≤7:=by linarith only[h₁,hg,h₃.2.2.1 hc]
   exact(not_le.mpr high (axis_short b.one (by linarith only[hu]) hm he b.front b.seedB
    (by unfold θ;linarith only[hu]) hs)).elim
 have hx':θ*(planeX F:ℚ)≤2:=by
  unfold θ
  linarith only[show(planeX F:ℚ)≤5 by exact_mod_cast (show planeX F≤5 by omega)]
 have hy':(planeY F:ℚ)+1≤2:=by rw[show planeY F=1 by omega];norm_num
 have hk:2/θ≤90:=by norm_num[θ]
 by_cases hb:planeB F≤18
 · exact .inl (axis_base b.one hm he (by exact_mod_cast hb)
    (cnt.trans (axis_sum a.par pk tc pr sub hon p hy hn b rd (axis_rate_tall b.one ht) hx' hy' (Or.inl hk))))
 have hc:=p.front hy (.inl ⟨hy.trans p.xy,by omega⟩)
 have hv':degreeG P≤82:=by
  rcases a.wide with he'|hs
  · linarith only[(room' he').spare,a.first hc,mul_le_mul_of_nonneg_right he' h₀,
     hg,hf,h₂,b.front]
  linarith only[hm,hs.2.2.2 hc]
 have hs:=cnt.trans (axis_sum a.par pk tc pr sub hon p hy hn b rd (axis_rate_full b.one hv') hx' hy' (Or.inl hk))
 rcases a.wide with h₃|h₃
 · exact .inr ⟨.inr hc,fun _ h=>(room' h₃).medium b.seedB hs h⟩
 exact(not_le.mpr high (axis_short b.one (by linarith only[hm,h₃.2.2.2 hc]) hm he b.front b.seedB
  (by norm_num[θ]) hs)).elim
end Iris71.Certificate.Corridor.Section.Fence72
end
end
end
section
set_option maxRecDepth 58000
set_option maxHeartbeats 300000000
section
set_option maxHeartbeats 3600000
set_option maxRecDepth 28000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Dual (Family)
open scoped Classical
variable{P:Ideal R}{F:R}{d:ℕ}
variable{E:ℚ}{D:Certificate.Interval.Terms E}
theorem second_grows(F:R):secondPane.rate F≤ secondProjection.rate F:=by
 rw[second_eq,Projection.rate,seed_wt]
 change _≤3/4*intrinsic F+(planeA F:ℚ)*88024/(4*((3119999:ℕ)+1:ℚ))
 apply add_le_add le_rfl
 rw[show(planeA F:ℚ)/(4*Dual.A)=(planeA F:ℚ)*(1/(4*Dual.A)) by ring,
  mul_div_assoc]
 exact mul_le_mul_of_nonneg_left (by norm_num[Dual.A]) (Nat.cast_nonneg _)
def na1I(v:Family)(P:Ideal R):=naJ6 v P∧(v= .back→ Classified .back P)
theorem na1I.screens{v:Family}(hv:na1I v P)
  (g:D.g.Y=topRate)(h:D.h.Y=halfTop):
  (v.strongG→ baseProjection.Screen D.g P) ∧
  (v.strongH→firstProjection.lens.Screen D.h P) ∧
  (v.strongJ→secondProjection.lens.Screen D.h P):=by
 cases v with
 | full=>
  have f:Classified .full P:=hv.1
  rcases f with he|⟨F,d,q,ht⟩
  · contradiction
  exact⟨fun _=>⟨F,d,q,g.le.trans ht⟩,
   fun _=>⟨F,d,q,h.le.trans ((top_half (l:=firstPane) ht).trans (first_grows F))⟩,
   fun _=>⟨F,d,q,h.le.trans ((top_half (l:=secondPane) ht).trans (second_grows F))⟩⟩
 | front=>
  have f:Classified .front P:=hv.1
  rcases f with he|⟨F,d,q,ht⟩
  · contradiction
  exact⟨by simp[Family.strongG],fun _=>⟨F,d,q,h.le.trans (le_trans ht (first_grows F))⟩,
   by simp[Family.strongJ]⟩
 | back=>
  rcases hv.2 rfl with he|⟨F,d,q,ht⟩
  · contradiction
  exact⟨by simp[Family.strongG],by simp[Family.strongH],
   fun _=>⟨F,d,q,h.le.trans (le_trans ht (second_grows F))⟩⟩
 | weak | base=>simp[Family.strongG,Family.strongH,Family.strongJ]
variable{G C M:ℕ}{N:Net Ω (Fin 5)}{tab:Layers (Dual.val M)}
variable{z s c b Q:ℚ}{κ:Type}{I:Finset κ}{w t n:κ→ℚ}{U:Motion}
theorem WindowSurvey.tightRight(ss:WindowSurvey N G C E tab)
  (hp:EitherPane N C tab z s c b Q)
  (h:secondProjection.lens.TightSource N C U tab I w t n):
  U.Timed (secondProjection.lens.cutoff U) 5 tab I w t n z s c b Q:=by
 refine⟨h.nonneg,h.time,h.price,?_,h.sectioned
  ⟨orderT,alignT,rfl⟩ ss.box ss.massWitness,ss.clockSlices hp,by intro hmode;contradiction⟩
 intro J hJ hpos i hi hR
 rcases hp with hp | hp
 · obtain⟨j,d,f,hj,he,q,u,hc⟩:=ss.reverseSynchronized hi hR
   exact⟨u.four,q.four.toResidual3,hp.old i hi hR j f hj he u,.right q.four hc,
    h.layer J hJ hpos i hi hR j d hj he q⟩
 · obtain⟨j,d,hj,he,u⟩:=ss.right.layer i hi hR
   exact⟨u.four,u.four.toResidual3,hp.old i hi hR j d hj he u,.same u.four,
    h.layer J hJ hpos i hi hR j d hj he u⟩
end Iris71.Geo
end
end
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Geo Iris71.Dual
open scoped Classical
def AtTick(M:ℕ)(i:Bin)(p:Sheet)(F:Motion)(cut:ℚ)(mode:ℕ)
  (a:Span→ℕ)(factor:ℕ)(xx:ℕ→ℕ):Prop:=
 ∀{L:Layers (value M)} {I:Finset (Ideal R)} {w t n:Ideal R→ℚ},
  PayTable L 8192 100000000 (maxClock i xx) →
  F.Timed cut mode L I w t n (value 215000) (value i.gap) (value (i.stop-215000))
   (value 170000) (rat 200 i.lo) →
  ∀j≤p.n,a (p.row j)<factor*(p.row j).C →
   AtMass I w t (value (a (p.row j))) (value (p.tick j+1))
def OuterTick(M:ℕ)(i:Bin)(p:Sheet)(E:ℚ)(xx:ℕ→ℕ):Prop:=
 ∀{L:Layers (value M)} {I:Finset (Ideal R)} {w t:Ideal R→ℚ},
  PayTable L 8192 100000000 (maxClock i xx) →
  CoarseSource L (value 215000) (value i.gap) (E*Dual.V) I w t →
  ∀j≤p.n,AtMass I w t (value (p.row j).C) (value (p.tick j+1))
def backMotion(q:Motion):Motion:={q with gain:=1000/1000}
theorem AtTick.reverse{M:ℕ}{i:Bin}{p:Sheet}{F:Motion}{xx:ℕ→ℕ}
  (h:AtTick M i p F (firstProjection.lens.cutoff F) 5 Span.H 1 xx)
  (hone:F.gain=1000/1000):
  AtTick M i p (backMotion F) (secondProjection.lens.cutoff (backMotion F)) 5 Span.J 1 xx:=by
 have eq:backMotion F=F:=by unfold backMotion;rw[←hone]
 rw[eq]
 intro L I w t n hp ht j hj hh
 have hj':(p.row j).H≤(p.row j).J:=le_max_left _ _
 exact(h hp ht j hj (lt_of_le_of_lt hj' hh)).mono (val_le.mpr hj') le_rfl
structure TickBook{E:ℚ} (M:ℕ) (i:Bin) (p:Sheet)
  (a b:Iris71.Certificate.Interval.Terms E)(xx:ℕ→ℕ):Prop where
 highG:b.g.Y=topRate
 highH:b.h.Y=halfTop
 fg:b.g.f=3/100
 fh:b.h.f=303/10000
 budget:b.g.A=a.g.A
 limit:b.g.L=a.g.L
 full:AtTick M i p b.g (baseProjection.cutoff b.g) 3 Span.G 2 xx
 strong:AtTick M i p b.h (firstProjection.lens.cutoff b.h) 5 Span.H 1 xx
 reverse:AtTick M i p (backMotion b.h) (secondProjection.lens.cutoff (backMotion b.h))
  5 Span.J 1 xx
 weak:AtTick M i p a.g (baseProjection.cutoff a.g) 3 Span.g 2 xx
 half:AtTick M i p a.h (firstProjection.lens.cutoff a.h) 5 Span.h 1 xx
 outer:OuterTick M i p E xx
theorem Trail.atTick{M d h:ℕ}{i:Bin}{p:Sheet}
  {v:Trail}{rt pt xx:ℕ→ℕ}{u:Span→ℕ}
  {F:Motion}{cut:ℚ}{cfg:DualRate}{mode:ℕ}
  (hi:i.check=true)(hD:d=if mode=3 then 2 else 3)
  (hR:Roots 8192 100000000 (d+1) rt pt)
  (hC:cfg.Valid F 100000000 cut)(audit:v.test i M d u h cfg rt pt xx p=true):
  AtTick M i p F cut mode u h xx:=by
 intro L I w t N hx H j hj hcap
 simp only[Trail.test,Bool.and_eq_true] at audit
 obtain⟨hc,hx₀⟩:=audit
 have hit:=allN_eq.mp hx₀ j (Nat.lt_succ_of_le hj)
 rw[ite_eq_left hcap] at hit
 obtain⟨hs,hδ,hδs⟩:=span_limits hi
 exact Ribbon.Store.pay (m:=config i d) H hD hs hδ hδs hR hx hC hc hit
theorem Bundle72.onOuter{E:ℚ}{a:Interval.Terms E}{i:Bin}{p:Sheet}
  {M:ℕ}{xx:ℕ→ℕ}{v:Bundle72}(h:v.outer M i p a.hl xx=true):
  OuterTick M i p E xx:=by
 intro L I w t hx H j hj
 have hit:=allN_eq.mp h j (Nat.lt_succ_of_le hj)
 simp only[Bool.and_eq_true] at hit
 obtain⟨hz,hp⟩:=hit
 rw[←a.hc.heavy,←a.hc.volume] at H
 have hw:=Ribbon.Store.payOuter H Ribbon.Store.average hx a.hv hp
 exact fun J hJ hpos hmass=>
  (val_le.mpr (of_decide_eq_true hz)).trans (hw J hJ hpos hmass)
def Correct{E:ℚ}(a b:Interval.Terms E):Prop:=
 na3S a∧a.g.f=3/100∧a.h.f=303/10000∧b.g.Y=topRate∧b.h.Y=halfTop ∧
  b.g.f=3/100∧b.h.f=303/10000∧b.g.A=a.g.A∧b.g.L=a.g.L
theorem Stamped.onSheet{k M:ℕ}{E:ℚ}{a b:Interval.Terms E}
  {i:Bin}{p:Sheet}{d:Docket}(r:Stamped k M i p a b d)
  (hi:i.check=true)(hc:Correct a b)(hone:b.h.gain=1000/1000):
  TickBook M i p a b (d.parcel.cap i):=by
 obtain⟨u,hu⟩:=r
 simp only[Bundle72.test,Bool.and_eq_true] at hu
 obtain⟨⟨⟨⟨⟨⟨hG,hH⟩,hg⟩,hh⟩,ho⟩,_⟩,_⟩:=hu
 obtain⟨_,_,_,yg,yh,fg,fh,ha,hl⟩:=hc
 exact⟨yg,yh,fg,fh,ha,hl,
  Trail.atTick (mode:=3) (d:=2) hi rfl Ribbon.Store.cubic b.gv hG,
  Trail.atTick (mode:=5) (d:=3) hi rfl Ribbon.Store.quartic b.hv hH,
  AtTick.reverse (Trail.atTick (mode:=5) (d:=3) hi rfl Ribbon.Store.quartic b.hv hH) hone,
  Trail.atTick (mode:=3) (d:=2) hi rfl Ribbon.Store.cubic a.gv hg,
  Trail.atTick (mode:=5) (d:=3) hi rfl Ribbon.Store.quartic a.hv hh,
  Bundle72.onOuter (a:=a) ho⟩
variable{M C G k f:ℕ}{E:ℚ}{N:Net Ω (Fin 5)}{L:Layers (value M)}
variable{i j:Iris71.Certificate.Corridor.Bin}{p:Sheet}{a b:Iris71.Certificate.Interval.Terms E}{xx:ℕ→ℕ}{P:Ideal R}
variable{I:Finset (Ideal R)}{t w:Ideal R→ℚ}
theorem takeTick{cost z:ℕ}(h:AtMass I w t (value cost) (value (z+1)))
  (hp:P∈I)(ht:t P≤value z):w P≤value cost:=
 h.single (val_nn _) hp (ht.trans_lt (rat_lt (by decide) (Nat.lt_succ_self z)))
theorem AtTick.single{F:Motion}{cut:ℚ}{mode factor j:ℕ}{u:Span→ℕ}
  {n:Ideal R→ℚ}(c:AtTick M i p F cut mode u factor xx)
  (hx:PayTable L 8192 100000000 (maxClock i xx))
  (s:F.Timed cut mode L I w t n (value 215000) (value i.gap) (value (i.stop-215000))
   (value 170000) (rat 200 i.lo))
  (hp:P∈I)(hj:j≤p.n)(ht:t P≤value (p.tick j))
  (h:w P≤factor*value (p.row j).C):w P≤value (u (p.row j)):=by
 rcases lt_or_ge (u (p.row j)) (factor*(p.row j).C) with he|he
 · exact takeTick (c hx s j hj he) hp ht
 apply h.trans
 rw[←show value (factor*(p.row j).C)=factor*value (p.row j).C by
  unfold value rat;rw[Nat.cast_mul,mul_div_assoc]]
 exact val_le.mpr he
end Iris71.Certificate.Corridor.Auction
end
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Dual Iris71.Certificate Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Auction
open scoped Classical
variable{M C G k f:ℕ}{E:ℚ}{N:Net Ω (Fin 5)}{L:Layers (value M)}
variable{i j:Iris71.Certificate.Corridor.Bin}{p:QuotePanel}{a b:Iris71.Certificate.Interval.Terms E}{xx:ℕ→ℕ}{P:Ideal R}
variable{I:Finset (Ideal R)}{row:Ideal R→Entry}{ax:Ideal R→Bool}
variable{v:Family}
theorem Register.single(reg:Register N C E i I ax row)(hp:P∈I):
  Register N C E i {P} ax row:=by
 have hsub:({P}:Finset (Ideal R))⊆I:=singleton_subset_iff.mpr hp
 exact⟨fun P h=>reg.time P (hsub h),fun P h=>reg.stop P (hsub h),
  fun P h=>reg.samples P (hsub h),fun P h=>reg.idle P (hsub h),
  fun P h=>reg.parent P (hsub h),fun P h=>reg.start P (hsub h),
  fun P h=>reg.jet P (hsub h),fun P h=>reg.first P (hsub h),fun P h=>reg.second P (hsub h)⟩
theorem Register.tick{lanes:List Iris71.Certificate.Corridor.Bin}(reg:Register N C E i I ax row)(hp:P∈I)(hn:P≠ ⊥)
  (s:Selection N G C E L f lanes i j)
  (hc:TickBook M i p.sheet a b xx)(hx:PayTable L 8192 100000000 (maxClock i xx))
  (inv:Lens.Invoices a.g I id (fun J=>(row J).N))
  (hg:na3S a)(fg:a.g.f=3/100)(fh:a.h.f=303/10000)
  (hv:na1I v P)(o:Section.OpenGroup p (row P))
  (low:(row P).G/2≤(row P).H)
  (sG:v.strongG→ baseProjection.Rebates b.g {P} id (fun J=>(row J).G))
  (sH:v= .full→firstProjection.lens.Rebates b.h {P} id (fun J=>(row J).H))
  (wG:v.useG→ baseProjection.Rebates a.g {P} id (fun J=>(row J).G) ∨
   ∀j≤p.sheet.n,2*(p.sheet.row j).C≤(p.sheet.row j).g)
  (wH:v.useH→firstProjection.lens.Rebates a.h {P} id (fun J=>(row J).H)):
  Section.CapsAt p (Section.WithGrade (row P) v):=by
 have nn:0≤(row P).H:=by
  rw[reg.first P hp hn]
  exact firstProjection.actual_nn s.survey.scale.large (reg.parent P hp hn)
 have cost:(3:ℚ)/100*(row P).G≤(row P).N ∧
   303/10000*(row P).H≤(row P).N∧303/10000*(row P).J≤(row P).N:=by
  have hi:=o.2.2.1
  have hj:=o.2.2.2
  norm_num[Dual.val,Dual.unit,rat] at hi hj
  exact⟨by linarith only[low,hi],by linarith only[nn,hi],hj.le⟩
 have single:=reg.single hp
 have sub:({P}:Finset (Ideal R))⊆I:=singleton_subset_iff.mpr hp
 have hz {F:Motion} (hl:F.L=a.g.L) (ha:F.A=a.g.A):
   Lens.Invoices F {P} id (fun J=>(row J).N):=by
  intro U hu hq hsmall hcost J hJ hmem
  rw[ha]
  rw[hl] at hcost
  exact inv U hu hq hsmall hcost J (hJ.trans sub) hmem
 have mv:=hv.1.directions hg
 have sv:=hv.screens (D:=b) hc.highG hc.highH
 have right:secondProjection.lens.Compatible (backMotion b.h) E:=
  ⟨b.hc.size,b.hc.heavy,b.hc.volume,b.hc.threshold,b.hc.staticCost⟩
 have sho:=s.survey
 have outerH:=reg.outer sho s.located.valid firstProjection Entry.H sho.left reg.first
  (fun J hJ he=>(reg.idle J hJ he).2.1)
 have outerJ:=reg.outer sho s.located.valid secondProjection Entry.J sho.right reg.second
  (fun J hJ he=>(reg.idle J hJ he).2.2)
 intro j hj ht
 change (row P).t≤value (p.sheet.tick j) at ht
 have hH:(row P).H≤value (p.sheet.row j).C:=takeTick (hc.outer hx outerH j hj) hp ht
 have hJ:(row P).J≤value (p.sheet.row j).C:=takeTick (hc.outer hx outerJ j hj) hp ht
 have hG:(row P).G≤(↑(2:ℕ):ℚ)*value (p.sheet.row j).C:=by
  norm_num;linarith only[low,hH]
 have hH':=hH.trans_eq (one_mul _).symm
 have hJ':=hJ.trans_eq (one_mul _).symm
 have here:P∈({P}:Finset (Ideal R)):=mem_singleton_self _
 refine⟨?_,?_,?_,?_,?_,hH,hJ⟩
 · change (if v.strongG then (row P).G else 0)≤_
   split
   · next hu=>
      have src:=single.tight sho Lens.flight_thin b.gm b.gc
       (hz (F:=b.g) hc.limit hc.budget) Entry.G (sG hu) (by
        intro J hJ _
        have eJ:J=P:=mem_singleton.mp hJ
        subst J
        refine⟨hn,reg.jet _ hp hn,sv.1 hu,?_⟩
        rw[hc.fg];exact cost.1)
      exact AtTick.single (p:=p.sheet) (j:=j) hc.full hx (sho.tightBase s.located.lower src) here hj ht hG
   exact val_nn _
 · change (if v.strongH then (row P).H else 0) ≤
    value (if v= .front then (p.sheet.row j).J else (p.sheet.row j).H)
   split
   · next hu=>
      by_cases hfull:v= .full
      · rw[if_neg (show v≠ .front by simp[hfull])]
        have src:=single.tight sho (Lens.project_thin firstProjection) b.hm b.hc
         (hz (F:=b.h) (b.limits.trans hc.limit) (b.amount.trans hc.budget)) Entry.H (sH hfull) (by
          intro J hJ _
          have eJ:J=P:=mem_singleton.mp hJ
          subst J
          refine⟨hn,reg.first _ hp hn,sv.2.1 hu,?_⟩
          rw[hc.fh];exact cost.2.1)
        exact AtTick.single (p:=p.sheet) (j:=j) hc.strong hx (sho.tightLeft s.located.lower src) here hj ht hH'
      have hf:v= .front:=by
       cases v<;>simp[Family.strongH] at hu hfull ⊢
      rw[if_pos hf]
      have cp:firstProjection.lens.Compatible (backMotion b.h) E:=
       ⟨b.hc.size,b.hc.heavy,b.hc.volume,b.hc.threshold,b.hc.staticCost⟩
      have src:=single.tight (F:=backMotion b.h) sho (Lens.project_thin firstProjection) b.hm cp
       (hz (F:=backMotion b.h) (b.limits.trans hc.limit) (b.amount.trans hc.budget)) Entry.H (firstProjection.lens.rebate_free (by norm_num[backMotion])) (by
        intro J hJ _
        have eJ:J=P:=mem_singleton.mp hJ
        subst J
        refine⟨hn,reg.first _ hp hn,sv.2.1 hu,?_⟩
        simpa only[backMotion,hc.fh] using cost.2.1)
      exact AtTick.single (p:=p.sheet) (j:=j) hc.reverse hx (sho.tightLeft s.located.lower src) here hj ht hH'
   exact val_nn _
 · change (if v.strongJ then (row P).J else 0)≤_
   split
   · next hu=>
      have src:=single.tight (F:=backMotion b.h) sho (Lens.project_thin secondProjection) b.hm right
       (hz (F:=backMotion b.h) (b.limits.trans hc.limit) (b.amount.trans hc.budget)) Entry.J (secondProjection.lens.rebate_free (by norm_num[backMotion])) (by
        intro J hJ _
        have eJ:J=P:=mem_singleton.mp hJ
        subst J
        refine⟨hn,reg.second _ hp hn,sv.2.2 hu,?_⟩
        simpa only[backMotion,hc.fh] using cost.2.2)
      exact AtTick.single (p:=p.sheet) (j:=j) hc.reverse hx (sho.tightRight s.located.lower src) here hj ht hJ'
   exact val_nn _
 · change (if v.useG then (row P).G else 0)≤_
   split
   · next hu=>
      by_cases safe:2*(p.sheet.row j).C≤(p.sheet.row j).g
      · have hl:=val_le.mpr safe
        rw[val_scale] at hl
        exact hG.trans hl
      have rebate:=(wG hu).resolve_right (fun h=>safe (h j hj))
      have src:=single.tight sho Lens.flight_thin a.gm a.gc
       (hz (F:=a.g) rfl rfl) Entry.G rebate (by
        intro J hJ _
        have eJ:J=P:=mem_singleton.mp hJ
        subst J
        refine⟨hn,reg.jet _ hp hn,mv.1 hu,?_⟩
        rw[fg];exact cost.1)
      exact AtTick.single (p:=p.sheet) (j:=j) hc.weak hx (sho.tightBase s.located.lower src) here hj ht hG
   exact val_nn _
 · change (if v.useH then (row P).H else 0)≤_
   split
   · next hu=>
      have src:=single.tight sho (Lens.project_thin firstProjection) a.hm a.hc
       (hz (F:=a.h) (a.limits.trans rfl) (a.amount.trans rfl)) Entry.H (wH hu) (by
        intro J hJ _
        have eJ:J=P:=mem_singleton.mp hJ
        subst J
        refine⟨hn,reg.first _ hp hn,mv.2 hu,?_⟩
        rw[fh];exact cost.2.1)
      exact AtTick.single (p:=p.sheet) (j:=j) hc.half hx (sho.tightLeft s.located.lower src) here hj ht hH'
   exact val_nn _
end Iris71.Geo
end
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open scoped Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 26000
def nf51:Prop:=
 ∀{g w t h m N rows i j},(s:Scene g w t h m N rows i j) →
  ∀cut,Assignment N ((panel h m).cost h*1000) (gateTime j) g w t cut →
  let C:=(panel h m).cost h*1000
  let Δ:=keepOnly N C i t cut
  let plan:=naH0 h m s.high
  ∀P∈sponsors N C i Δ cut,
   let r:=postedRow N C i plan.terms Δ cut P
   P≠ ⊥ → OpenGroup (venue (band h m) i) r →
   ∃v:Dual.Family,na1I v P∧ParentCase (venue (band h m) i) (WithGrade r v) P
theorem nDz5(f:nf51):na61:=by
 intro g w t h m N rows i j s cut sel
 let C:=(panel h m).cost h*1000
 let Δ:=keepOnly N C i t cut
 let plan:=naH0 h m s.high
 let pick:=choose N C i plan.terms Δ cut
 have ht:median<value i.stop:=lt_of_eq_of_lt
  (show median=Settlement.mid by norm_num[median,Settlement.mid,value,Iris71.Certificate.rat]) s.safe.2.2.1
 have keep:=sel.keep ht
 have q:Regular N C i j g w t Δ cut:=⟨sel,ht,keep.sub,keep.ok⟩
 have hk:band h m≤4:=by unfold Atlas71.Physical.Mixed.Numeric.band;split_ifs<;>decide
 have loc:=s.sel.located
 have hq:=quoted_at hk loc.row
 have reg:=q.register ((panel h m).slope/1000) pick loc.gap
 have hc':Correct plan.terms plan.strong:=
  ⟨plan.gates,plan.ratios.1,plan.ratios.2,plan.early⟩
 have hb:=(plan.stamped i loc.row).onSheet loc.valid hc' plan.strongHOne
 obtain⟨d,hc,hd⟩:=plan.bound
 have inv:=q.invoices s.data s.count ⟨by have:=s.low;omega,s.high⟩ hc _ plan.limit hd ((panel h m).slope/1000) pick
 have ok:=plan.ordered i loc.row
 simp only[Docket.ok,Bool.and_eq_true] at ok
 have pay:=expanded (p:=(book72 (band h m) i).parcel) s.sel.survey loc ok.1.1.1
 intro _ _ _ P hp _ hn ho
 obtain⟨v,hv,hv'⟩:=f s cut sel P hp hn ho
 refine⟨v,hv.1,hv',?_⟩
 have hm:=q.measured (D:=plan.terms) s.sel s.count hq.stop hq.ceiling hp s.service
 exact reg.tick hp hn s.sel hb pay inv plan.gates plan.ratios.1 plan.ratios.2 hv ho hm.low
  (fun _=>baseProjection.rebate_free (by rw[plan.strongGOne];norm_num))
  (fun _=>firstProjection.lens.rebate_free (by rw[plan.strongHOne];norm_num))
  (fun _=>Or.inl (baseProjection.rebate_free (by rw[plan.weakGOne];norm_num)))
  (fun _=>firstProjection.lens.rebate_free (by rw[plan.weakHOne];norm_num))
end Atlas71.Physical.Mixed.Numeric
end
end
section
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open scoped Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 26000
theorem nqQ1:nc7j:=by
 intro g w t h m N rows i j s cut sel
 let C:=(panel h m).cost h*1000
 let Δ:=keepOnly N C i t cut
 let plan:=naH0 h m s.high
 let pick:=choose N C i plan.terms Δ cut
 have ht:median<value i.stop:=lt_of_eq_of_lt
  (show median=Settlement.mid by norm_num[median,Settlement.mid,value,Iris71.Certificate.rat]) s.safe.2.2.1
 have keep:=sel.keep ht
 have q:Regular N C i j g w t Δ cut:=⟨sel,ht,keep.sub,keep.ok⟩
 have hk:band h m≤4:=by unfold Atlas71.Physical.Mixed.Numeric.band;split_ifs<;>decide
 have loc:=s.sel.located
 have hq:=quoted_at hk loc.row
 have reg:=q.register ((panel h m).slope/1000) pick loc.gap
 have hc':Correct plan.terms plan.strong:=
  ⟨plan.gates,plan.ratios.1,plan.ratios.2,plan.early⟩
 have hb:=(plan.stamped i loc.row).onSheet loc.valid hc' plan.strongHOne
 obtain⟨d,hc,hd⟩:=plan.bound
 have inv:=q.invoices s.data s.count ⟨by have:=s.low;omega,s.high⟩ hc _ plan.limit hd ((panel h m).slope/1000) pick
 have ok:=plan.ordered i loc.row
 simp only[Docket.ok,Bool.and_eq_true] at ok
 have pay:=expanded (p:=(book72 (band h m) i).parcel) s.sel.survey loc ok.1.1.1
 intro _ _ _ P hp _ hn ho
 intro v hv hback
 have hm:=q.measured (D:=plan.terms) s.sel s.count hq.stop hq.ceiling hp s.service
 exact reg.tick hp hn s.sel hb pay inv plan.gates plan.ratios.1 plan.ratios.2 ⟨hv,hback⟩ ho hm.low
  (fun _=>baseProjection.rebate_free (by rw[plan.strongGOne];norm_num))
  (fun _=>firstProjection.lens.rebate_free (by rw[plan.strongHOne];norm_num))
  (fun _=>Or.inl (baseProjection.rebate_free (by rw[plan.weakGOne];norm_num)))
  (fun _=>firstProjection.lens.rebate_free (by rw[plan.weakHOne];norm_num))
end Atlas71.Physical.Mixed.Numeric
end
section
set_option maxHeartbeats 9600000
set_option maxRecDepth 43000
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Dual
namespace Edge72
def tree:ℕ→ℕ→Bounds
 | 0=>forest0
 | 1=>forest1
 | 2=>forest2
 | 3=>forest3
 | _=>forest4
def Pass(k:ℕ)(b:QuotePanel):Prop:=
 Checks b.sheet.law.tax∧8400≤b.sheet.law.tax.proper∧157≤b.sheet.law.tax.curve ∧
 (k=4→(b.sheet.row b.sheet.n).C≤207*unit∧(b.sheet.row b.sheet.n).G≤75*unit ∧
  (b.sheet.row b.sheet.n).J≤64*unit)
instance (k:ℕ) (b:QuotePanel):Decidable (Pass k b):=by unfold Pass;infer_instance
def Aligned(k:ℕ)(b:QuotePanel):=b.sheet.book=tree k∧Pass k b
theorem nextEdge{k:ℕ}{l:List Bin}{i:Bin}
  (h:Aligned k (venue k i))
  (next:∀j∈l,Aligned k (venue k j)):
  ∀j∈i::l,Aligned k (venue k j):=by
 intro j hj
 rcases List.mem_cons.mp hj with rfl|u
 · exact h
 exact next j u
theorem edgeBand0:∀i∈Settlement.lane 0,Aligned 0 (venue 0 i):=
 fun _ h=>by simp[Settlement.lane] at h
theorem edgeBand1:∀i∈Settlement.lane 1,Aligned 1 (venue 1 i):=
 nextEdge (i:=b1_0) (show Aligned 1 na0l from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b1_1) (show Aligned 1 na1r from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b1_2) (show Aligned 1 na01 from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b1_3) (show Aligned 1 na1a from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b1_4) (show Aligned 1 na1j from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b1_5) (show Aligned 1 na1s from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b1_6) (show Aligned 1 na02 from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b1_7) (show Aligned 1 na1b from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b1_8) (show Aligned 1 na1k from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b1_9) (show Aligned 1 na1t from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b1_10) (show Aligned 1 na03 from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b1_11) (show Aligned 1 na1c from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b1_12) (show Aligned 1 na1l from ⟨rfl,by decide+kernel⟩) <|
 (by simp)
theorem edgeBand2:∀i∈Settlement.lane 2,Aligned 2 (venue 2 i):=
 nextEdge (i:=b2_0) (show Aligned 2 na0n from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b2_1) (show Aligned 2 na04 from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b2_2) (show Aligned 2 na1d from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b2_3) (show Aligned 2 na1m from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b2_4) (show Aligned 2 na1u from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b2_5) (show Aligned 2 na05 from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b2_6) (show Aligned 2 na1e from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b2_7) (show Aligned 2 na1n from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b2_8) (show Aligned 2 na1v from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b2_9) (show Aligned 2 na06 from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b2_10) (show Aligned 2 na1f from ⟨rfl,by decide+kernel⟩) <|
 (by simp)
theorem edgeBand3:∀i∈Settlement.lane 3,Aligned 3 (venue 3 i):=
 nextEdge (i:=b3_0) (show Aligned 3 na0m from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b3_1) (show Aligned 3 na1w from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b3_2) (show Aligned 3 na07 from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b3_3) (show Aligned 3 na1g from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b3_4) (show Aligned 3 na1o from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b3_5) (show Aligned 3 na0Y from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b3_6) (show Aligned 3 na08 from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b3_7) (show Aligned 3 na1h from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b3_8) (show Aligned 3 na1p from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b3_9) (show Aligned 3 na0Z from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b3_10) (show Aligned 3 na09 from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b3_11) (show Aligned 3 na1i from ⟨rfl,by decide+kernel⟩) <|
 nextEdge (i:=b3_12) (show Aligned 3 na1q from ⟨rfl,by decide+kernel⟩) <|
 (by simp)
theorem edgeBand4:∀i∈Settlement.lane 4,Aligned 4 (venue 4 i):=
 nextEdge (i:=b4_0) (show Aligned 4 na00 from ⟨rfl,by decide+kernel⟩) <|
 (by simp[Iris71.Certificate.Corridor.lane4])
theorem edgeAt{k:ℕ}(hk:k≤4){i:Bin}(hi:i∈Settlement.lane k):
  Aligned k (venue k i):=by
 interval_cases k
 · exact edgeBand0 i hi
 · exact edgeBand1 i hi
 · exact edgeBand2 i hi
 · exact edgeBand3 i hi
 · exact edgeBand4 i hi
end Edge72
end Iris71.Certificate.Corridor.Auction
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:Decoders}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:Catalog}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→ Sheet}{cv:κ→ Curve}
namespace Radial
open MvPolynomial
theorem seed_positive(p:PlaneLaw P F d)(v:InGraph P F H)(l:TwoLight P)
  (hy:1≤planeY F):1≤planeA F∧1≤planeB F:=by
 obtain⟨G,u⟩:=make_law p v hy
 have hn:tangent F (jetH H)∉P:=axis_det l v
 have h₃:degreeOf 3 (jetH H)≤planeA F:=by
  rw[u.shift]
  refine(degreeOf_add_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_) ?_)
  · rw[degreeOf_X_of_ne (by decide:(3:Fin 5)≠2),add_zero]
    exact degreeOf_le_iff.mpr fun e he=>(u.balance.bottom _ he).2.2.1
  exact degreeOf_le_iff.mpr fun e he=>(u.balance.top _ he).2.2.1
 have h₄:degreeOf 4 (jetH H)≤planeB F:=by
  rw[u.shift]
  refine(degreeOf_add_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_) ?_)
  · rw[degreeOf_X_of_ne (by decide:(4:Fin 5)≠2),add_zero]
    exact degreeOf_le_iff.mpr fun e he=>(u.balance.bottom _ he).2.2.2
  exact degreeOf_le_iff.mpr fun e he=>(u.balance.top _ he).2.2.2
 rw[tangent_apply] at hn
 constructor
 · by_contra! ha
   apply hn
   rw[pderiv_eq_zero_of_degreeOf_eq_zero (show degreeOf 3 F=0 from Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ha)),
    pderiv_eq_zero_of_degreeOf_eq_zero (show degreeOf 3 (jetH H)=0 by omega),
    zero_mul,mul_zero,sub_zero]
   exact P.zero_mem
 by_contra! hb
 apply hn
 rw[pderiv_eq_zero_of_degreeOf_eq_zero (show degreeOf 4 F=0 from Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hb)),
  pderiv_eq_zero_of_degreeOf_eq_zero (show degreeOf 4 (jetH H)=0 by omega),
  zero_mul,mul_zero,sub_zero]
 exact P.zero_mem
end Radial
end Iris71.Geo
end
end
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 34000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Certificate.Corridor.Auction.Port
open Iris71.Geo Iris71.Geo.Radial Iris71.Dual
def desk:ℕ→ Panel
 | 0=>desk0
 | 1=>desk1
 | 2=>desk2
 | 3=>desk3
 | _=>desk4
def na0i:ℕ→ℕ
 | 0=>15959
 | 1=>16374
 | 2=>17484
 | 3=>16095
 | _=>10751
theorem prices{k:ℕ}(hk:k≤4){i:Bin}(hi:i∈Settlement.lane k):
  (desk k).ok (venue k i).sheet.book (na0i k)=true:=by
 rw[(Edge72.edgeAt hk hi).1]
 interval_cases k
 · exact voted0
 · exact voted1
 · exact voted2
 · exact voted3
 · exact voted4
end Iris71.Certificate.Corridor.Auction.Port
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual Iris71.Geo.Radial
open scoped Classical
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}{E:ℚ}{b:QuotePanel}
variable{g:Decoders}{w:K}{t Γ:Finset K}{h:ℕ}{H:Raw}
def na2w(b:QuotePanel)(P:Ideal R)(r:Entry):=
 ∀{F d},PlaneLaw P F d→1≤planeY F→ ∀{a:Bounds},
  Plane.fee θ (planeX F) (planeY F)/θ+1≤a.tick →
  val a.z*r.N≤Lines.B*Plane.fee θ (planeX F) (planeY F) →
  b.sheet.law.AxisPaid a r
theorem Fence72.floors(a:Fence72 r P E)(hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d):
  floorG E (planeX F) (planeY F)≤r.G ∧
  Port.height E (planeX F) (planeY F) (planeB F) Lines.B≤r.H ∧
  Port.height E (planeX F) (planeY F) (planeA F) Lines.A≤r.J:=by
 have he:0≤E:=by linarith only[a.size]
 have hg:floorG E (planeX F) (planeY F)≤r.G:=
  (mul_le_mul_of_nonneg_left (p.fee_le a.par.size) he).trans a.degree.ge
 have h₁:2*Plane.a θ*(planeB F:ℚ)≤degreeI P:=by
  rw[show 2*Plane.a θ=2*θ-θ^2 by unfold Plane.a;ring]
  exact(mul_le_mul_of_nonneg_left
   (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast p.pos:(1:ℚ)≤d))
   (by norm_num[θ])).trans (p.lowerI a.par.prime a.par.size hv)
 have h₂:2*Plane.a θ*(planeA F:ℚ)≤degreeJ P:=by
  rw[show 2*Plane.a θ=2*θ-θ^2 by unfold Plane.a;ring]
  exact(mul_le_mul_of_nonneg_left
   (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast p.pos:(1:ℚ)≤d))
   (by norm_num[θ])).trans (p.lowerJ a.par.prime a.par.size hv)
 refine⟨hg,?_,?_⟩
 · have hh:=(mul_le_mul_of_nonneg_left h₁ he).trans a.front.le
   norm_num[Port.height,Lines.B] at hh ⊢
   linarith only[hg,hh]
 have hh:=(mul_le_mul_of_nonneg_left h₂ he).trans a.back.le
 norm_num[Port.height,Lines.A] at hh ⊢
 linarith only[hg,hh]
theorem Fence72.voted(a:Fence72 r P E)(hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d)
  (hy:1≤planeY F)(hx:planeY F≤2→4≤planeX F)(hb:1≤planeB F)
  (pay:na2w b P r)
  (chosen:Port.Covered b.sheet.book E (planeX F) (planeY F) (planeA F) (planeB F) r.N):
  Live72.naP9 b P r:=by
 obtain⟨k,i,hk,ht,path,bid⟩:=chosen
 obtain⟨hG,hH,hJ⟩:=a.floors hv p
 refine⟨Radial.family (planeX F) (planeY F) (planeB F),?_,?_,ParentCase.axis hk ht path
  ⟨bid.cls.symm,bid.limit,bid.G.trans hG,bid.H.trans hH,bid.J.trans hJ,
   bid.g.trans hG,bid.h.trans hH,bid.j.trans hJ,?_⟩⟩
 · unfold Radial.family
   split
   · exact p.full (by omega)
   split
   · exact⟨F,d,p,hy,by omega,hb⟩
   split
   · exact p.front hy (by omega)
   trivial
 · unfold Radial.family;split_ifs<;>simp
 intro hz
 have h:=bid.paid.resolve_left hz
 exact pay p hy h.1 h.2
end Iris71.Certificate.Corridor.Section
end
end
end
end
section
set_option Elab.async false
noncomputable section
namespace Koala29.Cramer
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
open scoped Classical
set_option maxHeartbeats 1300000
/-- A linear jet with seeds S and S^p has unique highest-jet coefficients
when the first seed has degree less than p. -/
theorem linear_form{E:Type} [Field E]{p a b:ℕ}(H:MvPolynomial (Fin 5) E)
  (hap:a<p)
  (h:∀d∈H.support,d 0+d 1+d 2≤1∧d 3≤a∧d 4≤b)
  (hw:∃d∈H.support,d 2=1):
  ∃A B C D:Polynomial E,A≠0∧A.natDegree≤a+p*b ∧
   B.natDegree≤a+p*b∧C.natDegree≤a+p*b∧D.natDegree≤a+p*b ∧
   ∀x:Fin 5→E,x 4=(x 3)^p→MvPolynomial.aeval x H =
    A.eval (x 3)*x 2+B.eval (x 3)*x 1+C.eval (x 3)*x 0+D.eval (x 3):=by
 let q (P:(Fin 5 →₀ ℕ)→ Prop) [DecidablePred P]:Polynomial E:=
  ∑d∈H.support.filter P,Polynomial.monomial (d 3+p*d 4) (H.coeff d)
 have hd (P:(Fin 5 →₀ ℕ)→ Prop) [DecidablePred P]:(q P).natDegree≤a+p*b:=by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd=> ?_
  obtain⟨_,hs,ht⟩:=h d (Finset.mem_filter.mp hd).1
  exact(Polynomial.natDegree_monomial_le _).trans (Nat.add_le_add hs (Nat.mul_le_mul_left p ht))
 refine⟨q (fun d=>d 2=1),q (fun d=>d 1=1),q (fun d=>d 0=1),
  q (fun d=>d 0+d 1+d 2=0), ?_,hd _,hd _,hd _,hd _, ?_⟩
 · obtain⟨m,hm,hm₂⟩:=hw
   have key:(q (fun d=>d 2=1)).coeff (m 3+p*m 4)=H.coeff m:=by
    unfold q
    rw[Polynomial.finsetSum_coeff,Finset.sum_eq_single m]
    · exact Polynomial.coeff_monomial_same _ _
    · intro d hd hne
      obtain⟨hd,hd₂⟩:=Finset.mem_filter.mp hd
      apply Polynomial.coeff_monomial_of_ne
      intro he
      have hd':=h d hd
      have hm':=h m hm
      have hs:m 3=d 3:=by
       have he':=congrArg (fun t=>t%p) he
       rwa[Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (hm'.2.1.trans_lt hap),Nat.mod_eq_of_lt (hd'.2.1.trans_lt hap)] at he'
      rw[hs] at he
      have ht:m 4=d 4:=Nat.mul_left_cancel (show 0<p by omega) (Nat.add_left_cancel he)
      apply hne
      ext i
      fin_cases i
      · change d 0=m 0
        omega
      · change d 1=m 1
        omega
      · change d 2=m 2
        omega
      · change d 3=m 3
        omega
      · change d 4=m 4
        omega
    · exact fun hn=>False.elim (hn (Finset.mem_filter.mpr ⟨hm,hm₂⟩))
   intro he
   rw[he,Polynomial.coeff_zero] at key
   exact MvPolynomial.mem_support_iff.mp hm key.symm
 · intro x hx
   rw[MvPolynomial.aeval_eq_eval,MvPolynomial.eval_eq']
   simp only[q,Polynomial.eval_finsetSum,Polynomial.eval_monomial,Finset.sum_filter,
    Finset.sum_mul, ←Finset.sum_add_distrib]
   refine Finset.sum_congr rfl fun d hd=> ?_
   rw[Fin.prod_univ_five]
   have hh:=(h d hd).1
   have hp:(d 0=0∧d 1=0∧d 2=1)∨(d 0=0∧d 1=1∧d 2=0) ∨
     (d 0=1∧d 1=0∧d 2=0)∨(d 0=0∧d 1=0∧d 2=0):=by omega
   rcases hp with ⟨h₀,h₁,h₂⟩|⟨h₀,h₁,h₂⟩|⟨h₀,h₁,h₂⟩|⟨h₀,h₁,h₂⟩ <;>
    simp[h₀,h₁,h₂,hx,pow_add,pow_mul]<;>ring
end Koala29.Cramer
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open scoped Classical
private theorem seed_point_power(g:Decoders)(w z:K):
  point g w z 4=(point g w z 3)^2130706433:=by
 rw[fourth,third,←map_sub,←map_sub,←map_sub]
 exact map_pow label (z-w) 2130706433
theorem linear_card(Γ:Finset K)(r:I→K)(g:Decoders)(w:K)(H:R)(a b:ℕ)
  (ha:wt (seedF slots 0) H≤a)(hb:wt (seedF slots 1) H≤b)
  (hap:a<2130706433)(he:0<a+2130706433*b)
  (hx:wt (jetF slots) H≤1)(hy:wt (idxF slots) H=2)
  (hh:∀z∈Γ,MvPolynomial.aeval (point g w z) H=0)
  (hi:Set.InjOn g (Γ:Set K))(hd:∀z∈Γ,(g z).natDegree≤132340)
  (hm:∀z∈Γ,178295≤(marks r (g z)).card):
  Γ.card≤500000*a+1000000000000000*b:=by
 have hs (d:Fin 5 →₀ ℕ) (h:d∈H.support):
   d 0+d 1+d 2≤1∧d 3≤a∧d 4≤b:=
  ⟨(le_sup (f:=jetF slots) h).trans hx,
   (le_sup (f:=seedF slots 0) h).trans ha,(le_sup (f:=seedF slots 1) h).trans hb⟩
 have hw:∃d∈H.support,d 2=1:=by
  by_contra! hv
  have hl:wt (idxF slots) H≤1:=by
   refine Finset.sup_le fun d h=> ?_
   change d 1+2*d 2≤1
   have:=(hs d h).1
   have:=hv d h
   omega
  omega
 obtain⟨A,B,C,D,hA,h₀,h₁,h₂,h₃,h₄⟩:=
  Koala29.Cramer.linear_form H hap hs hw
 letI:Algebra K Ω:=label.toAlgebra
 let m:=(algebraMap BaseField Ω).comp ((algebraMap (Polynomial L) BaseField).comp
  (Polynomial.mapRingHom (algebraMap K L)))
 let φ:Polynomial K →ₐ[K] Ω:={
  m with
  commutes':=by
   intro x
   change algebraMap BaseField Ω (algebraMap (Polynomial L) BaseField
    ((Polynomial.C x).map (algebraMap K L)))=label x
   rw[Polynomial.map_C];rfl }
 have hφ:Function.Injective φ:=
  (algebraMap BaseField Ω).injective.comp
   ((IsFractionRing.injective (Polynomial L) BaseField).comp
    (Polynomial.map_injective _ (algebraMap K L).injective))
 let pt:K→K:=fun z=>z-w
 have hp:Function.Injective pt:=fun _ _ h=>sub_left_inj.mp h
 let U:=Γ.filter fun z=>A.eval (label (pt z))≠0
 have hu:U⊆Γ:=filter_subset _ _
 have hexc:(Γ \ U).card≤a+2130706433*b:=by
  have hn:=label.injective.comp hp
  rw[←card_image_of_injective (Γ \ U) hn]
  apply le_trans _ h₀
  apply Polynomial.card_le_degree_of_subset_roots
  intro y hy'
  obtain⟨z,hz,rfl⟩:=mem_image.mp hy'
  apply(Polynomial.mem_roots hA).mpr
  by_contra hn'
  exact(mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,hn'⟩)
 have hcar:(univ:Finset I).card=262144:=card_univ.trans IRSProfile.card_index
 have hgood:U.card≤432342*(a+2130706433*b):=by
  apply Koala29.Cramer.ode_card φ hφ A B C D g pt P1.node r hcar hp.injOn
   P1.node.injective.injOn (hi.mono (show U⊆Γ from hu)) (fun z hz=>hd z (hu hz))
   he h₀ h₁ h₂ h₃
  · exact fun z hz=>(mem_filter.mp hz).2
  · intro z hz
    have hpower:point g w z 4=(point g w z 3)^2130706433:=
     seed_point_power g w z
    have h:=hh z (hu hz)
    rw[h₄ _ hpower] at h
    have hW:point g w z 2=φ (Polynomial.hasseDeriv 2 (g z)):=by
     change algebraMap BaseField Ω (algebraMap (Polynomial L) BaseField
      (Polynomial.hasseDeriv 2 ((g z).map (algebraMap K L))))=_
     rw[Polynomial.hasseDeriv_map];rfl
    have hZ:point g w z 1=φ (g z).derivative:=by
     change algebraMap BaseField Ω (algebraMap (Polynomial L) BaseField
      (((g z).map (algebraMap K L)).derivative))=_
     rw[Polynomial.derivative_map];rfl
    rw[hW,hZ] at h
    exact h
  · intro z hz
    apply(hm z (hu hz)).trans
    apply Finset.card_le_card
    intro i hi'
    unfold marks at hi'
    exact(@Finset.mem_filter I _ (fun _=>Classical.propDecidable _) _ i).mpr
     ⟨Finset.mem_univ i,(Finset.mem_filter.mp hi').2⟩
 have hc:=card_sdiff_add_card_eq_card hu
 omega
end Iris71.Geo
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling.Tuned
open MvPolynomial (degreeOf)
open scoped Classical
variable{N:Net Ω (Fin 5)}{C h:ℕ}{g:Decoders}{w:K}
variable{Γ Δ:Finset K}{cut:K→Ideal R}{i j:Bin}{F:R}{Q:Motion}
private theorem linear_shape(hy:Q.Y=halfTop)(hg:Q.gain≤1039/1000)
  (h₂:degreeOf 2 F≠0)(hs:firstProjection.lens.magnitude F/Q.Y<Q.gain):
  wt (jetF slots) F≤1∧wt (idxF slots) F=2∧wt (seedF slots 1) F≤1:=by
 have h:=(div_lt_iff₀ Q.degree).mp (hs.trans_le hg)
 rw[hy] at h
 change 3/4*intrinsic F +
  (wt (seedF slots 1) F:ℚ)*88024/(4*((276799:ℕ)+1:ℚ))<1039/1000*halfTop at h
 norm_num[halfTop] at h
 have ht:=(mul_le_mul_of_nonneg_left
  (show(1:ℚ)≤degreeOf 2 F by exact_mod_cast Nat.pos_of_ne_zero h₂)
  (show(0:ℚ)≤topRate by norm_num[topRate])).trans (high_factor F)
 unfold topRate at ht
 have hb:(0:ℚ)≤wt (seedF slots 1) F:=Nat.cast_nonneg _
 have hx:=Lens.linear_jet h₂ (show intrinsic F<109/100*topRate by
  unfold topRate
  linarith only[hb,h])
 refine⟨hx,le_antisymm ?_ ?_, ?_⟩
 · apply Finset.sup_le
   intro d hd
   have hu:=(Finset.le_sup (f:=jetF slots) hd).trans hx
   change d 0+d 1+d 2≤1 at hu
   change d 1+2*d 2≤2
   omega
 · have ha:=Nat.pos_of_ne_zero h₂
   obtain⟨d,hd,he⟩:=Finset.exists_mem_eq_sup F.support
    (show F.support.Nonempty from by
     by_contra hz
     rw[Finset.not_nonempty_iff_eq_empty] at hz
     simp[MvPolynomial.degreeOf_eq_sup,hz] at h₂) (fun d=>d 2)
   rw[MvPolynomial.degreeOf_eq_sup,he] at ha
   refine le_trans ?_ (Finset.le_sup (f:=idxF slots) hd)
   change 2≤d 1+2*d 2
   omega
 · by_contra! hc
   have hf:(2:ℚ)≤wt (seedF slots 1) F:=by exact_mod_cast Nat.succ_le_of_lt hc
   linarith only[ht,hf,h]
private theorem linear_size(p:Agreement g w Γ h)(hu:h≤1256)
  (hm:¬ Fixed F)(hf:SmallFactor F)
  (hx:wt (jetF slots) F≤1)(hy:wt (idxF slots) F=2)
  (hb:wt (seedF slots 1) F≤1)(hsub:Δ⊆Γ)
  (hz:∀z∈Δ,MvPolynomial.aeval (point g w z) F=0):
  Δ.card≤1002000000000000:=by
 obtain⟨r,U,V,F₀,a,hc,hw,hd⟩:=p
 have ha:=((box_mem slots).mp hf).2.2 0
 change wt (seedF slots 0) F≤3611999 at ha
 have he:0<wt (seedF slots 0) F+2130706433*wt (seedF slots 1) F:=by
  rw[seed_wt,seed_wt]
  change 0<degreeOf 3 F+2130706433*degreeOf 4 F
  unfold Iris71.Geo.Fixed at hm
  omega
 have hg:∀z∈Δ,(g z).natDegree≤132340:=by
  intro z h
  have:=hc.degree z (hsub h)
  omega
 have hs:=Iris71.Geo.linear_card Δ r g w F (wt (seedF slots 0) F)
  (wt (seedF slots 1) F) le_rfl le_rfl (by omega) he hx hy hz
  (hc.inj.mono (show(Δ:Set K)⊆Γ from fun _ h=>hsub h))
  hg (fun z h=>by have:=hw z (hsub h);omega)
 omega
/-- Sponsors sharing a linear equation are charged once for the union of their labels. -/
theorem Regular.linear_rebate(q:Regular N C i j g w Γ Δ cut)
  (p:Agreement g w Γ h)(hu:h≤1256)
  (hy:Q.Y=halfTop)(hg:Q.gain≤1039/1000)
  (he:14≤Q.E)(hv:Q.V=Dual.V)
  (E:ℚ)(pick:Ideal R→Dual.Family)(weights:Ideal R→ℚ)
  (U:Finset (Ideal R))(hU:U⊆sponsors N C i Δ cut)
  (cost:∀P∈U,303/10000*weights P≤(registerRow N C i E Δ cut pick P).N):
  ∀F:R,Prime F→ ¬Fixed F→ SmallFactor F→degreeOf 2 F≠0 →
   Q.Y≤firstProjection.lens.magnitude F →
   firstProjection.lens.magnitude F/Q.Y<Q.gain →
   firstProjection.lens.magnitude F/Q.Y<firstProjection.lens.cutoff Q →
   ∀I⊆U,(∀P∈I,F∈id P∧weights P≠0) →
   (∑P∈I,weights P)≤2*Q.E*Q.V*Q.Y^2:=by
 intro F _ hm hf h₂ _ hq _ I hI hi
 obtain⟨hx,ho,ht⟩:=linear_shape hy hg h₂ hq
 let map₀:=home N C i cut
 let B:=I.biUnion (fiber Δ map₀)
 have hb:B⊆Γ:=by
  intro x hx
  obtain⟨_,_,he⟩:=mem_biUnion.mp hx
  exact q.sub (fiber_mem.mp he).1
 have hz:∀x∈B,MvPolynomial.aeval (point g w x) F=0:=by
  intro x hx
  obtain⟨P,hP,he⟩:=mem_biUnion.mp hx
  exact q.sponsors_on (P:=P) x he F (hi P hP).1
 have hsize:=linear_size p hu hm hf hx ho ht hb hz
 have size:(∑P∈I,(registerRow N C i E Δ cut pick P).N)≤(B.card:ℚ)/Settlement.scale:=by
  unfold B map₀
  rw[card_biUnion (fiber_disjoint _ _ _),Nat.cast_sum,Finset.sum_div]
  exact sum_le_sum fun _ _=>netSamples_le _ _
 have lower:(303/10000:ℚ)*(∑P∈I,weights P)≤(B.card:ℚ)/Settlement.scale:=by
  rw[Finset.mul_sum]
  exact le_trans (sum_le_sum fun P hp=>cost P (hI hp)) size
 have upper:(B.card:ℚ)≤1002000000000000:=by exact_mod_cast hsize
 rw[hv,hy]
 unfold Dual.V halfTop
 unfold Settlement.scale at lower
 linarith only[he,lower,upper]
end Iris71.Certificate.Corridor.Section
end
set_option maxHeartbeats 4500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry
open MvPolynomial (degreeOf)
open scoped Classical
variable{P:Ideal R}{F:R}{d:ℕ}
/-- The admissible plane widths leave a gap above the full threshold. -/
theorem PlaneLaw.full_margin(q:PlaneLaw P F d)(ha:topRate≤ intrinsic F):
  (1039:ℚ)/1000*topRate≤ intrinsic F:=by
 rw[q.intrinsic_eq,topRate,Dual.V] at ha ⊢
 have hx:(planeY F:ℚ)≤planeX F:=by exact_mod_cast q.xy
 by_cases hy:2≤planeY F
 · have hu:(2:ℚ)≤planeY F:=by exact_mod_cast hy
   linarith only[hu,hx]
 rcases (show planeY F=0∨planeY F=1 by omega) with he | he
 · rw[he,Nat.cast_zero] at ha ⊢
   by_cases hn:planeX F≤10
   · have hv:(planeX F:ℚ)≤10:=by exact_mod_cast hn
     linarith only[ha,hv]
   have hv:(11:ℚ)≤planeX F:=by exact_mod_cast (show 11≤planeX F by omega)
   linarith only[hv]
 rw[he,Nat.cast_one] at ha ⊢
 by_cases hn:planeX F≤5
 · have hv:(planeX F:ℚ)≤5:=by exact_mod_cast hn
   linarith only[ha,hv]
 have hv:(6:ℚ)≤planeX F:=by exact_mod_cast (show 6≤planeX F by omega)
 linarith only[hv]
theorem full_magnitude(h:Classified .full P)(hf:F≠0)
  (hmem:F∈P)(h₂:degreeOf 2 F=0):
  (1039:ℚ)/1000*halfTop≤firstProjection.lens.magnitude F:=by
 rcases h with he|⟨f,d,q,hq⟩
 · contradiction
 have h₀:=q.full_margin hq
 have hl:=h₀.trans (intrinsic_dvd ((q.test F h₂).mp hmem) hf)
 have hh:=firstProjection.lens.rel F
 change 3/4*intrinsic F≤_ at hh
 have hc:halfTop=3/4*topRate:=by norm_num[halfTop,topRate]
 rw[hc]
 linarith only[hl,hh]
end Iris71.Geo
end
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling.Tuned
open MvPolynomial (degreeOf)
open scoped Classical
variable{N:Net Ω (Fin 5)}{C h:ℕ}{g:Decoders}{w:K}
variable{Γ Δ:Finset K}{cut:K→Ideal R}{i j:Bin}{P:Ideal R}{Q:Motion}
theorem Regular.full_rebate(q:Regular N C i j g w Γ Δ cut)
  (p:Agreement g w Γ h)(hu:h≤1256)
  (hy:Q.Y=halfTop)(hg:Q.gain≤1039/1000)
  (he:14≤Q.E)(hv:Q.V=Dual.V)
  (E:ℚ)(pick:Ideal R→Dual.Family)(weights:Ideal R→ℚ)
  (hp:P∈sponsors N C i Δ cut)
  (cost:303/10000*weights P≤(registerRow N C i E Δ cut pick P).N)
  (cls:Iris71.Geo.Classified .full P):
  firstProjection.lens.Rebates Q {P} id weights:=by
 intro F prime hm hb hlo hq hc I hI hi
 by_cases h₂:degreeOf 2 F=0
 · rcases I.eq_empty_or_nonempty with h | ⟨A,ha⟩
   · rw[h,sum_empty]
     have h₁:=zero_lt_one.trans Q.heavy
     have h₂:=Q.volume
     positivity
   have ha':A=P:=mem_singleton.mp (hI ha)
   subst A
   have lower:=full_magnitude cls prime.ne_zero (hi P ha).1 h₂
   exact(((div_lt_iff₀ Q.degree).mp (hq.trans_le hg)).not_ge (by rw[hy];exact lower)).elim
 exact q.linear_rebate p hu hy hg he hv E pick weights {P}
  (singleton_subset_iff.mpr hp) (by intro P' hp';rw[Finset.mem_singleton] at hp';subst P';exact cost)
  F prime hm hb h₂ hlo hq hc I hI hi
end Iris71.Certificate.Corridor.Section
end
end
section
set_option Elab.async false
set_option linter.all false
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
section
set_option backward.isDefEq.respectTransparency false
section
noncomputable section
namespace Iris71.Certificate.Corridor.Section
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
open Iris71.Certificate.Interval Iris71.Dual Live72
variable{R₀:Entry}{v:Family}{c:Peak.Concert}
theorem peak_gates:na3S billPeak:=⟨rfl,rfl⟩
theorem peak_book{m:Peak.Manifest}{p:Auction.Sheet}
  (ok:Peak.Stamped m i p)(hi:i.check=true):
  TickBook 11168834 i p billPeak strongPeak m.widths:=by
 have hz:dJPeak.Valid (backMotion strongPeak.h) 100000000
   (secondProjection.lens.cutoff (backMotion strongPeak.h)):=by
  have eq:backMotion strongPeak.h=mJPeak:=rfl
  rw[eq]
  have hc:secondProjection.lens.cutoff mJPeak=109/100:=by
   norm_num[Lens.cutoff,Projection.lens,topRate,mJPeak]
  rw[hc]
  exact okJPeak
 refine⟨rfl,rfl,rfl,rfl,rfl,rfl,
  Trail.atTick (mode:=3) (d:=2) hi rfl Ribbon.Store.cubic strongPeak.gv ok.strong,
  Trail.atTick (mode:=5) (d:=3) hi rfl Ribbon.Store.quartic strongPeak.hv ok.high,
  Trail.atTick (mode:=5) (d:=3) hi rfl Ribbon.Store.quartic hz ok.reverse,
  Trail.atTick (mode:=3) (d:=2) hi rfl Ribbon.Store.cubic billPeak.gv ok.base,
  Trail.atTick (mode:=5) (d:=3) hi rfl Ribbon.Store.quartic billPeak.hv ok.front,?_⟩
 intro tab pool w t hx source n hn
 exact ok.boundary hx source (Bool.and_eq_true_iff.mp (Iris71.Certificate.allN_eq.mp ok.ticks n (Nat.lt_succ_of_le hn))).1
theorem admitPeak(hv:naJ6 v P)(o:OpenGroup c.panel R₀)
  (h:Measured c.panel R₀):AdmitGrade billPeak P (WithGrade R₀ v):=by
 have hf:=o.2.2.1
 norm_num[Dual.val,Dual.unit,rat] at hf
 obtain⟨hg,hh⟩:=hv.directions peak_gates
 constructor
 · unfold Entry.g
   split
   · next h₀=>
      intro _
      refine⟨hg h₀,?_⟩
      change 3/100*R₀.G≤R₀.N
      linarith only[hf,h.low]
   exact fun h₀=>(h₀ rfl).elim
 unfold Entry.h
 split
 · next h₀=>
    intro _
    refine⟨hh h₀,?_⟩
    change 303/10000*R₀.H≤R₀.N
    linarith only[hf,h.height]
 exact fun h₀=>(h₀ rfl).elim
theorem fifthScreen(hv:naJ6 v P)(h:v.useG=true):
  baseProjection.Screen mZPeak P∧Weak.ZSite baseProjection mZPeak P:=by
 obtain⟨F,d,p,y⟩:=(hv.directions peak_gates).1 h
 exact⟨⟨F,d,p,le_trans (show mZPeak.Y≤billPeak.g.Y by norm_num[mZPeak,billPeak,mgPeak]) y⟩,
  Weak.ZSite.of_screen ⟨F,d,p,le_trans (show mZPeak.gain*mZPeak.Y≤billPeak.g.Y by
   norm_num[mZPeak,billPeak,mgPeak]) y⟩⟩
theorem baseSite(hv:naJ6 v P)
  (hg:v= .weak→ Weak.Site baseProjection billPeak.g P)
  (hr:(WithGrade R₀ v).g≠0):Weak.Site baseProjection billPeak.g P:=by
 have h:v.useG=true:=by
  by_contra hn
  exact hr (by simp[WithGrade,Entry.g,hn])
 cases v with
 | full=>
  change Iris71.Geo.Classified .full P at hv
  rcases hv with h|⟨F,d,p,hy⟩
  · contradiction
  exact Weak.Site.of_screen ⟨F,d,p,le_trans (show billPeak.g.gain*billPeak.g.Y≤topRate by
   norm_num[billPeak,mgPeak,topRate]) hy⟩
 | weak=>exact hg rfl
 | _=>contradiction
theorem chooseRaw(hp:P≠ ⊥)(o:OpenGroup c.panel R₀)
  (h:Measured c.panel R₀)(ha:AdmitGrade billPeak P (WithGrade R₀ v))
  (hg:(WithGrade R₀ v).g≠0→ Weak.Site baseProjection billPeak.g P){z:ℚ}
  (values:z≠0→z=R₀.G∧baseProjection.Screen mZPeak P∧Weak.ZSite baseProjection mZPeak P)
  (u:Peak.Classified c (WithGrade R₀ v) z):ChoiceAt c P R₀:=by
 refine⟨v,z,fun he=>(hp he).elim,ha,hg,?_,?_,u⟩
 · intro hz
   obtain⟨he,hs,hzsite⟩:=values hz
   refine⟨hp,he,hs,?_,hzsite⟩
   change 3/100*z≤R₀.N
   have hf:=o.2.2.1
   norm_num[Dual.val,Dual.unit,rat] at hf
   linarith only[he,hf,h.low]
 change z≤2*R₀.H
 by_cases hz:z=0
 · rw[hz];exact mul_nonneg (by norm_num) h.height
 linarith only[h.low,(values hz).1]
theorem chooseFrom(hp:P≠ ⊥)(o:OpenGroup c.panel R₀)
  (h:Measured c.panel R₀)(hv:naJ6 v P)
  (hg:v= .weak→ Weak.Site baseProjection billPeak.g P){z:ℚ}
  (values:z≠0→z=R₀.G∧baseProjection.Screen mZPeak P∧Weak.ZSite baseProjection mZPeak P)
  (u:Peak.Classified c (WithGrade R₀ v) z):ChoiceAt c P R₀:=
 chooseRaw hp o h (admitPeak hv o h) (baseSite hv hg) values u
def ordinaryPanel(c:Peak.Concert):QuotePanel:=
 {c.panel with sheet:={c.core.sheet with book:=fun x=>{c.core.sheet.book x with fee:=0}}}
theorem noAxisCase(hp:P≠ ⊥)(o:OpenGroup c.panel R₀)
  (h:Measured c.panel R₀)(hv:naJ6 v P)(ok:Peak.earlyWell c.panel=true)
  (obs:Observed c.panel (WithGrade R₀ v))
  (it:Item (ordinaryPanel c) (WithGrade R₀ v)):
  ChoiceAt c P R₀:=by
 cases it with
 | free ht=>exact(o.2.1.ne ht).elim
 | small hs=>
  have hn:v≠ .weak:=by
   intro he
   subst v
   cases hs with
   | front hf _=>contradiction
   | back hf _=>contradiction
   | proper hf _=>rcases hf with hf|hf<;>contradiction
  exact chooseFrom hp o h hv (fun he=>(hn he).elim) (fun h=>(h rfl).elim) (Peak.small obs ok hs)
 | @curve k hk=>
  have route:=Peak.profile obs ok hk
  by_cases he:k=10
  · subst k
    have hv':v= .weak:=hk.kind.trans (show face 10= .weak from rfl)
    subst v
    have hg:AdmitGrade billPeak P (WithGrade R₀ .front):=by
     exact⟨fun h=>(h rfl).elim,(admitPeak hv o h).2⟩
    change Peak.Classified c (WithGrade R₀ .front) R₀.G at route
    exact chooseRaw hp o h hg (fun h=>(h rfl).elim)
     (fun _=>⟨rfl,fifthScreen hv rfl⟩) route
  rw[Peak.ordinaryGrade.other he] at route
  have hn:v≠ .weak:=by
   have hk':v=face k:=hk.kind
   rw[hk']
   simp[face,he]
   split_ifs<;>simp
  apply chooseFrom hp o h hv (fun h=>(hn h).elim) _ route
  intro hz
  split at hz
  · next hu=>
     rw[if_pos hu]
     refine⟨rfl,fifthScreen hv ?_⟩
     change (WithGrade R₀ v).family.useG=true
     rw[hk.kind]
     unfold Peak.Uses at hu
     unfold face
     split_ifs<;>first | rfl | omega
  contradiction
 | axis hk hu path charge=>
   have hn:R₀.N≤Dual.val 0:=charge.limit
   have hp:=(mul_nonneg (Dual.val_nn _) h.height).trans_lt o.2.2.1
   exact(hp.not_ge (hn.trans val_zero.le)).elim
end Iris71.Certificate.Corridor.Section
end
end
section
noncomputable section
namespace Iris71.Certificate.Corridor.Section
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
open Iris71.Certificate.Interval Iris71.Dual
open Live72
theorem fullObservation{c:Peak.Concert}{v:Family}{u:Entry}
  (meas:Measured c.panel u)(side:val c.core.sheet.law.tax.s*u.Q≤u.H)
  (caps:naW2 c.panel P u)(hv:na1I v P):
  Observed c.panel (WithGrade u v):=
 ⟨meas.start,meas.stop,meas.count,meas.ceiling,meas.debit,meas.pay,side,meas.degree,
  meas.height,meas.other,meas.low,meas.half,meas.plain,caps v hv.1 hv.2⟩
theorem ordinaryPeak{tab:Layers (value 11168834)}
  (s:Selection N G C (14875/1000) tab 5201012 (bp0::peakLane) i j)
  (q:Regular N C i j g w₀ Γ Δ cut)(u:Ruling.Tuned.Agreement g w₀ Γ h)
  (hl:1075≤h)(hu:h≤1256)(hn:264940000000000000=Γ.card)
  (hp:P∈sponsors N C i Δ cut)(hne:P≠ ⊥)(axis:isAxis P=false)
  (o:OpenGroup (Peak.venue i).panel (postedRow N C i billPeak Δ cut P))
  (meas:Measured (Peak.venue i).panel (postedRow N C i billPeak Δ cut P))
  (live:Live72 g w₀ Γ (fiber Δ (home N C i cut) P) h P (postedRow N C i billPeak Δ cut P))
  (caps:naW2 (Peak.venue i).panel P (postedRow N C i billPeak Δ cut P)):
  ChoiceAt (Peak.venue i) P (postedRow N C i billPeak Δ cut P):=by
 let panel:=ordinaryPanel (Peak.venue i)
 have terms:=Peak.all_terms i s.located.row
 have prices:=Peak.specs i s.located.row
 have tune:=terms.tuning hl hu
 obtain⟨v,hv,hb,cert⟩:=live.ordinaryRoute (b:=panel) axis hn (lids prices.2 o caps) prices.1 tune
 have pay:=Peak.service (g:=g) (w:=w₀) (t:=Γ) (h:=h) u hl hu s
 have paid:Service g w₀ Γ N C i j (14875/1000) panel:=⟨pay.lines,pay.face⟩
 have hi:=(Peak.all_ready i s.located.row).high.symm.trans_le terms.upper
 have it:=q.peakItem (p:=panel) (D:=billPeak) (v:=v) s hp hne
  (Sheets.frame terms.frame) tune u hi (by decide) paid peak_limits live.right cert
 have ctr:=q.control (D:=billPeak) s hp hne terms.frame.2.2.1
 exact noAxisCase hne o meas hv terms.ok (fullObservation meas ctr caps ⟨hv,hb⟩) it
end Iris71.Certificate.Corridor.Section
end
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Peak
open Iris71.Dual
def Last(i:Bin):Prop:=
 let b:=(venue i).core.sheet
 (b.row b.n).C≤1200*unit∧(b.row (closeIndex (venue i).panel)).G≤668*unit
private theorem added{i:Bin}{l:List Bin}
  (h:Last i)(t:∀j∈l,Last j):∀j∈i::l,Last j:=by
 intro j hj
 rcases List.mem_cons.mp hj with hj|hj
 · exact hj.symm ▸ h
 exact t j hj
theorem last:∀i∈bp0 :: peakLane,Last i:=by
 exact
  added (i:=bp0) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp1) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp2) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp3) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp4) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp5) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp6) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp7) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp8) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp9) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp10) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp11) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp12) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp13) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp14) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp15) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp16) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp17) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp18) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp19) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp20) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp21) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp22) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp23) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp24) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp25) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp26) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp27) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp28) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp29) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp30) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp31) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp32) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp33) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp34) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp35) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp36) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp37) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp38) (by unfold Last;dsimp only;decide+kernel) <|
  added (i:=bp39) (by unfold Last;dsimp only;decide+kernel) <|
  fun _ h=>by simp at h
end Iris71.Certificate.Corridor.Auction.Peak
namespace Atlas71.Physical.Mixed.Numeric
open Atlas71.Multi Iris71 Iris71.Geo Iris71.Geo.Radial.Quintic
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Auction
open Iris71.Certificate.Corridor.Section
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
open Iris71.Certificate.Corridor.Section.Live72
def PeakAxes:Prop:=
 ∀{g w t h m},Ruling.Tuned.Agreement g w t h→264940000000000000=t.card →
  1075≤h→h≤1256→801≤ m→m≤h →
  Catalog.Coast5 g w t h m→Iris71.Geo.Radial.Sextic.Uniform.Catalog.Coast6 g w t h m →
  (∀C τ:ℕ,2*h+m≤C→ C≤τ→47226+h≤τ+2*m→ Atlas71.Lift.HasMixedLift g w t h τ C) →
  ∀{N:Net Ω (Fin 5)} {tab:Layers (value 11168834)} {i j:Bin},
  Selection N (3*h*14875) (3*h*1000) (14875/1000) tab 5201012 (bp0::peakLane) i j →
  (Settlement.mkFrame 11168834 14875 i j).safe (Settlement.peakCost i) →
  (∀z∈t,N.top (RingHom.ker (MvPolynomial.aeval (R:=Ω) (point g w z)))=0) →
  ∀cut,Assignment N (3*h*1000) (gateTime j) g w t cut→ ∀P∈sponsors N (3*h*1000) i (keepOnly N (3*h*1000) i t cut) cut,P≠ ⊥ →
   let a:=postedRow N (3*h*1000) i Iris71.Certificate.Interval.billPeak (keepOnly N (3*h*1000) i t cut) cut P
   OpenGroup (Peak.venue i).panel a→isAxis P=true →
   Measured (Peak.venue i).panel a →
   Live72 g w t (fiber (keepOnly N (3*h*1000) i t cut) (home N (3*h*1000) i cut) P) h P a →
   naW2 (Peak.venue i).panel P a→ ChoiceAt (Peak.venue i) P a
open Iris71.Certificate.Interval
theorem groups_of_axes(f:PeakAxes):PeakGroups:=by
 intro g w t h m u hn hl hu hs hm h5 h6 lift N tab i j s safe hits cut chosen P hp hne r o
 let C:=3*h*1000
 let Δ:=keepOnly N C i t cut
 let pick:=choose N C i billPeak Δ cut
 have ht:median<value i.stop:=lt_of_eq_of_lt
  (show median=Settlement.mid by norm_num[median,Settlement.mid,value,Iris71.Certificate.rat]) safe.2.2.1
 have keep:=chosen.keep ht
 have q:Regular N C i j g w t Δ cut:=⟨chosen,ht,keep.sub,keep.ok⟩
 have ready:=Peak.all_ready i s.located.row
 have reg:=q.register (14875/1000) pick s.located.gap
 have inv:=q.invoices u hn ⟨by omega,by omega⟩ (d:=76142) (.inl ⟨by omega,rfl⟩) mgPeak
  (by norm_num[mgPeak])
  (by norm_num[Ruling.Tuned.trimRate,Iris71.Dual.V,mgPeak,Settlement.scale])
  (14875/1000) pick
 have pay:=Peak.service (g:=g) (w:=w) (t:=t) (h:=h) u (by omega) hu s
 have meas:Measured (Peak.venue i).panel r:=q.measured (D:=billPeak) s hn ready.stop ready.high hp pay
 obtain⟨d,ok⟩:=Peak.enrolled i s.located.row
 have tc:=peak_book ok s.located.valid
 have coins:=Peak.expandedPeak s.survey s.located ok.clock
 have caps:naW2 (Peak.venue i).panel P r:=by
  intro v hv hb
  have sH:v= .full→firstProjection.lens.Rebates strongPeak.h {P} id
    (fun J=>(registerRow N C i (14875/1000) Δ cut pick J).H):=by
   intro heq
   have hhigh:=o.2.2.1
   norm_num[Dual.val,Dual.unit,Iris71.Certificate.rat] at hhigh
   apply q.full_rebate u (by omega) rfl (by norm_num[strongPeak,mHPeak])
    (by norm_num[strongPeak,mHPeak]) strongPeak.hc.volume (14875/1000) pick _ hp
   · change 303/10000*r.H≤r.N
     linarith only[hhigh,meas.height]
   · subst v
     exact hv
  exact reg.tick hp hne s tc coins inv peak_gates rfl rfl ⟨hv,hb⟩ o meas.low
   (fun _=>baseProjection.rebate_free (by norm_num[strongPeak,mGPeak])) sH
   (fun _=> .inr (fun n hn=>of_decide_eq_true
    (Bool.and_eq_true_iff.mp (Iris71.Certificate.allN_eq.mp ok.ticks n (Nat.lt_succ_of_le hn))).2))
   (fun _=>firstProjection.lens.rebate_free (by norm_num[billPeak,mhPeak]))
 have lastCap:r.H≤1460∧r.J≤1460:=by
  have ht':=o.2.1.le.trans (Iris71.Dual.val_le.mpr (Peak.specs i s.located.row).2.1)
  obtain⟨hc,_⟩:=Peak.last i s.located.row
  have v:=caps .base trivial (by simp) _ le_rfl ht'
  have lim:=(Iris71.Dual.val_le.mpr hc).trans
   (show Iris71.Dual.val (1200*Iris71.Dual.unit)≤1460 by
    norm_num[Iris71.Dual.val,Iris71.Dual.unit,Iris71.Certificate.rat])
  exact⟨v.2.2.2.2.2.1.trans lim,v.2.2.2.2.2.2.trans lim⟩
 have live:=q.livePeak s peak_limits u ⟨by omega,by omega⟩ (by norm_num) hp hne o lastCap
 cases he:isAxis P with
 | false=>exact ordinaryPeak s q u (by omega) hu hn hp hne he o meas live caps
 | true=>exact f u hn hl hu hs hm h5 h6 lift s safe hits cut chosen P hp hne o he meas live caps
end Atlas71.Physical.Mixed.Numeric
end
end
section
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual
open scoped Classical
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}{E:ℚ}
structure PeakFence(r:Entry) (P:Ideal R) (E:ℚ):Prop where
 par:Parent P true
 size:10751/1000≤E
 degree:r.G=E*degreeG P
 front:E*degreeI P=4*Lines.B*(r.H-r.G/2)
 back:E*degreeJ P=4*Lines.A*(r.J-r.G/2)
 left:r.H≤1200
 right:r.J≤1200
 wide:14875/1000≤E
 full:Iris71.Geo.Classified .full P→ r.G≤668
 first:Iris71.Geo.Classified .front P→ r.H≤640
 second:Iris71.Geo.Classified .back P→ r.J≤640
namespace PeakFence
variable(a:PeakFence r P E)
include a
theorem bound(hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d)(hy:1≤planeY F):
  AxisBounds P F∧planeA F≤11000∧planeB F≤2000∧degreeG P≤185:=by
 have ha:=height_axis p.pos (p.lowerJ a.par.prime a.par.size hv)
 have hb:=height_axis p.pos (p.lowerI a.par.prime a.par.size hv)
 have hi:0≤degreeI P:=by linarith only[hb,Nat.cast_nonneg (α:=ℚ) (planeB F)]
 have hj:0≤degreeJ P:=by linarith only[ha,Nat.cast_nonneg (α:=ℚ) (planeA F)]
 have hg:=p.one_le a.par.size hy
 have h₀:0≤degreeG P:=by linarith only[hg]
 have hd:=a.degree
 have h₁:=a.front
 have h₂:=a.back
 norm_num[Lines.A,Lines.B] at h₁ h₂
 have hl:degreeG P≤185∧degreeI P≤1270∧degreeJ P≤16480:=by
  have he:=a.wide
  have hs:=mul_le_mul_of_nonneg_right he h₀
  have ht:=mul_le_mul_of_nonneg_right he hi
  have hu:=mul_le_mul_of_nonneg_right he hj
  constructor
  · linarith only[ht,h₁,a.left,hd,hs,hi]
  constructor
  · linarith only[ht,h₁,a.left,hd,hs,h₀]
  linarith only[hu,h₂,a.right,hd,hs,h₀]
 have hm:(planeA F:ℚ)≤11000∧(planeA F:ℚ)*degreeG P≤11800*93:=by
  by_cases h:500≤planeA F
  · have hx:(planeA F:ℚ)≤11000∧degreeG P≤93:=by
     have he:=a.wide
     have hs:=mul_le_mul_of_nonneg_right he h₀
     have hu:=mul_le_mul_of_nonneg_right he hj
     have wt:=p.lowerJ a.par.prime a.par.size hv
     have pos:(1:ℚ)≤d:=by exact_mod_cast p.pos
     have raw:=le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℚ) (planeA F)) pos
     norm_num[θ] at wt
     constructor<;>linarith only[hu,h₂,a.second (p.back h),hd,hs,hg,hj,wt,raw]
    exact⟨hx.1,(mul_le_mul hx.1 hx.2 h₀ (by norm_num)).trans (by norm_num)⟩
  have hz:(planeA F:ℚ)≤500:=by exact_mod_cast (show planeA F≤500 by omega)
  exact⟨hz.trans (by norm_num),(mul_le_mul hz hl.1 h₀ (by norm_num)).trans (by norm_num)⟩
 refine⟨⟨hg,hl.1.trans (by norm_num),hi,hj,hl.2.1,hl.2.2,hm.1.trans (by norm_num),hm.2,hb⟩,
  by exact_mod_cast hm.1,?_,hl.1⟩
 by_cases h:18≤planeB F
 · have hs:=mul_le_mul_of_nonneg_right a.size h₀
   have ht:=mul_le_mul_of_nonneg_right a.size hi
   have hf:=a.first (p.front hy (.inl ⟨hy.trans p.xy,h⟩))
   have hu:(planeB F:ℚ)≤2000:=by linarith only[hb,hf,h₁,ht,hd,hs,h₀]
   exact_mod_cast hu
 omega
end PeakFence
end Iris71.Certificate.Corridor.Section
end
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
variable{a b v u k i y n x:ℚ}
structure PeakAxisRoom(v i y:ℚ):Prop where
 one:1≤v
 front:0≤ i
 spare:119/16*v≤y
 price:i≤17/20*(y-119/16*v)
theorem PeakAxisRoom.low(q:PeakAxisRoom v i y):7≤y:=
 by linarith only[q.one,q.spare]
theorem PeakAxisRoom.prod(q:PeakAxisRoom v i y):v*i≤29/1000*y^2:=by
 have hv:0≤v:=by linarith only[q.one]
 linarith only[mul_le_mul_of_nonneg_left q.price hv,sq_nonneg (y-119/8*v),sq_nonneg y]
theorem peak_axis_heavy(q:PeakAxisRoom v i y)(hx:y≤x)
  (h:n*Census.scale≤u*v*Census.p*(k*i+b*v)+3500000000000)
  (h₁:u*(k*i+b*v)≤(380+167*v)*i):
  n≤val 157*(x+38)^2*y:=by
 have hv:0≤v:=by linarith only[q.one]
 have hy:0≤y:=by linarith only[q.low]
 have ht:380+167*v≤45/2*(x+38)-470:=by linarith only[q.spare,hx,hv]
 have hp:=mul_le_mul_of_nonneg_left h₁ hv
 have h₂:=mul_le_mul ht q.prod (mul_nonneg hv q.front) (by linarith only[hx,hy])
 have h₃:y^2≤(x+38)*y:=by
  linarith only[mul_le_mul_of_nonneg_right hx hy,hy]
 have h₄:=mul_le_mul_of_nonneg_left h₃ (by linarith only[hx,hy]:0≤x+38)
 have h₅:14175≤(x+38)^2*y:=by
  have hh:(45:ℚ)≤x+38:=by linarith only[q.low,hx]
  have he:(45:ℚ)^2≤(x+38)^2:=sq_le_sq' (by linarith only[hh]) hh
  exact(show(14175:ℚ)≤45^2*7 by norm_num).trans
   (mul_le_mul he q.low (by norm_num) (sq_nonneg _))
 norm_num[val,Certificate.rat,unit,Census.p,Census.scale] at h ⊢
 linarith only[h,hp,h₂,h₄,h₅,show(49:ℚ)≤y^2 by nlinarith only[q.low]]
theorem PeakAxisRoom.medium(q:PeakAxisRoom v i y)(hb:b≤183/100*i)
  (h:n*Census.scale≤34*v*Census.p*(2/θ*i+b*v)+3500000000000)(hx:y≤x):
  n≤val 157*(x+38)^2*y:=by
 apply peak_axis_heavy q hx h
 have hv:0≤v:=by linarith only[q.one]
 rw[θ]
 linarith only[q.front,mul_le_mul_of_nonneg_right q.one q.front,mul_le_mul_of_nonneg_right hb hv,mul_nonneg hv q.front]
theorem PeakAxisRoom.large(q:PeakAxisRoom v i y)(hb:b≤183/100*i)
  (h:n*Census.scale≤34*v*Census.p*((v+1)/θ*i+b*v)+3500000000000)(hx:y≤x):
  n≤val 157*(x+38)^2*y:=by
 apply peak_axis_heavy q hx h
 have hv:0≤v:=by linarith only[q.one]
 rw[θ]
 linarith only[q.front,mul_le_mul_of_nonneg_right hb hv,mul_nonneg hv q.front]
theorem peak_axis_rate(hv:1≤v)(ha:v≤87):
  AxisRate (v/Plane.a θ) (34*v):=by
 rw[show v/Plane.a θ=1/Plane.a θ*v by ring]
 apply axis_rate hv ha<;>norm_num[Plane.a,θ,reciprocal,max_def,min_def]
end Iris71.Geo
end
noncomputable section
namespace Iris71.Certificate.Corridor.Section.PeakFence
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual
open scoped Classical
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}{E:ℚ}
variable{g:Decoders}{w:K}{t Γ:Finset K}{h:ℕ}{φ:Phase}
theorem proper(a:PeakFence r P E)(hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d)
  (hy:1≤planeY F)(hx:planeY F=1→4≤planeX F)(hn:ParentProbe P F)
  (pk:nae0 g w t h)(tc:Tuning72 φ h)(pr:φ.L≤72936)
  (sub:Γ⊆t)(hon:On g w P Γ)(cnt:r.N*Census.scale≤Γ.card)
  (high:val 6000000*r.H<r.N):
  (r.N≤val 8400*(r.H+35)*r.H) ∨
  ((Iris71.Geo.Classified .full P∨Iris71.Geo.Classified .front P) ∧
   ∀x≥r.H,r.N≤val 157*(x+38)^2*r.H):=by
 obtain⟨b,_,_,ht⟩:=a.bound hv p hy
 have hf:=a.front
 norm_num[Lines.B] at hf
 have hg:=a.degree
 have h₀:0≤degreeG P:=by linarith only[b.one]
 have h₁:=mul_le_mul_of_nonneg_right a.size h₀
 have h₂:=mul_le_mul_of_nonneg_right a.size b.front
 have hm:10751/2000*degreeG P≤r.H:=by linarith only[hf,hg,h₁,h₂,b.front]
 have he:degreeI P≤1171/1000*(r.H-10751/2000*degreeG P):=by
  linarith only[hf,hg,h₁,h₂,b.front]
 have room' (h:14875/1000≤E):PeakAxisRoom (degreeG P) (degreeI P) r.H:=by
  have hs:=mul_le_mul_of_nonneg_right h h₀
  have hu:=mul_le_mul_of_nonneg_right h b.front
  refine⟨b.one,b.front,?_,?_⟩<;>linarith only[hf,hg,hs,hu,h₀,b.front]
 have rd:=axis_read_high a.par p hy (by by_cases hf:planeY F=1<;>[exact .inr (hx hf);omega])
 by_cases h:2≤planeY F∨6≤planeX F
 · have hc:=p.full (h.imp_right fun u=>Or.inl ⟨hy,u⟩)
   have hv':degreeG P≤46:=by
    linarith only[mul_le_mul_of_nonneg_right a.wide h₀,a.full hc,hg]
   have hfc:=p.fee_le a.par.size
   have hy':=(Dual.slope.le_fee (by exact_mod_cast p.xy)).trans hfc
   have hx':θ*(planeX F:ℚ)≤degreeG P+1:=by
    unfold Plane.fee at hfc
    linarith only[hfc,mul_nonneg (sub_nonneg.mpr Dual.slope.lt.le) (Nat.cast_nonneg (α:=ℚ) (planeY F))]
   have hk:(degreeG P+1)/θ≤90∨(degreeG P+1)/θ≤144∧20≤degreeG P∧degreeG P≤46:=by
    rw[θ]
    rcases le_total (degreeG P) 20 with ht|ht
    · left;linarith
    exact Or.inr ⟨by linarith only[hv'],ht,hv'⟩
   have hs:=cnt.trans (axis_sum a.par pk tc pr sub hon p hy hn b rd (axis_rate_full b.one (hv'.trans (by norm_num))) hx' (add_le_add hy' le_rfl) hk)
   exact .inr ⟨.inl hc,fun _ h=>(room' a.wide).large b.seedB hs h⟩
 have hx':θ*(planeX F:ℚ)≤2:=by
  unfold θ
  linarith only[show(planeX F:ℚ)≤5 by exact_mod_cast (show planeX F≤5 by omega)]
 have hy':(planeY F:ℚ)+1≤2:=by rw[show planeY F=1 by omega];norm_num
 have hk:2/θ≤90:=by norm_num[θ]
 by_cases hb:planeB F≤18
 · exact .inl (axis_base b.one hm he (by exact_mod_cast hb)
    (cnt.trans (axis_sum a.par pk tc pr sub hon p hy hn b rd (axis_rate_tall b.one ht) hx' hy' (Or.inl hk))))
 have hc:=p.front hy (.inl ⟨hy.trans p.xy,by omega⟩)
 have hv':degreeG P≤87:=by
  have li:(18:ℚ)≤planeB F:=by exact_mod_cast (show 18≤planeB F by omega)
  linarith only[a.first hc,mul_le_mul_of_nonneg_right a.wide h₀,
   mul_le_mul_of_nonneg_right a.wide b.front,hg,hf,b.seedB,li]
 have hs:=cnt.trans (axis_sum a.par pk tc pr sub hon p hy hn b rd (peak_axis_rate b.one hv') hx' hy' (Or.inl hk))
 exact .inr ⟨.inr hc,fun _ h=>(room' a.wide).medium b.seedB hs h⟩
end Iris71.Certificate.Corridor.Section.PeakFence
end
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual Iris71.Geo.Radial
open scoped Classical
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}{E:ℚ}{b:QuotePanel}
variable{g:Decoders}{w:K}{t Γ:Finset K}{h:ℕ}{H:Raw}
theorem PeakFence.floors(a:PeakFence r P E)(hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d):
  floorG E (planeX F) (planeY F)≤r.G ∧
  Port.height E (planeX F) (planeY F) (planeB F) Lines.B≤r.H ∧
  Port.height E (planeX F) (planeY F) (planeA F) Lines.A≤r.J:=by
 have he:0≤E:=by linarith only[a.size]
 have hg:floorG E (planeX F) (planeY F)≤r.G:=
  (mul_le_mul_of_nonneg_left (p.fee_le a.par.size) he).trans a.degree.ge
 have h₁:2*Plane.a θ*(planeB F:ℚ)≤degreeI P:=by
  rw[show 2*Plane.a θ=2*θ-θ^2 by unfold Plane.a;ring]
  exact(mul_le_mul_of_nonneg_left
   (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast p.pos:(1:ℚ)≤d))
   (by norm_num[θ])).trans (p.lowerI a.par.prime a.par.size hv)
 have h₂:2*Plane.a θ*(planeA F:ℚ)≤degreeJ P:=by
  rw[show 2*Plane.a θ=2*θ-θ^2 by unfold Plane.a;ring]
  exact(mul_le_mul_of_nonneg_left
   (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast p.pos:(1:ℚ)≤d))
   (by norm_num[θ])).trans (p.lowerJ a.par.prime a.par.size hv)
 refine⟨hg,?_,?_⟩
 · have hh:=(mul_le_mul_of_nonneg_left h₁ he).trans a.front.le
   norm_num[Port.height,Lines.B] at hh ⊢
   linarith only[hg,hh]
 have hh:=(mul_le_mul_of_nonneg_left h₂ he).trans a.back.le
 norm_num[Port.height,Lines.A] at hh ⊢
 linarith only[hg,hh]
end Iris71.Certificate.Corridor.Section
end
end
end
section
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Dual
open scoped Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
variable{M G C f h height:ℕ}{N:Net Ω (Fin 5)}{L:Layers (value M)}
variable{laneNo:ℕ}{i j:Bin}{p:QuotePanel}{base:Scheme}
variable{P:Ideal R}{F:R}{d:ℕ}{E:ℚ}{g:Decoders}{w:K}{t:Finset K}
variable{e:Entry}{c:Children N C i j}{a:Bounds}
theorem Batch.payPeak(u:Batch c g w t E e)(s:Selection N G C E L f (bp0::peakLane) i j)
  (frame:Sheets.Frame p.sheet.law.phase E)(tune:Tuning72 p.sheet.law.phase h)
  (pk:nae0 g w t h)(ht:i.hi≤8420)(hM:5411000≤M)
  (srv:Service g w t N C i j E p)
  (hc:Edge72.Checks p.sheet.law.tax)(he:0≤e.N)
  (through:∀J∈u.nodes,P≤J)(pl:PlaneLaw P F d)(hy:1≤planeY F)
  (hq:Plane.fee θ (planeX F) (planeY F)/θ+1≤a.tick)
  (hx:val a.z*e.N≤Lines.B*Plane.fee θ (planeX F) (planeY F)):
  p.sheet.law.AxisPaid a e:=by
 apply u.axisPay srv he
 intro J hj hd r hr m hm hm' z hz
 have π:=u.peakPanel s frame tune pk ht hM hj hd hr.1
 have hvalid:=c.valid J (u.some hj)
 rw[hd] at hvalid
 have hp:Surface J:=(hvalid.resolve_left (by simp)).2
 have cart:=Sheets.cartesian (p:=p) s c (u.some hj) hd hp ht hM hr.1 (u.time J hj) pk tune frame
  (u.subset J hj) (u.onCurve J hj)
 have h₀:=π.reads pl.prime (through J hj pl.mem) pl.free hy
 let B:=surfaceSheet J π.size.le (u.fibre J).card
 have hq':=Edge72.sheet (z:=min e.N B.N) h₀ frame cart hr (by exact_mod_cast pl.xy)
  (by exact_mod_cast hy) (surfaceN_nn (projected_dimension π.prime π.size π.seeds true).le)
  (projected_N π.prime π.size π.seeds true) rfl hq (min_le_right _ _) (le_min he B.samples)
  ((mul_le_mul_of_nonneg_left (min_le_left _ _) (val_nn a.z)).trans hx) hc hm hm' hz
 unfold Sheets.Card.q at hq'
 unfold Children.samples Children.loss Children.pay
 rw[hd,if_pos rfl,u.time J hj]
 change _≤(e.t-value 215000)*((surfaceH J+Lines.B*surfaceN J)/Sheets.norm E)
 rw[←mul_div_assoc]
 exact hq'
namespace Peak
private theorem more{i:Bin}{l:List Bin}
  (h:Edge72.Pass 0 (venue i).panel)(t:∀j∈l,Edge72.Pass 0 (venue j).panel):
  ∀j∈i::l,Edge72.Pass 0 (venue j).panel:=by
 intro j hj
 rcases List.mem_cons.mp hj with hj|hj
 · exact hj.symm ▸ h
 exact t j hj
set_option maxHeartbeats 36000000 in
theorem physical:∀i∈bp0 :: peakLane,Edge72.Pass 0 (venue i).panel:=by
 exact
  more (i:=bp0) Kq <|
  more (i:=bp1) Kq <|
  more (i:=bp2) Kq <|
  more (i:=bp3) Kq <|
  more (i:=bp4) Kq <|
  more (i:=bp5) Kq <|
  more (i:=bp6) Kq <|
  more (i:=bp7) Kq <|
  more (i:=bp8) Kq <|
  more (i:=bp9) Kq <|
  more (i:=bp10) Kq <|
  more (i:=bp11) Kq <|
  more (i:=bp12) Kq <|
  more (i:=bp13) Kq <|
  more (i:=bp14) Kq <|
  more (i:=bp15) Kq <|
  more (i:=bp16) Kq <|
  more (i:=bp17) Kq <|
  more (i:=bp18) Kq <|
  more (i:=bp19) Kq <|
  more (i:=bp20) Kq <|
  more (i:=bp21) Kq <|
  more (i:=bp22) Kq <|
  more (i:=bp23) Kq <|
  more (i:=bp24) Kq <|
  more (i:=bp25) Kq <|
  more (i:=bp26) Kq <|
  more (i:=bp27) Kq <|
  more (i:=bp28) Kq <|
  more (i:=bp29) Kq <|
  more (i:=bp30) Kq <|
  more (i:=bp31) Kq <|
  more (i:=bp32) Kq <|
  more (i:=bp33) Kq <|
  more (i:=bp34) Kq <|
  more (i:=bp35) Kq <|
  more (i:=bp36) Kq <|
  more (i:=bp37) Kq <|
  more (i:=bp38) Kq <|
  more (i:=bp39) Kq <|
  fun _ h=>by simp at h
end Peak
end Iris71.Certificate.Corridor.Auction
end
end
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 36000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 48000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Port.Peak
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Iris71.Dual Iris71.Geo.Radial
open scoped Classical
def shore0(i:ℕ):ℕ:=
 (if i<1188 then
  (if i<594 then
  (if i<297 then
  (if i<148 then
  (entry 26 0xa2650980003450540db28994260000d1415036ca2650980003290540db28994260000f5c0322851af953c0003d700c8a146be54f0000f5c0322851af953c0003d700c8a146be54f0000f5c0322851af953c0003d700c8a146be54f0000f5c0322851af953c0003d700c8a146be54f0000f5c0322851af953c0003d700c8a146be54f0000f5c0322851af953c0003d700c8a146be54f0000f5c0322851af953c0003d700c8a146be54f0000f5c0322851af953c0003d700c8a146be54f0000f5c0322851af953c0003d700c8a146be54f0000f5c0322851af953c0003d700c8a146be54f0000f5c0322851af953c0003d700c8a146be54f0000f5c0322851af953c0003d700c8a146be54f0000f5c0322851af953c0003d700c8a146be54f0000f5c0322851af953c0003d700c8a146be54f0000f5c0322851af953c0003d700c8a146be54f0000f5c0322851af953c0003d700c8a146be54f0000f5c0322851af953c0003d700c8a146be54f0000f5c0322851af953c0003d700c8a146be54f0000f5c0322851af953c0003d700c8a146be54f0000f5c0322851af953c0003d700c8a146be54f0000ec40322851af953c0003b100c8a146be54f0000e540322851af953c00037b00c8a146be54f0000d7c0322851af953c00034500c8a146be54f (i-0)) else
  (entry 26 0x3cb02925214491a50000ec40a4948512469400039502925214491a50000dec0a4948512469400035f02925214491a5000107415036ca26509800041d0540db2899426000107415036ca26509800041d0540db2899426000107415036ca26509800041d0540db2899426000107415036ca2650980004010540db2899426000100415036ca2650980004010540db2899426000100415036ca2650980004010540db28994260000f9c15036ca2650980003e70540db28994260000f9c15036ca2650980003e70540db28994260000f9c15036ca2650980003e70540db28994260000f9c15036ca2650980003e70540db28994260000f9c15036ca2650980003e70540db28994260000f9c15036ca2650980003cb0540db28994260000f2c15036ca2650980003cb0540db28994260000f2c15036ca2650980003cb0540db28994260000ec415036ca2650980003b10540db28994260000ec415036ca2650980003b10540db28994260000ec415036ca2650980003b10540db28994260000ec415036ca2650980003950540db28994260000e5415036ca2650980003950540db28994260000dec15036ca26509800037b0540db28994260000dec15036ca26509800037b0540db28994260000d7c15036ca26509800035f0540db28994260000d7c15036c (i-148))) else
  (if i<445 then
  (entry 25 0x6c1dbd00010740d6bccd83b7a00020e81ad799b076f40003e7035af3360ede800079606b5e66c1dbd0000ec40d6bccd83b7a0001bd81ad799b076f400053d0524a45124694000a7a0a4948a248d280014f41492914491a500029e829252289234a00053d0524a45124694000a560a4948a248d280014ac1492914491a5000295829252289234a00052b0524a45124694000a540a4948a248d2800143c1492914491a500027a829252289234a0004f50524a451246940009ea0a4948a248d280013d01492914491a500027a029252289234a0004d90524a451246940009800a4948a248d280012fc1492914491a500025f829252289234a0004bf0524a451246940009460a4948a248d280012241492914491a5000244829252289234a0004890524a451246940009120a4948a248d280012241492914491a5000236029252289234a0004530524a451246940008d20a4948a248d280013d41492914491a500026c829252289234a0004bf0524a451246940009460a4948a248d280012241492914491a5000244829252289234a0004530524a451246940008a60a4948a248d280010dc1492914491a500020e829252289234a00041d0524a451246940007ce0a4948a248d28000f9c1492914491a5 (i-297)) else
  (entry 24 0x48904ec36a2106400046d04ec36a2106400045304ec36a2106400041d04ec36a2106400040104ec36a210640003e704ec36a210640003b104ec36a2106400039504ec36a2106400053d06b5e6d83b7a00053d06b5e6d83b7a00053d06b5e6d83b7a00053d06b5e6d83b7a00053d06b5e6d83b7a00053d06b5e6d83b7a00053d06b5e6d83b7a00053d06b5e6d83b7a00053d06b5e6d83b7a00053d06b5e6d83b7a00053d06b5e6d83b7a00053d06b5e6d83b7a00053d06b5e6d83b7a00053d06b5e6d83b7a00053d06b5e6d83b7a00053d06b5e6d83b7a00053d06b5e6d83b7a00053d06b5e6d83b7a00053d06b5e6d83b7a00053d06b5e6d83b7a00053d06b5e6d83b7a00053d06b5e6d83b7a00053d06b5e6d83b7a00053d06b5e6d83b7a00053d06b5e6d83b7a00053d06b5e6d83b7a00052b06b5e6d83b7a00052b06b5e6d83b7a00050f06b5e6d83b7a0004f506b5e6d83b7a0004f406b5e6d83b7a0004c006b5e6d83b7a0004bf06b5e6d83b7a0004bf06b5e6d83b7a00048906b5e6d83b7a00048906b5e6d83b7a00046d06b5e6d83b7a0003c506b5e6d83b7a0004bf06b5e6d83b7a00048906b5e6d83b7a00046d06b5e6d83b7a00045306b5e6 (i-445)))) else
  (if i<891 then
  (if i<742 then
  (entry 24 0x8190240004a303d99881902400048903d99881902400045303d99881902400041d03d99881902400041d03d9988190240003e703d9988190240003cb03d9988190240003b103d99881902400037b03d99881902400053d04ec36a2106400053d04ec36a2106400053d04ec36a2106400053d04ec36a2106400053d04ec36a2106400053d04ec36a2106400053d04ec36a2106400053d04ec36a2106400053d04ec36a2106400053d04ec36a2106400053d04ec36a2106400053d04ec36a2106400053d04ec36a2106400053d04ec36a2106400053d04ec36a2106400053d04ec36a2106400053d04ec36a2106400053d04ec36a2106400053d04ec36a2106400053d04ec36a2106400053d04ec36a2106400053d04ec36a2106400053d04ec36a2106400053d04ec36a2106400053d04ec36a2106400053d04ec36a2106400053d04ec36a2106400053d04ec36a2106400053d04ec36a2106400052b04ec36a2106400052b04ec36a210640004f504ec36a210640004f504ec36a210640004d004ec36a210640004bf04ec36a210640004a304ec36a2106400048904ec36a2106400043704ec36a2106400043a04ec36a210640004bf04ec36a21064 (i-594)) else
  (entry 24 0x3d70322856be54f0003d70322856be54f0003d70322856be54f0003d70322856be54f0003d70322856be54f0003d70322856be54f0003cb0322856be54f0003b10322856be54f0003950322856be54f00037b0322856be54f00035f0322856be54f00053d03d99881902400053d03d99881902400053d03d99881902400053d03d99881902400053d03d99881902400053d03d99881902400053d03d99881902400053d03d99881902400053d03d99881902400053d03d99881902400053d03d99881902400053d03d99881902400053d03d99881902400053d03d99881902400053d03d99881902400053d03d99881902400053d03d99881902400053d03d99881902400053d03d99881902400053d03d99881902400053d03d99881902400053d03d99881902400053d03d99881902400053d03d99881902400053d03d99881902400053d03d99881902400053d03d99881902400053d03d99881902400052b03d99881902400052a03d9988190240004f503d9988190240004f403d9988190240004bf03d9988190240004bf03d99881902400048903d99881902400043a03d99881902400052b03d9988190240004f503d9988190240004bf03d998 (i-742))) else
  (if i<1039 then
  (entry 26 0xa2650980003950540db28994260000e5415036ca2650980003950540db28994260000dec15036ca26509800037b0540db28994260000dec15036ca26509800037b0540db28994260000d7c15036ca26509800035f0540db28994260000d1415036ca2650980003450540db28994260000ca415036ca2650980003d700c8a146be54f0000f5c0322851af953c0003d700c8a146be54f0000f5c0322851af953c0003d700c8a146be54f0000f5c0322851af953c0003d700c8a146be54f0000f5c0322851af953c0003d700c8a146be54f0000f5c0322851af953c0003d700c8a146be54f0000f5c0322851af953c0003d700c8a146be54f0000f5c0322851af953c0003d700c8a146be54f0000f5c0322851af953c0003d700c8a146be54f0000f5c0322851af953c0003d700c8a146be54f0000f5c0322851af953c0003d700c8a146be54f0000f5c0322851af953c0003d700c8a146be54f0000f5c0322851af953c0003d700c8a146be54f0000f5c0322851af953c0003d700c8a146be54f0000f5c0322851af953c0003d700c8a146be54f0000f5c0322851af953c0003d700c8a146be54f0000f5c0322851af953c0003d700c8a146be54f0000f5c0322851af953c0003d700c8a146be54f0000f5c0322851af953c0003d700c8a146be54f (i-891)) else
  (entry 26 0x48902925214491a500012240a4948512469400048902925214491a500011c40a4948512469400045e02925214491a50000e3c0a494851246940004ad02925214491a500013640a494851246940004bf02925214491a5000128c0a4948512469400048902925214491a500012240a4948512469400045302925214491a5000114c0a4948512469400041d02925214491a500010740a4948512469400040102925214491a50000f9c0a494851246940003e702925214491a50000ec40a494851246940003b102925214491a50000e440a4948512469400037b02925214491a5000107415036ca2650980004010540db2899426000100415036ca2650980004010540db2899426000100415036ca2650980004010540db28994260000f9c15036ca2650980003e70540db28994260000f9c15036ca2650980003e70540db28994260000f9c15036ca2650980003e70540db28994260000f9c15036ca2650980003e70540db28994260000f9c15036ca2650980003e70540db28994260000f2c15036ca2650980003cb0540db28994260000f2c15036ca2650980003cb0540db28994260000ec415036ca2650980003b10540db28994260000ec415036ca2650980003b10540db28994260000ec415036ca2650980003b10540db28994260000ec415036c (i-1039))))) else
  (if i<1782 then
  (if i<1485 then
  (if i<1336 then
  (entry 25 0x6c1dbd00014f40d6bccd83b7a00029e81ad799b076f400053d035af3360ede8000a7a06b5e66c1dbd00014f40d6bccd83b7a00029e81ad799b076f400053d035af3360ede8000a7a06b5e66c1dbd00014f40d6bccd83b7a00029e81ad799b076f400053d035af3360ede8000a7a06b5e66c1dbd00014f40d6bccd83b7a00029581ad799b076f400052b035af3360ede8000a1e06b5e66c1dbd00013d40d6bccd83b7a00027a01ad799b076f40004c0035af3360ede800097e06b5e66c1dbd000128c0d6bccd83b7a00024481ad799b076f4000489035af3360ede800087406b5e66c1dbd00010e80d6bccd83b7a00024481ad799b076f4000453035af3360ede80008a606b5e66c1dbd00010740d6bccd83b7a00020081ad799b076f40003e7035af3360ede800076206b5e66c1dbd0000e540d6bccd83b7a000295829252289234a00052b0524a45124694000a560a4948a248d280014a81492914491a5000287829252289234a0004f50524a451246940009ea0a4948a248d280013d41492914491a500027a029252289234a0004d80524a451246940009800a4948a248d280012fc1492914491a500025f829252289234a0004bf0524a4512469400097e0a4948a248d2800128c1492914491a5 (i-1188)) else
  (entry 24 0x41d03d99881902400040903d9988190240003e703d9988190240003b103d99881902400039503d99881902400053d04ec36a2106400053d04ec36a2106400053d04ec36a2106400053d04ec36a2106400053d04ec36a2106400053d04ec36a2106400053d04ec36a2106400053d04ec36a2106400053d04ec36a2106400053d04ec36a2106400053d04ec36a2106400053d04ec36a2106400053d04ec36a2106400053d04ec36a2106400053d04ec36a2106400053d04ec36a2106400053d04ec36a2106400053d04ec36a2106400053d04ec36a2106400053d04ec36a2106400053d04ec36a2106400053d04ec36a2106400053d04ec36a2106400052b04ec36a2106400050f04ec36a210640004f504ec36a210640004d904ec36a210640004bf04ec36a210640004a304ec36a2106400048904ec36a2106400043a04ec36a2106400043a04ec36a2106400043a04ec36a2106400045304ec36a2106400043704ec36a2106400041d04ec36a210640003e704ec36a210640003cb04ec36a210640003a504ec36a2106400053d06b5e6d83b7a00053d06b5e6d83b7a00053d06b5e6d83b7a00053d06b5e6d83b7a00053d06b5e6d83b7a00053d06b5e6 (i-1336))) else
  (if i<1633 then
  (entry 24 0x6be54f0003d70322856be54f0003d70322856be54f0003d70322856be54f0003d70322856be54f0003d70322856be54f0003d70322856be54f0003d70322856be54f0003d70322856be54f0003d70322856be54f0003d70322856be54f0003d70322856be54f0003d70322856be54f0003b10322856be54f0003b10322856be54f00037b0322856be54f00053d03d99881902400053d03d99881902400053d03d99881902400053d03d99881902400053d03d99881902400053d03d99881902400053d03d99881902400053d03d99881902400053d03d99881902400053d03d99881902400053d03d99881902400053d03d99881902400053d03d99881902400053d03d99881902400053d03d99881902400053d03d99881902400053d03d99881902400053d03d99881902400053d03d99881902400053d03d99881902400053d03d99881902400053d03d99881902400052b03d99881902400052a03d9988190240004f503d9988190240004f403d9988190240004bf03d9988190240004bf03d99881902400043a03d99881902400043a03d9988190240004d803d9988190240004bf03d99881902400048903d99881902400045303d998819024 (i-1485)) else
  (entry 26 0x45302925214491a5000114c0a4948512469400041d02925214491a500010740a4948512469400040102925214491a50000f9c0a494851246940003cb02925214491a50000ec40a4948512469400039502925214491a50000dec0a494851246940003b10540db28994260000ec415036ca2650980003b10540db28994260000ec415036ca2650980003b10540db28994260000e5415036ca2650980003950540db28994260000e5415036ca26509800037b0540db28994260000dec15036ca26509800037b0540db28994260000dec15036ca26509800035f0540db28994260000d1415036ca2650980003450540db28994260000ca415036ca2650980003d700c8a146be54f0000f5c0322851af953c0003d700c8a146be54f0000f5c0322851af953c0003d700c8a146be54f0000f5c0322851af953c0003d700c8a146be54f0000f5c0322851af953c0003d700c8a146be54f0000f5c0322851af953c0003d700c8a146be54f0000f5c0322851af953c0003d700c8a146be54f0000f5c0322851af953c0003d700c8a146be54f0000f5c0322851af953c0003d700c8a146be54f0000f5c0322851af953c0003d700c8a146be54f0000f5c0322851af953c0003d700c8a146be54f0000f5c0322851af953c0003d700c8a146be54f0000f5c032285 (i-1633)))) else
  (if i<2079 then
  (if i<1930 then
  (entry 25 0x40c812000130007b33081902400025f80f666103204800043a01eccc206409000087403d99840c81200010e807b33081902400021d00f666103204800045301eccc206409000083a03d99840c812000100407b3308190240001f380f66610320480003b101eccc2064090000a7a04ec3651083200014f409d86ca21064000295813b0d94420c800052a02761b28841900009ea04ec3651083200013d009d86ca2106400025f813b0d94420c80004bf02761b288419000087404ec3651083200010e809d86ca2106400021d013b0d94420c800043a02761b288419000083a04ec36510832000100409d86ca210640001f3813b0d94420c80003b102761b28841900009ea06b5e66c1dbd00013d40d6bccd83b7a00026c81ad799b076f40004bf035af3360ede800097e06b5e66c1dbd00012240d6bccd83b7a00024481ad799b076f400043a035af3360ede800087406b5e66c1dbd00010e80d6bccd83b7a00022981ad799b076f400042e035af3360ede800083a06b5e66c1dbd0000f9c0d6bccd83b7a0001e581ad799b076f4000395035af3360ede800078a0a4948a248d280013001492914491a500025f829252289234a0004a30524a451246940009120a4948a248d280011b41492914491a5 (i-1782)) else
  (entry 24 0x901a116c0215c6b4800037b0005da0009260901a116c0215c6b4800035f0005cd0009260901a116c0215c6b480003450005970009260901a116c0215c6b480003290005610009260901a116c0215c6b4800030f00052b0009260901a116c0215c6b480002f30005070009260901a116c0215c6b480002f30004f50009260901a116c0215c6b480002d90004bf0009260901a116c0215c6b480002bc0004890009260901a116c0215c6b480002bc0004890008f60901a116c0215c6b480002a300045300088a0901a116c0215c6b4800028a00043700081f0901a116c0215c6b4800028400041d0007b30901a116c0215c6b4800026d0003e700077c0901a116c0215c6b480003d70322856be54f0003d70322856be54f0003d70322856be54f0003ce0322856be54f0003d70322856be54f0003d70322856be54f0003d70322856be54f0003d70322856be54f0003d70322856be54f0003d70322856be54f0003d70322856be54f0003d70322856be54f0003d70322856be54f0003d70322856be54f0003b10322856be54f0003950322856be54f00053d03d99881902400053d03d99881902400052b03d99881902400050f03d9988190240004f503d998 (i-1930))) else
  (if i<2227 then
  (entry 26 0x28841900004f5013b0d8a2106400013d004ec3628841900004bf013b0d8a2106400010e804ec36288419000043a013b0d8a2106400010e804ec362884190000437013b0d8a21064000107404ec3628841900003e7013b0d8a210640000ec404ec3628841900004c401ad798d83b7a00012fc06b5e6360ede80004a301ad798d83b7a000122406b5e6360ede800043a01ad798d83b7a00010e806b5e6360ede800043a01ad798d83b7a00010dc06b5e6360ede800041d01ad798d83b7a0000f9c06b5e6360ede80003cb01ad798d83b7a0000ec406b5e6360ede80004a302925214491a500012240a4948512469400046c02925214491a5000114c0a4948512469400043702925214491a500010740a4948512469400040102925214491a50000f9c0a494851246940003e702925214491a50000ec40a4948512469400039502925214491a50000dec0a494851246940003b10540db28994260000ec415036ca2650980003950540db28994260000e5415036ca2650980003950540db28994260000dec15036ca26509800037b0540db28994260000dec15036ca26509800035f0540db28994260000d7c15036ca2650980003450540db28994260000d1415036ca2650980003b10001768000926024068416c021171ad2000037b0001768000926 (i-2079)) else
  (entry 24 0x37b0005da0009260901a116c0215c6b4800035f0005cd0009260901a116c0215c6b480003450005980009260901a116c0215c6b480003290005610009260901a116c0215c6b4800030f00052b0009260901a116c0215c6b480002f30004f50009260901a116c0215c6b480002da0004d90009260901a116c0215c6b480002d90004bf0009260901a116c0215c6b480002bc0004890009260901a116c0215c6b480002a30004530008c10901a116c0215c6b4800028a0004370008550901a116c0215c6b4800028400041d0007e90901a116c0215c6b480003d70322856be54f0003d70322856be54f0003d70322856be54f0003d70322856be54f0003d70322856be54f0003d70322856be54f0003d70322856be54f0003d70322856be54f0003d70322856be54f0003d70322856be54f0003d70322856be54f0003b10322856be54f00052b03d99881902400052a03d9988190240004f503d9988190240004d803d99881902400043a03d99881902400043a03d99881902400043a03d99881902400043a03d99881902400043703d99881902400041d03d9988190240003e703d9988190240003c203d99881902400053d04ec36a2106400052b04ec36 (i-2227))))))
def shore1(i:ℕ):ℕ:=
 (if i<1188 then
  (if i<594 then
  (if i<297 then
  (if i<148 then
  (entry 18 0x42d651b4f55a9156fc6390def0c7bfaedd8dee113b93c04f0c126c049dc142304b1412c505218132104cbc14eb04e20138d0555813ed04fdc15c6051781463058f414d00536416ba0551c155005ce415c80575817c205948165a0615016df05bb018ee05dec1788066401821060ac1a3b0633c18d906bc419840664c1bb9069241a5a072201b9e06cc81d6505c581ca107944185105f741f49082b82092088d8210a0743422940859c215708e64227a08a3824ef08ff0240f09984259e096e827f809d9827870a6c829680a61c2ba20ae542bb10b6e82e080b8a430140c2c030d60cab433c50cfbc35a60dcac37630e4bc3b1f0ed603d660fe9c3fed1093844fc114e8480c12d044b8513b9052ba14c04574c16f805c3e1857c674019e9c6df51d7b8765d1fac88962227d095c92922ca5692e180cd72339c4f1a84463512cc58dd1994766d82b70dcc11f34cb (i-0)) else
  (entry 18 0x98432e0f4b8c32e8e0e49b3949cf29c4b4112dc45892dbd4b6f8e2a8e3db01f6e2809510235f08d7c25c408fec24050994024a9092a026dd09548255809dd8260109830281009b1026ce0a2d4278909e24295f0a148285b0a84c29290a4a42acb0a8082a0d0ae242af10abd42c520af682be60b4902cdb0b3982e030b79c2de70bbac2ef80bc102fde0c074302c0c39c315f0c57c31f90ca6832a70cc5033f40d00c344a0d5b0356a0d64c36e40dc0036e80e23438940e1503a430e94839e90f09c3c280ee203e1b0f8843d581010840520fccc429210a48414611448452210e5047ce11f7c460712b4c4ad4123044e14138504bb1146bc51af13c2055b61572852c2168dc5a4e15bbc5f4717d885bb6194846528184c06bbe1af6867831ce3873ac1bc2c7ccf1f39877fd21f88880e20c0495892570490fd29b7ca70a28c90bd8c2f6f4bbea37354dd0d381510b0c (i-148))) else
  (if i<445 then
  (entry 18 0x1e5787a67234448d7c241e4a90a2a68cb13434b88d3a639d411857465fd525e68de5a4fba425b42ded1ba81a38061e0187806a6018e5063941b0206558195606dac19cc0672c1bda069201a47071481ac806b1c1cc906d3c1b4f075201bd406f6c1dc5071a41c70079481d06074381ee2076a81db007de01e500795c201d07c1c1f0e083101fc907f2021720823c2095088c42169085b422f108930224c08f00233c08cf0249a090e8244309634254e0954c267f0a554295509e542add0ab7428ae0b20c2c830a78c264408cbc2b320a46829400b25c2ae80abf82e1c0b2e42ccf0bf182ec20bb6831930c3cc310c0c22033650cdd8337d0d85c36250d7dc390a0e48c38cc0f1a83c760efa8402e101383f75111b0449010e1c49611261c483113c544f3f1368455d1157a854221775c5e2416fd867f71a0ec65971d22474d91c7ac84ba214b08206268cc9aac (i-297)) else
  (entry 18 0x5b99192d8651e19e3c735b1ceec775821b0887382355ca1df28a08adcd329c0cb4d38ebd0dfc43cf14ec56542996e8a35b7299dcb6d016e30569c15a905ce8160305814179705964165a05fe416c605b08185d05cb4172e06338179705e68193a0602c180b066c01876062201a2806410190b06aa019830660c1b2f068641a2006f001ab106ae01c5306d4c1b57073b01c00070081d94072b41cb50790c1d6e075e01ef5078e81e4107ef41f1407c70208b07fe420050859020f0084042258087fc220408d3c231b08cb424600913c24610960825a5096bc26c409c3c27230a05c28a10a2d8298b0a9682a640ac882c320b1202cda0b9042e540bb00308c0c27430e00cc6c332c0cce835f90d81835e70ec3c3b0f0e390363e0da203c420f1443c81100b8411e1052044ab11a5846cc11a104d02134fc4cd01532c550e152fc5e35179f85e811a7f86a481aa207901 (i-445)))) else
  (if i<891 then
  (if i<742 then
  (entry 18 0x13f6c52d81621c58e11714063ac18fe4685a1c7c4727f1e19084f5216508ea927eb0a0472bea0c7cb32244e67d428a50b6b54d898f316432a979cc76b721ac0539013e104f98153a050cc14330566814880523815f00538414dd0594c153f0551416ba0569815ac05c84161005854179105a0016830601016f305be4188205d9417670640417f505ff0198d061d0187506868190d064641aad066b819b006d241a54069681bef06bfc1aff072941bc206f241d610722c1c97078a41d65075bc1efe079381e5907fa41f4707d5c20d70815420650877421790861c22fe08af422cf090a4241209094257f0962c25a609b90272a09d0028730a3c429090a88c2ae80ac5c2bfc0b4802d4e0b8682fa90bf6430620c9c432aa0cbf035970d72835e70e4c4396c0e5103a740e9d03d100f5b43d9d1060042ad10bb043291237c492412b1c504e1424852471659859af (i-594)) else
  (entry 18 0x47731268849d91378850f0144f055a3167885a4617d3c650f196286bbd1cdb473d51f114869d21c78931f284f8a2062d4a4c93b32880ed9c42f710d465774190dc64c66ad79c7f1323b204e3812c204b5413df04c64132c050e0137a04e10149304f4c13e4053b014390512c15520529014aa056e41511054901625055fc159a05a40160205850170d05a24168c05e28171205c8c180d05e9417b206248183c0610819280635018e006718197f066241a72068c81a3d06c841af006be81be206ee41bc8072c01c94072801d89075e81d87079e01e7907a181f7307e2c1f980820020ac082f421a1087a0220508b6c234a08d582433092fc24d7096a0266109a0827430a0ac284c0a40c2a230a9142af30b1502c740b46c2ec80bbb02f7d0c5f031af0c8dc2ee40bb90353f0d2a434dc0e2d038840e2f43b510f3ac3d2f0feb042161096c44f6120a8487912cf04f8c (i-742))) else
  (if i<1039 then
  (entry 18 0x190f060f31aad06ace19d68725d1c9786ed11ed947b7a1df7886352196482df24ef493c1242f8a4b229370a2de2eb1cbafc2ef14d9943672ce01a41c09075d46c19545c552b58e0e7b5ededfab734bad85eb9b4135f047b411fb04ee0124504938141304a6412a4051d812f204bf014d704d48135c054ec13b504ef015a2050641424058401487052481686053f4150505bf8157505600177a057d4160306010168205a1c189005c30171b0649417a605ecc19c10612818570699c18fb0641c1b1b066d419c406f581a7a06a281c9f06d341b5e075d01c300710c1e5b074ac1d3c07d481e3007910205e07d441f67085e020860827022b106f78229708ff4203907b2c256f07d8027360a6d4276b09cb02ae50a1c8288c0aca02a970aad82d720b3d02d1f0bfe82f9b0bf1032e20ca7432c10d88c36010d8b439960e7403a150f6243e4d0fa00421b10dec43c2 (i-891)) else
  (entry 18 0x2c960a66429990b8702c4e0b18c2fc90b9282e580c64c30710c220338c0cb6832f10d5f035770d62c359d0e184387c0e1ac3bac0ef203b8d0fd903f840fc4c43c910fa8431c12318490111ef44eae13b584d431564c55c314edc5dd0178385b8619fa06824194e0747d1d2bc720821150849820b5498e62649c9a522d5c8b5ec2f4cce032382b4f51149a99278058aa1b3006cf9ea7b2d56bf58420aaa42a360a8d42b720ac482b1d0b0f02c010b0302d070b3f42d000b7902dff0b7f82ecc0bc482f1e0bf2830350c10030c70c57031690c77432a50ca9432fe0cfd034080d0a4355d0d5a835760db9036e40db2038790e1f838410e8a83a300e7243bf20f0083b6b0f7bc3dff0f4d44008100283f21109404250104c044b91132c437211dc44771117884a5d129744895136244d9d12e6c5116144ac4ede15434552314a5c59731663056c8179e05e9016e1c6424 (i-1039))))) else
  (if i<1782 then
  (if i<1485 then
  (if i<1336 then
  (entry 18 0x73d81e3d076901db407bd41e73079e41fbf07d181f54082342030080f8216708490212c089402231088e8235408d44235c09184247d0923c25860973025e009b10273809d1428170a30828d20a6242a6f0a9fc2b1f0b1202c5f0b3682e590b9942ecc0c23c30a60c38033120ccc4333d0d77435fc0d798390e0e4c438d40f2ac2fe10f11837f70e47c40170fecc4023112a8455d1163c49fd12eb44be6132d4533d14df45457171985cb5176c067ef1a0c469b81da3c76eb1e6388a2922a608f7d2953ca5f02c038ce3333b60e5e54476512f15421999216696e8db2cb66730de079501d52075541ee0077c01df407ddc1e9d07a70201507d201f50082fc200c0803021730834420d3088a021a5086b422f208a04228708f0c237108de8249f091c424720963425790960c267f09a78269d09e5c27d309f6828b40a46c1dac0a7841edc07b702b2f09f7427dd (i-1188)) else
  (entry 18 0x8c6f270849cf52b48cc338310f4e3614116105a653bbd864b6204e9086c2f7b0f5e06204179d05e70190106090182a0663418ab062b01a190650c194c06abc19e0067981b5206a201a9106fd01b3206cd01ca706fcc1bfb075881cbd073101e2b076541da207bf41e7907a281fe507dc81f800835c20870826421e20869c21c708bfc22f008c3c242c091482473095f025d4097e426e909ddc27990a1e029500a5d82a2c0ad2c2b770aff42d910b6c42e100c00c30320c1ac32c50cbf032f60d7a0361e0d7f039810e6ec396e0f62c3dd90f5743ef30fbcc42070fe10401b11e0c476111ea44e0013ab84ef5144bc578f15f6c5a7218a9c630e1991070dd1c52875df20f98846f22ef09e7127be0abf931858c6e0385d1081c424854bd262fad8d70a21e716d1c6b241aab0673419d206cd01a5c069701bba06bc01af70713c1b9206e4c1ced070e41c40076341cef (i-1336))) else
  (if i<1633 then
  (entry 18 0xc64834d20d2b034e10e0c838780e2a83c0c0f3503d181022441ed108b845d711fc04834130ac4f1c13db453d915f98583e175e062dc18d1c69ae1c35c71561e7888396210e09062276d49e6b2c778c4db317b0e9ac418b90765561e588b7629fea33fc3ad3135105d4416c805b4417d105d3817560617817d705f9018f2061bc18770662419080645c1a2e066c419b906b5c1a61069b41b9106c7c1b2f071601be506fd01d25073001ccf077f81dad076f41ef107a941eb807fa81fb007f2821030835c20ee088a02216088a8236808dc4238b0931424e809408264109a28269d09f7828570a1a429ae0a9142a640ae9c2c720b2502dcf0bb802f030c0c831950c6e432d80d2b834d70d7a438310e13839530d12034480f5043a2d0ee4c41e21027040da10ed8469b11b6c49d9137004e1114550567815b445aab185e061c819a506f641bf6076722088082a3 (i-1485)) else
  (entry 18 0x544d176205dc61720c672d19d7066aa1cc6073411ceb4823620a648446259bc96a926cc8b2642caf0bd0737074dc8c3d21921334869d620f6a9b5ab46a99fb43d3d15f84ec8151d8548b14a0858d3163a8569e176e85dd216d60635618d8860c91a74c69d319ce8713d1c5686eac1e8e07a471de8484de2141082ad24808921d24204a2ac28b54a29a2e3a0b91e2ee10d880362e0dfad41d35079146b71544a553058d7a7a551e9f1b84d79d46e751817030568015a905e181621058b0180b05aa416b00626c173805d10192e05f4017e2067401871062081a760648c192f06c9419de067b01be106a901ab3072a41b7806e201d810715c1c69079941d52075881f5b079601e670819c1f7707e2c2180082b820c908ae821fa08858240608da4238d095cc250609488270109b0826dd0a30028a80a33c2aa208cac23bb0b2f826160b4b02f180b9d02ea20c8843161 (i-1633)))) else
  (if i<2079 then
  (if i<1930 then
  (entry 18 0xeb184765113dc454e137a44c01131604ffd1526454f0165205f3e17e8065111b4506d741d2c07f501ff848a792635c99732ab88bf0f30008e0913fa88ffd852d5d7e395ff028929bec0efeee0cf4036550da1c36e30e7603a220e9943df60f8dc3e7910aa842ed10c8848281220848af10e48440d13d584d251359c57791575456211659060bc1844065171baa86f121d2a0813d206f88a5226c9c9bb52a998c1d530a90dfa540a0d0385523e98349613528352c176b08eb0d76838f60e41438dc0f1d83c9c0f124407e1028c40170f0583c91112b8439a10fe849fa129dc4a9c1416851d41484853a516b505b1a1741066081995c68f01d1d874be1e318877c21fbc8e9b2888ca2a12bc18ca0b32aa0e4a1430d10ce953b2d90246456a8a4dc6c3f1dc70e0c03bcb0efb43b270fe9c3fc80fad043ff1108442e812404493c11f304eda13c3c4d70156cc55c5 (i-1782)) else
  (entry 18 0x35220d4c035be0e20439780ec1438e00e3b4397b0f16c3d750fcd43d380f4e03ddc10388422d11084423e108f842f6118dc47a11278848301210848ff131ec4e3c143344f4b13d305023150cc563b164e057f71601458f2176c4600018e7862d018b6863ec1a7786ccb1c40070b91c2e471f91e7a47d7a20b0c832d20cec84b52417094d726e3c9d02274a89edd2c6f4b784302ecc3cd30f24c6103a474f1513f881044e41135072e55c6d642f5e1e18520615098941a814abb29b9acf06adc1dcb10120c72832e00cc3c34c90b6a02da80e0b837120dd303a610ed503b940fc78405710268444a118c4468012a5c4d3d13660522d15724563616e60609c1840067a41b9486ecb1de4080af205008dbf269649b082bc34c0bb30644e610401e501b854dad7ff06076a9a1fbf97302300cbbc34ba0d38835ee0e0c4385d0e5883c220f1883d561031c4108107bc3cff (i-1930))) else
  (if i<2227 then
  (entry 18 0x13dac5015124d449b915fec543c1524461fe17b985f3b190246c821b3c873821fae47f45223c8981b262d8a8e62f888bee5376a0fd583f91146a25ee3d7d079fd52f5b5be2c8453a1024440e412b5048af1244c51751423850bc166a45970166785c661919864a01a0e0726c1cb2477ed214dc858e236c89f3927ec4ae0c318fcc6b738ded070c41eb14d48620358950a220f0a31c318c48b4138684e431399c5498153145503171945c92173ec65d6197e866de1c60471ba1cd54806a202c483fb25108947126adcaf912c060bc7536258d9063cf511c27472d9615b68ae9a391a94873364cd67c60b61a3c068f019c1470491c1986e801e41079231de0883a120f90828324518916c241d4a2a828b44a2842e5acb9ca2ed68d91b3655cdf9041e0d07d64699d5165546f1905d788f9e2babc19f8e4ee3aec32230cb7c341c0c77031dc0c984351b0d7d8375c (i-2079)) else
  (entry 18 0x3f4a10238429e102bc40af1058c4485117c4483b119fc467c11d044ab5131944efa135e04d8b139405246150cc573f157d055f415bd85b9817818618d1823c60a1186c4678c1aa086eac1b8cc6e3d1bdb0777f1ebcc803a20170805c207108d85247d098ab266e099b926d90ae622d104bd1b2fe54bfc630750e50b3b42cf98c3fab0feed4070151855787572395f33d7d19605d695ecac10adad1bdb72f786bff6c40c50f9083f10105dc44901134c490f12da44bc91420c53e7150d059c6179785ebd196946bd61b18875671f77c7e5122d9c96df25ec8ac322f1f4bd6e38a50fb053f1094e5a5e07179d8a439aee4ebc844420911864466111e284c77132ec4e051229849621581052c814cb057e8175245db218e586ac11acc4731e1f2b47d342223c95a425970a8af2eca4bbf337770f98c3ea65478d5d9957810a0b36eb82bbc3843fd1224848dd125e04f18 (i-2227))))))
def shore2(i:ℕ):ℕ:=
 (if i<1188 then
  (if i<594 then
  (if i<297 then
  (if i<148 then
  (entry 26 0xd837c428690010ab88842dde90d6cc305bd7f1170731c5c8a4929a04e4a705c008e1e5c23b40209030f02410ff091a49424c3b809282142527190961160253695097bbcc264ecb0974f0026c0fe09c8f4c26785209e798428043f09c93d42887db0a3c3bc27da2a0a5f98029eade0a2637c2a83020abcc782961d60ae5bb02c0adf0a8d6202cbb6d0b4ce582b15430b7c7dc2e6e5e0b007cc2f3c2d0bef4ec2cfcc60c26f843121e80b81c303213200ca79e42f22440ce90f034356b0c140f434422b0d7a4183192a50da46c43509270cbaeb836faa50de1bd8345e360d8a49c3673b50d5e3903727f50dfa35c367d7b0e15b7c38b56c0deb60c39e6f90e97db438f7120eee7c43c388c0e970203db6060f8ecd83be02a0ff83e0406d430f61ff442416e10b56c43f58f21137f80457cf410566b847c65d121b58843925d12c06d84bb3ba11834bc4ea18213d802448d70114ae68c53863c13003085763c116100e84fa25f173039c5db02014f66ec62fe0a1900ba858cf351a95dd86b764017aee6c7322251d17f3c65ee911f761fc7f3c5e1bb8cec8b327c23317a47a512a27142889e2134225babcb3149e2d4d9a89e6ad534b7710d573162f69d3502712b416cb50f1527b5464fc555f5ce56001fdef982d7d8ec7e8a67c9f2452a3d67d0c (i-0)) else
  (entry 25 0x39261728e2a1948c030856ffa627ae5318017149df44fc4fd47ed8b938cc3b2d4ba1d6c6ca0cdf387acbde756e24d01781f80e813f07443502f46901d3cc00ea5a005f17203af2141d87b60bf4c6076dde83b8ca8180ea40efc1a0781cf0306a541e3b5c0f254b06174c03d02381e90860c436107b26703db27818b20e0f8a8907c93a031be601f63b00fb9df06439283f6b601fc5fa0c9fc00802d504037bc1972f4103272081d6b83351a420c2ae1069dd0678548424a1021365c0d0e570863158433bec1a5b2410fc830882bd03539f8226b90113ee906b8a0845c90822f71c0d960708d91e846eee41b7a0811f61408ffe083799c4247c5812480d07094804a2be8252a280e41a5096e8284b9d6c1ce8121334e9099fc003aa89c2726bc139e3907723c04fe4e42808be0f23890a33bc051cbc01ecfea14df4b0a758d83eca3c2ac43a156e4e080228857c6a42bfc8a105e660b480785a7488218486173ff30ba6c4044c6e830094a1812cf08d790063899431e26a123d5d0cef5b067b91425c0ee1b00e70d88a904e775838a5be1c644c0a3e6f07789983bea0a15881c0fe1a307f5d582d9ef82212fe11146c861ae6449ff502517c90d427d0a356a851e19c1d638d170ee90b8f488432dae35e86d (i-148))) else
  (if i<445 then
  (entry 26 0x16f8c884e78bb19ff0e468b4e91654bd079b5fe1ea5790696726250cc78954e2420f96b8c0330a306c318b84f7245fc8051a35935506f6a1e9c6588cca0010c0cc04b25b812dbd8043a57c13068204c651c11138e04d18b4135952044fdd013889a04e708c116d2e04f37ec13e1ec0467350141682050ab8411ce8a05189a414773b04809e414b1ef0531ce81238cc0541564151b23049c6c0155cf3055cd0812ad4d056e44015cfed04baf24161a0f058c600132d7205a015416986304dca5016ec5705c143013bb7c05d7a581777fa05021ec17d7a005fc7001459dd0616068187301052c01818e0b9063f1d4150b82065c934198eec055b3841a0dc3068ad5015d4c206a64901a99240590f301a992406a649016bab706a64901a992405ce9c41a992606a649017c42e06b3dd01ae63406164dc1b821106e681818fb0c0710f181c5cc7066ad001d165d074c2041a6bfe077f10c1e17a606b7fd41ef86707c54a81b82060803978202ca7071104c21428f0858a241d1b5608a69dc22bc580783154241d0509104301f1bce0974c7c25f99708143c827c85c09fc69021b47d0a830a42a38b708d4a402cb3800b38fa0253c6b0bf6ec43010cd09e273c33b0380cfad382a5fad0e1c6c038b4290b7d77c3e84d90fb43e832aaa211a468446ea69 (i-297)) else
  (entry 26 0x56e9ec1a86ea86af2ab17d191c76dd441df5a9c6a4e0d21f4d1888fa9e1e652509f821d283a75c9045c930bc718c4babd2d6ea9cfde0764012d70fffe375ce18717735c5774d60ad3fb0ab6deabc149aaf054e0bc15547e053569015871b0569030151301057669015f7400554bb8163010059398015959705a2a9416a9b20576cac16e9ab05c25fc1623de05d35d8176e1d059bfa417b66605f5fb816bf8d060935818474505c4c30189935062f280176ab4064501419387505f1b641995bf066ed181827d90687ba01a459806238701ab03f06b60b018fa1806d2a041b73bf065b13c1bee80070649819e55307274b01cc95206997281d578d07615441aee6f0787b5c1e4e5606e00641ef46307c96f81c1bb907f66f0200d1a07309a420d0aa08418d01d75680876ce822131d078d8b822fbcb08cd8f41f066b090d49824726107fa080258a8c0972b4c20dd8f09bff60274377087a5d82899a10a383bc230f390a975a02aa8c9091493c2c51d80b2870025b8340b9fc5c2ed40e09d1a7430ef370c527702904ef0c843543210d50abf54c325ce20ca058c2d3b230d261d834e1120bf3c08379eb20dfb79832ce670ec895c3b79080d4fdf43f44d80fe91903830fe110d578449f900efe9c04a37fe12abd5440aa9e146cb04523a4711a7f3c5b45fc (i-445)))) else
  (if i<891 then
  (if i<742 then
  (entry 26 0x1ab16b861bb771ce06f07489ef1a8199c7f89c2202da6074956d23bdc5490530020a21e8a37bf429458d095e24830088e4c215ca2ca9270eb04243b5f308e238444c961b135af7f5027819c0c51a71765825a17cddae13f375d3c20633f50188b96062d004191f5d063bc4c191874065c8d419574f06606c819c892067125419f00f0688ac81a374c0698f881a80d706abf501add9c06b8d241b2e9d06d76a01b4a5706ed0801be48106ed9641c40e4071cac01c27af07355fc1d08d00727b0c1d72960769df41d1c0b07863541e4f7407680241ec91307c05fc1e2b4f07e10ac1fbe8807af9fc204b180821e181f5a500847bc8215d9d07ffe3c220109089084020af2108bca38233623085a83823f511090ed9422317f0942a102553cd08c1b242634f609a05cc23eb7009ddb2427c6bd09384e828d2b80a499c025ea2d0a92fc82aa3c309c22b82be62a0b109d0283f840b696ec2e06ed0a647f42f8fcb0bfd9802b04060c6a9e03217000b2694c33fd1b0d1c1382e5a910da4290370b500c12d383970160e7cc9432752d0f2a2843d352f0d387ec404b4b10389dc37a003111b5cc4510930eafd984593651164d943e57e911e020c47fbb010a18ec4c25ef132b4b446e1001467e5852356312c7980582cac1634ee4505746180a1b860e4c4 (i-594)) else
  (entry 26 0x60b87b1bfeec071175c19ca30c791b881e958cc6ef896210e7988599fe1e29e6492150724e912c85033d28f6150a5a47d255775cbb76f62f65118ac1892371ca58df01ef337af8d0dce9e44423fd05e64757f9f31643ffe5d4744603d38e829a0eac10a53fbbeb1ffc470a0761e1c1cf1d3074afec1dee98075c3f81daccc07968041df690078cfa81eca0b07a0a941ec1c007cfc1c1f15c507d5adc1fb94b07ec1f01ff377080e4dc205375082620c20bf36083fcf02146740852ee421b475087f7d021df3f089cfc022bfe2089e95c233e5308e3378231d9b090529c2465e708f26e424f8100952fe0247f71097a570264039094fe7026e9ce09d0fc8260b3709fec3828589409b8d5c291e980a5ff6427c9300a958e02abb3c0a2f8842ba3fa0b034a829c3b80b428c82d78000ab6eec2e8b890bbf8c42c08340c0ac3430a2f50b52dfc31ec430c9a6f82ea8560cf4d083456ef0c087a035e4cf0d9bcfc31bbf40e09a0c38b8560cdeb883a9efa0ece3b03563f60f558503df8f60ddf508405543104082439ce5010e9fd4445fb90f17e24475c2412080bc3f3cb312e0cb84c54e6109ccd44c7e81131fa04461628132b6884d4154128ee9850dfc4145ff644d0c42156cdd45661da14352c05b514c1704148557eb4187bdec62c27416c219469dad7 (i-742))) else
  (if i<1039 then
  (entry 24 0x1a448e13d16f1b563d1b65df1498371ca62d1cb6c01582641e33311e44e0169b0d2010e52023ec17f2b3225c8022713119a3492543a9255a781bd769291201292b9c1edab82e4eec2e6c6823436d3607f4362b482a6cbe42b6a942e41b385fd55bc08b5c0226612614a6032ca6803b23a15022cfe12322d62424392373fd23c90e24acb3241fb7247708253b1d24d3ea252d9625cffb25910b25ed52266b592657c926b6b1270e2e2728dd278a6a27b88328052b286988286b6928ed522954ca29272529e2452a4d2529ec8b2ae54d2b53ab2abc602bf7762c69872b97842d1a062d900a2c7eec2e4e912ec8a92d73ac2f96723015052e76d930f3963176f22f8a2d3267e532f08130aed233f60534840031e6a435a01436343133339d3769803803da3497fd39552e39f66136165d3b675a3c0ff437b19b3da45c3e54fc396d6c40116340caba3b4ddd42976941aa403d574d42610642e42a3f8fd743c08342e4e841ebeb43fd54447b2143082a46606946f21c44dffe4917ad49b2c2470d2e4c1a614cbf554979284f754c50250d4c2f4c53386053f46e4f3ea357783e58426052b8ba5c4fa45d29c556b41161e11762cdb55b506b685ac2695cfa (i-891)) else
  (entry 25 0x196a720e5797072bd1c3426941d37920ea7e706b2d6c3c15de1e243e0dca7087bc6643e18261c72480ff73e08029003a555a21052a10912d07714dc44740c2258cc0f534b88e4a2847662e1fa3bb128ad0894e0d04182d026cc9f1378d088818e85186fe28eb5711be168ac284c566a6a252f7c16dade8b792b84e64bc30e443188bf58a6792069822034fa4a164c880e6312c7399863061081fd5cd8ffd4046ab54247c4b5240cdf0f0eda8a606a053689c23359798efdfcc87a58572bb13fb8012005938f05e2ab6761c5bb6d3b679f36b55e2d5c9a800686fb8405614203ab20d26b3081f2884119001a81101068ec08387c8356e38212af8109da606bbee843109c2198e20d958f087a8c043f60c1b697c112882089887837562022bd3211674b06fc0b8465e702340ea0e1c9508e9e784773441c8660121381090e57039b07824ae14126065074bcd84a7b3c2550b80ec5ec0975a284bd4181deec0133cf309a37583cb1542728e6139ea707b29784fc9e827f9e00fa2670a2bef8518a681fc93814c59d0a6852040b1f82a79c215483b083d71856fc582b959210d0b60b26f88596820225e8c16eb900b7c0a84660642f352017a78f09068d86178f430d78c1290bc0c9d6686523c4264c4a1a35b8 (i-1039))))) else
  (if i<1782 then
  (if i<1485 then
  (if i<1336 then
  (entry 26 0x70095c1a6af5071f3f01ca6ec06ba2601d2ac5075587c1b6df707790781e10fa06fef501eaa2f07b62ac1c930d07df9401fae89074d27820620308250741de1aa0855c28218b2b07a6df8225f6708a56e81f639f08df5c823b626080ef3c24b3e4093bcc421262009817d0264416088941027776a09ee2a0233b630a43324295173091b2b02acb7c0ac4fb425bce80b2e83c2d06b409cc5742ee0870bcc76c28cfa10c52324319f5f0aa810833ff340d16ef02caca80dc4dd8372dd20bc06c0378dc40debab031b0660e7778c3a28920d338703d6c190f6ff00387a19106735841f8df0ef8b14469dd211c0fa83fe753132cf204d262f11364f45445bf1531e304b2e8a177d5e45e8b3514e15786ad11c1ae01bc5f0d4f1f2ec587d90f91c09650977e762622dd08c4e1330fb9a8c5586931014251c850847aa5a569a3c9896836e29f50d04cff1015e319057e46c137df9058fb4816555804efd24169f6005ad9c01403f405c1498171cca05130d817709805e235c14984a05f88d017fb18053a268185a89061d070153d9506368dc18f4830565eac1961f2065f41015f754067ca181a0e6c05974041a8cdd06aa69416c95e06cc8081b4fbc05cf5001be323070078817b97d072868c1caf2e060fc481caf2e072bcb818cef2072bcb81caf2e (i-1188)) else
  (entry 26 0xa1a3b73236dc0cac9453024210f5466c3dedbc4f3aeb74fc93914271e3564c04dd2a80275e9d0687e362e321cf396b7fc074893c1d5e9707645f01d9d61077ee0c1e2fed0787b6c1ea17d07b5e301ea74607d45781f892707cdcd8200bfd081167c1fcf560834940210ded081c17821a56e0878cac211b2508a1a8022c69f087426823770808ee5d42291c9091e14424bd5a08d7fa0258c5309750b0243c5509ad46026fffc094a29427f4f90a10ca42626a80a53aa029a08009ce1e82ac55a0ac6ccc2860910b172fc2cb6f50a687382e19240b9e07c2aff9a0bffef03063cd0b1f8103216300ca00d82e21e80d1909834d4850bfc4a436f2660dda75431f2f90e72e003a4ac10d0c0e83cfcc60f6142436b3a71025b084129050e62d6444ae9d11531283cc83f1257d904a0a0c1020c484ecb1413b2c5044d9be140ef54509ee3127e15c5586c615865405018e617104645ce486159219864738e194b1a05d44f01baa9a46f7c6f198ae787bc21c1f2d59871ebe5234a5548e495f20902a4a574f529b4e709a8097327369ccb8a5530a2881063c2a4225be911efec5fb6c998270617f9cecee82b62bbdce9817fabb064aaac194dc906156f019a52406724f018b56606899e01a4b97064686c1aaf3c06b55cc19844706d004c1b6774067d1881bd9b9 (i-1336))) else
  (if i<1633 then
  (entry 27 0xb22dec1599f742e642305d907a0b44e5218746283154d685e720e0cf38c81a21c4031b52b86e58f40deb1cc1a4fb783b243587761d90e061181ff1968407f538789c9d116ae64232d3804187c2099c1071369b5a24193f0561d9f0ae046614414d0313327c63735f8ba90f71ce35b43a699646f8cd891a70df23b4d5846e4eecb7ec3a97424c932786a4869280d106b20afa696b8321113099148411756a822f56d04681a008e2c5c11dfbf0240d5d04867b209255481272ca024e5d004aefd40972bd012d0e1826686304d7c4e099a25013b400027c0cc04e767e0a1e09c146a190281add05334dc0a7e84014845802ad09e05667b40a818dc160e5e02c83f905629720b6045c16f65182c366b05e00e00bdc20c16b6a50309d7006225900baef94192e07832d69d06049a00d0ff741a603c031ab5906c9c200db548819a9cd0388bb707233b20d488201d7fdc83b95bd06e38640f6c71c1f2829839486308156661054cd01dd740843f75608953700f961cc23d202848623f082a33e12f095c2646cd844a8a50a0cf4a145071c24378a055aeff0ad341e132f6142d43e685a87cd0a3646216b061c2da2e7857780c0c0d34e1849a382e50ba867456c0d02b6e18a1fd837bd0207062090d326401e5e8c03d3f8f0727da810be42421c69e83eebb6895ecf312e895023356945596db0acc3ca (i-1485)) else
  (entry 25 0x2931bc19169d0c97f3857867e3616021b26e18bbbafc75db4e3b2bdd197aa2904649082bf423840d424a03792647bc7f199054915c2a79201294f50cacd6265dea42e012e204f54103b7527edb0d5c4430ae5ce11cc03e95d7d30afa76d049b74c300562180f3d09742e86318f031a6941372370cd14f066c0f8281d601a9d490d55c8053089c377aea1bcc7e0ac93907433b03a39ac1687b10f4ca387aa8f42f5b6a20760b10442306456ec4580a022d41d0d6d6289696104b769e1d298e14b8860a6263040a3362eac9a176483093becc6cd270368b8216380c90c80d88698963b0c0d2e1a6a171cf0ccb8bc6a65d3b5369ee8a9e9fc549e522ab89615a31e8ad43f0577bd62c1c821630e68b348cc59fd1c2d82e216fb9b0b7b5845d6b522f2dec1774ec8bfeee860f09a2ff55318ab7c8c7603462226a32c90e19a7988c8fc5868a93234e02619c05e8d7f0b06d1a5634d8361be12b0e166486c8f6a39aacc1d24500df49107772863c5e391cbd3d8f7c8a47d3dac3b446b202d501043ec07a67c242f8a421db6a8fd37188ba674469b6620cc0e923cac4938ba04419ce26307593500548db5b25029e1288b2c127950ca5b42652e11326a2c114d5160a5af02510ab12a39691548360a6394a585c8e (i-1633)))) else
  (if i<2079 then
  (if i<1930 then
  (entry 26 0x1a48c606168071b431386ddafd1a762d0758fea1d9d82c71f02b1ffc3a880f3021edba588cdf0d23816ec878c33275ce589ec8b325e4e38b380632d44b14add5dc3492324d432a233bfdcd005a1040b19a505d094533ddcd503d9e5caa509e5eaf77ab97f6b73f89ec09db7ba41d70e238e041027210643203b81861144cb445ac830fb7dfc49bb4d129840442c05513c77904fd25011d0ff8556987158ba904c96dd169a25c5ace3114bda74609941184e7445abd631a4186c69bad918f17f873854d1d14d386d4042203e2d081e7421e71b6c92d92424fcc408b28b22af3138ad23582940378d11db334b44b8cfb03843c9b5511737349155ed8af38b639c8be207b7ebf6ebbb04d3bf0b0e8283471790d329882e5a8a0ddfb2437de060c31c083afcc80ed8d10338fbb0f49b803d50ec0db32cc3fec84100e1683a9c9a11092c0447e190fcae9c493aa4126763043e2bd13da4f44fd803124978457193b15e5ac44fd70d183b984617ebb162a5586df99c1ba8d2864e38a200976480f2db1dc0c689b486b271296894dc8c3214874c9ac9833fc3792213804907d497f8e3b8ba68a632bada0813f0c24a50a0931580213c00098b99c2650c40899d9c27ecc20a0465023bcb20a7b0202a138409517842c3c590b19bac27115b0bbcbb02f213e (i-1782)) else
  (entry 27 0x6af58d0d620bc1b6989032874386a992a0e738381c2fa48386dbc0739da10d3e0dc1bffbe43ce4a307764ff0ef092c1e9e7a037cb320763df5101e8681fc80c83fa16308273be0ec66b41f6369044b0c08883af4110c3a622f61f83f094f08641f4126dc7824c787449a440897146710f377424336304fd3350a06129141214a2930f0049b71c89de02515dae762c39aa8588e690b5d0e3144fe542ba31706122750c6139c18ca43232eaf905b37090c49c771b81564388e5f87141b18e8ba271a4377238d0fe07ff7e59098591213be9644530807da7ab110eba826ae13a5114478a2616794dfec027eff525722820c70bd79a616cf34d60546cbc67ce384331f2edfa47d145e9a5157535174227c7b026b71db0ed079ba26f8234b20385967b8e73612c4c2bf7d60644a570cae9ea173878c335529866aa530c50f6019fb0e0346182866be330dbeaf21bb7a403605ba074fab00ebf2641c943b03e9fde07e57d70f392fa21c9204442d8e082d99712664942523a74470c3f0a237f91478686271cb845abcf88b7419815ee60633c53546896a18c9daec1e5ab4e3d57d147899d0128557a25713024c96a94c0a7b81859fca367c87a8cbcb111cbe46b36877388e50b915185a8237192850bdd70a3235e12b2b542afe4f056e08b09e7f1c16ffb802e7a9f05462050c5e2ae18ff5642d2dad8692317 (i-1930))) else
  (if i<2227 then
  (entry 26 0x1787f0855f17619828d06680f81780ff46ddd191ba3d306816241e2a3a07973d61d2178c867e0d21da2c481d4962637c6c99f4662513368b284ae2cf566cafc4b536392b8da89383749ea9189c6846b725d372bab65f29559b365790d5d4b14a305c6e503038ccd410d54284387fb0f30dbc46e0fd11cd0cc418258130191c4c671211d29e452526214afa6c4d80fe168996c5aa09b15251e06428c4192d4445de8331c5ba2c7213371ab4eac83ead3212c6587dfda827e0a20a07c072764a68cd4a6e33a6470dc11bd4a1fd552a7880657635a394b5f8f510ec272de40b6624c2dc2560a45a983058340c215842b599f0ce720833cdc20b849e03790ea0df1c84316d120f1da943cb30b0d6b0ac42b37610bdf243b3fef12bc3284b3fa710bbcb0565f0f15af3104e48d619d787867d1c2183a15483768c2103b90859c1f2ecf8c8bc1fcf3c907956195a258d4e6c15b2a3070cbcc1c418505a31941d83260764a3c178cd307c41241f20b1063005c20ede4083fe241a387d08ce81c234d490704828262364098e2f81e7b740a7db5c2a0ef20871fa82f3e420bd68d4269ba60dc308c372dc10b9cafc43d7bb11009483dbbd517404385d3d761aaa110a7574c29f23f85d0607186f41c697b90197843865fa111a1a35c60c9de1978cec6e38d6 (i-2079)) else
  (entry 27 0x79c4611007b7e22b3dc443842b0872a61114d6f6203ba5444104f893c9881211b98242cd7c4a1e40889742612307e2279fd144df84109c1a3313ff3fe24f23604e71fb8ab835f1539d842a7f7885723a10a09499155f9f22eee4ec5d8b0e0bb4bbf180325c2c39adc5e7c448d0674f1a27680345e4a86b78368c67bda1a985403af7a587756068eef4901ea9bd2391d64c7ae72611222eb22f880e46073ac8fd98891113bd24e10c652d1d3caaa03e955b1182be446c56bb720bc4ae29aa1181376fe8c6f05ddce450101edb81d43567e499ad69543cd69a8881ab5367584e8f9bd5ff772349a7d619d620353b399568917130740ef10f890701f4f4583e1559084e0bb10bf07e20fbf4c479a6d8906a6011b573826f24604e927c099be75156ee882b40c045494558bf9155182b1f42f644d46d25c70dc64571b3e1ca3fe75948113ea104389a26eeab44eaa9a4a51f3019454b23314ef475606a126deac2544ac06ea924b1e4df02433c5805d3ba70d6cf721b21040324275074f9de0ec65a81b4fd043e3cb907d357d0efcc1c21b739843ef53084a8561289638255c33448cc1a8a583bc14dad5e28add705e33e08bdf91317504603717c546f235d0ddf05c21866a643a741c8c477f15bbd3a2bdffc4633e6bcfd423f1ff79d25d0690ef58b4b5f01e44049c90f0abc3f615a868c27a89985d4d26 (i-2227))))))
def shore3(i:ℕ):ℕ:=
 (if i<1188 then
  (if i<594 then
  (if i<297 then
  (if i<148 then
  (entry 29 0x8274e86cb143c31fe00bd4febe16f914c110bf3f5771f9fabb914cda347e6b115bf3588adf9fc39ae6a295f72da705bf3f8735cbdccb4e4c56f67e7f0e6b94f6309c89dc76fcfe1cd7256492b8d80f09f978b24e40298971779c43f2eacf5c6c0784e23dc497e5d59eb8abb2f9c30fae8fcbab3d70fed13382fd369f97567ae1348f370155e23f2eacf5c140170df66ed07e5d59eb8058061bd75b80fcbab3d6fb463d3791bf69f97567adecc37b6ebd1f13f2eacf5bc3c07adcf86757e5d59eb762be61b893894fcbab3d6e6d003b6ec4035f97567b312c8d76d95fcbbf2eacf62797b19265b8877e5d59ec3d51b1a1342abcfc792308c5d5654546d26e41a12230dacdd782e953a453d97e203644c0fe759f7881cb753f2dd875f6486d50e64afd7d722ccbe57ac3e190e6c2f8f77737bcaa1642aecc85ee2946ef5cde688469d9a3d53945de7d0dc906cb72f79b5aa5bc7c756209694fef170e2c77f92e940968015de71120ede592e80100e53b4b44b9d7f1bcefdfd42775831c6ba752dddf9fb0fae8ee57073db682bf3fe81dcd56b3ee5712157e801373920cde1c648e00fcbe62b711c7063836a54df97cc54dfdbb936f49132bf2eacf5ba736ecdc18f1a7d76e42b6b4ebb9b3475f4f785dbd6c1dbf2b5c2faa9e793552d56cba76a2bb913bf17549a4cd13ad185f0475a43ca33e732919cf6b90e658589663fde7b2e4f2fdc1b678ec938491642dfd5b6a898b18bd5826c518200 (i-0)) else
  (entry 29 0xfe8190b7e6dff9bf36ffcdf9ff40efc03a767dca5423f3726ddef9ad34f778b087e6853d3cc28e0de523bc6f614c9476e8d093b56942ef8a14174ab6d7fa52cb3a5edf2e5693fa28949ac014bd892c95253c71a91e40ff7aac2f0a44aa955208f192f413f0b47c7165a3e3e9b5e5c36728ed703f470f308bc67b7f51acabf68cad1b77834ad4a2fceee51677ab6eec6977453ed56a271e6f5dbdc24689107314420d42bb1374e50f144fa867543175b165ca16f40fd0a0dc72e9c1c4b4228619a0e69165d0417be822d4ab40bc20db9a1ff5d017958e800916f728001d9fadac8cfc0401ee3bd1a73ea5eed9f2768d5c432bd27b35aff3d4192bb7ec82bcf23942678881256f17b409ded2b74ec9f316dc9c7bd3a7264f9d398d8db47179e72d0bd3395cbb0b5f53f8ce148d366ff8f636aeee459ba638c4dbd0fe6d3f2a49361debb9ae02dc5a32c4326973ab1346d53ab3952324cda4ce66623d3b65eec6b99177b74c70ada6c9320ab30be8cc9833b6458c5ee825ec41772f00d79b0c673fcb6a0d065aaa69d5f9f7aa95e7a374ade8c2ebba44852a23caf94ecd3656fa0676506a23127e0a5facf90e4498ee3d24bc9e7757afd1c92215d848f87e12aa96c9d21b9d4f90b334454a6578e3e9c10b1efc233a7e4580472734aa387da774c7018e8cd019b465923aa91af23d16649db8b245ea51379e0e25d3feb129b1b7a01d71e43b8d81a1d2ae073ac4d8f8526b64c2802a3a690538d0536a3e (i-148))) else
  (if i<445 then
  (entry 29 0x7726aeebd65339dd8631a6eb90ff978cf93dba5ae149d1e50e2ed2341a732cb93b9799b6dd079eb4e2ff96b71623ffb8903cd5bf47a2adf5ac256d76e4b36fb4f45b775523566f9699ef8fb4cf5064aeac1f3e73d4192b9e47284d553d386791ca133bdb0e7aa71321cef6c39e764f98b5425eae9d93e62ce9c993ea78dd513a731b19ce0a40d4cc62fa7382903390ebefa9380264e2aa4c26ff8f6351b18e99bfe26e4dd31c62a201515374c7189b4e06d5410bba26ce646735c05b8a7c29a34d5a187a6973ab14ecbfea9a57abfcd053f5a9c1f8c133bdb469988f4ed354e3566576a45324941ba64baa5cc7c9b8a62d83734b7c0f2988aaa1cc19db229582aff3010fdf97b0adb52681b0a5ec41772eaac4ba4739b3cb890fca5b55e0947d165e7e79848bf3cc2468decdfefcf30917e79848d178b029f9e6122fcf3091a2671303f3f5771f9e612343bf0768abba0bc5bde806857458915eb7348ad308a506a346e28d3d75141b0aba01d71e44b7af26251e2293ed63c788a924e442d5eaa322ac0d0fa215e8784c56c8ef83521b9e5b50d338ae90e5b19c2ff115a16d49bd1fda0d985041d9425719c23bcc1e107de17483c804bc6f5483e0b7da0305526768cd590140e3ec9a06584ff170ce2b809dc71c03c76be28b64cefefa2037f3aebe446fd151f9d30e2fd0016d873257ebf3cc245f9fbf3d0b2c7b77e754693f3aa34a0ec7cf4fce5a697e7652cc0ce6f59f9a582afcd2c15 (i-297)) else
  (entry 29 0xed2c2db710480a38562a15d444c5edfad4976f92a9039b41ef5ba81a4cdcad5f77187b39b6a4db35b40f274decd62d6be4cfd35d87209b3f317cd4fa2946a3ed6a352ac041a3c33fad183c1a672d9c3b3aab2ad9c8b59739ac0d396a788ecb1399ee71f4e512c5ec8b95c2b97ce28694e570ae5f2a9bbb49bf96e24ab68ebe53e17a13741f6094f1bfaca3e9b6e6dd5231291933c9423bdbcd8e97ee50a469727872c69ac4e9d49ccbb5a4d34cc334d78559357bd5c97ca3126900f492591b57927546eccf46c5649ede0f244dbec99911ab4913451646c6ba7326baa591a4a02c89dde72637c94722ad24490e8f3fcc3a4b724359ff320d93879821de9c836438e4034bdf2f412718ff5295c7d183aa5da96e31f460ea8f27aa3cb7567ba3c9ea8f1daed08966a935c757213239746ab2c29f178e56ac2c6f15c1a564d7951bc57068d90430ca9f4f42359ebe11a23edf94cdae8468b96fe32676fb289e0ac8c9dc624624ccfa4f4170f18928f88bd141449a862962f4505116b1a8292d85bac5ac5fd22c1e70f246445f8ae10b1453f2882462fa9315211718a1feaec8878a9e287ae47137ccf6903f78ec4df33da251f6651f7d2a66a96f65354b7b2a3c6fadee60ce2074ed21947271459f999240fcd2c158dabe7cbf0a57cdf74c8a519ab2027d1090c3e6e3859f978b24f8128447bcc3353f2eacf5ebbfe9cf5913967e5d59ebcedaac9e66ecbafc4d59478b1552bc39d619f27aa4ceec91aa (i-445)))) else
  (if i<891 then
  (if i<742 then
  (entry 29 0x6eaf0c5bb0a4119b7de74edb1eb76749512cb662cbf9b135df8e5e03566b79be135929bf1c531712d457e3469d911db7b33b11a3516d8d0e24ec6d5219ab3c842f99c8ec6cd5e4a4b660ad3eb2dd7285a1b1ce2c903595642dfd5b2aa75318b9069ac52d9218ef3078449303ca22ba0b71d9447288afc5fc4178c363a83af710c081187e5d1dc71dbee61fab2430e957038dea907c3c19cca1c39fe11b8e05d870e7f8434ce2ba35db8330d810ca8629901c695e47a192d52f0bb8b728cdafecc2ee37aa15a282319153738569da4c2671bc230e8e1d0a3a85384aa5f24608d516128bf4508201428bc03b3421bbdce0f10d8f16e0d0683ea471c1a68fa62be2af106f09dc8305349455b5cea0c0aa5f0500a468a5552dc15ba5c608d30c7140c71e8243d5cc0e3ec9a267e44b03da22d8167834c4aaeb3e05f3d67021b54e890716b408c89f602784cd112216580c34bf402647fe2072dd300a78f77fe430843e74bc20024c0cff3e22687592be3fcf8899fcebaf90e1460a7f5bfdfbf7c63e21a58612fe33b3a7e93741430e5081fada8f0fce51a085aa78dbf3a61c5f9ca3410a4a8117e728d03f39468212d8f28fd1cf7e7e8a3d44212d9ddf9ce64cfd1458c83b6db1bf39cc99f9b636f063ea7f7e8a2c63f45163209ffacaccb205a665902d40f496fdd989aecec0bd2e812d002baa79189d440cf2e9a3403745f46039fe745de536146e68dd5772e25ba3c012901c89cf00e3a47d2 (i-594)) else
  (entry 29 0xf35a3da6d40accb6511399e13c640d8293096b76587bb67b901ab46568d48d1d67548ceeb4d0e6b5a45f89ee7489f66856354b3e340d5c7f7a5ece1359766811c0380b1fbd9682592ca3e08b6dfcb36b216fead8ec3288d75294762ad0c7b1254beda43e7cac20a22560bbaf733106a017d7fe00bdf940381cd4dcbf30c835f9b677b03043517e6a9f6bf30c83605729dafcf91367e61906c0968015f9f226cfcc320d80dd75bbf30c835f9cfd730127da47e73f5cbf39fae6016974afce7eb97e64da4c0080729f9cfd72fce7eb97fc407ebf35fd5df9afeaeff47c2b7e73f5cbf35fd5dfd872c0fcd7f577e6bfabbf8fda65f9afeaefc139107edd9ea3f2b1e5df6cabe8fd371127de90d2beb31001f9fb0fafb2436a7d1090c3f3f61f5f512b12f95eb0f7e7ec3ebe781f5df1ba4defcfd87d7ca61e0be13040df9fb0faf89c8337bb633f3f3fe81defb4ee0f6df9d27e7fd03bdd60171ecbffd8fcffa077b64be43d67daa1f9ff40ef61fee17a92ec5bf3fe81deb3f164f4a71be7e7fd03bd47fb55e7d3e36fd0026e7a4f83cbcdad52dfa004dcf427dce799d4243f4009b9e7513c4f2aecea7e801373ccb19c9e4601fefd0026e794924d3c6bebc9f97cc54f230d33789a6e6bf2f98a9e365afef0f54d97e5f31539fef141cff78a0fcbe62b746030539f9bc35f97cc56e6bc6fb72f826f3d853251c98c6fae3e423b79ecba438a03c69c345a5cf1988b970248d9b7ddfa5dde12d14de44aae (i-742))) else
  (if i<1039 then
  (entry 29 0x8ca7e0ad0c21d122e7264716e90b4a04bea3c5448e9628e65f13de242489261bcc48363c275730c70f621b1878cd3f4dd40d4e191ccd90c1879099d0fd2424209a6116cbab2f0a54f827b4fcc1315c4a53f3e8b00bc4cc8038fdfc8f5f199f9e7b6cfcee2268e1137bbf3b8899f9dc44d12c8d6a7e72d34bf3969a60b85c46f92fa1b7c7c459bf3429e9cccc674e5793667e6853d397c0bd1c98c6fafcd0a7a729ec61390f87e5f9a14f4e48aac471cc5ce3f23c01dc826b0ce2ef3887e05d9138d95771c480482fbcad40715a1303862d809f69017ee1fd801707faf6beb137f1c2de604e05085a7d41f01b838d775bf827fafa019e9702842d37c8952df2fca2adfc13fd6f32355be3f257dbde9d1edde85577c5a96ab7971711ba6f6b6f833d946ef6e863726c96def671a8dd4125c6e147883dd334fdb99c12adbb64727b460e6b7048fa5b618a9cf614c946dd210b36a1d581eb299cedb040d46cf8174bd45b6fdb5242e0d97e6ec7a4bb1cb67a03a5b1e9a40f418ef76cbb4693620faa1e733f30d90bc636bf8ba63cc6c0f2150e883214cdab792e08c43abcbe60a77706f1de2047cf03ebc14bd1f632cbb06f7aa3d47989f6d40bbb729d9dedd6eb85ea37e801373ac2e691d3a5860fcfbdfd74912e539fb8975f97567ae7203ab72e4b1ebf2eacf5ca35a26e3d44817e5d59eb8c94325c41312cfaad2237074d28b7fba3c9f0be208ded71ee6ecca71bd7db609b9535aedb8c6d2 (i-891)) else
  (entry 29 0x1334ab857b9acee3e0b1f02648bfaf087686983f7096cc4e1f060dc5abd066064397ef7a9415311b609d9ca12e6626e81e0de240d12a1e1fd69db0218f3a80c312e44470dea00ba3beffc861087b5dc33fa32299fc676750d9427f7e74c38bf3a61c616e78c8fd0016d7e7085bc254bb09f9d51a4fcea8d28382d583f3aa349f9d51a504b4a7f7e7652cbf3969a6040b474fce5a697e72d34bfc155e9f9912d4fcd9e6e7e7ec3ebf36ffcdf9912d4fcffa077e0b88e3ee52a11f9a53a2f8c723e7c479c9bf3a98a5eaace44f50ca107e5f4223c6fe925e283c6ef862bf976bbb72bb4dd719e2bf9d4e8be2f4743dd893a4305e1c698cc4e3113bbb1ab0d64e1541d66ff89b9628f6349bd251bcdd546aec45148736cbd279b397b15858d44e6c3651935c02e8b0485234d5a455a6973ab15fca2809a36a9d4d056c3abe10c7933bdb4699b499cd793865a6575403326434faec0118cc6da00262bf1e95c8b9d9988a93e4c2f76c6b7aab3d3010fdf97dbe49d6be430a5e17ec12eb5e05acec17f4b7fa7c65ba1be9591718296779694b2c6832afe7cf12bdab7a95c2b97d5b3fc1a55b475f2a854d9aad7a2b4a611e6a527548d5485ae9941e165c9f9faa2a66317d26ee7e0934d488d46c63a64b3c3cd254a876a82177449136fb6474e7974ecb3de9151373c8948a7e9aa59932107d53905aa0052df03ca3e9c64b1efc233a4d03614759317a3a2761b47a66fb8dc446b46cdd2ee8b0d78519a05ca (i-1039))))) else
  (if i<1782 then
  (if i<1485 then
  (if i<1336 then
  (entry 29 0x8ced98ac8c5f5263329b6718f30529138cdf463a28662ff51f321cb6338bfcf5c45df708e41a2739175a59a8b4a60bc80877c22d1537b15a61148f9a94a4569c9be2a104291e88f768a830bcc50647b23b81253141a68a89be67b4734ba3a265b8bf128fb328dea907c4a3c45223522cd1aedc1988d030844439cd233f77c710f9c1c8811fe3c6426eb2201d25b0f744608be982f43dd11821d159a516e0d068748029c3686df62b7955b0dcb54f86830c4451fcaee19c03430c462e8899fa9243118ba216c286911ae2bf85b427f307da00220ed5ced280aef6a840de43b3d07ddacc158ef9213986a9496bbb246a9dca607b0bd193b765e368bb125319e4b7e28ea9e656751df583c012901d10415ee81e05576cf720398de041cbc4f56ea7fcde71f6ed138de639dce913ece16540f7081ff7b8e148fdbcf6b40de4d65b6fa8fd8b6ed0185b6865f0daa24596c3e5e6b6113a59aa08d64d52e2586a5fcfcb3a042eda2d413ad13a643a0a019bcb44c6ee58cd5074088b67961bd77cae15cbe7fc10072b8572f956d74d4fc7f902550a9b329d8b909f1e28bca762e42525fc733d888f3947305cca0f367e79a999f283edd993c9d42cf0842ae4e842a1269a6619d8940cc991a90a4be56e73a6b7f592cf0f3493dbc1a72c5fbd24a0aa991fd2994e166662474e7972300ba99bd456048ab3e76448fb2f369f47a90d67fcbdcd67726b2a5c6f7359dc7b9acee4d14e9e1ee6b3b8f7359dc (i-1188)) else
  (entry 29 0xcfe96ab63f9bf431e112f597d49dac54b873626406331f11e21852b026c20a0856165c41afec63557e46908bd603f15e4efa52f0157ce1cc95fb05c1004826e6104371a45e0a4672304698638696184c12501a606c86650c8736281e994a40be7ace17dd62d02f068b810c66bc2ea4eae04c847f0178306856168340617fe600dad790a293428078ed7c003621a12c5825000fbf67f9ddba422ea045fefc1c8feb7d4984110afbfaa5d8dfbe2aeb07640ea7f13660bf57b51a0d15380fda0b0f7e8e7bf417c9991fa39efcfd147a882a5a8ebf473df9fa28f5104692c77e8e6b13f451ea2070ea84fd1cd627e8a2c640bbdd6df9b636efcdb1b78102d1d3f36c6ddfa28b1901495807e6d8dbbf363fb60040394fd1458c7e6a5c43fd1e82df9b636efcd8fed7f40c85bf352e21f9b1fdafd78f467e6c7f6bf363fb5f9fb0fafcd8fed7e6c7f6bf3f61f5f9b1fdafcd8fed7e7ec3ead5d053d6ae829efcffa07674b167b47a4635f9ff40edd47cbf6e6a9f8bf3fe81db67d162dae1a9070163f7b6558d1db16a7a6dda612c6b95c46b5ae856db5b7738d4c31e26a376f6b5f0dbc1a50b2d0d217e0c6a32a4fb40b06d59f2291ad0a296366c4966b34788a998834fecadc7fa65395d131d913218fe6272c760e6c60c0638b12c546d88bd7a7274bf148f1ae48475f44f24d421351d767ee8e423ec497e6b3a39ad22f1bce0f492ae62ec6f8a6fe365147324b7b768da00a046a1c812477c1a91a87204 (i-1336))) else
  (if i<1633 then
  (entry 28 0xdaf963eec3c5e2d9efba1d8fd4d5ea178ccd7f7dafd6ebcbae7fd129d5d4fbfd4fbface5a442dd3e9765d2d42fde34a821d1a567ad0ca022e0af8c3cf82404ce7b700dde5581cd3ba39cc2f09edb46b28cac9ddbc9fdedbd833d6bc832f60c760e6cd4d412ec5b2214c4fb868d135212c2fb054c24140dcd4a63cc04db77bf7f7cec8edc52bd62d95bc979abc438b18ba7e630b9abfd1bea6023b709b7fb680ca9fcffa07fbe7b09fadd00dfcffa07fb2436afa3ea48fd0026efaa11cff97b456fd0026efa21218f8f7773fd0026ef95ed22f86e715fd0026ef8b7404f7ae753fd0026ef80b812f709878fd0026ef76e1f1f6892fefd0026ef6c97c8f5eda50fcbe62af66dcd8f546ea9fcbe62af5db42af4c6d6ffcbe62af51de0ff447c8bfcbe62af49f079f3cb41afcbe62af41fed5f321fa7fcbe62af3aaa33f2ae4dafcbe844f32c064f2300fffcbe844f2ae2b4f1b2d7ffcbe844f2300fff132165fcbe844f1f0813f0b53defcbe844f1341a6f076b1cfcbe844f0f61feeff9197fc7ce1bf06e9fbef7c819fbf9165f030d74ef3e35bfb32dfcefb2a1ceede1f6fa6fcf1ef7477cee5c644f96b609c4d34a7c4d34a7f8a3547cf1d976d75a8aef7a1221d7e48e9d729bbde0db5a7d5da57cd4f6feede937dbd3b223bd30c9d3dc2cf60d18486ed0d8970d988af5cf545dbceb1a1ed66db10cce0f54cc38058d352f7eca9b99cc9fdedb (i-1485)) else
  (entry 29 0xfd0026e7cc4b94be521ef5f97cc54f717e6a7b6ae08bf2eacf5e929a10f42d5e47e5d59ebc6fe925e30147af9bf2f077638febb949361eb299ceeb64368758f72cbc3fb7fdcf8a382e74bff975ddae6b8e9f2cdc67cb0ce52f6586f763a4b7a9f005ba2674ad9caad66cacf464eb1363e296d2a714b6bdd9c84ff844cb717e25bd79336f763d88afc5fc4439cd269b4b630f2eac387833994ca74fea1a6715d0ce60939832324c2b4ed26150d9cf2db045584377b9c2080ece557940105b981182b74b8c9dcee02055e0f1024bc9691ec757bfcf8899fdf33191f7547c7e800b6bf4005b63588e1afcee2267e771134527a6f5f9cb4d2fce5a6986ccacbbf30a8e9f968c7f04695307c668cc3e1f4c09f9ff40ef07115877fa001bcb6f27dbf28df6de57434792df8a37ba1671bbc6f4ef21d18e6f3a233374e117de32e17addc67406e62a5c3c46c7adba708bedc51db878602873724f691b7487d6f04332f6e0c78d36cac351df8baa4dba49656d5c72f3bd968c9b618a9cda0df427755808b6a6b3b1b33d432ee6b8b66d06fa136476c3ddbb578cd99ea196c448dfbb585c59b25aff8d7feffe767316db62f178daf8d968ec365ab6c3142535d738edd776e32d7b94386b5cc7fbacfa449aeacc42d6783d8754d72cb5c79295ac1172ce9e58696b5a5a3356630d1d2d8942d642d396ab0c813a3cc371f546614f8ef0fa741e6b5baef72fdf6c47fce7c2a246ee5fab372c64b1e1b4d26dbef7eb (i-1633)))) else
  (if i<2079 then
  (if i<1930 then
  (entry 29 0x5528e8bbbc9db4595a48eeca6aa1a7716cabb23e850190b7f56cd4a63c637ccc73196a1799563bacc4e49e7621dcafb20b1c718590866c24140d629c6c5301e67197ffe140c2349c35f13df8af657a297d2fc3abba6cf25da0f052eaa6f4171d5086b88a8d75b2e09c2d9446016bda2aeb1329d159abbf32cb799e1f9f7bfafcd8fed7e6cc293f3ef7f5f9b30a4fcd98527e7defebf36d761f9b30a4fcfbdfd7e6cc293f3e44d9f97567afcd98527e6cc293f2eacf578a2576be8e43f7e5d59eb40d67f19fa965afcbab3d6725d12337821999f66770cc8398165fb53c33453bb5947b0cac9df20e652416eb204afb98f94b2cc75c7f862f3b2eb159e1d587a0fb0c3608986183bd3aff3f8f1819a004c061b965d9f0112f7d85017b2bd14b5b38875d7d1de2eaafc7e0f4927d057a88c82479a6c19d5d260918fa503da49582a8792c0ea98d205f3d67038754262f3939b1f6f2e604b400adce89d36f5f25fc02d2e95c33ece8e147aaf7fa4142b7f261a9bec449ee2411186edd2a53759779dbf6f8a2db911346dabe40373e46a1b29b24ed8de4a46d19289b5bc6be5ace6124d6a53766a20d953502841da5ca21cd174764689ef0cb393ed499cf7a5ace12bf2649107032c451dd95b8ff4c2fe58163b469d31d19921fffeb14fce5a697e7652cbfb0e581f9cb4d2fce5a697e9b77bbf3679b9f9912d4fcfd87d7e6dff9bf36ffcdf9ff40efcdbff37e644b53f3fe81df8074ecfb929dc (i-1782)) else
  (entry 28 0xcf210becf210becc75ef6e4b4599dc2cf60d0feb89cd1b1fbcd0dd19ca853cee27deb6da326e5cef34cecb3c74acb07793c89038ee066dc0d833d6bcce17f7c92cf3cc8f87fec68ff3dde1fb3ad5e4a4bcacc85dc6f998ec6f998ec47db5fdb7fcd6d389b34c8a552bc4d1be7c49e768c23fa36d8de5fed11f828c63984ac28ef48c26f789c015ae6d5fe324ce50231c3adf19c0312e7c015ae6bdc7483d2e510dcbb39abc12566cbdae042bd7cab1bb75302cfabf21c893965be745cdbb2fb7dbb185c7b8da6a9cc0c696c53941cbb6ef9cb872c02b872c02b65fcc8c81a89fc1b39cbb86ca2fb5b731cb58c2bdb3a596cc3d07d8bdc95f3b4fa86ab2c5c60b2ba1ffb0b8281befb8b5b954d90b136bc5afdac45afbf547adc8170b984fbfb44d7adacf727eac8e756ac5e64aaa9fd5ee02c7efd457e34d373ed8dfb7c51cff05efcff05efdf08ccace11842cd341ffd5fe324cc0a0e9cb54fc5d5fe324ca35f71c963178d3c0df3c82100ac756fa3d19a7bfc61e5e9c54b6cecf29665c3c882cc32f1c0cc8a949c1c5906c0dfc25c9a1de9bf53768be8b155c674d27bd00801bc3b36fc3315c2ba6d143b9bae67bfc2df2b7c9db7b7110a1bbc7cc6b4fd803b46e24ab7295f6b2079ecb167276b235872af0b071ae7d14af399f98eda23efecef6ebf29a894ed684e7ec8df5ef1de204ecef6ebec506adf12136ceced073ec12dfcf021458aa40a41 (i-1930))) else
  (if i<2227 then
  (entry 29 0x7e5bb0ebdfcf92d61a6d66b2766f67b4a20930f220b1872a46af55698360fd6bc306459f981406d8c01594c5fd8c6aaf8ca8117bf2806bdc5ca35da571caef5df657740faeb83a1ea5cd256cae50e46168da2b2b70fe2a5b6cb07ac088c9568e228eb42830f55998ad2c67fc3162712b2fcffa075eb4e782fc31f29f9ff40ed17c2326955d3e3f4009b9aaad138d4f6fee7e8013734e409f5a6523bcd38997068b2c4b3441d33da1dfdb4cf4c9086774278b386974599dc6eacca2339658a69fb29bae9d946c6acc778bc563d1cc1b1dbdbb5866fdc6c4b857362428452f997685835c818c163a405c6206e2f7e369d7b845ccfcbab3d79cdf7d3cd710ddf6e53a4f1bfa4978a0f1bbe4826b5df1483aef435a97b464febb45e9edd9d5896f3d953f754f2313a985a49e13b644e7f8c1373e27e9bb583cc9ca203aae4ae73b74c5df2386d600dc304bf6e52b8626f20b62b781dfa9c00186cda514f66cefaec3674c92dab954f2d5791e569241f93421c51da0a0ee123bd63181c315840ced27642ebe7b013c2668078da747b6ba45fdf4406feb7fbf8e1330bbf4005b5fa002db18f3e827e771133f3aa34a2ad9a1efcea8d27e75469445c2b75f9cb4d2fce5a69865b842bf3969a5f9cb4d307189177dff1f6bf00c83e0042e34f6ce6f37b47294bf3726dde06515aeff47fc7e6f6abb9f091e1cf58098e8b10b370163f7b525696da235342d0e2be067288dbb9b41ef5bc62ac8d2e510e (i-2079)) else
  (entry 28 0xd1a3b3ccb13807c218e06c0ff737c0cd19fbeb7a24cf95998c8fc650bff3351bef1b59beb6090bc9ddb6cd16a30c6ad981bdcfc35bccf3a5bccf3a5ba9d727ca97b4bc445a36bb96660baaf104ba7e630b872c02c7f8253c1e63e8b9550a8b8613dfb838c40b64a8d0c505ec5bf2d603b6c9ecdb616b8cb602699b3e9ab2c1e63e8bc3ff10b436d79b38bcbdb38be3cb1818b3be97e1db92d1e6b181404b0fd7bdb0f6979af086b1bad8125b5c931eae83fcdae594a9ae58ed1ac60164b6e2531b1d6055ab38c44ab8076cab8076ca9bd0dbb2431f6adcf983a792646a89f665a86bf91a6edf07ad51ba6a924722a39a928a56e17ba56e17ba3c29b8d74d215bc512bbbf7f166bb3d9ddbe2aec1bd9451cc364463bc3b1ddbba6cf3c0eeaadba4c0cfb98a6b8be97e1db82a345b769e57bbf8e79b5e94deb57588ab924b63b3ca197b30d2a6b63b5fbb14dff9b0e066eb2fdbb7aed2748ae4f72aaf6ccf6ac475bbabbb249ab33c2aa97e3caa8f74a4a68c9afa68c76fa60f20be92a259ea4ee4ce98e805e8747e1ea0faa3e956224e7489f6b209859b464623e658588bc6caefbc055f3bd7a8c1ba97430ba36581bb0cd86b8b1848b829d1ab86c8a4b6a3703b61af99b5840acb4573cdb3f90d1b271c65b20c7f7b19ff0caee2a36af84ce5af27729aab83c5ad05fffac9810da5f0bb1aa40a41a9d6d6ffa40a84fcd10a0fcb761df934f5efcb761d (i-2227))))))
def shore4(i:ℕ):ℕ:=
 (if i<1188 then
  (if i<594 then
  (if i<297 then
  (if i<148 then
  (entry 32 0x77182c9f8ccdfcfa628200d7625454106d15b63748117e2047dba2c14210883627c6a53627a71596ba4b160fcab4bf71c98cd77fb78557e1c75a6f72c6663e98b4b636f2c3f06d1cc2ccdb94b1dd7e48c05d5a65bf8847c1af267daabcd1fcb1bbcfbc43ac3a4d2fb931ecc2b83d3a4ba942bb9bb58f9b30b4a00340a6411bc8b1ded5acb1029ebba3341efaae319ec0ad2fcdb8a01b8d90aa4f2b01a97242409cf88cd3a657f3e5a594c19399c9664ca26c8dc7a183151a968e48a69e67f5a89da1f1c29346deb99a620b2299803b048ff2dc2f963ce0ef956fd71d8c91e60e921e4da29143fc8189234bf96b57fece8d005eb485a7650c70649d576d33eb9d821dc38b712925027223ebd27ea4e14c6f7e3b4e702af7166e249bf87166fabe72cb72207023f1a87380f7a4741156de6f6b60a6726edce67232d3aa6d8bccaa6fb7bba46f7423ff6b93cb636ceebd516c9ae22c69783bb96a0305c769a31bff6746761e66ec427e66987d9864fd654b63c00ae56373763b6293beb36079f3f9602e8f9660175f385d256e3c5cc942315d6396305997891059304a3b5a8664e955e8e3655581a3d45716afe552075f3e51a3b690531d63b14e03f6034da2afcf4eef579149c37072496fa5e44a99c27f4555d1964503b6f845ef9ea540b11bb1405bc10a410011ec3bdcef1f3b8041923c2a36b236b11b9e365d093137449af73143be1230f51ca631eac3902b8bb10a2b3e8bb82c012460257e0bb02530071b256eebfa1efc2b4d1ec2a5f01e06bf8518116f1717dce6c8158f1d0410a68410107f84e30bb7004d08a6c158089145d1 (i-0)) else
  (entry 33 0x732749e9287e44369424d3be4c668a11a43768ddd219c2bdc94133fea06b0e3ebc354e1dda1d274fa3097e7a4004baa09c62102945f0a2b380005105fba70f75b0256805a55cb3d77e15619603276cbd83ea76589852dc2422910d8edebd46c6c18851829db1e5b0bf4eefd84edaac701be18e95f4842eeaf4bdb675fc1cd5feb925f21b5c3b7f25be92ddf3d68922aeab39a35857b2cd8b3abd18e39d5d2e328af2a4b12b550fa03baa5bae31ddc1e869ea4c6235552168187ba81148953eb0e0629f005c6d729489eca67f62895329bda36e0c2d8ed4a0c3c2ea4da6a4bdb855a5428ea6ec3346fbaf53b5d581e0510b8756287abcb81691cd062a097adc15035f6f6acca497b33dccb3459eb9531cd8e49264a752c3b7b3a3e43b0b0827b9c4dcf80b426db2e33b5defb9d299ba2e0bccdaa6f8eb5754d51301f9cd297bdc1b955ed2d4da589f9a4d2bb76b35aa406a934a1776d6e5009f90350eeb8f692174a0d48f613ae29a4722f31fee39258fce72d252539af4637446d431b4398e8a2cc2e3045c27e9822d699aeb414a90b1890f7db9c476c87e67990ca390d188789866259c54e05b7d560f6b3c83076a64a09988bb6bc09178fae03e154612df322d97e47b087bf0f2d9b250939c26f64f81657afb0503488db5dc9df9c93f8ef7d83f08dce7499ba351ed45d10d4d231498c2b470a57ca7b8416215619e29842d97ffba86c9997a141297ece9a1cd3a88d09ac28d7db83b8a31e8e0ff98ec2ae3ef1677b2f5eca882b2f5034901cc32495cb285b45a591191013651b72c94c77afe6a5f96ce26554c584a624cb44530a8b1b0b9b2c164449096142239af2554ace62de774c7dab (i-148))) else
  (if i<445 then
  (entry 33 0x262898d715b39b0ac8809a93a43b9423226bba6e68eb1d3a5874f2590642d8a557187247200c27d177c6d02adf6263c6a5912fd4a6e09ffefec8354303301a7322580b2fd9d1837d9cdf41bb71dfb2e20cf018ff454cec7d763d96572ea5811cd926588e28240bca5252a7a3373f7031931026d9354856545a2188522bfeb65f2434d80389a1d97bc4af16ae642cdad4d0fec9b5b87b13e1a47abfec4e18fe5b6f0bf5a9138e034faac25243e1e11788b8f1945cf1282d707384148b0a5a2cc9f04901fe49cb80b9cf56c4ddd9255fcac2db0fdcd5aca8839ba373eae54321f45bae2b0d53d4f37b646619bd8bd818a1438d8e6f2e6d921792d1cd441b273491ddeaeb88ee418b6781ad74763ab0310a9d4379bbb0010fa3f733ecd8e397d0e37df8cb6f14e236ff3670d7b9f5be37bfea9bb33b284dd180df77a7783e9b64e4de0db1219f7ef117a13c7c71eeb5be38f75add9e56850f8e3dd6b7c71eeb5ba3298e29f1c7bad6f8e3dd6b723bc465be367defdf1c7bad6dff25a7371c702da386ed76d1b66a7b32dd7728286e73a6c33592c643db121bd3ad807faf068b045bcb4de7c94da5e43852cc33eeea67147ea5b3752e371c0e2c0d6c8b052cf642c826ab50d70c1986129dccc2b3dd8d67df1361af46012bd79794fb4caf0c6365b75592c2da7cb8558b875f3ab0857ed25801b91db00fb88d15372e2a6a94a8b615d27ccc028a350a5d4436a452b41ac2034d80ad1226a10eb5d5aa6c27692f4dfe4494ffa38297297e9d14b0f93c89b3c00d4eea27c62004dabccfef8aa6094d12b773aa658c29d30cbdf515d74afa69e8d8ce34b2d63c9ff1bc54cbbb59ece5d654f96 (i-297)) else
  (entry 33 0x510e13e122c588a4914cd0b4895bc0aa43eb5cf3d1f2be5f21101dcfe46eea7a2c372106981e36f0ee8bf1f14c05ef45cda33dc827213ca58ba09d2bc0e854193b8a1ec748240f47100e07a4443e42aa90b3e1527f7800870775782c700ce0160810fd09b1dcdf85aeb12cc2b0f0c620e8d344b0843d25283c59954c1226f7ae0a0990350458b2b980fe7830406398cee01c3e042ff60eab17f1e8d053f640d215f8e5d86afab549c67cfb730ebe6cee779ee2be2e2f652c3af7b71221c3ce84ef39e572d00ef3fec57877d28d693bb61dffde1903c84ec0186437592e8533b6e98621cfd365cee7106bf6754be64638f197319c634cbc6e763cd996fe4ebfab7c37ecedc8254bbadb6edd406d5cfc433830e3f19ae7b9de0d684ae996e9e1d96b4b581845a4206750d9d679c86732a670b36403f4dabec50b8c9aba164648583c8b4956268d8a14a23ec43656b7674b74403012a25dd7ef35338ca8523db5da386452ea828b518d0e2d32b6486c965abed2dc308c896f96268b7eab06fba5b5eed0d89aaf529779567a2c5ab96b63385341ba1a2970b738169a87ad2a0ee1e89502a6dd9ac05082e936bce0f89ac7de96559053e8256be04f529ed03cea62cdac947efd98423ceb13d1421084b689cd30f6449c2220a6e17e9fd0771170e8319acc54b0ce0c59f5d4d75cf9d95f3e902a09764df72efb26fb977d914306466900dde4746b299aba0f9cdfe8fbe0ca067d4080db3ea425141dd8738a4ede90a5e76819ab138959e721c2cea7ecf8da234c6a9ecd9c35189d949d7a53ad4c78161026345053b373bbca3171d6a564b820acfe66a02f3e2a636dfb951930010be2af7144cae2d39 (i-445)))) else
  (if i<891 then
  (if i<742 then
  (entry 32 0x4683610b48616f484196f71b413dca98438bb9813c07be813bbae47a3e4678f0362c6fc635d28b0e386543532feef2ff2f9b8c9331eb912f29499fc72904a4d02aa674a9222660d821eda5ec22662d511a92d5f01a5d490c18d59edf1267e91d1241c29e0d9c943909950927097f9c8aef8043e5fb11841afa35a8d8ecc5a2e2f7e2e3d0f715c14ae9fe3967f463b6e6f38ce966e77f4baff10d03cbf070a253e4d38527ed8c8b73ecad7444e1d86fdfea0beaf1e92d3625df0c6156e63c6d16e59157f9dc28d204e293045be1ace4ced93c0016decad724ddec754fd63cf3a4daf2366ada4d75f8d32baab6d6cdd725d5efb621cfd39be1d2d444d4d2235838cc9e1799ceaf6027cdd3ac41c9526adcca4b5d81c9a8c5e8c623e02ec6024d3ac528cd5cc29c2820c1a6b3dbc0e20b4abf24d6b0bcfdc890bc3aa30fbb800bbbb871778fb7a78720b7def994b3ab899eb2eebdd0b402fb25aeed0359ae17a55ab0133f17aa089f98a942feacac344c0ea4fd46fda4352952a836055d9ff76b309f2a23c1a3f0dffa9ab2d09799e8055f9fb6563f957db4e094b6d2a89b340dfa900d2b5d8f48e3a696b597cb8a8674a289eb2a6492185327850c69d58430cc0e8d4e871e7f5aa1c67e44fdf1886ec55079595681784ae6128352fd7c732ef779722e2bc47e2944c96d27acea6c1a5cbd78b87b5266fba54466106d1573385eae60b270e55fce0d086d8c82e374ab6a0c74ab6a0c67a32a8262b017ae625154b4619aad615d7c4d915d078add64d785ac57e44234578b717c5bc131ce521b426951c598e356aed98e4c00f6a74ba37dbc (i-594)) else
  (entry 32 0x470cf78844144a3843c8250f4358c3703f9b4e873f50dc303f5e20693aeb6e3f3a99798f3b03580435e8244835999d4236435c9b30a2c000305b9d6630feed1a2b05ba3c2ac14af32b387a6325129e9424d2baae24c8dbe21eb5d8af1e7d72681d85ea1817e3c15917afd45d153745d2109080d31066f8a40b897f1f08a011dd088bd048daf648cde4e095ebe3035fe6d8715b05e0f46587df3e80aed5a919b2dceb53b1db57c86dd2e32117d8f5054fd764470ad03d002fd51e18c4d346b6aacd804de0d0f03621cf3a3441ca9f46d8ccd2d77bcb38631fc7c697b0c8a88fc7c6fb17ebc4e1d67dc47da8dac2d4d0b4c1b77cb7c02de2d0be9580f9beaf8a4abbe9c0feba4a968dbb9710cdb78d80eab67cc67ab86d9136b342336cb28e59f5b532909baf5fc4c1ae80e330b1b2c831ab4e597aaa6f0078adfbc37fa71f24a4a65b6152aa34d465a2e857a3a20d1443a65d87259e9427329db9df4aa2755ab89a406952998582669e7a892195e6a014950e5a979a6f207f9157825d9080dd37965146978cc0164a8c087345922062008827f5188759e2338ddbda8e836ab850829fb1d989830e5b7e9ef9837df6c7a6851508fc79c6127c79201e918091aab574db37fe74186d777bf7ec546fe73d4f6f2f2ea277478cc26ae562f46a33aed9727fcff165e3a32b652d09566dbcf24b60bf53966018de0768c4a7c25b9b58ff5ae4766063b3d9fa5e14e5225e14e5225e8784725d8ea2725d2fb3fc593fcc4d59733800590f762b583ca67e551c053f54c0e60854d9c06750a55f885049e1a350f1a29a4be999024b8b47dd4cce195646d8c9cf (i-742))) else
  (if i<1039 then
  (entry 33 0x72bbabc74345d5d3dbbe0f146dda9aca78259efb0b54dceeb9aa4edc78fb82b3846607593d32f00f4ade2e68b22c1fcca6660db95fcb988b03996d62fa74b689bc8a6ca008bdaa9a82e49545f8ce6cabdd0ce4e5c1084271c13fe17362f7068cfadffe46625b93295f415dcf50ad4fe7a382ebc466aeac918cf3b004c5f300266d25101f2415348a11fdbd0808428238a28756470142fd04fae79385e1a033406ccefb7d495ba1c58b332edad3997a6950ab499911b64c284dc321e6f7fd63cd7cf4c6401045629581bbabd59706d8577e152c1d15316567417f32fd5ccf157cdd65c8aa41a4b95df357a2aec0bbec14f777cb4b86b718d5bb40b54a94a2ad8d6985fa94b3dabc66512ff4022c42e6471604e44389fb39bf756a5baa22b1c6e5e539f53adaa97b177854629280268cbbf3d4b92032aa4dac7894b9d74482878c115d42111d76945715a04ee9930b27469d46122c8807099e0b9ec4c814c4fa394ce7cd2b7641e894df1d2645b24d1ba46dca7f521a626ba883d409246bac6b3a3289ede10a142d728946176b443897ffa07138ae909decc56841e009b3f377c8b202b51944ff9a9a8e7b06ce9d3e1fb1cc1ed8f00d8ef181db677c3974a3b80f2aa9cff7beacbdcab6d8598f0cbe383c9c14177b00518c04621766cc1bd38316f6f4598097ee78b6d25cee63600714323aceda982b44f08c865695e63f812fb300c8536984e47fb0c1d1de3e5d28f6342f0ebb3e9772aef7cb45aa4685ae560c22d4fcf2115bdec584af0caad0573a147d29ce018314fdbeffca7366e1050baa467282925f893fb0a26c9b6ca0524c6e2aae260fd34a129f145d490bcb87a48069c79 (i-891)) else
  (entry 33 0xdb5d26ca75fb8d10bac4e2fcdace46482d9c23c706cb7fdc2b4551ca09a9c2e29cd48a8c416613f80d33f19b2659eae34b8c6cd768065316e40328204861a9ce4fd6c4cea86e6241344eb3f28ac297df8131abeb0f72b6575c245ae3e0b15d711b945ec5c073b95944caef2c78ef2f580ae4490aa96d35a5504713bae9d9ee0544d77bf2a1cd97235a132f0ca6754e4313277506aad3da9de486b9fd1a411bd4694bac67e6876ddafc436fada1a7743c150fb22c2007d0176f64a351b851cc4c3fe0e5366d5088cfa1613428749d9a034e2a0f84668725dbc5f702eb10cb41b7b109b8a445b6aa51d6e2702f0aaa459155779f88a434d544d4a8f741b9b6ff18dbf6027c7343867627517658139397b0883867c202a57782015132cf4bb854471556a63822aab396d975052629a97cd1bdd4a84d4f6e51d8b6d50598aaba8051b905c167f4769af459954d2d283eb70c2963d2a0a3f72950b7c0d6bb06589a3dabdda51d96d4f6d2500ae5448391a3a21896a8599ed00768302830b4130ea26b1e04e354f97ba0be7c1ea8116106da5b9d5f95c34e9c0ef8ebbdfbc453755842e9b845665d6b51317a678a84273375f5d6abe5fc614c049d6925f3f17415440d5bf961a470acaf4186aea1b7dd3b282ada6093ee1380d35094dc247b88371238dc5dda4b65ebe47e7dd1fa3e8fec55456132a58d8d0dab46b30b01a826b3e7d165781398b04f725cf38f3632229f81fd110297519c181e6542fe9526217e2496f332a6122834c5c334192a3dce5b80135b00cac11e803faf2d4a0c2f999f558d014fa61a8029112adc43d0f78511e7e6fcab1ba18f7f76a1831d3b3e82dca292d6978e5bf6821 (i-1039))))) else
  (if i<1782 then
  (if i<1485 then
  (if i<1336 then
  (entry 33 0x6b6ad8c5b759af5d5a6ce50a8d29c10596ce5590533baaf33d9ca50ec0d613bf99653f67e0b267cb4bda4ed444ac5c5d386628b10ec33a2d3a21821f6378c0745e396553acc82f1244d9d770b67cac67a8b425b9f4209adaaaefc9847a3086b242205558c175d8af7c6d0115a4ee60eac6b46425cc49852a9f0e69354e61c69eb4eb64295135d6ada86bdbdc9605288fc9ccec7c14e1c242caacea143d2e68965c9683b0925320699824548633d21953eeea0f1d6bd45b8dcce22bbd4f39370e9d5a856103a1426801a1257cb9240fe7c565e7e9f74fa481149841e35d0e04f0b6c4828a37256a393431afa6ba1077107be1d888e3e75ca4625e7231f5ac65b0f3427ac677f5ffc93b4b16bd9c7c9a580e31c76c46f6b995735c7bc841acaec6c0e669e16e64cef8f6323357e11b3eb2448bb3e9df05d3b24e4331184289581e3b88ab44a5d45ebbcae326f40dc61364b6c24acd5d214454545c6227879831349392347823b66e3bb768b52148cb388c83d0994639f34d6364e5c5613a128c609c0fec944fb62b181b703e320da4ad20859076bf81ce5f3540e5934b88b354c5840d8d12f605c5872f137e63237fed6d8a3fd7c105620dd5cccfc1b53727dcd0c88435626a35f0f991f6f7fd6f0685217c003d21b2af1e80a627506efb556785483adbc0a0e05a07012b76ec79a0c175fd6bbd3ffcea8c5d0d3fe6ce7e9707d7e4419acb90eb904dc70395aef8b1c38f6fda29df37cd407a5e9fcdf44db4703076d6407ee3c49beef1ad69e654d63724597675e52b34800b4e1a2b3bb0ae8c3493e66951fc6bafdc6885c8dd936cebf71a2175fb8d10b8042c795d7ee3442ebf71a21 (i-1188)) else
  (entry 32 0x31790b61295552a929068c872a4f10072248eea022083cad22196dce1ab378131a7fb1fa18a92fd212863e5f126110270d7fb83a09a9d3b30995cee4d631700cda94899fd9c19624d3233b80d68d1b7fd59cc440cfffa3f8d266efb9d1caf3afcccfa2ffce4e2b4acd769e36c9833189ca363ce2c95edd47c5ec4bf7c5cd82d8c5051dd4c2a80f3cc184f302c0dae53cbf1bf301bcf522cdbc2a9a0fbb946c4bb8813cc8b7b4722eb7e1d525b3c5e159b2fa5865b40cc0f5af295647ae568496b033f6eeaa3ed37ea978d0bcac4f5227a5403513a451cbaca828f773a029b36c9ef3f44ca3edf9849aae9740997f833f9fb426e895222aa693fa04219b590dc78f847ea48e63c4f996b5f6f689f8349b88dae5319219455e8437fe048305bce98d4110477e671e627d5b44c688751177786bb25477853269835d9ac772959a05719c60537e193cb86c98be1d6ba6731078c76a466688e31365a2bb9773063540606c8e275f9128a96ce599c75a4287d359727c966699d91973a08dab73a08dab6021f4fc644841f56248579f597aaf28581014f057a5df0752a26591525ec4ae51ef41095634bb854c4987f54bf44284509f813f45eaa044458a2b964a8083613f33348e3ecfd14f43bd1ce437f9935c37a41fb33c26037d3045f8633002cceb3395fa952810f7c927cd559529cfe96a1f391f0b1f017fca1e6358bf15af4e7b158af11210c8885f0b5554d50b3dbd0df0d8f41febe5e2beeb2411bcedcddb3ee807cf50e76fab1aeaaae22de3fcac58e374a130e76a7995e0150140df56885ce418deebdbdca824db1e7f7ae0e8f2dad79b75bd (i-1336))) else
  (if i<1633 then
  (entry 32 0x5565b7f351d7e9db525fcde7520752fc4f225db74ed167414e8274724c32a3804b20553e4ac099d14919fdd54727776a46dd05bf45bd6c274311dd6442b6d48d422761d23eb398b83e67b3143e4773c03a1bf11139d4300639f904b235455b1734f063733556b8e6302556562fd70007304124182aa59d0e2a57ba752a9b9ab224cd0a292487c6b924487c081e8374931e4ac8551d23c09917c6438b179834ce14efb51a107cd152105bbf360b65dc9a089ce8c7088788b5bd8e55bcbe203d68bd4b5a98ba37aa12ba796700b98a886eb6d33f17b6939274b5d46ff1b36171e3b29b8efeb1dfa8a7afe18b27aec076f2addf8cdeac531e91aac1c7daa9f32a08a8b5c1c8a6b4ac07a5e386fea509103da28d2788a1ab513ca14c8d639e59450d9d7507879da7115799e84da699346fe299c928609588e66794cc491795d980b291314d2d9054064591d8087b8ca621cf8bcaac5a8dc3d23c880b060c874af54f899d0e95835c44e4829e9eed8562f9d67ea2f4d47de8f66a81146e9779db204d7924ecd67cb104587504bedc7453e3a57837c6de7004440b6f7371fe73a883136b2decf26a6aefff6f0266fc661414226571b24d6a5edd1d610c6713606b0fe565baa2395bdc95fb5b41a2df6111942f56b9cbfd561aa62e5c47b6815176655150f4a7d35771e6865d19d1a15d19d1a15263ccfa587026e754b3ce364d4144214ffe7cbe4fa539d45010406b4b5dc8bc4b13b1c54c02ef114680a6964623cd1f47af3bc0415834694100429142dfc7313bdcd2d13b865bb83db07b0536189f9035c8474137e6700c2fe3abdb2f96a532 (i-1485)) else
  (entry 33 0xa0abd49642d6bd10a152323852ec7bc2e7d3338ff3e697a52234b0d40ce81a665473c276c44102a3799a8f65f50d3cb5c1c772406d42fc6380997d3e5570d6609a2e53e9514429d0adde9755132fc8e1232f646d924ff26823d290e2d1b82c711106343966193214433e758a17c5604418ca75a15e1f7af0ae7e9bb4a089af2dfd6424a2fe2d1f3191072947be031b965ef90aaef1bb1c797788d60783c365a3562970e30ce9dfe48574c07cf5c346df7cdc3a73308e19231d182510c8f36541edf1b2208e24fb880cff67f91d4833ed47741e2d8a4eec5c822f562c542acb98819b217545590eba76bdc26ca6e3fdab946f3055c3482dacacc5bc64fdb338da7d60cc197351cc448dd85e6e46c11965a967520b4f36201307964809d466501a498ac5209cc4ec004c6d35193b2479e34812362e1e48211d0c629ca3a1a14e0bca5a8861639960817578af7d7a684fb71a08ab29e672d57763b8c9c8ef6d8546b77d3aa0558ed1339d452aa522b45b521c0a0725be653e1429354b2a04f3f974a017332275c91eed390278f091122a114cb83d25a620701491c24c580955e53e94a388e68a2bca782522ac85f090781ba543fa8fa0a34a143b91899acbc84a37884447fc006a2080729502da9c4284b8434941f95e069f862158d00cd18507fb2c5523d59ac7c1f025f9b8f67381d67754b7c13bca7ea71db497d94e7919796733f53dc393f11881c0a91fb4dd7496046ded6d4236443c959a85d7150d2d5164068d7f72932c1b30a193799f0cc9ee5bfe60e9cd2e3018351c98400bf98a13a7a66511ed6002e84b8a1954255710a0c90a9458e27d612c7e5869162cdf020a706707655bd2858 (i-1633)))) else
  (if i<2079 then
  (if i<1930 then
  (entry 32 0x5c0db11547bedc404b1936424ab08c0742491e094645e16445f225a4470b9f704131f92f40e13938426304f43bcfad823b848e413d2ee61e36118b2c35c116f7377f88412ff8a1f52fab1ac5311ca898296d5625292beed729fe026b226a91e62229a5d121de6fd41adf3d181aa97c32187672b912aa1be7128356700d67948d09c20fc209addb117509c4f165df0a206501af646f3c36655fdffbfa5f0cfc656947350b59d134105909bc0b6329560453b4c06052ed8baf5cf875d64d894ede4cd7f822568217bb6141b9db5fbe15624fdc9f2152ab72585247b6514904811c4cb715814c5a0133503a4a344653d84746059e7d4a2a75713fac20453f538eff436bbfc2388088ba38285b993bd40b1e30cdd018308b303c3355524628976d0b285531ee299912af1fb494ed1f811fd01e3e46ee1614215415ed2ed010b5fa8b0b8fc8bd0b793343903ee9817a85ba497a1701d48a2aea707424c59a73a3956383cd45ee6d9743f46d1a9f147d6e90bd891be16287755519767cbd32760388b57489b5996f65bd186c7a85cb6c1564df67ded16765bdef63656255ea6c98f6d55ea905a35e48432e65e298ae571f6d4056b868585e7610304f11ccc14ec38729561a9fc4466d3bd94628f96a4cdf45d23d2cc48e3cdad700424791b833222fd532da8789361e9e56282f55bb27fdd67227b33e9a1c32e9341c075648162c1ffa0ee6a6140ecd1e6fca8e26e2b4b0d085b40d1a58c5d20c61ad6b3ea6accfb6bcc039db2ca5dfe351a5526711b936aa599df7a5359d63689bb193784a95b4766895300074a96aff338d82b85b8d34daca (i-1782)) else
  (entry 31 0x4b09332095eccf8f2872d1764195d1dc6ff04e689a6dcc51f704eee3e712f6c6eef57a8b09a13b10a7ea3e0fa44a2c474cfba88e7af9d0e58eece14bc2584122d63b7dc94ecb03b2fca2075abfdc01154ad7ef93902f7eb48d9dcef51b3d3a6fee7a51f8eef178de85e1a8c27ba94e31f703fea60e52b5981ca453beb87f48c77140ee32dbabe599a37d005b523d2416a38ae8cd1744b6da61239f3307796060f44068c2faea0d85b3fe0300135e96115fe10bae4242d616ab23ac15f99958261ee6ad71b5555f112bc2a1981ce4f0f9e589c5e9739387c76a267571604d80ecac940ef94114157b7a1c78c5243784be484b357010816c199f5c0cc439fa47067036563ce050dcc9b8a309b350587e66429ae60b78b80015e4ce092bbc71e055edeb449885b9711e519f020705c843cd5029c798e3c20eeab74614c1094626abcc1c453cf5607f3bf2b0fe577f61f28da9aa4ae4c94e22f9ba9b1a086740f3a89e6f0ded8cde1bdb197b94efb3670a8b66a662eecbb4c5fd9419798326bf47aa3fee0b9c635ab1e8bc8459d12eefc6611d3637c1e7676c824e316cf7e84b95ed5ed4fbd5394b0731aa7aae4c5528dc956e4ab4bde69c68f46e5ed290c6057dc6c48af71c4e65f524feea9410ff9506e247aa16f376491efc14913f98d11e9e4a71e5efccc3c51ada0731ec440bd9f46b9782850b296dfd5441ec854c82c61558b44d89611382ca22221952f06c8726d71678b9ace61ae5709f7a0e8ece083514b24c0ae758037329b1e9e6066ec95229e3958e8b61cb1b161132685139b5c168c4a (i-1930))) else
  (if i<2227 then
  (entry 33 0x2332a6c793a1c0f30b707ff1a5a4dafc72415e6a59346f71289965bac04181ae61236ad9f311a10459493afcdea4026641e1feb88c890c56806072134f5838b19fbd1dccf2178c57ecd586221e37e331647e3148c97fe0a37a30d052d6f6322031c6610ffca5eb8787d90082cec1ddc164ed18b084fd63202f2919f0176ce5607487171d40eeca0f201afa7d8d9dab4bc70024f8e3772878c194241974cd3ab038664760512e6bacb517e1dc0e4be6e1eda657ab4f22c0ceccb95f23d7e8bc33bd3450112ed727e3582d1577eb2048ef73e7e472dc74b26486d170f8c677c07bca13ce420bd9f71a1011148cf705e046bd292c82913c96b146dba9109e25b65c39bce1d81cb82dbf0b0823ed83d43efdc1e7405a8a91c23664b4813cba58b290ad4417bd388f0ed72c4768ada826be5c23d0e63e6b286d7ef9049a536fa1fb4b6a3cfcdd59588ac3935b3ade454a9d593067102e269806be66cb635c7bd239db339884c26c70c260f82d663569a30215636c74caa87bca45d047a1e24471ac61213e23d4999f2ef43a0a14531cf218b20e4ecaab8532849ae2971797e10536f7a85a355d742ced5fd70d0952da72ad447839476fc32095e1a18dcd75da86e4dddd9bee5e28f1a6f26816d33eb94e78b29bd6b23feb96d912868c0e622f0405df85f0a2ee3324a1b2bc4408ad9a1084569c8b0a32ae41d553b9245509d6eb39c5cde43932309e59d517a9b9d8a58990bb3c59cce99e19f3cb919afce0a63ecc4a831e39cf21ad15a86895a72dde4ab5bc751f0b218b8ac2f71a455e556264d2322ce260d10e4128d66b289c20257e4e10f5d1269455b912adf073093424c6c4790b773 (i-2079)) else
  (entry 31 0x412713e17f90675cf625ced5fcd4455bf9a687e7d83db28f877e435e57dc813a6b0e0d780d5c86f0243ba9d9cf4773af25ab972ce9a96dc3b9921c1f6c8e382fd3816ee2bfc0dde58241aeefdb833750199686dda5ad0d5e6299bb7c2bb3b22c176402b086be3e36517faadf42ff1b0655e6ff170be658fe16ee895f2b693c0f56cbdd00ad76e8a955dedda2b13ff1252aee66c9b84a1bd3479fb9a68387144bdb7edc98309f1922d051521f0963642b2ca9285403441063467ea07124d83da6fa90722d985cdde27879bb3394e367fa7f26842034cc54d2251699e20d2b5bb3e25699aff8aa1d40f12c4beb2233e376a3ff615a878b42438f1587c31d9241b228db22dc4c3137588887dea0fce68fc1f9107e43dea422c2a0f49e8d7f8421145ead0239a24e0418e4e17826df1830153b70deb69c3e3d17a17679496004e41c07ddc6098ac388999b468c58ca0d07bf5fda0917402f71a59d5e3cff9abc93958950d5da0a9de364f5343e00e91c0cac1214ddb723789d6d3c9ed38c785759d4e3f03d697ad449e2efec30c520c9c8483e5fa9105ac6f5165604b82288685c44779b04cd03a4184ba61dd078de1f63ba4400bcff05dd79179877084521625445883c92c29b978de83c104a6b2aa068087fc1e4ae2b77a2f700ede5e721e6459a4361ef4956bada944dc83aadd807428c2fcb222f61aa2b02a657f7c54a7af6ea9b61452452df4da89701cd90d1850e1b0b855e35b1acfe614d49749694a8a92af31991aa9c2a6276e26244e3df65daa780eb9a3e1f6d31efc9bea563c5c47043516 (i-2227))))))
def shore5(i:ℕ):ℕ:=
 (if i<1188 then
  (if i<594 then
  (if i<297 then
  (if i<148 then
  (entry 38 0x85e9007741d94c00a6f88a41c90aa231a4d77179d282993226c6d10cf89b1b4433dfc9ef420589c66957962719a55e589b14f79325a611857c972eef69b226c53de4c970a5ee54e5f1f9474789b14f79325dec0e4d9981412dd0e26c53de4c97d7d90dfa62b964a4389d40941f2611509a2398f7d5554a27539fcbe98ae59290e65af1e29e89d4e7f2fa64876471f99e35dc23a27539fcbe9995da72de69a0249fa89d4e7f2fa68696a8269acae7433a27539fcbe9a7ccbd4566d37e0d2989d4e7f2fa6b62f387c9bc1dd00e627539fcbe9b4cb97bde7041273d589d4e7f2fa6ed8909cb9c9ba15f2a27539fcbe9c2c18c4b273d1ff2df89d4e7f2fa7240d3cd59d6ca795b227539fcbe9d095d738277596b92189d4e7f2f9d29a2d4bf9e32daac1a27539fcbe7f9020acf5e1c69875389d4e7f2fa059d5ac3b83d4c70c0627de632d47d970ff679fc21b40db7a7c33162a086573ff8858112a881fc5d379be875dc9568e23b156b568107e036ce275aa507a8aad167726072f77c3a8acf4b37ca2e85c243f8295eaa6022f661d0318c9b568d520d6bac5aa8ce23ced12365e7107b842e3db8aa377bb72b28ea87f9636144add10b8eef7cd09e3f1d8ed168600d1a57e4046e70c790f0063e2e1c44a4950915cfd58d24895a45168816b5605a4a4da8165934ca0eb8a24aceca3d93dfbdd63a526a70f5489b19e13b654a30380f95eaab675626c20c0549692bd95ca5d685cd0c89b03c1bbe5fc9a47fe98d5321d92274bd6739996efbf9a66957be58689d2f59ce66bfebe6369bdd61d98227539fcbe9cc7bf11567639817648aca3cc3da79c1ec4719f461da366328f40f2fa0462f2de28482181378eb9ee2f2e893bc2c57a31b66465e44284fec5a48ee6c1e294e404f3093b775c52a9ac120c91a7917f800a5b1ccdf19a92251576ea77cc116d9a5580a432af27a624bac7fd41c0a7a4be3685ae8c6ebb4ebcfffa93a (i-0)) else
  (entry 38 0x223986d0e289c350efd2270d43bf489b083015228d7b6d858a7105987e270bf9a998c7c792e1a32ac40be189c94e6b1a3c9b245da8f6b8ccf3a35c06d06192314540a649e1854405fb6954795b24e9ef136caf2cc06d7f9c7ae156cca6b5975b3898d7675fff8ee185b3f79bc6c6d19869481805c4c7506d3517ee41b55bbaf83603c81922db5ca766566d72651429817fc679f6d8e058cd5b6a6cff936085696581b715faad46de13af63182a5c4e936dfd301c65b863e945260da5b6cc5b8d7178df6e516540f183cee5ce26e6d3d59edba32f88b36124a32d71baa306b9f6ed3220cb585015d8026eef66a3e9bc2d98a0a6171a65e0dbc9dcf5326f439e1c2d868c9df616f7c1d8dbdbe60e3cbf61d3de18bdbed59e48e6fd165f405880b0a8f870064bf1b1c08a7e05c622985e339c0fcee674705aa74c8d897059ff1709378657dc2bef16c062a695aff5c3a2a585a710050dc258b567b43471220ab885c56cc335a6306d3065dc655f2f537195421a098d4795c3071eb674245c7bcb20e4639d6a171dc917238607261c082dd8f6f7c4ef729b59d3cdcae12c7466419206365cbfb77d25731dc82b259193b3dcc7374df5201ce39669f164ce2fc961cf953813a7402991f819479c4473744f0853f1d1ce8495b6575f0fb11d32fd02d974e9a635a997653407f754317a921d591f7bfd663fe8bda5d76e0d5a475f85130c19b052484e768061f12dda78f264a673b695765dc5be11d777313d51359ef989b0577c71f4239df9589b9d6845e7ac51e1f4ecdfa789ca63125a38f00700793544fd0de5632e954698cf64f4de89454b667a442ed531a938c2a107b0da1ce15ecb27928c6b1afa2101f0514b8d97c387d915db049ba2537d3cf043c5f5513c5ff6d21637e6dfa1129bf57e8f6f1a0db94c1061b7fec228c920031956276fc072f62e065aaa50881b75fe91dc5ebd7d1f838a45a2460eaddd90f73874206aa171a9017f (i-148))) else
  (if i<445 then
  (entry 38 0x91e7cf74fa36ddf6d8b932a6d88264e2dda1b28ff7047fa2536d8a257952628fc524a65249a396c68115525c3dba6019596ed117263b4b195e9913af224265a6c69999b251e3cc26d5891a9e9e5e3dba4276b2718649dcfa81a5da4efdb4577077f077a9c2bef16c06956834fa5c2bef16c070e8a96169a62f7fd2470e8a96169c4874053a69aa304fa5c4874053a715b30cd69a77b3b247715b30cd69c655f2f5369f9689251c6550868271cea1b08da88d5a5d871cea1b08dc821da0546a59db63c1c8a40b8a37261c082ddaa3ee7ab27261cf50b1ca6d674f36ac1f35ba9ca6d674f372d54b0b8dabe0180c472e2c42c2dcc7720ac96b2e4f9759cceba39cb7374df5201ad8e0e46373785cf91dceaf49e436b99cb4521cf24010d17402991f81af4127f95741fb72099d118a12ce6c07001119d18df22767490f9322db16700a1f74ae6f290dd3a698d6a6c9090f1d9d41caaff77543542b55b3974350c754317a921d608847e56d1cbd6769d6c243ba475da909211b5be2225b89b7279cca26dc9e7326db122618a26dc9e73289b7279cc9b810ac7ba89b7279cca26dc9e7326e57f9908226c6d10cf89b7279cc9baaa6bec67ee36ade75f9269cdac6efa90d295fad31f32c7ed09ccce1bd3b5f6cd7f5009d621fdbff321c6fc072f62dffc2f1a058011532dfdc0c03435e80938cb64e035195ac67d7363312e051b9cce48186ac46a5e59803af1820adeadda0932d66ca7a1e8bbaf20b44b1ef2830fa79bf9eb632d08283a8307c8a0fcadbe437b964a73ee1266e13eb84bc050cd1f18508b648589e77fc616e8f5a007d38a9570a1a12adc2b86b1b368cdf904c33ac87942153421ed7f43467f560424ee229d6befb88ec384d62019a868a889bc2c2f2e26c11244c81cbddf0ea26dc9e73289b161e8020ca8c07db89bba1df0a26ee877c284cf7191ee26f8e073789ba86bcb61aae31d6689c83263862720c98e1 (i-297)) else
  (entry 38 0x24a4fcc585998e6327d6680a00d54946aed329a6c7b178579b7a13e1ca59ed4643b9cc2e235e274a023a1498e2e117567a75cdbd39effab2f3a6ed568b9ea097cf415e838a1ff869f098c6dbe8a8cb261da2ff16dfee8b764bf0aa4f3662dc694eaa8287a7aaa7c7529db1b5651a7bb895881c755fc4a475fa72fe31d94f8c017720f0d75c9d938a7667769a487261c8afaa146769a487261dbb2468ae7264e4d90ddb5a157af77290df6cdca7b26cea772dbf8ea1de026c95d72bb793819ddd68f4a377c08774a1cbd5e9ed977bcb0dce5e01618ee2732fd47071e08f63e11785ae6992dcdabfe1e4785347c0b9e25eda0a87387f7f481e2eba0b4178f7d859c9cf094197078f3525d45e4c4ec14573fd200ca1e4c5e61c8798766f925d0ea33b237991085161e77a73fc77475207975e72aeab8e7a1c1e8e09d2f5c7e367a29dceca9e9e3d5f8774f5d43d89e9e4153bf7ac0951971d5398b8677ad2aa70f1ec42967547573adc419ec42967547b6e341d95d72f18cd47b6e341d95eead7974e7624ddf551ef2b478557c0908baedd9828a9e77c0df9a10df19d46a4576bb933369f19d46a457ca7292c09dbdd59d787cc6abb431f425c5c307747582d31f4157e0567d6778a7b9de864cbbd7d6465cc71f69a72c4877fc573c81f69b75e857e05c24d49e161466c17e05c24d49f99623d9478afa11cc5f996651297ea6734a5de4a3e48bf7ec55e04cdfc531f11f79a3465ebdfc185a97d7f6113a54de7ff0a58e7f620b6a95fec1115df7a9acc2e79fec1115df801110e6d9ebef4dd97a27d12d47689f44b51d7b7723c8ee5bdc13b269497339d6df0521251689cb76ca662720c98e17c91bac34a28879259f8a67a1bf59f4e2a55c28b38442e1e2dc25079e89d40941f2315a3f72e8c999c526627539fcbe8d8d8a24be36e5f933989d4e7f2fa3b12d04138f0d09eff6283b368e59019f11b62418563efb8bb38d502a467a8dc76 (i-445)))) else
  (if i<891 then
  (if i<742 then
  (entry 38 0x9caedc91ee4cbe4b09d9dab3bc5ba78f0626bc9503c0073a7d5db958ba002049ace5c4d88e1ca13232693a86b3995f4993043fc568c6c49e34a396414cba6ed6a8e98a51e93b90296d736e909e91b388d29c411f7eca7ba31872e87dc8f3e3a9770855caa7dd4ff7aa5bcffc0f6afd5f2741ac7fd41c0aaa70796f3aea9c93092bcb695a577b964a73ee00b32411f808f1eb799eed6037c3808e1412ca03e26aa307bd5073476033f506558135930861f08b7e89681316f7a9606dd7fa477c61422d92061fdf79081ea0c2b75f1f2f8ebc81ea0c2b760932d66ca7cbadd955a08af8e11082ac1b3069f3d534487828f570c1a0bb83f6857d3468b8960bb7fbbcb83516b2dd5f5cdcd82b83505d0d420f5b9e5a27db2bdb1fe0e49c2c9283f60b5c49f74b1086c83fc771d6a11f31b2fd7e13437f3e1168f5cef84bf5e7465f94af3a7e849de80fc214a1f04b37eb26b5bd214092a09f8568475601fb9d6f289856a8a04fe177b23f947f35de42d216b6a36688622896041fdd7a06a78614ffedca1a12adc2b7fc964087e198c48cfb86dbf05822001675fa186c878f11a1cb6ebab180462f89d61c8d478238793db7cba029dd24ed8771b9ac7e1f7b5b9a68107e036ce1f60bf59a883f534ca20523cb4a7881d0fac3622103a02981ab3c9afa22103a02988ec384d6207b6b7e0088c9c0f93224c56cff5824fd38d96243b04272899bcde36e0adc8cbad8976c4390e26fa093e08318d1405e26f0b0bca89be824f820e2e2238f89be824f8226fa093e083ebbaf4d226842a4b189a584220211a73353389bd67258e269657a5d84cb201ea626f59c96389c3c93436154450c1089a595e976269657a5d85df253586a3e91d04da8fa474136199a500a192d1d8fcf64d04bd2dc8711292542507c773bd946c24523252e42a4599546601b8a57032db348f664ce43e5a9584b8f9724dc2c9e43955e0309814583502620867fbf (i-594)) else
  (entry 38 0x23be4d40789eaa1e5d027e26714be908bd5a70a814d21c3aa1371d275e493de875ea227087b228bceac5179426d91b768fa33d3e3a4b841377658beeff3aa5df1152da9af1fd84d9849a19dfe9f8c12640a8ba92e45a6b26ea65daa21b8304eabcee33059da4313592b1ff50702ad50703f0e83b5f8bb6af0798e46ebec168d22a4c4bf9f2ec79e0fcccb2695bac36a54f6aefcb4dadcf942d642fabb2867fbdaa4a2741cfc4689c3b816161b0f39aeb89c6e1b2422741cfc4686e5cdb17e26cfdeda189d073f11a1c44a495089b3f7b6862741cfc468759c625be2741cfc4689bd0562fa1e74b394189bd0562fa26f4158be87d21ef3de26f4158be89ccfa420a205ad581689bd0562fa26f4158be885dc445f62715cb5fd89c572d7f621fc43b4689bd0562fa2715cb5fd88c3b712962715cb5fd89c572d7f6242289e7489c572d7f628b5e4688894dd394522771b68fd8a8a418bc2264d2b0f08a5048d8ce2b70e072089b19e13b62ab459dc98b38442e1e26c6784ed8b00269fd22e85c243f89b19e13b62d6ca5bff8be7daaf1e26c6784ed8bab748c3e30dc3582889b19e13b6302c615988cb1d3fc4226c20c0548c754e7a6233fe3161989b083015232f43cc9a8d46499b1e26c20c0548d0bcb29de36c6400fc89b083015235a79db248df59c7eae26c20c0548db17dc44a38f34df3c89b083015237e3b9b808ea7a42c7e26c0f06ef8e4160182e3bbdf342789b03c1bbe3a126f5a48f0b43253226c0f06ef8eccacdcfa3d6bf746989b03c1bbe3c4d349f88fa39fa1ca26c0f06ef8f6b4f4a823fb5f197b89d2f59ce63e8cbe16190346e3612274bd67398febaa299e416501d8d89d2f59ce656fe4e4eb95bf9393ae274bd673995453d712a57325504789d2f59ce65a1fd76a4970928ce1a35c06d06197c76492ea6163b7bf18eb0fb64aa64ff39c2499d1954ee23feb529029ab6a6f7126d0a42e719178b9b996704774ca8 (i-742))) else
  (if i<1039 then
  (entry 38 0x7d5c77cad1bb8a174677e2f91418df93dd6c4d6fa3825989fc304dfb77f4c4a3091c1f397c06802cb872de0119c269d717e99cf5605867a6d6817fecd271ca68779c38292db159a0b148408873d248340a105d81ff3843b0ae391d584e97d385e344c55a17e52dd457725c9d53a1f3a88d6587f0e3e579e5722c50189b6b8a26226e6f70177c436e4fb626e6f701789b9bdc05dffe6bf7ba89be381cde26f8e07378588178c8e2eebf3da98bd8f110da272539ac696be6f19525d53bfac589c94e6b1a5c24f11a297c76492ea272539ac6977b039366607b7ceda89c94e6b1a5fb679a0f9889b852d627b015050983a735b4a63df555528a31a79b2e62ac12c66996a396e922950a1025991e5ab91e678424a838a99ec8a7e6657c40019a3d8db7fe2b80b519699f3a0ab9a6ac6d796d8b0317849a6940720739b116733562d25134429ab1b5e5b66df05c3088b904a5c066c459ccd59bfc579d2e2f5af7de59b9ab02e2a71425887b8bfda3d5d27007346209cc91eac7e3111378739c4cdb776e74d24b0768c8aae7ce6730aa4ada9d83522e06330cec2679d119551b2774ac8dd08d2dcd3d02764c0838c9e48eb425e35c06d0619ddf4992d27a97b0b678db77db62e793ac95619f1025481a37f812a0e9e9e62eb627d81ce0c28e45adbfc67c577c3239fc20795963a34316729f6606ec8e8049c11438ed4fc9c927ec6e254fa07b38306e3c74d6e2583714da515e936e328b8f8a5f741606b23f82485c45f10be3f4aeccfd8b5b296ffe1727b7d797d53cde04a323f33e488f213fdd7a1b35f410992b84fa85a4e48b86d889b03c1bbe4f71de0fe949bcfde9626c9f6ff29508900c7e57205392189d4e7f2fa592474ebd9721e342b227539fcbe9791366dba618cb70f289d4e7f2fa635331342998e09c8ba2bb3afb3e9a4bf308266bcc5c6d18c2ca92f9a6ebb2081a9c866d84fa360320e879d2a93903277befbd5e (i-891)) else
  (entry 38 0x1cfbe1c39e8cd0087f823121588637447427d32115bbc6e28492b48395d289f7e228508610e4e1508760bb751847f9ee16f3e75d185e79f9ac5d66731025866e13c3aa1a9a6bfc5812861502e1cbb438b58771edefea02a7864ae87fa8574ce20fd4d328815d9a20e6238189b9a890ec109ca088f3b27989bc2c2f2e26f0b0bcb830b98098226c11244d89c0a69ae60fdb57f9689bba1df0a26ee877c284f8feaf9a26ee877c289bba1df0a18034695f89ba86bcb626f8e07378737a14b5226f8e073789be381cde22861d61989cd9155922711b095d89b19e13b6270d43bf489cd91559226c20c0548a2b9cc07e29c41661f89c84589aa2fcf636818c125942de26eee15508dda6082f6380f0930289d2e3da9a3f9126cf6902ce4beba30aa95e1b926700a1e24a350dfe3901b97f72a551a66966956fe3ba1254595890398bb39eb266386c101465c929ca6dc91375a067261cf50b197f291ac9727e77248dca620c182661756dcd5cb1650e6f72e2d3040d992b0eea572ffc7489dcc775c3d66681e4a7d1cceab5b5c7374df52019ad82e449738e59a7c5ceae5a1dd66e9285925cf24010d173e54e04e99c69f1845741ff31011d0f4433c567513d11c9d1df0e6f374953ad4619e4a26a8774ae7e424dd330c23c267c36be891d41caaff77525b17ce99ffafecf97560aaefc9d5f934a34684cf0f9b1d6f651faf75cd6b449da205de2d0761bcd633dd8c4fe98368d111cf65d9f17dec7769a487261a4857239676d6855ebddbd1f496c6971388a81dd3de68c67769bb9245a7102f4b877c493d231df8b1b8136a23569761e0f21889a785ad70fa5aa3ee7ab278b66471e1e3534edd86af8060311e4c4ec145796e662aa1ad8eec2b379ceb20c4de7b1cfa446bd081e845e99e0fee87a866ee4d5b16700a1f7b0d91eae1ecb27928c6ce5d0d431ef1ea65a37be6b470d9b5f185ac97c7edc0979f279520046e1ffe31d9f4f3806d7 (i-1039))))) else
  (if i<1782 then
  (if i<1485 then
  (if i<1336 then
  (entry 38 0x7d25db6291e68d197af7d41618e35f6039098379e0c9d9a1f613e83177de2e30619e87a2eebc7de323eda5f851589cf7a7bf3ea1df889936207e7110da65eaf70bbaf7e751dbf3dfb42733387b1709380dfb40b53ba7f10254c09ed6131bd17f10f79601fdc310e167ba49716a5fdc0f9ec97fb044577deffe335437fd0783c6e0044439b67c61422d9200454cb7f806fc3b295f2eb76556807359e84e02be4993b7d1922a0e202e0846748110cace59f5dfdb2c78119b3167e05681d7157df28947a605681d71581bbd7f685f94af3a7e81b9a69ace08784c1ea7ec78aa62e0831f9bfd825ffbfd31fd1dc485a82701d867a0ac6804237fc9507d3a0ac680423831388531201b6aed4483108250dac7e35ee3680ee6fecba91ecc1e3ea298e6c4e2067c69eb2927161047e44a19e870823f8fbb5e467a8dc7691e476c1720b8db2f6092d6e5b61e4c70790728f8a71f2fa507c2af61945b473fda43955e030956bf12d0a56a8d4a99924f7a1d7a5b6ffd23f9711f0df8650c6ef2b89852a7860e6277af985962fbbfcea67e8bc96a9a3a7d75e26259a527c9beccf593a702fc6b449b5c0a73b6775109e9d9e22af21aa7a4c34fdaa0178fccda80fdca45aa29b9e656e89f3a4055a2ce588c6a9e3435086a54e3b52ba95ca207006f6f3b03c1d83d2f243764b69cb65bea0d98a3765bd473e1da6921c986fdca69dfdda6921c9876d647cfd5c063ba7a776f47d25b1dcc6467c370607bd899dcc6467c3776d8f888dc2650537c7787dfb6cddf11571f070d24048b1df0e74a1478010930b1c42de48d7781e636e95e16b9a64b7162055ef5e1e4dd3867897a6e961c65ed553578b66471e1e3cd4975171ed253955e44b6efd9794fd88869c90d80307796e662aa1e6af3cf6f727d2551d9e72b2997d79f047d9a1cb50ecb797a29dcecaa334021fe0732c120292334021fe08cd0087f81ce5ba31738cd0087f82334021fe0 (i-1188)) else
  (entry 38 0x299d435e57acd6a2be56b4cd96fb4a999be9e72bc5028b02af84a41192b3f742bb8b16ce5c71ac79e6b6b8b13d8aef4ecffe68872b48074c9ced87728508b6d2232a52dd830702881cbddf0ea1623b854185eed95d3a083a0590e85cf51a552188a25810824fd38d96183dd191986985531120a57aa980866637687a1b21e3c4682d6f9e29e1b3325401872ee24daa0bd2c3be3870c8b02c21de14c2858357a30a9e1dc7fdc0987f2fef30e0e67b469c87b5fd0d1a207d353dd83eff42d8a20791bf0b88854f8a0e10e4f12378862f1c212232755f2e847be59e7a234543246893178acd2133d81a1289157ff9b225f975e3e852f68584e256f0766189a10a92c615cbce62289a10a92c626961088085bd673b5a26842a4b189a5842202188ac6dd289a11c591226961088086887367fe26847164489a595e9761b34de43a89c3c93436270f24d0d8737a14b52270f24d0d89a595e9761e373671c89c3c9343627139ac768816b5605a269657a5d89c728a28e21fc8a37d89c3c9343627139ac7688e61b438a271ca28a389c4e6b1da25c28459089c4e6b1da27139ac7689b19e13b627139ac7689c4e6b1da26c6784ed89c4e6b1da27139ac7689b19e13b6f7006bf73bdc01afdce26c20c054a77c88566e93b6f1e3c89b083015272f8721ab9d0ca17e4a26c20c0549e25eacd02799ad96ec9ac9ba99767df3b5fe89fef45beea71f6e098ba109acadbe856f1d39f9e6adbffe68b2f10c03a30a0c863a82710636aa4777e597a932946ec3a31124e9de99068d5ffa6b930894a979a694a3a84fcb817aa291c4fdba953dabbf2a9cc41bf9aac8db14aab538a6008acd6fbce3eb544060bdb26103687ebe60a824fafdf3d65ade06b598b57b77ebefb5eef97a4697858801f25ef038aa627c1dada855e25480cfd7bfe255d2df18ff482678ce2dec49f170368237ca4036571e429b48587c9aecfb35f38b190be796600ebc5f38b190be (i-1336))) else
  (if i<1633 then
  (entry 38 0x9e562377f24c8fa29f69f10775ebe7ef001fec94719287ee81da85221a137c3261a56fb0d755a2029587fe8a87569b6973982dc468db43bee8a43c5b0e7262f1d125aa521172cc6972198e189a727f4b629b135633ca791703b8e714a7b957a88d13d91aa58aed91a9e203d1d2eaa089c46fab27fc5f16812ea51d6aca1ddbbeab544060bda2bf40e46abaf240b3daf587cd13695da2d70ab114004022c6dbc4cefa88167c3cecdcbf7b12b42cdceee2b01d18a34b61b620e32db6039f5cb0000fb2a6e348e8314b99b79d5d6d3ca124eabc2c2d2acaf2cf14b3089b0830152291330d938ad33ba53226c20c0548aad1677262ca16e0f589b03c1bbe2bcd8325a8b91f114de26c0f06ef8b38442e1e2f661d03189b03c1bbe2e857a4ce8c244113ae26c0f06ef8bfc824eb63235ed35289b03c1bbe31699f0828ce85ff35a26c0f06ef8cb0e21b0634bdb298889b03c1bbe342f2ca778d85e8ad7a274bd67398d3e9ed9da378c4cded89d2f59ce63640a226c8e2af85ad6274bd67398dfa14883a39ca4c4e289d2f59ce639058060b8eb9076bae274bd67398e89184e323c64f6e6289d2f59ce63b2e1dc7b8f5b479c72274b8f6a68f1384563a3e8e7e87289d2e3da9a3d6d6d04d8febaa299e274b8f6a68fa39fa1ca40d825aca89d2e3da9a3f209e0a8907e702ade274b8f6a69034dec246428b4601f89d2e3da9a416319f0090ec16330227d67455590a7848de244d43c3098a3b8ba8c6432e21b279159a715ca2a94fa8d8911552af9a4648f38958b0de2994644e71b21d91dee8eee22e6a3c3e4af7afd8f8abdebf63e28c075ffc8e9c4bde77ca0e7c0248e32533b361a084793a66842be69db9a556cbe8e87faab2f2a2a581ae766f71e6446a396414cba904802a199d808b57da94e8502a5a5bd3d05b27d64cd13da6e86a3a6a9d9c57ebea1933ff1d2a353e2ff7a95b8d678a8f754347daaa7a9bf2aac9ff17c5 (i-1485)) else
  (entry 38 0x226c0f06ef8b8a4260322eb5f74a289d2f59ce63381bead48d0500eb0e27539fcbe8e472103b63a05fd06b89d4e7f2fa3f9126cf69008a0a6062db4accd6919fce94f647938affa8db77db62e4e9a7ad6e93d0ba9e16414ecec5295e1ba3aba58b6757629371cf695a61ffd89db98c45af73e5e10392489ba0638dee6f3b1a9579ce21b5b2a7caa5a9919f7a4dca25c5ebd7d1f7f310c0919fcc3ee8b3720a012de1ff41e0f1b7ff0bc6815cadd0bbb2808e1412ca02be4993b736a0e388605dc8338a8187f7de41d0a75ce26824cb59b2a09b6611f774eaaef58e0d41743508371806451d762dd59c845a3d73be11f2d6bf876e0f604821631126ab85ada8d9a1e03215f2186ea79634a1c5e8be35795c1f81e622103a02988a7a15e85ebfb36d4789b044913226c11244c7ccaeb634626e6f701789b9bdc05dfceaee10189be381cde26f8e073782219cab7a2742d87c289d83e287e188a8195a8bf0996f063070ca81f89b083015242985725290ef1139563d05225d69b2f6dec4270150632a8f8a71f2fa6e8ca108f9c53e3e5623eba10d2e9bf199e4267322efb478ffbb20c5e719e9ae3b9d1796deb6410d56d5a9cc8bbed1e759c4aa3690780120e274e6603169ddf353a7643034be189d8e605d9278cdfd0d5910a13fb16777be1b9d9e8336c4be4509ef8269e48eb425e7becb7ede91b06952aa7a611df379f49aff6164757c0a7a9efb2dfb7a7e9400031922bdab6567d26bfd85a00ebbb33e49d07f65a9f99c8773e81c607a4c92bddb4ce67fa8c740fa099d793524c9e219dca02a48fa1a83983bb099371c2e0e2828e4121aa15c284a3e4ef5e9688a0eabffd36862e5304e94212dd212844cf83f0a1dccb762e52411f432a15fae259a88ba9f1e794dae9151a86c9c3608a2572264025497566b68af2432a422f78694d1959700528a4dc1596ed8a8bec7696578d1a84c9c63e6ca86749495c839068da597e76ac3210e (i-1633)))) else
  (if i<2079 then
  (if i<1930 then
  (entry 38 0xc9a27e3032459c3788baa7b56aa92ab3dbeb5991faa6c68eaff481d46ac7fd41c0aa2059f0f3ada7a63bd2b8b6f06cfaa959a962abdb07f435affd90812eb29d1d2b0b14067d872c6dbc4cefaf24013436cd2e7f81eb3b9b99d72c7084c767b5660dac76d7b0e525eb4ff6a65a2dee655581b818c41f52e2a3e44f6ba560f17feeacc9cc6ebcd8422b76f38cbc144bd46e6fc67087ddebe6bfe51ec4f701873f09e89b27dbfca27139ac7689c49fbfaa26c9f6ff289c49fbfaa27127efea89b27dbfca270e992c389c49fbfaa26c9f6ff289c49fbfaa26cfdeda189d4e7f2fa27127efea89c49fbfaa27539fcbeb719cc8406d420cc88089d4e7f2fa98e93e71da6850cf9aa27539fcbea7b6ddb9aaa02bdc331a69eeaf5f6a47cfaa9aa98fda221ea2aef0f93aaf422efc6ad0490615aaeb7659a2b2f28b016acf8e9e636b552c4a4cae8f486e7abbf088411b05a33dbfec2edcf3d6b1091da2eacf90dfa0cb301058a6ecd842835fb81c6c2a46d64ea4a45b5ec39497af601e4238b85c9078fae29b7fe6784b2fc906216a1533d986119e069214e31d8298612d63f9e198c0365a85bae3ff6a19e275c1d86c878f11a1a21cd9ffae8f7d9c92b3a97db1f871129254273fd557f29bbf8aa2ea1f487bcf799d3d629126836e542b887edc406a6c2f732f89b512e519a65a6777859c6fe90a9e72a6324729b17c03cd277b2115909e1458d10273d0139509f830b3da67f48335be9ee199c82684cdfed0ca18f5d3f2e85abaac58a32b8578528d5346ee1a42fad7c0e951931ec6a56fdef72a9eceb2301a79122f1c69f8df6f1cabdc336aeaa921856acaa73106fe6c44462bb1ad4a5f6ab2b59cd3f588825dddc9a26f8e073789ba86bcb6230edc4a589be381cde26f8e073789935c867e2711b095d89cd91559226c6784ed89c350efd2270d43bf489b0830152270d43bf489cd91559226c20c0548a35edb61629c870f02 (i-1782)) else
  (entry 38 0x29c411f7eca71047dfb2a4a88783897d2db133676022d5f6a5a01484d2a29b50942a8b160035aaae744c9a9941c8b7ca7b86153a4a733e13c7aa89619c31aa504dc3deb1523616c9aa2d53986812ea51d6a8d48b04d2af4cef884abfe6d94d2b8026ea0d9c2af386aa87dc8f3e3aa80002106b69e98ef4ada7a63bd2bf1239c7c9df884395a8ed1adfecac43190d0ebdf145923afa85f9c66c6e174ba39fd1fd7202961c28125ae49a8245ec5ca9456eb18e4b2926ce9563071a1e47a72169ecd59c16b0782acbd6ce327b5acb3a558c1c6d6fada7a0a42fad7c0ea71685661b2b2337a0ed757f734fb6038633e6dfa151b81a6a48de35eb1471298bb51fe08ee6e0a7baa0ab84007b6dae9969bda4a97e6e28aebc8e9d49fb7ee305a16eb2933040baca4cc102f352398adacb6282e9ac8cfe377cbad03fd2eaf5f3398afbda7ed684afe5426fb0b05a33dbfed6f327d0cbe3a7a87cb01ed02f0dc0874b474b0a8223ccfb4a49395aee7bd53f65c21b226a670e2e60868c3a8e171531720e14abb9c0f9231afba70b9c5c6ad4cb74b1c8382cbdc7561d961325287f7ed9ac9ba99768c6c49e34a3c4adc9566c5f00f34a66faf7eda99bebdfb69b8d48a4269f91d48d5a893069fb68791e9c85a98050a9aaa846fdea8a1e47a7216abe92c5f9aba6bd5b128e2d1b13cacb0c8f556b565422efa52963148ab9829a73caf1420a5869c2725a36b0611eb9b6c39a1710fa919ad9b5ec8905979ab2f045ecd2adcd097dbb454bce5b6d42c6dc5bae1782d302d9d9f5560b72e54a58ec3923d2bab8e2b7a376e6349fcf9b3eff700faedbcc5f43bc24f2c5fede6a3a493be3779f67afb22508b9bc0cf07de3050239dcec1e84bf77f04431be78c46a326ee7140dcadb98ed4fc9c924935e97e692b84fa85a3d9a5ac639270070c7e4bcb3762c8fd2bb33f64ae13ea169317d49cce40ff38cfd92b9c075664cf3b867a90d49eb10b26d7f5f1a (i-1930))) else
  (if i<2227 then
  (entry 38 0x89d6a941ea319d68d9ec283be1e9f0335871ec8d29495692c1847ae6db08db51f8637692ccc7b1f5028abec94914d39b3290f1212ce95bf552b3ff9a21cad5704cf91b590beaecad700597c8b81040836ade2f404a6b7bf880846ec05d99bbb9a27fd302e7fffb09bbec9a75f56f09859b2cbc5bf5426f0cfe0b1b8bec598f74efc3ecaa1bc8a42a3ad706b338dbec219310e4626c20c054b614f30ee6d254ad9d489b08301529501d67e8a45ad4b02226c0f06efa25f3a7e6a8a9606b9d89b03c1bbe8ebe68438a3fca4338e8ed202587a551a8a38a966619afda5ab6318729bb9e1e56a73c712ce69f760af1da8ca71f916a41b787d1aa45835fdeab306c501aafa1854fab4f44144cad193fb25ab51361648b0ded484bebe4886601afbe40826ed4b49b7b9b238b75946c9eb7ae2fba7b53e662d64470b1bb5c369322227539fcbe8ed3df8afe3be039c9c8a832f915a3f9126cf6902ce4beba2f0c9d8cb912cfdae56455a835e78d2d8491064a80e81d392bb1b19863ac4373f4941f1dcef651114a253908c20063e5705d581b95e1cd8f1e49d1acd9c97980f008a5f5a903c094c78522ca6715229d999e6f89c3e5e1a1fb939c141089fa70ed964429ae6ecb8127b2f4ce8d9f1bff7aee7c9277372a20a230e1a89176760aa4a5c358a697eed0018a625a90e25e598fe28a8688f9ab461aab63cee7a3e6226721e4f6df2e87b60e8a7dece4d4c2688a75afbee232703e4c7c41e9008e26c11244d89b0449135f6022b88b89b9bdc05e26ee877c27ee79d341a26ee877c289bba1df0a021c0baa889be381cde26f8e0737828191d99226f8e073789be381cde13c29cf0b8a38cdab4228d8d4a81881617aff2342437f408d2c937a2e270bf9a9990ca8a4bbe43bb1a9d989c1d1744e578dfd80195f16cb68e553b0322f9ac9ba99768bb56f334a58ac91eee96d5e26d6a7b293d3ca59ed4643b9c1efa995690beb5f03 (i-2079)) else
  (entry 38 0x2948988ff8aa4695a1fec76a0dd43b2d401637ecc03ba12ab4e26f94aa9ad764d38abfb37b3d2cf1186414b4ad866756d38f93a17b6d23aa8dea2a98a0dcade79cb05ad6db9ea04b6a444ba5ada9112e96b8b4a9866eaaab4b7caaff4e37ccedf2421ee8b8a3e91142e348e8314baca4cc102b34b0ebcbb20732ea26e7bc95059badb5744b6ec0b21d46bce9b1e282bd3e51a3ab4774a6542f1ad036d2bd1d55e496f4c667839bf4f70be06c81ccba89b729e8a8eefc03241ffbfaf7549aefebd72ed5c1cca1cd22d3fda9968ba15a981270733c13a1c25761f2ff097a946cbc46d016cb6e1f3d8ac6bd6ac9908313efe085bc52a3c65f714aa8732ac7543cd1caf14c6f049c174484817227721248c84d622607213588981ca4bd7c0b7040a958b9c5c007c5ab3334e9e31cb942d327b2f3eee094cd8e7a0e5b1926f4eb2cafabb7fff46391ada8cf5728815b3d5ca2056d15d3c471683c5b2385b719cc8406d0b4e6ccab81ccaf25ed58c8fadfb5edb0bc4ac2e0cc0beb72e6c2576dee655581b2e2f8a6d6e408df4e8b9bbbe6adad3fda9969bb10fcfaeeef3590fc5b76c72d9baf52ab73ebbdbea5bfdee8771fdedbf6fb0582700c655d54bcf8ce2587080ac8eb4c2760aea7f0105f6815c4a7298ddb14d3a8a33c4012bbb871dbeacc44c80bc54a57228d9f5d8ca93b012e72cbad64dcce0187ae373806c9798ce969974a6540f001ce944fa80f9653174863595745d905a51d9a339294e894a14e58beeff3ac13e935d32fb49f441b96c7337c66dc0062db7b760c1c0a2d815eed83b8ba8bf126e45bc62f6b84aeec77eea353c9c3bb115d4136eb415f5e9bc91635c96f4645fe03bdb015790afb7f5fb9dbf3fbdffcb0348dc119c13b79b85306b338dbec495b520a30f9ddbe91c44ba0448f24ba324e3c69cf4ad471c5900260cebad6c6fb26d7f5f1aca2e689b862c9d1685889c91a74ca275aa507a8bb817e20a275aa507a (i-2227))))))
def shore6(i:ℕ):ℕ:=
 (if i<1188 then
  (if i<594 then
  (if i<297 then
  (if i<148 then
  (entry 30 0x84591e6a583accd81a95c020620aa091b01f82029dc3880a770e22df578e8093cb26024f2c980a7d091d5d3ff474fdeac2029f424751abb69d217db680a7d091d3088c0744a9382029f4247479821dcf4c1008086e0fdd0916b9739a65c6021837f73d30401cd05fbd80860dfdcde87cd72e65a16021837f73215d9dca0788380860dfdcaf283572377336021837f727238f5c75564180860dfdc8b441e717f23da021837f71d646cdc51459c80860dfdc61f58c70de8106021837f71308ed1c275cdb80860dfdc39b8c67045f3da021837f708e37f5bfe5a5480860dfe60f68806fb6c212021837f8b0981824d8477080860dfe241e69a8677d4020194df88d4112f62e8111a90e35f3a2124f4084c1c3fe2e3eb4682e6edce058f7f3896e878202119137fba7a02226f6c07f9a7df5fb5d5b187c54211fa8e8f27df23d421bda0807db1d1b5f438af9861b6835f3391567c1b04a614c656a7bdc5c01ec7d1f284413a01eb7ac527a1f177e0cc979a79c202d5e460e5f82323cb9e2ef3a578216c1e049e61977a7e001dc3b5a480a785f1da6dbc675ff606602a24ac757963f5d36fe9780a8d601d19329c73b50eea021f98b733f0bcdca3e3338087e62dc83f754716abe66021837f70be2ca9c0b5f597f9f3759be2a1486ef2337df7aa19c6e3db8a1b6966cb7c0b9bf1b3563d86c4a9d19e8232536b519b2dab8436477c90fe9a7afaed695adf35d53f3ba685c77499f98dcb728fe09d9adeefd66495001bdc7472650fed3d929963d (i-0)) else
  (entry 30 0x205a76b88096ba9e025aea780a892b200a985b7ff2ca86025c2387e0e5cd5f78fb7b80910c79eeaee037b6f7019f4c6b33790e3c01e349e00ba0324028ee0e3aa38e39eee68f9c0a364bb5a8d012c9b97417be8c5a2c0a2ecb57ee518b40a2c30aba8a40089b8fd45368999672a266aec2e2e1cf0a23d30e2884ecc0b86fe80287a87f8a1c0b742e0a9670a1970ee685b6ee0b7cc3f02850bfd9a11a15cede6e5bba0f0ecea8309d1ab73e0d028264df2a05afe7adc24f00a03197028022a60b6ab851a7f7ef009fb6b98ed93738c9f64b4ba7cf0180b5f1f34e7c477a69ee9835ed6677629e9d780279d3740b5514cee792fbb69e24c7c2d3cbe909dd3e44276af140b468b372756cd009d39d1aad0474359d0a508272e8480b3b7454271a228a9c68dc02ccb731c9bf0fa026faefb7b2a453a26dcfd529b4d6deac8ccfb09afe4f826b5ab00b1c4e01a69d96009a4c4ae2c4f41da99d64d9a66cfab6b081b4a664fc0609917c65ebfcfa1398b1c63662047c6af5a4ee66030c5897e508e2bab4901976f8f625d0f7d9adfbb1165aa3e899683acbeb477b3095d46c7256b8ba6ac4e947e54512cd94f2f8b6adc95739435f1825040017aa90b8464d4afc0932bd226a6333e3926fdaae4911768a8798f8e4530d859126b79a9d0dbc09035a59e40435c0a5ff876a3bff8c08ed5a41691fa29a8da83ba63635b4ea2e0d0f230d12008c27c096845ec008aa3ffe22a022c09f01f02623532e588b1c436723664086c52c021a8aaed99bd7bc211ee966 (i-148))) else
  (if i<445 then
  (entry 30 0x794c3701f3c64d7783dd0d5dfb590d7af5de3ddb6890f769d8821e2db8ea75505c21d45af5f76429391ce8a63d7384feb1cd0c5c871f3daf1c73d0206f979961c05e5df6ffe4002a3f38a89dfb0c0276af140a8d1c10276af1409d5b3402a1ed4619d5b3402742a8c0a84a5e3a742a8c09cba12029fd6a3b9cba120271a228aa7caf64e71a37009c18f0029e1f50f9c18f0026f22c8aa730d9766e6eb2b9b4d6dea9b6cfdb9b4d598a6bf93e0a68bbe026bf93e09aaf088298d9e209a9ca4d669312b8a5e13302689302c99d64d9a9637d5099d1969a6630dc2a5395d026593f0e9917c65e939313098f0db4262f65d4a4902c82625a453985a32829043701983331f25f94238a3bcf1065ef8c10976f40268cec5a0976f8f625c74bfea2e7d8c25b82e8f96aa34da89abf0880a244620289118a2089316028911880a244628632ae080a244620289118a1105a26029dc3880a244628259ff48bc999fa31d969fa021426e2ff74c08bdea4027e999c38b508d022cb465c9f01f0262a7bc108a7b21c2798692089ecc20226992008d69d6ea24aa08088e5f2ce48d0e408858a902204ad8091541a021e1b4008745357a41d250086a612de19636308f93dc0216b41488589f07a3a988ae84b8d93212208008dad24a20ef63c18390d22a31ffa2982b1a0de0a420488b49e9960698edf8163fc022876f4e809d816602a337e889bdb02028911880a7bf121ca5b1a809e04a2027812885761aca026e414809f114a0e5bb45809219c60248671 (i-297)) else
  (entry 30 0x1e2ed6f173270fe9cb3ada67735bee5c7e265c71b47a85d62ff8070c1bc09c1df6ea73aa8535bda94b46f244081c621b056e04aa05b7428696f1d38ddb2709a66c5dc575b1d1f096b0effe1ab7fd68694ac3a1a5ca919693ff756703d9569680eaa258363df9bbf92aa5853b0095b33e026e5ea5495b33e025528cc49b491b02559928194fd59066be665a94f76592523a9509ad252425271e80943e382a6a0c87094430a024f9f2669a33c8b64f07b1e937d5ef2678e9519386d86a4cc7b9c99bc86524c19a1a92bb480265b7e0092c0d90249d3380991f193e49d2058920b76ba633439291ffba3e4685c80987f222646e642c91570802607d68991467182439d0ba97d4ff16439cbfb90917c425d831b3907be40240c840097300a3e40c84008fc32c365af58ef8fc32c363dec1f0964a1f023d582c08f0d180257f4b108f074ffe3a7c5609588acaa3a7c5608e54f6ce54f1fa58e307d9a378dc0094d6fa0237a08008d7779ea51947e08d7afece34bd55d93f3450234bc2e58cc328024e025278cc32802315ba0693145802315b56e8c0de6a249fbb808beb3bce2e49f5591e984022e8b8008b3da2d245e53908b3c8fea2b97ef090beb0022b97ef08a7b6a82412b5296cb616d9b2d85b68fb89d81d4a804677119dc23bfea39808f00ce02486718e6dd00200f514f7ffb9caa36b49287f38b881fc120908086e0fdf8c3e457df3cfe2021837f7d17370df3bf20180860dfdf0086007bc258fe013d2757ad791ddea6733c7ec6a059e628c80 (i-445)))) else
  (if i<891 then
  (if i<742 then
  (entry 30 0x70d066e9e0e629b701896b1bec076076b964c1bb97b3d6e6d8b79d44e7f36d995d21b512a00736f0ff9b12b5716bf7c6f5c620c2b6af27ae5aa3c3516f72ba91a6b7a006940d32db44698468274c959f5cb456a8a56b59a74ce6664950019dc3d0064fe9c0192c46398f93dc0229740fe89f1950e3dbc6a089f2b78225fc3378f4a0dba26acf21893d2f123bbb84e8941a5be22c710d8ea622ba23923c0887ba2823a18b5e887ba282204ad808e3e259e20d62ec87add93e37ea96687cc33c21da1ccf8db206b61da214087006c0235a71198701860219d68008d21821a1af2b408655678233f4367864ec496172ab5f8cb3da9617b88808586848631b067985a8bc02146de158c0078de150928084dad3462f14c7e84d88a02118d82f8b6da44e12532c0841f75962c9a27d842d02160ef63c18aca437e0f7c0f18366f6de2a1ff54837a3e020c58cf48a4134020c81d7882b1e542275c60982d35a7a09a2806896e878209bc740820ace7224a1380822c105e07212a488bec1e607212a48163fc0221df0b781851bbe0486f21880f6802050b71180bc3eba1e88e3d80df7d0e026d27b873b9bde0276059809b49ee1b0f703809b49ee026d27b866011e202dd12180b304121778998809c569202cbccb857a831e02715a48096488e13c939d80b2f32e02cbccb8463041da1d6ab36875aace0f6e13f78879879e0abab483325e69ddcf37f7734c0b9dbd83c776837e15d883c4e7b74082dd5aa69f7505d9f5e8a0fc7744a5d8dcfd4d67 (i-594)) else
  (entry 30 0x1ef4f3296f614455bb09a3d7a752921b8d232f6d95f5ade3d34696cf0d70db196079776d76cdaf018c26b3628f5d720b466a740b79a7900e67420f661a49afad689ddc29c8e154067bcce499cebb33701daf95992540065cbce01b7240e764c76ab59192da06b2de0e58c7969e62d4c801a0f568061782601845228083c276660229190809658ca0dfb772809359060229190835d341a02952b3808a46420cc979a80a54ace022919082eadefa0229190809cb3520aa3179809cb3520272cd4827508020272cd4808d918208c8f2e809cb3520272cd481ed50760252d398094b4e6073472c809cb3520252d39818aeb2a0252d398094b4e60522e698094b4e600c96658106881e01fbb757fdb1c1203115a680119079fe39b0480a785f1fee9e807f38b882029e17c7f6cea2dfb5d5b180a785f1fc6162f7e967606029e17c7ece1865f9372dd80a785f1f9d85907dddc6fa02a24ac7e14e659f65d0c080a892b1f74e45e7d57580202a24ac7d8c2de1f3db8ed80a892b1f4dd0697cba001602a24ac7cf6f411f1ea16c80a892b1f2dc2447c1bc6b202a35807c7679c5ef7170080a8d601f0eb2817bc3e90202a35807bfb0e5dedf7bb580a8d601eef35cb7b3e730202a35807b6fa5edebf896c8087e62decfb5337ac0a0c2021f98b7affbac9ea832ac8087e62dd887ade7621eb7a021f98b768468d5d85df148087e62dd607cc1751bb005f4c6b3374865b41d0546347c138469cd8c99e72f3dec9ebca3ab7246aa79c7776e979aa67d1c50fb1c (i-742))) else
  (if i<1039 then
  (entry 30 0x8d8413ce8111c508c93d2e631bf3339f2bb59e2e70c808b54b70677cff478a5d16222903b349c88822a243702b88ed30ce6c0002887c87d561e4df339958860618cbec0860e38f25d208cf845ee002112315695017d6609e1bcd825708b248ff22980a2adb6027f4008ec8e16e027f400809fd0022a5462e809b9052026e41484baad8dfaff1447ea42e02024431e7556bfe1d3801b880910c79d46e82a74865b42024431e74c22301d108b5080910c79d1a21ab73ef50fe01c0aca742cbefdce69971802e6881cf565867342af520037af2737ccd99cba07db7fcc6c39cc8531a72a1fb09fe2ae9a72da003dc9298667f6a2cd9ca4fcd8720299c9fca3c16724a6199c6cbec47ee72db5c80a6727153d4a5fa98d11719c3969c456a657e8270a1c53f2d570bd2b49f906ab1711868a9c1bae7d7e01690dc30797370358155f737d8870883939bff03787d6d70a9c0a88856fa6e751f4c6b336ff2f629bd911097cf1935dbe8b0516f1887adf2c9f9a6f69a78dbb7e23c7c72a615bc51d5e6e9a9525f0cd4006edb9601b9880a47bf3b8cdba9855e6e189f85eed086686df2b22446cedb7b547db222f55aa847dee01ec55a2e7f1858be11e15b38d8e0155f7f2fc37bb094f60dd5175789cee15df9f5ba80a8d601deaa480770ddbe2029ac6676b57e69d86c62480860dfdd6cfc3a75083166021837f74b0bcedd0349c480860dfdced57567327541dfdfb5a572971899c8653497e574f91c63532870ee1135f48ab6d707601adbf9c56c (i-891)) else
  (entry 30 0x264c53997dc25601f8f7ea398bc1f7e17c61f585b4340e610bfb8853c18721405dfc97a7b36a12157c0845a80a65bf964783d40c520e6f552894b6ac20c5488082d327322751d31824da7ca082b39c891212e205bd6808142dc4620f8884809d816602760598749771a02a337e809941ce1952582809e04a20278128854bc02e0278128809e04a21104e80809f114a026e414830c73fa026e414809b905206af661808d024e0256b8180a785f2025aea7808d024e02a24ac80341aadffcb2a18092079dfa2dbf17e6f6e6a0277bd47cd25781f2b57ab8087f701ec189007ac72701f964a0078e10da1e303d6e7ad62361da0d3e77662007ddaa95a073c91401ceadbf9aec92d0e6dd4e809b4d598ab9bf7509b25f3026c08cffae41af926b1202a9a9c9096b7a3fff9a751a4e6930da9ad8a5052689445699d64d9ab4c46c499b3eada66321edacda04d66593f0e993f0182b2192b098f08b3a6326d08ac29b95661ee87898548ec2aeef4d698331dfa602f860ab69e8825ef8c1097961872ac1b93d9748deb25c88b80aa85117a5b3f44a96bb4162a8b92309655d16a58e89f4a9ab693e576643095b33e02a4a0c1f95664a0655007a0a8a673225332c2294ab8182a082cd594392322504d124a787d43e4e8caa0937d72429b6cfdb930bfc424b99aa8a636788249d33809229f80296367a891b4c0664642b40a4e46e2243f0d8090d7184290437019035b88240435c0a33b16823d6702e8f354fa2895eb448e83b812397ccb9a163503236a138c (i-1039))))) else
  (if i<1782 then
  (if i<1485 then
  (if i<1336 then
  (entry 30 0x8dc2bf1647a61008da32262356997c919ecf023556ea88ceabae645506808cea712a32ca8e090e3ab0a328ae608c49ead642536ce8c455b5a2f7a900902a78022f7c8348b97a82a3f744ee8b96bdae2cb0f178f8302f22cb34278ae5fbc23c60c868ac2760229edaa08ea622ba29ec8708a13c4e638f89678a0fdaee27391318dd160422713df68964e40235926b5895b44562457ac08cd8f5ca2457ac088acfc5e31b067988af54d62110e9d8be8cc4a215bb9c87fe49022d6868087ed358e1ea01fb8aca590a1ea01fb874125362858378874450458c520b5898a0eadad7ad506ca323c2232f03078d857cde7bb72b8820a851e628c80794f0b521dce7f078836159e126d807b546d89ddcf76877428901e8a0fc776652eedd8cc4fb78f4d1a5d4fd6c57514c305dd922a77419f67dcf7ece075c82d19cb5418872a44c45cf96049715f5249c52130971cada9dbfebb306fc26351bdc70cc6e5e69c1b909c306ca14a69b2d8cd66c7ed141a576e206ad31241aaecc689f7761f25997de8961875d67c93a909603593256ccf809ed9503a56ccf80956698827a0afc095401e8253ca3779e1c771653ca37794a6ac46772eb2094857c0250e5c409d7ae1ee50e963093ed660274a85d593c8bc224df57bc9cb080364d5ee80933201c27195c27930bfc424b036409bee8f424a684ac924f4fda6ddd1fc9229f802477c8809b27c31246e5f67918c0a466ac1ef091467181f7095809a38e305f7095807dc2560266a18437dc25601f709580 (i-1188)) else
  (entry 30 0x1a84949d6614f1219774d2f681192f19300749647e354d97f57d5636438018c7935d637f4d4d87c51b461a9f401831f52b60666c018067b00889bdb0212e753e8453400221532968472eb82107dd65880f680210ca3ea83aa02621f1508483dbe1460de8f808780b5ba0dd7df6831510da1d85f5c8336ecfe0b3384a86f9ee8a0b4c5818254fbaa1ad39268290812208a78c4865bb39e08ab87a81c71482184054f81e84d9e061420085cb946e05f75788121a06215d8b13813c65ce036101f8514716e03e4f1d80b74486134022780b7448602cc1048484f0ea02dd12180b30412107d34e80b733a202cc10483b9cc3602dcce880b2f32e0dd62a88096488e0259223830c73fa025922380b2f32e0adf4d28096488e0254e7382323cba02cbccb809315c207342ea8096488e0254e738169dae2024c570809539ce039557a809539ce0254e7380a785f20254e73809539ce029e17c809539ce0254e7380a785f1733b9dc5ccee77202a24ac69684f65ac4afa280a892b1c314eaa708bd60202a24ac6fc00fd9be4617c72385501bb2d8366e7ab961c3d1db66db57301b5f26806f8e8cb9b2024606c565a11b8064006b612a75aca8c006c518ceda8cef9669e6279da9bc79a68e17f1da2af678683d5a019e29640675555c19734abe6614bb81972ddc162d97f3d91cb42664496b9a4f34aa98fb7b11e3d92b4693805aca3d86df68ef4f35a4cd48a08f19d70a3a8bd5892ee9dba3ab0c708e589c864a91bb08e63255e3840151923439023840151 (i-1336))) else
  (if i<1633 then
  (entry 30 0x6f9d69bde10cef56f184d4dba7b54677305131b86f5196d9582c5d88a4a46d09cd55b2743f774f597b9b04e0006b888da9cf208606af0d259aa0b7f97279fd49a77a7b9695ae8fdc450a8768baa335a0d01546fc425c59e04094671acb85b8e78ae6634c0cd972ddc16c8910ad93ce2c864980301aae23a463971b718ce7f0068c207c188fe42661d82da19a498b360c922b5818cf34643659657d579005eec65f985ac98f5d9a4ef9755697a80a892b200718097f96d00a02a24ac7fba7a01fd1e01280a8d601fde345a7ee5a71a02a35807f38b881fa8e8f280a8d601fb5d9d87e5f036e02a35807e837a8df7fb6fa80a8d601f8b5d807dac415202a35807ddea2e9f5afe6380a8d601f630b787d1e1222021f98b7d5e4265f32a4138087e62df45373a7c8a6a3e021f98b7cb60275f12b1c18087e62df1d9e717c0c67d6021f98b7c36d079eede79f8087e62deff04567b7dae36021fdc07bbca6a9ecf9cc08087f701edf67407affbaca021fdc07b3e7301eafcf388087f701ec7a7547a80b452021fdc07ac03f59e9858008087f701ea84d037a227736019c6007a5d5521e7903ae802516b1e8f98b679c4da7dff0746a79ff2b39e652e4d7f602001e7801ff7953bdb5fb76c526483d7f9920f5fe7e79805da6b0b306dcd0105f7e0bdf6e1228e5b6d2300728fefa5b431f2e6c9a9081c5ada9c6bf7c6f5ae9351f703784e1ab8161e6a8a2e95bb92b0069c7a019a5d84826d565271a234c31683885d9af2057d6769d2219c6b2e1 (i-1485)) else
  (entry 30 0x202a35807eecc0b5fb30ddd8087e62df6cdd007d9252d2021837f7c715bf9f0f62fc80860dfdec189007ae69561fc1ea9a79893421e53ac007cf1935ddf5bd4577b43c3dea96584760689c1d72778278029cd5cfdb75f73c20999d2ec30b7197fd09c5d643970aae401bc16f3a6ecd3c0272366408b7301962dcc4f59bc68faa2b09d808a9ef0426b6055e89f2b782273913199e4eb7623da8bb88e48f02638d5cd8812b6021fbf81497e3ac221c0618086def6425ab269785ee2202172afc29558fbb212d9d9a8494cb024f7c2cd8358957e0cafebb92404c2607212a481a5f7a6411d25880a8cdfa02a337e8e2b93fe027f400809fd0022da0eca809b9052026e4148840779a02281e28082e4ba107d7a37e8e6bddf99998080a892b1e97a4267a1fe969ee51da471ec2621c534f607b546d89c657ba371133ad1ecd3ccd715bc6a5c2f5ce47af1ce75c412bfe7083d801eaceef770bd7391c12805c7a864055c1ac4936ff304d9e91e537702d7d65bed92ef7a08c94dbfccc2f6f7d1969e7626916fa6e751bc9dc9f797b1e49bdb81716eefab11e56d5316f27727dbabc3ef7912cbbdbbbeac46e649cb1e3582826eb6fb75b87da3578984b69b9f92f66e033f0de100e2e6e514679b738b857802a735b7f1ddd6d7c56fddf106606dcaeb79b56e6e877721ce9b6bb4066d23ba7ddc5d08a6d79e7ddb3ae80876da86e1b5035f26ccff715da772e57f79dbb1fa7db8c76428415e00f53e7fd98bb9d81530e7107721dc1e7d9a7a93526dc062e39 (i-1633)))) else
  (if i<2079 then
  (if i<1930 then
  (entry 30 0x573962e5e6e5c3c678539c59d451c0793c4b799a6238466495001a3081f06597af61951fcd36774facd92321e56437cc8d98c5f29637da9b98ce7f0064b6bfd5895647662181f598cce95f612bd969838af00616411357faa0b45fb7e8017dae8195e8b6409796d1805d433ccd74f6ec05d0b94ad6ab23395bbfd0996e0c5bd80a6b19a0254e7380957d16029ac6680957d160255f4580a6b19a0259a6a80957d16029ac6680957d1602952b380860dfe0255f4580957d16021837f603fecc5857cfc080860dfda8e20d56a07f072021837f6942f3e5a43518169f72af1a1799806817c309a29cf4c673aab799c2d6e76740027d98926c9660051999725081650e3e7d933898c64021d758f27fb8639d5a258801f14627f5fb589266145fb5f765844bcb460e2bc0173bae345f93fc497db2ee985932bda1268a518430652e142bbe0842f2c820f7c544848778520f26380837a3e020ee730d650e1f19982440d83325e69c25628b7180dcb609d420072f22819cb18ce481cd4f95c81afd571d2f3c1cd0c99070fe9d1dc3512f571fdd9f5bfa5a806fccb515c27734c6ec70d81ba3d2c76f39aad9b661d976d590001b5c89446c3fb72db08f5946b910301ab612e06abcf151a513fa3695b1a81a499c5966ac97819e93343678a59018e6317d65cf6ff996f8b61822382ce026e414809f114a062baca809b9052026e41480c445b60256b81808d024e029e17c8096ba9e025aea780a892b2025aea7808d024e02a24ac802a616dffc7136 (i-1782)) else
  (entry 29 0x1a6b7a00d35bd0068578d87a3eb3d7c0de138d53a94ee8aa5783451d6379d7a735e6c3452ef39b9734cb7d7d9ee9c38cf3fc5e66637f7392ac945b8e78aed11aec0e6b20dc734be1c1958aed2e262ce56d11a6133c12b9b965ebd8cb2f5ec6458f2077f0613daf8e0cfccdc25ee483117f234ae778ce4b2fdd1eabeeaadb8fb29bb4138d83be1c6a24e4e223793368f3a01a514d68c7e19876231427f111bc9983edf33d72206067f6283b155d84d83bb483c1ac28fdfd1a1db4f9c20b9994bcfc2a48525faecd32fd18ba17a0d45ad045551e4b6f48afe7423d793d5afbc9ead7dd451ab3314418f8bcbebdbc988bd5cf08ed2e6d7def6f9be9dc8043aee0fc890ae48f9716ddaf33b6e1caa5a6f22b70cb04017b02d2db55d3c4da001a0acf92ba763d7c10bdb1aeedc3b2bf2c4692316162826b0810945760858b91c2a81b12b571d7b1344f1fdd9f750ae751a8573a8e34c60d6925d38345b6f91b479d00d042f8e67c6bc3368f3a019cdb860cd9a60f6bff28eb315e03d9719f67d5d6b2be529cc7326007fba6c85ecc7fc3b063b137f3430f32f8befeb1c5118e366eca7830e10dc185769a6caaa43ee097d40301a755b8ec962fbe9a6ce5ef3e0030fcfacd77ea9c0bb3bf57dffb0d06e49b863712e34bbb545c9db17602ed63733b6cb9982b32fd295950b797df9dc67e3d9ff9f139dc2fb73c797c6cbd13e1b06b8f62ad17789cee17c26a373eadb251f137738f82e72e7d1b4b355cc3143 (i-1930))) else
  (if i<2227 then
  (entry 30 0x8084644df8868ac5a7cceed6d3bcc67d7184998ff876063e45cfdf349aa46316b0018b8754b6268ebfd888db1561f146d184c537061148a0183eaf535fbc6cad800bac85fe757b978cbc5c5ee8bba17ae02b15c4b053976759a65d8211b9688fb485c4d062d70a1e3d57aa625d6b8d8485aaf8b7a02a24ac60cc9ff1867a19a80a892b1ab709096b743e0202a35806cca70d1b26a42080a8d601af9afd66bb31d01af8dd456ad0d0b9aa865c86a95e0b1a70edcb699178d1a4a90a86893d5d1a1b6f4067a694699d4d52c673700bd975da5565ece4cd974afea63b5a3e991d9568645c9dbd852bf0e62f04b398b2b9005e781aed84515c060f8ee26021837f7bf4b44def534007fe1bdcdec189007ac72701fae0f9a79eaf201e71db867d6db249e2c44fe789a9801f04dd087773cdfddd554407a74e911d881a3676067a45e3572b374ab6055d1e9cd276ea4885cbf4e8b72e39cedd2e46e171424c51c49519572226bf1bd24c936f101a99bc27eb76d04a03db36f1336b426d1da9855606a45f6d248cfb2083b946ae0e5e7d0912db4120ac79508290700a40079fe81a63b7e06146ef8ecaa75e02a337e80a8cdfa356b2fe809fd00202781288bc4e8da0278128809e04a227e9aac809b9052026e41487dac03a026e414809b90521550fb08027ac0200a87868232d5fdf63aa137d6e8c02025c2387a3f3d01e880a5380982655d8147b175f9f7fdd9f2e9a72385501b1a721e6aab434daa3d1426945b21dd62ff80713a3d19ae440c0 (i-2079)) else
  (entry 30 0x1abbfdfb67a5ea418c96f9a6298aa3d89fdb286173fc4da7a144d6699b7498848c38619119c185ccbc760665f5da2a05f3657196d983fef52607f200181fc8005f6576bd9d9f79a643cd6897f8921d5f6e4be97d579005e4f56bd985d17a630c5cad7b033625e468f4978c90e85d3a73199274e5161af036975e947e5d2075c574591aa5c091e698c3172b6037496970bf4735bda0b2d6f685cc5ad42299859044d5eacc9216b4ff415a91e7a16a39cb359969a457e0b6de5cf995956550b9c593ec44164fa55758415e21761a3845afe80555eb4f0157d132cd5f44cb356eec2e56cd4dd958f9b3dd57620d2565f76e15916a9b558602a162ea48f56a235014f6b78154c56f6d5315bdb53eef461b719222603fecc5875fe8f5fb5c51d84b5c4060e1f0018f2f79d6034de1d7faa0b4629040557cf29c45edb9131859044d5e2af681772a23e6013abd17426bdf5ccfa1d57aa24805bf9499d6e6a2925d32d6d16ae92335a8351d56e4b33a597b898964e751659c8f43160d3db257eea1d55eaae4a56cf40015a2e38155552dd955546f155163a3ddae5930774c0a69dbaea8e765e6539dcb178276cf6da9d720b465b18544d711aa12754fcee98136e006019ec0183541115f625cd57cc713a5f9d512d79bb3e85e2ac5097930e625d670581748a5f05cd6e84971004295c10d5356d327315b19d2696b8d8485983a7656753f4959a62a555db30ba589496696175c8e5506fa355cc314356fbb24dfd220a580913dbe02119137ec2704e0211913 (i-2227))))))
def shore7(i:ℕ):ℕ:=
 (if i<1188 then
  (if i<594 then
  (if i<297 then
  (if i<148 then
  (entry 8 0xbf1fbfbf1fbfbf1dbfbf25afaf25b1b125b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b323b3b323b3b321b3b321b3b31fb3b31fb3b3 (i-0)) else
  (entry 8 0x23d9d923d9d921d9d921d9d91fd9d927bfbf27bfbf27bfbf27bfbf27bfbf27bfbf27bfbf25bfbf25bfbf25bfbf25bfbf25bfbf25bfbf25bfbf25bfbf25bfbf25bfbf25bfbf25bfbf25bfbf25bfbf25bfbf25bfbf23bfbf23bfbf23bfbf23bfbf23bfbf23bfbf23bfbf23bfbf23bfbf23bfbf23bfbf23bfbf21bfbf21bfbf21bfbf21bfbf21bfbf21bfbf21bfbf1fbfbf1fbfbf1fbf (i-148))) else
  (if i<445 then
  (entry 8 0xfb27fbfb27fbfb25fbfb23fbfb23fbfb21fbfb31d9d931d9d931d9d931d9d931d9d931d9d931d9d931d9d931d9d931d9d92fd9d92fd9d92fd9d92fd9d92fd9d92fd9d92dd9d92dd9d92dd9d92dd9d92dd9d92bd9d92bd9d92bd9d92bd9d92bd9d92bd9d929d9d929d9d929d9d92fd9d92dd9d92dd9d92bd9d92bd9d92bd9d929d9d929d9d927d9d927d9d927d9d925d9d925d9d9 (i-297)) else
  (entry 9 0x2b85c2c530b858a6170b13c2e162585c2c4b0b8588e170b10c2e163166b3462d1688c5a6d318b5dae316db6c62df6f8c5c6e318b9dd23176bb462f1788c5eef718bedf6317dbec62fb7d8c5f6fb18bedf6317dbec62fb7d8c5f6fb18bedf6317dbec62fb7d8c5f6fb18bedf6317dbec62fb7d8c5f6fb18bedf62f7dbec5efb7d8bdf6fb16bedf62d7dbec5afb7d8adf6fb15bedf6297dbec46fb7d8b5f6fb15bedf6297dbec52fb (i-445)))) else
  (if i<891 then
  (if i<742 then
  (entry 9 0x6b8adaed715b5dae296bb5c4ed76b89daed712b5dae236bb5c46d76b885aed718af57a315fafc62c3618c58ac518b25923166b3462d1688c5aad518b65b2316eb7462e3718c5cee718bb5da3179bcc62f97c8c5feff18c1e0e3185c2c630b858c6170b18c2e163185c2c630b858c6170b18c2e163185c2c630b858c6170b18c2e163185c2c630b858be170b17c2e162d85c2c5b0b858ae170b15c2e162785c2c530b858b6170b (i-594)) else
  (entry 8 0x25b3b325b3b325b3b325b3b325b3b325b3b323b3b323b3b321b3b321b3b31fb3b331b1b331b5b531b9b931bbbd31bfc131c3c331c7c931cbcd31d1d131d5d531d7d731d7d731d7d731d7d731d7d731d7d731d7d731d7d731d7d731d7d731d7d731d7d731d7d731d7d731d7d731d7d731d7d731d7d731d7d731d7d72fd7d72fd7d72dd7d72dd7d72bd7d729d7d731d7d72fd7d72dd7 (i-742))) else
  (if i<1039 then
  (entry 8 0xb521b5b521b5b521b5b521b5b521b5b521b5b521b5b51fb5b51fb5b51fb5b51fb5b51db5b525a9ab25adad25b1b125b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b3 (i-891)) else
  (entry 8 0x2bcbcb2bcbcb2bcbcb2bcbcb29cbcb21cbcb2dcbcb2dcbcb2dcbcb2bcbcb2bcbcb2bcbcb29cbcb29cbcb27cbcb27cbcb25cbcb25cbcb25cbcb23cbcb23cbcb21cbcb21cbcb27b5b525b5b525b5b525b5b525b5b525b5b525b5b525b5b525b5b525b5b525b5b525b5b525b5b525b5b525b5b525b5b523b5b523b5b523b5b523b5b523b5b523b5b523b5b523b5b523b5b523b5b523b5 (i-1039))))) else
  (if i<1782 then
  (if i<1485 then
  (if i<1336 then
  (entry 8 0xe931e9e931e9e931e9e931e9e931e9e931e9e931e9e931e9e931e9e931e9e931e9e931e9e931e9e931e9e931e9e92fe9e92fe9e92fe9e92de9e92de9e92be9e92be9e92be9e929e9e929e9e92be9e929e9e929e9e927e9e925e9e925e9e923e9e921e9e931cbcb31cbcb31cbcb31cbcb2fcbcb2fcbcb2fcbcb2fcbcb2fcbcb2dcbcb2dcbcb2dcbcb2dcbcb2dcbcb2dcbcb2bcbcb (i-1188)) else
  (entry 9 0x276bb5c4ed76b895aed711b5dae216bb5c62df6f8c5cae518ba5d23177bbc62f57a8c5f6fb18c06023184c24630b858c6170b18c2e163185c2c630b858c6170b18c2e163185c2c630b858c6170b18c2e163185c2c630b858c6170b18c2e163185c2c5f0b858be170b16c2e162d85c2c570b858ae170b14c2e162985c2c530b858a6170b13c2e162785c2c4b0b8588e170b11c2e163174ba462e9748c5d2e918ba5d23174ba462e9 (i-1336))) else
  (if i<1633 then
  (entry 8 0xb325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b323b3b323b3b321b3b331d7d731d7d731d7d731d7d731d7d731d7d731d7d731d7d731d7d731d7d731d7d731d7d731d7d731d7d731d7d731d7d731d7d731d7d731d7d731d7d731d7d731d7d731d7d731d7d72fd7d72fd7d72dd7d72dd7d729d7d729d7d72dd7d72dd7d72bd7d729d7d7 (i-1485)) else
  (entry 8 0x29bfbf29bfbf27bfbf27bfbf25bfbf25bfbf23bfbf23bfbf21bfbf21bfbf23abab23abab23abab23abab23abab21abab21abab21abab21abab21abab21abab21abab1fabab1fabab1fabab1dabab25b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3 (i-1633)))) else
  (if i<2079 then
  (if i<1930 then
  (entry 8 0xd72dd7d72dd7d729d7d729d7d729d7d729d7d729d7d727d7d725d7d725d7d723d7d731fbfb31fbfb31fbfb31fbfb2ffbfb2ffbfb2dfbfb2dfbfb29fbfb29fbfb29fbfb29fbfb27fbfb25fbfb25fbfb23fbfb2fd9d92fd9d92dd9d92dd9d92dd9d92bd9d92bd9d929d9d929d9d929d9d929d9d927d9d927d9d925d9d923d9d921d9d923bfbf2dbfbf2dbfbf2bbfbf2bbfbf29bfbf (i-1782)) else
  (entry 8 0x9999992137579999991f37579999991f35579999991d33579999991d31579999991b2f579999991b2f579999991b2d57999999192b57999999192b5599999919295199999919274d99999917274999999917254799999925b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b323b3b321b3b331d7d731d7d731d7d72fd7d72fd7 (i-1930))) else
  (if i<2227 then
  (entry 8 0xe92fe9e92fe9e92de9e929e9e929e9e929e9e927e9e927e9e925e9e923e9e92dcbcb2dcbcb2bcbcb2bcbcb29cbcb29cbcb29cbcb27cbcb27cbcb25cbcb23cbcb23cbcb2bb5b52bb5b529b5b529b5b527b5b527b5b525b5b525b5b525b5b523b5b521b5b521b5b523a3a323a3a321a3a321a3a321a3a321a3a321a3a321a3a31fa3a31fa3a31fa3a31fa3a3233757999999213757 (i-2079)) else
  (entry 8 0x2137579999991f37579999991f35579999991d33579999991d31579999991b2f579999991b2d579999991b2d57999999192b5799999919295399999919274f99999917274b99999925b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b325b3b323b3b331d7d731d7d72fd7d72dd7d729d7d729d7d729d7d729d7d727d7d727d7d725d7d723d7d731e9e931e9 (i-2227))))))
def shore8(i:ℕ):ℕ:=
 (if i<1188 then
  (if i<594 then
  (if i<297 then
  (if i<148 then
  (entry 5 0xe6f9cdf39ce737be6f9cdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7be6f7bdef9bdef7b (i-0)) else
  (entry 5 0x1ce737ce739cdf39ce737ce6f9cdf39be737ce6f9cdf39ce739ce739ce739ce737ce6f9cdf39be737ce6f9cdf39be737ce6f9cdf39ce739ce739ce739ce737ce6f9cdf39be737ce6f9cdf39ce739ce739cdf39be737ce6f9ce739ce739c (i-148))) else
  (if i<445 then
  (entry 5 0xdef7bdef7bdef9bdef7bdef7ce739ce739ce739ce737ce6f9cdf39be737ce739cdf39be737ce6f9cdf39ce739ce6f9cdf39be739ce6f9cdf39be737ce6f9ce739be739ce6f9ce739be739ce6f9cdf39be737ce739cdf39be737ce6f9c (i-297)) else
  (entry 5 0x1be739ce6f9cdf39ce737ce6f9ce739ce739bdf39ce739ce739ce739ce737ce739ce739ce6f7cdef9bdf37be6f7cdef9bdf37be6f7cdef9bdf37be6f7cdef9bdef7bdef7cdef7bdef7be6f7bdef7bdef7bdef7cdef9bdef7bdef7cdef7b (i-445)))) else
  (if i<891 then
  (if i<742 then
  (entry 5 0xdf37bdef7bdef7bdef7bdef7cdef7bdef7be6f7ce739bdf39ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739be737ce6f9cdf39ce737ce739cdf39ce737ce6f9c (i-594)) else
  (entry 5 0x1bdef7bdef7bdef7bdef7bdf37bdef7cdef7bdf37be737ce739be739be737ce739cdf39be6f9ce739bdf37be6f7cdef9bdf37be6f7cdef9bdf37be6f7cdef9bdf37be6f7cdef9bdf37bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7b (i-742))) else
  (if i<1039 then
  (entry 5 0xe739ce739ce737ce6f9cdf39be739ce739cdf39be739ce6f9bdf39bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7b (i-891)) else
  (entry 5 0x1be737ce6f9cdf39ce739ce6f9ce739be739ce6f9cdf39be737ce6f9cdf39ce737ce6f9cdf39be739ce6f9cdf39ce739ce739ce739ce737ce6f9cdf39be737ce6f9cdf39be737ce6f9ce739ce739ce739cdf39be737ce6f9cdf39be737c (i-1039))))) else
  (if i<1782 then
  (if i<1485 then
  (if i<1336 then
  (entry 5 0xdf37be6f7cdef9bdf37be6f7cdef9bdf37be6f7cdef9bdf37bdef7bdef9bdef7bdef7cdef7bdf37bdef7bdef7bdef7bdef7bdef7bdef7be6f7bdef7bdf37bdf39be737ce6f9ce739be737ce6f9cdf39ce739ce6f9cdf39be737ce739c (i-1188)) else
  (entry 5 0x1bdef7bdef7bdef7cdef9ce737ce739ce739ce739ce739cdf39ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739ce739be739ce6f9ce739be739ce6f9cdf39be737ce6f9ce739be737ce739cdf39cdef9bdf37be6f7cdef9b (i-1336))) else
  (if i<1633 then
  (entry 5 0xdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef9bdf37be6f7cdef9bdf37be6f7cdef9bdf37be6f7cdef9bdf37be6f7cdef9bdf37be6f7cdef9bdf37bdef7bdef7bdef7bdef7bdef7bdef7be6f7bdef7bdef7b (i-1485)) else
  (entry 5 0x1be737ce6f9cdf39ce737ce739cdf39ce737ce6f9cdf39be737ce6f9ce739ce739ce6f9cdf39be737ce739cdf39be739ce6f7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7b (i-1633)))) else
  (if i<2079 then
  (if i<1930 then
  (entry 5 0xdf37bdef7bdef7bdef7bdef7bdef7bdf37bdef7bdef9bdf37bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdf37bdef7bdef7ce6f9ce739be737ce6f9cdf39be737ce6f9cdf39ce737ce6f9ce739ce739ce739cdf39ce737ce739c (i-1782)) else
  (entry 5 0x1bdef7cdef7be6f7bdef7bdef7be6f7bdef7bdef7be737bdef9bdef7bdef7bdef9bdef7be6f7bdef7bdef7bd737bdef9bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7cdef9bdf37bdef7cdef7b (i-1930))) else
  (if i<2227 then
  (entry 5 0xdef7bdef7bdef7bdef7bdef7cdef7bdef7bdef7ce737ce739cdf39be737ce6f9ce739be737ce739cdf39ce737ce739cdf39ce737ce739cdf39be737ce739cdf39be737ce739ce739ce737ce6f9cdf39ce739ce6f9cdf39be6f7bdef9b (i-2079)) else
  (entry 5 0x1be6f7bdf37bdef7be6f7bdf37bdef7bdef7bdf37bdef7ce6f7bdef7bdef7cdef7bdef7bdef7ae6f7bdf37bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7be6f7bdef7bdef7bdef7cdef7bdef7be6f7cdef7b (i-2227))))))
def shore9(i:ℕ):ℕ:=
 (if i<1188 then
  (if i<594 then
  (if i<297 then
  (if i<148 then
  (entry 1 0xffc00000000000136ffffffffffffffffffff (i-0)) else
  (entry 1 0x1fffffffffffffffffffffffffffffffffffff (i-148))) else
  (if i<445 then
  (entry 1 0xffffe000000000000000db6db6fffffffffff (i-297)) else
  (entry 1 0x1fffffe000000000000000000000000db6ffff (i-445)))) else
  (if i<891 then
  (if i<742 then
  (entry 1 0xfffffff00000000000000000000000001b7ff (i-594)) else
  (entry 1 0x1ffffffff0000000000000000000000006dfff (i-742))) else
  (if i<1039 then
  (entry 1 0xfffffffff80000000000000000036ffffffff (i-891)) else
  (entry 1 0xdb6ffffffffffffffffffffffffffffffffff (i-1039))))) else
  (if i<1782 then
  (if i<1485 then
  (if i<1336 then
  (entry 1 0x5b6ffffffff00000000005b (i-1188)) else
  (entry 1 0x1fffc00000000000000000006dbffffffe0000 (i-1336))) else
  (if i<1633 then
  (entry 1 0xfffffffffffc00000000000000000036fffff (i-1485)) else
  (entry 1 0x1fffffffffffffffffff80000000000000036f (i-1633)))) else
  (if i<2079 then
  (if i<1930 then
  (entry 1 0xb7ffffffc00036ffffffc00db7fffffffffff (i-1782)) else
  (entry 1 0x1fffffffffffffffffffffc37fffffffffc001 (i-1930))) else
  (if i<2227 then
  (entry 1 0x36fffffedb7ffffffffffffffffffffffffff (i-2079)) else
  (entry 1 0x1fffffffffffffffffeffffffffe037fffffe0 (i-2227))))))
def coastHigh(n:ℕ):ℕ:=
 if n=18 then 46 else
 if n=19 then 48 else
 if n=20 then 39 else
 if n=21 then 16 else
 if n=22 then 12 else
 0
def coastRate(n k:ℕ):ℕ:=
 if n=18 then (if k≤12 then 16843568534 else if k≤24 then 19732736656 else if k≤32 then 22845630061 else if k≤46 then 23480978125 else 26500000000) else
 if n=19 then (if k≤6 then 15941148320 else if k≤15 then 18630708729 else if k≤30 then 22995134040 else if k≤48 then 24342933193 else 26500000000) else
 if n=20 then (if k≤8 then 17446158568 else if k≤20 then 22888612940 else if k≤39 then 23738996330 else 26500000000) else
 if n=21 then (if k≤7 then 19987837918 else if k≤16 then 23749074154 else 26500000000) else
 if n=22 then (if k≤6 then 20641237595 else if k≤12 then 23437744047 else 26500000000) else
 26500000000
def coastBase(n:ℕ):ℕ:=
 if n=18 then 0 else
 if n=19 then 138 else
 if n=20 then 1002 else
 if n=21 then 1704 else
 if n=22 then 2088 else
 0
def coastSlots(y:ℕ):ℕ:=if y=7 then 6 else 3
def coastLo(y j:ℕ):ℕ:=
 if y=7 then
  if j=0 then 1 else if j=1 then 51 else if j=2 then 201 else
  if j=3 then 491 else if j=4 then 1201 else 2801
 else if j=0 then 1 else if j=1 then 51 else 1501
def coastHi(y j:ℕ):ℕ:=
 if y=7 then
  if j=0 then 50 else if j=1 then 200 else if j=2 then 490 else
  if j=3 then 1200 else if j=4 then 2800 else 9300
 else if j=0 then 50 else if j=1 then 1500 else 11000
def coastOffer(n y k j:ℕ):Ticket:=
 ⟨n-2*y,y,coastLo y j,coastHi y j,k,k,coastRate n k⟩
def coastIndex(n y k j:ℕ):=
 coastBase n+(if n=18 then 0 else (y-1)*3*coastHigh n) +
  (k-1)*coastSlots y+j
def coastCue(i:ℕ):Sea.Cue:=
 ⟨shore0 i,shore1 i,shore2 i,shore3 i,shore4 i,shore5 i,shore6 i,shore7 i,shore8 i,false⟩
def coastTest(n y k j:ℕ):Bool:=
 let i:=coastIndex n y k j
 if shore9 i=1 then
  @Sea.Cue.tiltTest mode (coastCue i) (coastOffer n y k j) mode.start 1256
 else
  @Sea.Cue.test mode (coastCue i) (coastOffer n y k j) mode.start 1256
def coastLine(n y:ℕ):Bool:=
 allN (coastHigh n) (fun i=>allN (coastSlots y) (coastTest n y (i+1)))
theorem nBZ1:coastLine 18 6=true :=Kq
theorem nBZ2:coastLine 19 1=true :=Kq
theorem nBZ3:coastLine 19 2=true :=Kq
theorem nBZ4:coastLine 19 3=true :=Kq
theorem nBZ5:coastLine 19 4=true :=Kq
theorem nBZ6:coastLine 19 5=true :=Kq
theorem nBZ7:coastLine 19 6=true :=Kq
theorem nBZ8:coastLine 20 1=true :=Kq
theorem nBZ9:coastLine 20 2=true :=Kq
theorem nB0a:coastLine 20 3=true :=Kq
theorem nB0b:coastLine 20 4=true :=Kq
theorem nB0c:coastLine 20 5=true :=Kq
theorem nB0d:coastLine 20 6=true :=Kq
theorem nB0e:coastLine 21 1=true :=Kq
theorem nB0f:coastLine 21 2=true :=Kq
theorem nB0g:coastLine 21 3=true :=Kq
theorem nB0h:coastLine 21 4=true :=Kq
theorem nB0i:coastLine 21 5=true :=Kq
theorem nB0j:coastLine 21 6=true :=Kq
theorem nB0k:coastLine 21 7=true :=Kq
theorem nB0l:coastLine 22 1=true :=Kq
theorem nB0m:coastLine 22 2=true :=Kq
theorem nB0n:coastLine 22 3=true :=Kq
theorem nB0o:coastLine 22 4=true :=Kq
theorem nB0p:coastLine 22 5=true :=Kq
theorem nB0q:coastLine 22 6=true :=Kq
theorem nB0r:coastLine 22 7=true :=Kq
theorem coastReal{n y k j:ℕ}(hl:18≤n)(hn:n≤22)(hy:1≤y)
  (hx:3*y≤n)(h₀:n=18→y=6)
  (hk:0<k)(hu:k≤coastHigh n)(hj:j<coastSlots y):
  coastTest n y k j=true:=by
 have hz:y≤7:=by omega
 have h:coastLine n y=true:=by
  by_cases he18:n=18
  · subst n
    by_cases hd6:y=6
    · subst y
      exact nBZ1
    omega
  by_cases he19:n=19
  · subst n
    by_cases hd1:y=1
    · subst y
      exact nBZ2
    by_cases hd2:y=2
    · subst y
      exact nBZ3
    by_cases hd3:y=3
    · subst y
      exact nBZ4
    by_cases hd4:y=4
    · subst y
      exact nBZ5
    by_cases hd5:y=5
    · subst y
      exact nBZ6
    by_cases hd6:y=6
    · subst y
      exact nBZ7
    omega
  by_cases he20:n=20
  · subst n
    by_cases hd1:y=1
    · subst y
      exact nBZ8
    by_cases hd2:y=2
    · subst y
      exact nBZ9
    by_cases hd3:y=3
    · subst y
      exact nB0a
    by_cases hd4:y=4
    · subst y
      exact nB0b
    by_cases hd5:y=5
    · subst y
      exact nB0c
    by_cases hd6:y=6
    · subst y
      exact nB0d
    omega
  by_cases he21:n=21
  · subst n
    by_cases hd1:y=1
    · subst y
      exact nB0e
    by_cases hd2:y=2
    · subst y
      exact nB0f
    by_cases hd3:y=3
    · subst y
      exact nB0g
    by_cases hd4:y=4
    · subst y
      exact nB0h
    by_cases hd5:y=5
    · subst y
      exact nB0i
    by_cases hd6:y=6
    · subst y
      exact nB0j
    by_cases hd7:y=7
    · subst y
      exact nB0k
    omega
  by_cases he22:n=22
  · subst n
    by_cases hd1:y=1
    · subst y
      exact nB0l
    by_cases hd2:y=2
    · subst y
      exact nB0m
    by_cases hd3:y=3
    · subst y
      exact nB0n
    by_cases hd4:y=4
    · subst y
      exact nB0o
    by_cases hd5:y=5
    · subst y
      exact nB0p
    by_cases hd6:y=6
    · subst y
      exact nB0q
    by_cases hd7:y=7
    · subst y
      exact nB0r
    omega
  omega
 have h':=allN_eq.mp h (k-1) (by omega)
 change allN (coastSlots y) (coastTest n y (k-1+1))=true at h'
 rw[show k-1+1=k by omega] at h'
 exact allN_eq.mp h' j hj
theorem coast_slot{y a:ℕ}(ha:0<a)(ha':a≤11000)
  (h₇:y=7→a≤9300):
  ∃j<coastSlots y,coastLo y j≤a∧a≤coastHi y j:=by
 by_cases h:y=7
 · subst y
   by_cases e:a≤50
   · exact⟨0,by decide,ha,e⟩
   by_cases f:a≤200
   · exact⟨1,by decide,show 51≤a by omega,f⟩
   by_cases g:a≤490
   · exact⟨2,by decide,show 201≤a by omega,g⟩
   by_cases s:a≤1200
   · exact⟨3,by decide,show 491≤a by omega,s⟩
   by_cases u:a≤2800
   · exact⟨4,by decide,show 1201≤a by omega,u⟩
   exact⟨5,by decide,show 2801≤a by omega,h₇ rfl⟩
 by_cases e:a≤50
 · exact⟨0,by simp[coastSlots,h],by simp[coastLo,h];omega,by simpa[coastHi,h] using e⟩
 by_cases f:a≤1500
 · exact⟨1,by simp[coastSlots,h],by simp[coastLo,h];omega,by simpa[coastHi,h] using f⟩
 exact⟨2,by simp[coastSlots,h],by simp[coastLo,h];omega,by simpa[coastHi,h] using ha'⟩
def CoastAllowance(x y a k:ℕ)(N:ℚ):Prop:=
 ∀n,x+2*y=n→18≤n→n≤22→(n=18→y=6)→k≤coastHigh n →
  (y=7→a≤9300)→N≤val (coastRate n k)
theorem coastPrice{P:Ideal R}{F:R}{N:ℚ}{g:Decoders}{w:K}
  {t Γ:Finset K}{h:ℕ}{H:Raw}(st: @Sea.Site mode g w t h)(hi:h≤1256)
  (sub:Γ⊆t)(hon:On g w P Γ)
  (p:PlaneLaw P F 1)(v:InGraph P F H)(lt:TwoLight P)
  (hy:1≤planeY F)(ha0:0<planeA F)(ha1:planeA F≤11000)(hb0:0<planeB F)
  (hn:0≤N)(hu:N≤265)(hc:N*Census.scale≤Γ.card):
  CoastAllowance (planeX F) (planeY F) (planeA F) (planeB F) N:=by
 intro n he hl ht h₀ hk h₇
 letI:Sea.Mode:=mode
 obtain⟨j,hj,ha,ha'⟩:=coast_slot ha0 ha1 h₇
 have hxy:=p.xy
 have hx:planeX F=n-2*planeY F:=by omega
 have hx₀:6≤planeX F:=by omega
 have nx:¬ 0<tinyFee (planeX F) (planeY F):=by
  obtain⟨e,he⟩:=Nat.exists_eq_add_of_le hx₀
  rw[he,Nat.add_comm 6]
  change ¬ 0<(0:ℕ)
  omega
 have pay:=coastReal hl ht hy (by omega) h₀ hb0 hk hj
 have use (c:(coastOffer n (planeY F) (planeB F) j).validSea mode.start 1256):
   N≤val (coastRate n (planeB F)):=
  c st st.2.2.2.1 (by omega) sub hon p v lt hx rfl ha ha' (le_refl _) (le_refl _) hn hu hc
   (fun x _ _=>False.elim (by omega)) (fun _ b=>False.elim (nx b))
 simp only[coastTest] at pay
 split at pay
 · exact use (Sea.Cue.tilt_valid (Sea.trim_price Sea.wide_price)
    (Sea.bad_price Sea.wide_price) Sea.donor_price pay)
 exact use (Sea.Cue.valid (Sea.order_price Sea.wide_price)
  (Sea.bad_price Sea.wide_price) Sea.donor_price pay)
end Iris71.Certificate.Corridor.Auction.Port.Peak
end
end
section
set_option Elab.async false
set_option linter.all false
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Dual
set_option maxHeartbeats 9600000
set_option maxRecDepth 43000
def OrdinaryEnd(b:QuotePanel):Prop:=(b.sheet.row b.sheet.n).G≤365*unit
instance (b:QuotePanel):Decidable (OrdinaryEnd b):=by unfold OrdinaryEnd;infer_instance
theorem nextOrdinaryEnd{k:ℕ}{l:List Bin}{i:Bin}
  (h:OrdinaryEnd (venue k i))
  (next:∀j∈l,OrdinaryEnd (venue k j)):
  ∀j∈i::l,OrdinaryEnd (venue k j):=by
 intro j hj
 rcases List.mem_cons.mp hj with rfl|u
 · exact h
 exact next j u
theorem ordinaryEndBand0:∀i∈Settlement.lane 0,OrdinaryEnd (venue 0 i):=
 fun _ h=>by simp[Settlement.lane] at h
theorem ordinaryEndBand1:∀i∈Settlement.lane 1,OrdinaryEnd (venue 1 i):=
 nextOrdinaryEnd (i:=b1_0) (show OrdinaryEnd na0l from by decide+kernel) <|
 nextOrdinaryEnd (i:=b1_1) (show OrdinaryEnd na1r from by decide+kernel) <|
 nextOrdinaryEnd (i:=b1_2) (show OrdinaryEnd na01 from by decide+kernel) <|
 nextOrdinaryEnd (i:=b1_3) (show OrdinaryEnd na1a from by decide+kernel) <|
 nextOrdinaryEnd (i:=b1_4) (show OrdinaryEnd na1j from by decide+kernel) <|
 nextOrdinaryEnd (i:=b1_5) (show OrdinaryEnd na1s from by decide+kernel) <|
 nextOrdinaryEnd (i:=b1_6) (show OrdinaryEnd na02 from by decide+kernel) <|
 nextOrdinaryEnd (i:=b1_7) (show OrdinaryEnd na1b from by decide+kernel) <|
 nextOrdinaryEnd (i:=b1_8) (show OrdinaryEnd na1k from by decide+kernel) <|
 nextOrdinaryEnd (i:=b1_9) (show OrdinaryEnd na1t from by decide+kernel) <|
 nextOrdinaryEnd (i:=b1_10) (show OrdinaryEnd na03 from by decide+kernel) <|
 nextOrdinaryEnd (i:=b1_11) (show OrdinaryEnd na1c from by decide+kernel) <|
 nextOrdinaryEnd (i:=b1_12) (show OrdinaryEnd na1l from by decide+kernel) <|
 (by simp)
theorem ordinaryEndBand2:∀i∈Settlement.lane 2,OrdinaryEnd (venue 2 i):=
 nextOrdinaryEnd (i:=b2_0) (show OrdinaryEnd na0n from by decide+kernel) <|
 nextOrdinaryEnd (i:=b2_1) (show OrdinaryEnd na04 from by decide+kernel) <|
 nextOrdinaryEnd (i:=b2_2) (show OrdinaryEnd na1d from by decide+kernel) <|
 nextOrdinaryEnd (i:=b2_3) (show OrdinaryEnd na1m from by decide+kernel) <|
 nextOrdinaryEnd (i:=b2_4) (show OrdinaryEnd na1u from by decide+kernel) <|
 nextOrdinaryEnd (i:=b2_5) (show OrdinaryEnd na05 from by decide+kernel) <|
 nextOrdinaryEnd (i:=b2_6) (show OrdinaryEnd na1e from by decide+kernel) <|
 nextOrdinaryEnd (i:=b2_7) (show OrdinaryEnd na1n from by decide+kernel) <|
 nextOrdinaryEnd (i:=b2_8) (show OrdinaryEnd na1v from by decide+kernel) <|
 nextOrdinaryEnd (i:=b2_9) (show OrdinaryEnd na06 from by decide+kernel) <|
 nextOrdinaryEnd (i:=b2_10) (show OrdinaryEnd na1f from by decide+kernel) <|
 (by simp)
theorem ordinaryEndBand3:∀i∈Settlement.lane 3,OrdinaryEnd (venue 3 i):=
 nextOrdinaryEnd (i:=b3_0) (show OrdinaryEnd na0m from by decide+kernel) <|
 nextOrdinaryEnd (i:=b3_1) (show OrdinaryEnd na1w from by decide+kernel) <|
 nextOrdinaryEnd (i:=b3_2) (show OrdinaryEnd na07 from by decide+kernel) <|
 nextOrdinaryEnd (i:=b3_3) (show OrdinaryEnd na1g from by decide+kernel) <|
 nextOrdinaryEnd (i:=b3_4) (show OrdinaryEnd na1o from by decide+kernel) <|
 nextOrdinaryEnd (i:=b3_5) (show OrdinaryEnd na0Y from by decide+kernel) <|
 nextOrdinaryEnd (i:=b3_6) (show OrdinaryEnd na08 from by decide+kernel) <|
 nextOrdinaryEnd (i:=b3_7) (show OrdinaryEnd na1h from by decide+kernel) <|
 nextOrdinaryEnd (i:=b3_8) (show OrdinaryEnd na1p from by decide+kernel) <|
 nextOrdinaryEnd (i:=b3_9) (show OrdinaryEnd na0Z from by decide+kernel) <|
 nextOrdinaryEnd (i:=b3_10) (show OrdinaryEnd na09 from by decide+kernel) <|
 nextOrdinaryEnd (i:=b3_11) (show OrdinaryEnd na1i from by decide+kernel) <|
 nextOrdinaryEnd (i:=b3_12) (show OrdinaryEnd na1q from by decide+kernel) <|
 (by simp)
theorem ordinaryEndBand4:∀i∈Settlement.lane 4,OrdinaryEnd (venue 4 i):=
 nextOrdinaryEnd (i:=b4_0) (show OrdinaryEnd na00 from by decide+kernel) <|
 (by simp[Iris71.Certificate.Corridor.lane4])
theorem ordinaryEndAt{k:ℕ}(hk:k≤4){i:Bin}(hi:i∈Settlement.lane k):
  OrdinaryEnd (venue k i):=by
 interval_cases k
 · exact ordinaryEndBand0 i hi
 · exact ordinaryEndBand1 i hi
 · exact ordinaryEndBand2 i hi
 · exact ordinaryEndBand3 i hi
 · exact ordinaryEndBand4 i hi
end Iris71.Certificate.Corridor.Auction
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Port
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Iris71.Dual Iris71.Geo.Radial
open scoped Classical
variable{P:Ideal R}{F:R}{r:Ticket}{d:ℕ}{N:ℚ}
variable{g:Decoders}{w:K}{t Γ:Finset K}{h m:ℕ}{H:Raw}
set_option maxHeartbeats 9000000
set_option maxRecDepth 38000
abbrev currents:ℕ→ Sea.Mode
 | 0=>rowMode0
 | 1=>rowMode1
 | 2=>rowMode2
 | 3=>rowMode3
 | _=>rowMode4
def finish:ℕ→ℕ
 | 0=>1256
 | 1=>1208
 | 2=>1128
 | 3=>1747
 | _=>5547
def Received(k:ℕ)(j:ℕ):=
 ∃u tilt, @Sea.verify (currents k) (decide (k=0)) ((desk k).book.row j) u tilt (finish k)=true
theorem receipts{k j:ℕ}(hk:k≤4)(hj:j<(desk k).book.size):Received k j:=by
 interval_cases k
 · exact⟨note0 j,decide (cap0_9 j=1),allN_eq.mp paid0 j hj⟩
 · exact⟨note1 j,tilt1 j,allN_eq.mp paid1 j hj⟩
 · exact⟨note2 j,tilt2 j,allN_eq.mp paid2 j hj⟩
 · exact⟨note3 j,decide (cap3_9 j=1),allN_eq.mp paid3 j hj⟩
 · exact⟨note4 j,decide (cap4_9 j=1),allN_eq.mp paid4 j hj⟩
theorem rate_five{a b A B:ℕ}(peak:Bool)(ha:a≤A)(hb:b≤B):
  Quintic.Catalog.charge peak a b≤Quintic.Catalog.charge peak A B:=by
 cases peak<;>unfold Quintic.Catalog.charge<;>split_ifs<;>omega
theorem fee {k j : ℕ} (hk : k ≤ 4) (hj : j < (desk k).book.size)
    (site : @Sea.Site (currents k) g w t (h-(currents k).shift))
    (hi : h-(currents k).shift ≤ finish k)
    (main : Quintic.Catalog.mainBand h m = decide (k = 0))
    (pr : Quintic.Catalog.Price5 g w t h m)
    (sub : Γ ⊆ t) (hon : On g w P Γ)
    (p : PlaneLaw P F 1) (v : InGraph P F H) (lt : TwoLight P)
    (cov : ((desk k).book.row j).covers (planeX F) (planeY F) (planeA F) (planeB F))
    (hn : 0 ≤ N) (hu : N ≤ 265) (hc : N*Census.scale ≤ Γ.card)
    (q₄ : planeX F = 4 → planeY F = 1 → planeB F ≤ 30 →
       Γ.card ≤ 392000*(2130706433*planeB F+30100))
    (q₃ : 3 ≤ planeY F → 0 < tinyFee (planeX F) (planeY F) →
       Γ.card ≤ smallCost (currents k).start (planeX F) (planeY F) (planeB F)) :
    N ≤ val ((desk k).book.row j).rate := by
  letI : Sea.Mode := currents k
  obtain ⟨u,tilt,ok⟩ := receipts hk hj
  obtain ⟨hx,hy,ha,ha',hb,hb'⟩ := cov
  have use (c : ((desk k).book.row j).validSea (currents k).start (finish k)) :
      N ≤ val ((desk k).book.row j).rate :=
    c site site.2.2.2.1 hi sub hon p v lt hx hy ha ha' hb hb' hn hu hc q₄ q₃
  simp only [Sea.verify,Bool.or_eq_true] at ok
  rcases ok with (ok|ok)|ok
  · exact use (Sea.easy_valid ok)
  · obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := of_decide_eq_true ok
    have c := pr sub (hx.trans h₁) (hy.trans h₂) (h₃.trans_le ha) (ha'.trans h₄)
      (h₅.trans_le hb) (hb'.trans h₆) hon p v lt
    rw [main] at c
    have hr := (Nat.mul_le_mul_right 10000000 (rate_five (decide (k = 0)) ha' hb')).trans h₇
    apply Sea.easy_scale hc
    exact c.le.trans (by rw [show 100000000000000 = 10000000*10000000 by decide,← mul_assoc]
                         exact Nat.mul_le_mul_right _ hr)
  split at ok
  · exact use (Sea.Cue.tilt_valid (Sea.trim_price Sea.wide_price)
      (Sea.bad_price Sea.wide_price) Sea.donor_price ok)
  exact use (Sea.Cue.valid (Sea.order_price Sea.wide_price)
    (Sea.bad_price Sea.wide_price) Sea.donor_price ok)
open Atlas71.Physical.Mixed.Numeric
theorem sailing(pk:nae0 g w t h)(hl:1075≤h)(hu:h≤5547)
  (hm:m≤h)(lf:CommonLift g w t h m):
  let k:=Atlas71.Physical.Mixed.Numeric.band h m
  let z:=currents k
  @Sea.Site z g w t (h-z.shift)∧h-z.shift≤finish k ∧
  Quintic.Catalog.mainBand h m=decide (k=0) ∧
  (z.start=1748→((na0i k:ℚ)/1000)<1595/100):=by
 let k:=Atlas71.Physical.Mixed.Numeric.band h m
 let z:=currents k
 obtain⟨clear,lf⟩:=lf
 have ht:z.shift≤h:=z.small.trans (by omega)
 have hh:=Nat.sub_add_cancel ht
 have a:z.start≤h-z.shift∧h-z.shift≤finish k ∧
   2*h+m≤3*(h-z.shift)∧3*(h-z.shift)≤z.tip+(h-z.shift) ∧
   47284+h≤z.tip+(h-z.shift)+2*m ∧
   Quintic.Catalog.mainBand h m=decide (k=0)∧(z.start=1748→k=4):=by
  have hk:k≤4:=by unfold k Atlas71.Physical.Mixed.Numeric.band;split_ifs<;>decide
  have hw:k=Atlas71.Physical.Mixed.Numeric.band h m:=rfl
  unfold z
  generalize k=n at hk hw ⊢
  unfold Atlas71.Physical.Mixed.Numeric.band at hw
  unfold Quintic.Catalog.mainBand
  interval_cases n
  · change 1212≤h-0∧h-0≤1256∧2*h+m≤3*(h-0) ∧
     3*(h-0)≤45468+(h-0)∧47284+h≤45468+(h-0)+2*m ∧
     decide (h≤1256∧908≤ m)=decide (0=0)∧(1212=1748→0=4)
    split_ifs at hw<;>norm_num at hw<;>norm_num<;>omega
  · change 1117≤h-48∧h-48≤1208∧2*h+m≤3*(h-48) ∧
     3*(h-48)≤45746+(h-48)∧47284+h≤45746+(h-48)+2*m ∧
     decide (h≤1256∧908≤ m)=decide (1=0)∧(1117=1748→1=4)
    split_ifs at hw<;>norm_num at hw<;>norm_num<;>omega
  · change 947≤h-128∧h-128≤1128∧2*h+m≤3*(h-128) ∧
     3*(h-128)≤47412+(h-128)∧47284+h≤47412+(h-128)+2*m ∧
     decide (h≤1256∧908≤ m)=decide (2=0)∧(947=1748→2=4)
    split_ifs at hw<;>norm_num at hw<;>norm_num<;>omega
  · change 1257≤h-0∧h-0≤1747∧2*h+m≤3*(h-0) ∧
     3*(h-0)≤47284+(h-0)∧47284+h≤47284+(h-0)+2*m ∧
     decide (h≤1256∧908≤ m)=decide (3=0)∧(1257=1748→3=4)
    split_ifs at hw<;>norm_num at hw<;>norm_num<;>omega
  · change 1748≤h-0∧h-0≤5547∧2*h+m≤3*(h-0) ∧
     3*(h-0)≤47284+(h-0)∧47284+h≤47284+(h-0)+2*m ∧
     decide (h≤1256∧908≤ m)=decide (4=0)∧(1748=1748→4=4)
    split_ifs at hw<;>norm_num at hw<;>norm_num<;>omega
 obtain⟨ha,hb,hc,hd,he,hf,hg⟩:=a
 refine⟨⟨hh.symm ▸ pk,by omega,by omega,ha,by have:=z.small;omega,?_⟩,hb,hf,?_⟩
 · rw[hh]
   exact lf _ _ hc hd he
 intro hs
 change (na0i k:ℚ)/1000<_
 rw[hg hs]
 norm_num[na0i]
end Iris71.Certificate.Corridor.Auction.Port
end
noncomputable section
namespace Iris71.Certificate.Corridor.Section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual Iris71.Geo.Radial
section
open scoped Classical
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}{E:ℚ}{b:QuotePanel}
variable{g:Decoders}{w:K}{t Γ:Finset K}{h:ℕ}{H:Raw}
set_option maxHeartbeats 7000000
set_option maxRecDepth 38000
namespace Live72
variable(q:Live72 g w t Γ h P r)
include q
theorem tiny72(p:PlaneLaw P F d)(v:InGraph P F H)
  (ha:planeA F≤11000)(hb:1≤planeB F)
  (hp:0<tinyFee (planeX F) (planeY F)):
  Γ.card≤Quartz72.Pressure.Tiny.whole (planeX F) (planeY F)
   (2130706433*planeB F+11010+2000000*planeY F):=by
 obtain⟨G,l⟩:=Slope.represent v.lift v.proportional p q.cover
 obtain⟨_,_,_,_,_,u⟩:=q.na0T
 have hs:Quartz72.Pressure.Tiny.Small (Quartz72.jetDegree G) (MvPolynomial.degreeOf 1 G):=by
  change Quartz72.Pressure.Tiny.Small (Quartz71.jetDegree G) _
  rw[l.width,l.slope]
  unfold Quartz72.Pressure.Tiny.Small
  unfold tinyFee at hp
  split at hp<;>omega
 have hc:=Quartz72.Pressure.Tiny.direct Iris71.Line.line_law u q.subset l.irred hs
  (l.first.trans_le ha) hb l.second.le l.samples
 have he:Quartz72.jetDegree G=planeX F:=l.width
 rw[he,l.slope] at hc
 exact hc
theorem ne8d(p:PlaneLaw P F d)(v:InGraph P F H)(ha:planeA F≤11000)
  (hb:1≤planeB F)(hx:planeX F=4)(hy:planeY F=1):
  Γ.card≤392000*(2130706433*planeB F+30100):=by
 obtain⟨G,l⟩:=Slope.represent v.lift v.proportional p q.cover
 obtain⟨_,_,_,_,_,u⟩:=q.na0T
 exact u.quartic q.subset l.irred (l.width.trans_le hx.le) (l.slope.trans hy)
  (l.first.trans_le (ha.trans Dp)) (l.second.symm ▸ hb) l.second.le l.samples
theorem more72(hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d)(v:InGraph P F H)
  (a:Fence72 r P E)(ha:planeA F≤11000)(hb:1≤planeB F)
  (hy:planeY F=2):4≤planeX F:=by
 by_contra! hx
 have ht:=p.xy
 have hs:0<tinyFee (planeX F) (planeY F):=by
  rw[hy]
  rcases (show planeX F=2∨planeX F=3 by omega) with H|H<;>rw[H]<;>decide
 have hc:=q.tiny72 p v ha hb hs
 rw[hy] at hc
 have h₀:Γ.card≤14356*(2130706433*planeB F+11010+2000000*2)+1024:=hc
 have he:=q.count.trans (Nat.cast_le (α:=ℚ) |>.mpr h₀)
 have hh:=q.high
 norm_num[Settlement.scale,Dual.val,Dual.unit,rat] at he hh
 obtain⟨hg,hb',_⟩:=a.floors hv p
 have hf:2≤Plane.fee θ (planeX F) (planeY F):=
  (show(2:ℚ)≤planeY F by exact_mod_cast hy.ge).trans (Dual.slope.le_fee (by exact_mod_cast ht))
 have hf':=mul_le_mul_of_nonneg_left hf (show 0≤E by linarith only[a.size])
 have hm:=(Nat.cast_nonneg (α:=ℚ) (planeB F))
 have h₁:=mul_le_mul_of_nonneg_right a.size hm
 unfold Port.height floorG at hb'
 norm_num[Plane.a,θ,Lines.B] at hb'
 unfold θ at hf'
 rcases a.wide with hw|hw
 · have h₂:=mul_le_mul_of_nonneg_right hw hm
   linarith only[hh,he,hb',hf',h₂,hw,hm]
 by_cases h:18≤planeB F
 · have h₂:=hw.2.2.2 (p.front (by omega) (.inl ⟨by omega,h⟩))
   linarith only[hh,he,hb',hf',h₁,h₂,a.size]
 have h₂:(planeB F:ℚ)<18:=by exact_mod_cast Nat.lt_of_not_ge h
 linarith only[hh,he,hb',hf',h₁,h₂,a.size,hm]
theorem na7s(tot:264940000000000000=t.card):0≤r.N∧r.N≤265:=by
 have h₁:=(mul_nonneg (val_nn _) q.degrees.2.2.1).trans q.high.le
 have h₂:=q.count.trans (Nat.cast_le (α:=ℚ) |>.mpr (Finset.card_le_card q.subset))
 rw[←tot] at h₂
 norm_num[Settlement.scale] at h₂
 exact⟨h₁,by linarith only[h₂]⟩
end Live72
theorem Fence72.byProbe{k:ℕ}(f:Fence72 r P E)(q:Live72 g w t Γ h P r)
  (hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d)
  (hy:1≤planeY F)(hx:planeY F=1→4≤planeX F)(hn:ParentProbe P F)
  (cfg:Edge72.Pass k b)(tune:Tuning72 b.sheet.law.phase h):
  Live72.naP9 b P r:=by
 have hc:b.sheet.law.phase.L≤72936:=cfg.1.1.trans Dp
 have hh:=q.degrees.2.2.1
 rcases f.proper hv p hy hx hn q.data tune hc q.subset q.cover q.count q.high with ha|⟨hv,hb⟩
 · refine⟨.base,trivial,by simp,.small (.front rfl ?_)⟩
   intro x h
   change r.H≤x at h
   have h₁:val 8400*(r.H+35)≤val b.sheet.law.phase.proper*(x+35):=
    mul_le_mul (val_le.mpr cfg.2.1) (by linarith only[h]) (by linarith only[hh]) (val_nn _)
   exact ha.trans (mul_le_mul_of_nonneg_right (h₁.trans (le_max_right ..)) hh)
 have hl (x:ℚ) (h:r.H≤x):
   r.N≤b.sheet.law.phase.curveFee x*r.H:=by
  exact(hb x h).trans (mul_le_mul_of_nonneg_right
   (mul_le_mul_of_nonneg_right (val_le.mpr cfg.2.2.1) (sq_nonneg _)) hh)
 rcases hv with hv|hv
 · exact⟨.full,hv,by simp,.small (.proper (.inr rfl) (fun x _ hx=>hl x hx))⟩
 exact⟨.front,hv,by simp,.small (.proper (.inl rfl) (fun x _ hx=>hl x hx))⟩
theorem Fence72.last{k:ℕ}(cfg:Edge72.Pass k b)(last:Ends72 b)
  (o:OpenGroup b r)(cap:Live72.naW2 b P r)
  (hk:k=4):
  r.H≤207∧r.J≤207∧(Iris71.Geo.Classified .full P→ r.G≤75) ∧
   (Iris71.Geo.Classified .front P→ r.H≤64):=by
 have ht:=o.2.1.le.trans (val_le.mpr last.1)
 obtain⟨hc,hg,hh⟩:=cfg.2.2.2 hk
 have u:=cap .base trivial (by simp) _ le_rfl ht
 have c:=(val_le.mpr hc).trans (show Dual.val (207*unit)≤207 by norm_num[Dual.val,unit,rat])
 refine⟨u.2.2.2.2.2.1.trans c,u.2.2.2.2.2.2.trans c,fun h=> ?_,fun h=> ?_⟩
 · exact(cap .full h (by simp) _ le_rfl ht).1.trans
    ((val_le.mpr hg).trans (by norm_num[Dual.val,unit,rat]))
 exact(cap .front h (by simp) _ le_rfl ht).2.1.trans
  ((val_le.mpr hh).trans (by norm_num[Dual.val,unit,rat]))
theorem Fence72.cutoff(f:Fence72 r P E)(hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d)
  (hy:3≤planeY F)(hs:E<1595/100):planeB F≤120:=by
 by_contra! hb
 have hx:=p.xy
 have h₀:=(f.wide.resolve_left hs.not_ge).2.2.2 (p.front (by omega) (.inl ⟨by omega,by omega⟩))
 have h₁:=(f.floors hv p).2.1
 have h₂:=Dual.slope.le_fee (x:=(planeX F:ℚ)) (y:=planeY F) (by exact_mod_cast hx)
 have h₃:=mul_le_mul_of_nonneg_left
  ((show(3:ℚ)≤planeY F by exact_mod_cast hy).trans h₂) (show 0≤E by linarith only[f.size])
 have h₄:=mul_le_mul_of_nonneg_left (show(120:ℚ)<planeB F by exact_mod_cast hb).le
  (show 0≤E by linarith only[f.size])
 unfold Port.height floorG at h₁
 norm_num[Plane.a,θ,Lines.B] at h₁
 unfold θ at h₃
 linarith only[h₀,h₁,h₃,h₄,f.size]
end
section
open Atlas71.Physical.Mixed.Numeric
open scoped Classical
variable{P:Ideal R}{F:R}{r:Entry}{i:Bin}
variable{g:Decoders}{w:K}{t Γ:Finset K}{h m:ℕ}{H:Raw}
set_option maxHeartbeats 6000000
set_option maxRecDepth 38000
theorem Live72.lastGraph (q : Live72 g w t Γ h P r)
    (f : Fence72 r P ((Port.na0i (Atlas71.Physical.Mixed.Numeric.band h m):ℚ)/1000))
    (hk : Atlas71.Physical.Mixed.Numeric.band h m ≤ 4) (hi : i ∈ Settlement.lane (Atlas71.Physical.Mixed.Numeric.band h m))
    (hm : m ≤ h) (tot : 264940000000000000 = t.card)
    (pr : Quintic.Catalog.Price5 g w t h m) (lf : CommonLift g w t h m)
    (pay : na2w (venue (Atlas71.Physical.Mixed.Numeric.band h m) i) P r)
    (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F 1)
    (hy : 1 ≤ planeY F) (hx : planeY F = 1 → 4 ≤ planeX F) (v : InGraph P F H) :
    Live72.naP9 (venue (Atlas71.Physical.Mixed.Numeric.band h m) i) P r := by
  have lt : TwoLight P := f.par.light
  obtain ⟨ha,hb⟩ := Radial.seed_positive p v lt hy
  obtain ⟨_,ha',hb',_⟩ := f.bound hv p hy
  have hx' (ht : planeY F ≤ 2) : 4 ≤ planeX F := by
    by_cases h : planeY F = 1
    · exact hx h
    exact q.more72 hv p v f ha' hb (by omega)
  obtain ⟨hl,hu⟩ := q.na7s tot
  apply f.voted hv p hy hx' hb pay
  apply Port.Panel.locate (Port.prices hk hi) hy p.xy hx' ha ha' hb hb' hu
  intro j hj cov
  obtain ⟨site,top,main,hs⟩ := Port.sailing q.data q.span.low q.span.high hm lf
  refine Port.fee hk hj site top main pr q.subset q.cover p v lt cov hl hu q.count
    (fun hl hh _ => q.ne8d p v ha' hb hl hh) ?_
  intro hl hf
  unfold smallCost
  rw [min_eq_left (by split
                      next h => exact f.cutoff hv p hl (hs h)
                      exact hb')]
  exact q.tiny72 p v ha' hb hf
theorem Live72.axisRoute(q:Live72 g w t Γ h P r)
  (axis:isAxis P=true)
  (f:Fence72 r P ((Port.na0i (Atlas71.Physical.Mixed.Numeric.band h m):ℚ)/1000))
  (hk:Atlas71.Physical.Mixed.Numeric.band h m≤4)(hi:i∈Settlement.lane (Atlas71.Physical.Mixed.Numeric.band h m))
  (hm:m≤h)(tot:264940000000000000=t.card)
  (pr:Quintic.Catalog.Price5 g w t h m)(lf:CommonLift g w t h m)
  (pay:na2w (venue (Atlas71.Physical.Mixed.Numeric.band h m) i) P r)
  (tune:Tuning72 (venue (Atlas71.Physical.Mixed.Numeric.band h m) i).sheet.law.phase h):
  Live72.naP9 (venue (Atlas71.Physical.Mixed.Numeric.band h m) i) P r:=by
 obtain⟨hv,F,d,p⟩:=q.plane
 have hc:=q.cuts hv p
 obtain⟨hy,hx⟩:=hc.2.2.2.2.2.1 axis
 have hx₀:planeX F<p7000:=by
  exact_mod_cast (hc.1.trans (mul_le_mul_of_nonneg_left q.degrees.2.1 (by norm_num))).trans_lt
   (show(4:ℚ)*2920<p7000 by norm_num[p7000])
 rcases p.branch f.par.prime (p.xy.trans_lt hx₀) with hn|⟨H,v⟩
 · exact f.byProbe q hv p hy hx hn (Edge72.edgeAt hk hi).2 tune
 have he:=p.degree_one f.par.prime f.par.size ((v.lift.fits p.free).polar p.xy hy) v.graph.law v.graph.live
 subst d
 exact q.lastGraph f hk hi hm tot pr lf pay hv p hy hx v
end
end Iris71.Certificate.Corridor.Section
end
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
open Iris71.Geo Iris71.Certificate
open Atlas71.Multi Iris71 Iris71.Geo Iris71.Dual
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open Iris71.Certificate.Corridor.Section.Live72
open scoped Classical
set_option maxHeartbeats 11000000
set_option maxRecDepth 40000
theorem axisGrades:nc69:=by
 intro g w t h m N rows i j s cut sel
 let C:=(panel h m).cost h*1000
 let Δ:=keepOnly N C i t cut
 let plan:=naH0 h m s.high
 let E:ℚ:=(panel h m).slope/1000
 have ht:median<value i.stop:=lt_of_eq_of_lt
  (show median=Settlement.mid by norm_num[median,Settlement.mid,value,Iris71.Certificate.rat]) s.safe.2.2.1
 have keep:=sel.keep ht
 have q:Regular N C i j g w t Δ cut:=⟨sel,ht,keep.sub,keep.ok⟩
 obtain⟨hm,c,hc,ready⟩:=bandService h m s.high
 have hk:band h m≤4:=by unfold Atlas71.Physical.Mixed.Numeric.band;split_ifs<;>decide
 have eq:((Port.na0i (band h m):ℚ)/1000)=E:=by
  unfold E Atlas71.Physical.Mixed.Numeric.panel Atlas71.Physical.Mixed.Numeric.band
  split_ifs<;>rfl
 have he:10751/1000≤E:=by
  rw[←eq]
  generalize band h m=k at hk ⊢
  interval_cases k<;>norm_num[Port.na0i]
 have hw (hn:band h m≠4):1595/100≤E:=by
  rw[←eq]
  generalize band h m=k at hk hn ⊢
  interval_cases k<;>norm_num[Port.na0i]
  exact(hn rfl).elim
 have loc:=s.sel.located.row
 have hq:=quoted_at hk loc
 have a:=audited hk loc
 have u:=ready i loc
 have cfg:=(Edge72.edgeAt hk loc).2
 have last:=endsAt hk loc
 intro _ _ _ P hp _ hn ho live cap axis
 let r:=postedRow N C i plan.terms Δ cut P
 have lid:=lids last ho cap
 have sharp (hc:Iris71.Geo.Classified .full P):r.G≤365:=by
  have htick:=ho.2.1.le.trans (val_le.mpr last.1)
  have hu:=cap .full hc (by simp) _ le_rfl htick
  exact hu.1.trans ((val_le.mpr (ordinaryEndAt hk loc)).trans
   (by norm_num[Dual.val,Dual.unit,Iris71.Certificate.rat]))
 have f:Fence72 r P E:=by
  refine⟨?_,he,?_,?_,?_,live.left,live.right,?_,sharp,lid.front,lid.back⟩
  · simpa only[axis] using live.parent
  · simp only[r,postedRow,registerRow,ite_eq_right hn,axis]
    rfl
  · simp only[r,postedRow,registerRow,ite_eq_right hn,axis]
    change E*degreeI P=4*Lines.B*(E*(degreeG P/2+degreeI P/(4*Lines.B))-E*degreeG P/2)
    norm_num[Lines.B];ring
  · simp only[r,postedRow,registerRow,ite_eq_right hn,axis]
    change E*degreeJ P=4*Lines.A*(E*(degreeG P/2+degreeJ P/(4*Lines.A))-E*degreeG P/2)
    norm_num[Lines.A];ring
  by_cases hd:band h m=4
  · exact .inr (Fence72.last cfg last ho cap hd)
  exact .inl (hw hd)
 have pay:na2w (venue (band h m) i) P r:=by
  intro F d p hy b hx hz
  have hi:=(live.na7s s.count).1
  apply(q.batch (D:=plan.terms) s.sel hp).payPlane s.sel u.1 hc (by have:=s.low;omega) s.high s.data
   ⟨hq.ceiling,hq.sheet,hq.stop,a.1,a.2.1,a.2.2,u.2,hq.verified⟩ hm cfg.1 hi _ p hy hx hz
  intro J hj
  exact((Finset.mem_filter.mp hj).2:seating N C i J=P) ▸ (seated N C i J).cover
 have hjet:=na55 hc
 have hjFrame:=na56 hc
 obtain⟨_,_,h₁,h₂,h₃⟩:=u.1
 exact live.axisRoute axis (eq.symm ▸ f) hk loc s.simple s.count s.five.1 s.five.2 pay
  ⟨by have:=s.low;omega,s.high,by omega,by omega,by omega⟩
theorem finalShape:na61:=shapeByGrades nqQ1 axisGrades
end Atlas71.Physical.Mixed.Numeric
end
noncomputable section
namespace Iris71.Certificate.Corridor.Auction.Port.Peak
set_option autoImplicit false
open Iris71.Geo Iris71.Geo.Radial Iris71.Dual Iris71.Certificate.Corridor.Auction.Peak
variable{x y a k:ℕ}{N:ℚ}
set_option maxHeartbeats 36000000
set_option maxRecDepth 36000
theorem coastReach{r:Ticket}{n path:ℕ}
  (h:traverse (fun j=>test (Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j) r 14875 &&
   decide (visible (flagsPeak j) r∧n+2≤(Iris71.Certificate.Corridor.Auction.Peak.boundsPeak j).tick))
    16 (rootOf 7) path=true)
  (hy:1≤y)(hx:y≤x)(he:x+2*y=n)
  (hl:18≤n)(hu:n≤22)
  (ht:r.x+2*r.y=n)(hr:6≤r.x)(hq:r.y≤y)
  (ha:r.al≤a)(hb:r.bl≤k)(hn:N≤val r.rate):
  CoveredPeak x y a k N:=by
 obtain⟨i,hp,hc⟩:=traverse_ok h
 obtain⟨hc,hh⟩:=Bool.and_eq_true_iff.mp hc
 obtain⟨hf,hh⟩:=of_decide_eq_true hh
 have b:=(test.sound hc).1
 refine⟨7,i,by decide,by decide,hp,
  b.relax (by positivity) ?_ ?_ ha hb hn (.inr (.inr ?_)),?_⟩
 · rw[b.cls]
   have hx₀:x≥6:=by omega
   simp only[family,hr,hx₀,or_true,if_true]
 · rw[fee_num,fee_num]
   apply div_le_div_of_nonneg_right _ (by norm_num)
   exact_mod_cast (show numeratorF r.x r.y≤numeratorF x y by unfold numeratorF;omega)
 · apply le_trans _ (Nat.cast_le.mpr hh)
   rw[fee_num]
   have hv:numeratorF x y≤(n+1)*28896:=by unfold numeratorF;omega
   have hp:=Nat.cast_le (α:=ℚ) |>.mpr hv
   norm_num[θ]
   push_cast at hp
   linarith only[hp]
 obtain⟨f₁,f₂,f₃,f₄⟩:=hf
 refine⟨fun h=>(f₁ h).trans ha,?_,?_,AxisFloor.mono f₄ (by omega) hb⟩
 · intro h
   have he:=f₂ h
   exact⟨hy,by omega⟩
 · intro h
   have he:=f₃ h
   omega
theorem remote(hy:1≤y)(hx:y≤x)
  (ha:1≤a)(hb:1≤k)(hn:N≤265)
  (hout:¬(x+2*y≤18∧y≤5))(hc:CoastAllowance x y a k N):CoveredPeak x y a k N:=by
 have hf:family x y k=Family.full:=by
  unfold family
  rw[ite_eq_left (by omega:y≥2∨x≥6)]
 by_cases ht18:x+2*y≤18
 · have he:x+2*y=18:=by omega
   have h₀:18=18→y=6:=by omega
   by_cases c12:k≤12
   · have kp:k≤coastHigh 18:=by change k≤46;omega
     have paid:=hc 18 he Dp Dp h₀ kp (by omega)
     have hr:N≤val 16843568534:=by simpa[coastRate,c12] using paid
     exact coastReach (n:=18) (r:=nb2y) njw4 hy hx he
      Dp Dp Dp Dp (show 6≤y by omega)
      (show 1≤a by omega) (show 1≤k by omega) hr
   by_cases c24:k≤24
   · have kp:k≤coastHigh 18:=by change k≤46;omega
     have paid:=hc 18 he Dp Dp h₀ kp (by omega)
     have hr:N≤val 19732736656:=by simpa[coastRate,c12,c24] using paid
     exact coastReach (n:=18) (r:=nb2z) njw5 hy hx he
      Dp Dp Dp Dp (show 6≤y by omega)
      (show 1≤a by omega) (show 13≤k by omega) hr
   by_cases c32:k≤32
   · have kp:k≤coastHigh 18:=by change k≤46;omega
     have paid:=hc 18 he Dp Dp h₀ kp (by omega)
     have hr:N≤val 22845630061:=by simpa[coastRate,c12,c24,c32] using paid
     exact coastReach (n:=18) (r:=nb2A) njw6 hy hx he
      Dp Dp Dp Dp (show 6≤y by omega)
      (show 1≤a by omega) (show 25≤k by omega) hr
   by_cases c46:k≤46
   · have kp:k≤coastHigh 18:=by change k≤46;omega
     have paid:=hc 18 he Dp Dp h₀ kp (by omega)
     have hr:N≤val 23480978125:=by simpa[coastRate,c12,c24,c32,c46] using paid
     exact coastReach (n:=18) (r:=nb2B) njw7 hy hx he
      Dp Dp Dp Dp (show 6≤y by omega)
      (show 1≤a by omega) (show 33≤k by omega) hr
   by_cases c60:k≤60
   · have hr:N≤val 26500000000:=hn.trans (by norm_num[Iris71.Dual.val,rat,unit])
     exact coastReach (n:=18) (r:=nb2C) njw8 hy hx he
      Dp Dp Dp Dp (show 6≤y by omega)
      (show 1≤a by omega) (show 47≤k by omega) hr
   have hr:N≤val 26500000000:=hn.trans (by norm_num[Iris71.Dual.val,rat,unit])
   exact coastReach (n:=18) (r:=nb2D) njw9 hy hx he
    Dp Dp Dp Dp (show 6≤y by omega)
    (show 1≤a by omega) (show 61≤k by omega) hr
 by_cases ht19:x+2*y≤19
 · have he:x+2*y=19:=by omega
   have h₀:19=18→y=6:=by omega
   by_cases c6:k≤6
   · have kp:k≤coastHigh 19:=by change k≤48;omega
     have paid:=hc 19 he Dp Dp h₀ kp (by omega)
     have hr:N≤val 15941148320:=by simpa[coastRate,c6] using paid
     exact coastReach (n:=19) (r:=nb2E) njx0 hy hx he
      Dp Dp Dp Dp (show 1≤y by omega)
      (show 1≤a by omega) (show 1≤k by omega) hr
   by_cases c15:k≤15
   · have kp:k≤coastHigh 19:=by change k≤48;omega
     have paid:=hc 19 he Dp Dp h₀ kp (by omega)
     have hr:N≤val 18630708729:=by simpa[coastRate,c6,c15] using paid
     exact coastReach (n:=19) (r:=nb2F) njx1 hy hx he
      Dp Dp Dp Dp (show 1≤y by omega)
      (show 1≤a by omega) (show 7≤k by omega) hr
   by_cases c30:k≤30
   · have kp:k≤coastHigh 19:=by change k≤48;omega
     have paid:=hc 19 he Dp Dp h₀ kp (by omega)
     have hr:N≤val 22995134040:=by simpa[coastRate,c6,c15,c30] using paid
     exact coastReach (n:=19) (r:=nb2G) njx2 hy hx he
      Dp Dp Dp Dp (show 1≤y by omega)
      (show 1≤a by omega) (show 16≤k by omega) hr
   by_cases c48:k≤48
   · have kp:k≤coastHigh 19:=by change k≤48;omega
     have paid:=hc 19 he Dp Dp h₀ kp (by omega)
     have hr:N≤val 24342933193:=by simpa[coastRate,c6,c15,c30,c48] using paid
     exact coastReach (n:=19) (r:=nb2H) njx3 hy hx he
      Dp Dp Dp Dp (show 1≤y by omega)
      (show 1≤a by omega) (show 31≤k by omega) hr
   have hr:N≤val 26500000000:=hn.trans (by norm_num[Iris71.Dual.val,rat,unit])
   exact coastReach (n:=19) (r:=nb2I) njx4 hy hx he
    Dp Dp Dp Dp (show 1≤y by omega)
    (show 1≤a by omega) (show 49≤k by omega) hr
 by_cases ht20:x+2*y≤20
 · have he:x+2*y=20:=by omega
   have h₀:20=18→y=6:=by omega
   by_cases c8:k≤8
   · have kp:k≤coastHigh 20:=by change k≤39;omega
     have paid:=hc 20 he Dp Dp h₀ kp (by omega)
     have hr:N≤val 17446158568:=by simpa[coastRate,c8] using paid
     exact coastReach (n:=20) (r:=nb2J) njx5 hy hx he
      Dp Dp Dp Dp (show 1≤y by omega)
      (show 1≤a by omega) (show 1≤k by omega) hr
   by_cases c20:k≤20
   · have kp:k≤coastHigh 20:=by change k≤39;omega
     have paid:=hc 20 he Dp Dp h₀ kp (by omega)
     have hr:N≤val 22888612940:=by simpa[coastRate,c8,c20] using paid
     exact coastReach (n:=20) (r:=nb2K) njx6 hy hx he
      Dp Dp Dp Dp (show 1≤y by omega)
      (show 1≤a by omega) (show 9≤k by omega) hr
   by_cases c39:k≤39
   · have kp:k≤coastHigh 20:=by change k≤39;omega
     have paid:=hc 20 he Dp Dp h₀ kp (by omega)
     have hr:N≤val 23738996330:=by simpa[coastRate,c8,c20,c39] using paid
     exact coastReach (n:=20) (r:=nb2L) njx7 hy hx he
      Dp Dp Dp Dp (show 1≤y by omega)
      (show 1≤a by omega) (show 21≤k by omega) hr
   have hr:N≤val 26500000000:=hn.trans (by norm_num[Iris71.Dual.val,rat,unit])
   exact coastReach (n:=20) (r:=nb2M) njx8 hy hx he
    Dp Dp Dp Dp (show 1≤y by omega)
    (show 1≤a by omega) (show 40≤k by omega) hr
 by_cases ht21:x+2*y≤21
 · have he:x+2*y=21:=by omega
   have h₀:21=18→y=6:=by omega
   by_cases high:9301≤a
   · have hr:N≤val 26500000000:=hn.trans (by norm_num[Iris71.Dual.val,rat,unit])
     exact coastReach (n:=21) (r:=nb2N) njx9 hy hx he
      Dp Dp Dp Dp (show 1≤y by omega)
      (show 9301≤a by omega) (show 1≤k by omega) hr
   by_cases c7:k≤7
   · have kp:k≤coastHigh 21:=by change k≤16;omega
     have paid:=hc 21 he Dp Dp h₀ kp (by omega)
     have hr:N≤val 19987837918:=by simpa[coastRate,c7] using paid
     exact coastReach (n:=21) (r:=nb2O) njy0 hy hx he
      Dp Dp Dp Dp (show 1≤y by omega)
      (show 1≤a by omega) (show 1≤k by omega) hr
   by_cases c16:k≤16
   · have kp:k≤coastHigh 21:=by change k≤16;omega
     have paid:=hc 21 he Dp Dp h₀ kp (by omega)
     have hr:N≤val 23749074154:=by simpa[coastRate,c7,c16] using paid
     exact coastReach (n:=21) (r:=nb2P) njy1 hy hx he
      Dp Dp Dp Dp (show 1≤y by omega)
      (show 1≤a by omega) (show 8≤k by omega) hr
   have hr:N≤val 26500000000:=hn.trans (by norm_num[Iris71.Dual.val,rat,unit])
   exact coastReach (n:=21) (r:=nb2Q) njy2 hy hx he
    Dp Dp Dp Dp (show 1≤y by omega)
    (show 1≤a by omega) (show 17≤k by omega) hr
 by_cases ht22:x+2*y≤22
 · have he:x+2*y=22:=by omega
   have h₀:22=18→y=6:=by omega
   by_cases high:9301≤a
   · have hr:N≤val 26500000000:=hn.trans (by norm_num[Iris71.Dual.val,rat,unit])
     exact coastReach (n:=22) (r:=nb2R) njy3 hy hx he
      Dp Dp Dp Dp (show 1≤y by omega)
      (show 9301≤a by omega) (show 1≤k by omega) hr
   by_cases c6:k≤6
   · have kp:k≤coastHigh 22:=by change k≤12;omega
     have paid:=hc 22 he Dp Dp h₀ kp (by omega)
     have hr:N≤val 20641237595:=by simpa[coastRate,c6] using paid
     exact coastReach (n:=22) (r:=nb2S) njy4 hy hx he
      Dp Dp Dp Dp (show 1≤y by omega)
      (show 1≤a by omega) (show 1≤k by omega) hr
   by_cases c12:k≤12
   · have kp:k≤coastHigh 22:=by change k≤12;omega
     have paid:=hc 22 he Dp Dp h₀ kp (by omega)
     have hr:N≤val 23437744047:=by simpa[coastRate,c6,c12] using paid
     exact coastReach (n:=22) (r:=nb2T) njy5 hy hx he
      Dp Dp Dp Dp (show 1≤y by omega)
      (show 1≤a by omega) (show 7≤k by omega) hr
   have hr:N≤val 26500000000:=hn.trans (by norm_num[Iris71.Dual.val,rat,unit])
   exact coastReach (n:=22) (r:=nb2U) njy6 hy hx he
    Dp Dp Dp Dp (show 1≤y by omega)
    (show 1≤a by omega) (show 13≤k by omega) hr
 by_cases ht23:x+2*y≤23
 · obtain⟨i,hp,hc⟩:=traverse_ok edge23
   obtain⟨hc,hh⟩:=Bool.and_eq_true_iff.mp hc
   obtain⟨hf₀,hh⟩:=of_decide_eq_true hh
   have b:=(test.sound hc).1
   refine⟨7,i,by decide,by decide,hp,
    b.relax (by positivity) ?_ ?_ ha hb ?_ (.inr (.inr ?_)),?_⟩
   · rw[hf]
     exact b.cls
   · change Plane.fee θ (↑(21:ℕ)) (↑(1:ℕ))≤Plane.fee θ x y
     rw[fee_num,fee_num]
     apply div_le_div_of_nonneg_right _ (by norm_num)
     exact_mod_cast (show numeratorF 21 1≤numeratorF x y by unfold numeratorF;omega)
   · exact hn.trans (by norm_num[band23,Iris71.Dual.val,rat,unit])
   · apply le_trans _ (Nat.cast_le.mpr hh)
     rw[fee_num]
     have hv:numeratorF x y≤24*28896:=by unfold numeratorF;omega
     have hq:=Nat.cast_le (α:=ℚ) |>.mpr hv
     norm_num[θ]
     change (numeratorF x y:ℚ)≤ ↑(24*28896:ℕ) at hq
     norm_num only[Nat.cast_mul,Nat.cast_ofNat] at hq
     linarith only[hq]
   have hfloor:AxisFloor (flagsPeak i) x y k:=
    AxisFloor.mono hf₀.2.2.2 (by simp only[band23];omega) hb
   simp[visible,band23] at hf₀
   simp[OpenFlags,hf₀,hfloor]
 by_cases ht24:x+2*y≤24
 · obtain⟨i,hp,hc⟩:=traverse_ok edge24
   obtain⟨hc,hh⟩:=Bool.and_eq_true_iff.mp hc
   obtain⟨hf₀,hh⟩:=of_decide_eq_true hh
   have b:=(test.sound hc).1
   refine⟨7,i,by decide,by decide,hp,
    b.relax (by positivity) ?_ ?_ ha hb ?_ (.inr (.inr ?_)),?_⟩
   · rw[hf]
     exact b.cls
   · change Plane.fee θ (↑(22:ℕ)) (↑(1:ℕ))≤Plane.fee θ x y
     rw[fee_num,fee_num]
     apply div_le_div_of_nonneg_right _ (by norm_num)
     exact_mod_cast (show numeratorF 22 1≤numeratorF x y by unfold numeratorF;omega)
   · exact hn.trans (by norm_num[band24,Iris71.Dual.val,rat,unit])
   · apply le_trans _ (Nat.cast_le.mpr hh)
     rw[fee_num]
     have hv:numeratorF x y≤25*28896:=by unfold numeratorF;omega
     have hq:=Nat.cast_le (α:=ℚ) |>.mpr hv
     norm_num[θ]
     change (numeratorF x y:ℚ)≤ ↑(25*28896:ℕ) at hq
     norm_num only[Nat.cast_mul,Nat.cast_ofNat] at hq
     linarith only[hq]
   have hfloor:AxisFloor (flagsPeak i) x y k:=
    AxisFloor.mono hf₀.2.2.2 (by simp only[band24];omega) hb
   simp[visible,band24] at hf₀
   simp[OpenFlags,hf₀,hfloor]
 by_cases ht25:x+2*y≤25
 · obtain⟨i,hp,hc⟩:=traverse_ok edge25
   obtain⟨hc,hh⟩:=Bool.and_eq_true_iff.mp hc
   obtain⟨hf₀,hh⟩:=of_decide_eq_true hh
   have b:=(test.sound hc).1
   refine⟨7,i,by decide,by decide,hp,
    b.relax (by positivity) ?_ ?_ ha hb ?_ (.inr (.inr ?_)),?_⟩
   · rw[hf]
     exact b.cls
   · change Plane.fee θ (↑(23:ℕ)) (↑(1:ℕ))≤Plane.fee θ x y
     rw[fee_num,fee_num]
     apply div_le_div_of_nonneg_right _ (by norm_num)
     exact_mod_cast (show numeratorF 23 1≤numeratorF x y by unfold numeratorF;omega)
   · exact hn.trans (by norm_num[band25,Iris71.Dual.val,rat,unit])
   · apply le_trans _ (Nat.cast_le.mpr hh)
     rw[fee_num]
     have hv:numeratorF x y≤26*28896:=by unfold numeratorF;omega
     have hq:=Nat.cast_le (α:=ℚ) |>.mpr hv
     norm_num[θ]
     change (numeratorF x y:ℚ)≤ ↑(26*28896:ℕ) at hq
     norm_num only[Nat.cast_mul,Nat.cast_ofNat] at hq
     linarith only[hq]
   have hfloor:AxisFloor (flagsPeak i) x y k:=
    AxisFloor.mono hf₀.2.2.2 (by simp only[band25];omega) hb
   simp[visible,band25] at hf₀
   simp[OpenFlags,hf₀,hfloor]
 by_cases ht26:x+2*y≤26
 · obtain⟨i,hp,hc⟩:=traverse_ok edge26
   obtain⟨hc,hh⟩:=Bool.and_eq_true_iff.mp hc
   obtain⟨hf₀,hh⟩:=of_decide_eq_true hh
   have b:=(test.sound hc).1
   refine⟨7,i,by decide,by decide,hp,
    b.relax (by positivity) ?_ ?_ ha hb ?_ (.inr (.inr ?_)),?_⟩
   · rw[hf]
     exact b.cls
   · change Plane.fee θ (↑(24:ℕ)) (↑(1:ℕ))≤Plane.fee θ x y
     rw[fee_num,fee_num]
     apply div_le_div_of_nonneg_right _ (by norm_num)
     exact_mod_cast (show numeratorF 24 1≤numeratorF x y by unfold numeratorF;omega)
   · exact hn.trans (by norm_num[band26,Iris71.Dual.val,rat,unit])
   · apply le_trans _ (Nat.cast_le.mpr hh)
     rw[fee_num]
     have hv:numeratorF x y≤27*28896:=by unfold numeratorF;omega
     have hq:=Nat.cast_le (α:=ℚ) |>.mpr hv
     norm_num[θ]
     change (numeratorF x y:ℚ)≤ ↑(27*28896:ℕ) at hq
     norm_num only[Nat.cast_mul,Nat.cast_ofNat] at hq
     linarith only[hq]
   have hfloor:AxisFloor (flagsPeak i) x y k:=
    AxisFloor.mono hf₀.2.2.2 (by simp only[band26];omega) hb
   simp[visible,band26] at hf₀
   simp[OpenFlags,hf₀,hfloor]
 obtain⟨i,hp,hc⟩:=traverse_ok outside
 obtain⟨hc,hh⟩:=Bool.and_eq_true_iff.mp hc
 obtain⟨hf₀,hh⟩:=of_decide_eq_true hh
 have b:=(test.sound hc).1
 refine⟨7,i,by decide,by decide,hp,
  b.relax (by positivity) ?_ ?_ ha hb ?_ (.inl hh),?_⟩
 · rw[hf]
   exact b.cls
 · change Plane.fee θ (↑(25:ℕ)) (↑(1:ℕ))≤Plane.fee θ x y
   rw[fee_num,fee_num]
   apply div_le_div_of_nonneg_right _ (by norm_num)
   exact_mod_cast (show numeratorF 25 1≤numeratorF x y by unfold numeratorF;omega)
 · exact hn.trans (by norm_num[outsideRow,Iris71.Dual.val,rat,unit])
 have hfloor:AxisFloor (flagsPeak i) x y k:=
  AxisFloor.mono hf₀.2.2.2 (by simp only[outsideRow];omega) hb
 simp[visible,outsideRow] at hf₀
 simp[OpenFlags,hf₀,hfloor]
end Iris71.Certificate.Corridor.Auction.Port.Peak
end
noncomputable section
namespace Iris71.Certificate.Corridor.Section
set_option autoImplicit false
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual Iris71.Geo.Radial
open scoped Classical
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}{E:ℚ}{b:QuotePanel}
variable{g:Decoders}{w:K}{t Γ:Finset K}{h:ℕ}{H:Raw}
section
set_option maxHeartbeats 36000000
set_option maxRecDepth 36000
namespace Live72
variable(q:Live72 g w t Γ h P r)
include q
theorem morePeak(hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d)(v:InGraph P F H)
  (a:PeakFence r P E)(ha:planeA F≤11000)(hb:1≤planeB F)
  (hy:planeY F=2):4≤planeX F:=by
 by_contra! hx
 have ht:=p.xy
 have hs:0<tinyFee (planeX F) (planeY F):=by
  rw[hy]
  rcases (show planeX F=2∨planeX F=3 by omega) with H|H<;>rw[H]<;>decide
 have hc:=q.tiny72 p v ha hb hs
 rw[hy] at hc
 have h₀:Γ.card≤14356*(2130706433*planeB F+11010+2000000*2)+1024:=hc
 have he:=q.count.trans (Nat.cast_le (α:=ℚ) |>.mpr h₀)
 have hh:=q.high
 norm_num[Settlement.scale,Dual.val,Dual.unit,rat] at he hh
 obtain⟨hg,hb',_⟩:=a.floors hv p
 have hf:2≤Plane.fee θ (planeX F) (planeY F):=
  (show(2:ℚ)≤planeY F by exact_mod_cast hy.ge).trans (Dual.slope.le_fee (by exact_mod_cast ht))
 have hf':=mul_le_mul_of_nonneg_left hf (show 0≤E by linarith only[a.size])
 have hm:=(Nat.cast_nonneg (α:=ℚ) (planeB F))
 have h₁:=mul_le_mul_of_nonneg_right a.size hm
 unfold Port.height floorG at hb'
 norm_num[Plane.a,θ,Lines.B] at hb'
 unfold θ at hf'
 have hw:=a.wide
 have h₂:=mul_le_mul_of_nonneg_right hw hm
 linarith only[hh,he,hb',hf',h₂,hw,hm]
end Live72
theorem PeakFence.byProbe{k:ℕ}(f:PeakFence r P E)(q:Live72 g w t Γ h P r)
  (hv:dim (planeIdeal P)=3)(p:PlaneLaw P F d)
  (hy:1≤planeY F)(hx:planeY F=1→4≤planeX F)(hn:ParentProbe P F)
  (cfg:Edge72.Pass k b)(tune:Tuning72 b.sheet.law.phase h):
  ∃v,na1I v P∧Small b.sheet.law.phase (WithGrade r v):=by
 have hc:b.sheet.law.phase.L≤72936:=cfg.1.1.trans Dp
 have hh:=q.degrees.2.2.1
 rcases f.proper hv p hy hx hn q.data tune hc q.subset q.cover q.count q.high with ha|⟨hv,hb⟩
 · refine⟨.base,⟨trivial,by simp⟩,.front rfl ?_⟩
   intro x h
   change r.H≤x at h
   have h₁:val 8400*(r.H+35)≤val b.sheet.law.phase.proper*(x+35):=
    mul_le_mul (val_le.mpr cfg.2.1) (by linarith only[h]) (by linarith only[hh]) (val_nn _)
   exact ha.trans (mul_le_mul_of_nonneg_right (h₁.trans (le_max_right ..)) hh)
 have hl (x:ℚ) (h:r.H≤x):
   r.N≤b.sheet.law.phase.curveFee x*r.H:=by
  exact(hb x h).trans (mul_le_mul_of_nonneg_right
   (mul_le_mul_of_nonneg_right (val_le.mpr cfg.2.2.1) (sq_nonneg _)) hh)
 rcases hv with hv|hv
 · exact⟨.full,⟨hv,by simp⟩,.proper (.inr rfl) (fun x _ hx=>hl x hx)⟩
 exact⟨.front,⟨hv,by simp⟩,.proper (.inl rfl) (fun x _ hx=>hl x hx)⟩
variable{m:ℕ}
theorem Live72.peakGraphRoute(q:Live72 g w t Γ h P r)
  (f:PeakFence r P (14875/1000))
  (hl:1075≤h)(hu:h≤1256)(hs:801≤ m)(hm:m≤h)
  (tot:264940000000000000=t.card)
  (pr:Quintic.Catalog.Coast5 g w t h m)(pr6:Sextic.Uniform.Catalog.Coast6 g w t h m)
  (lf:∀C τ:ℕ,2*h+m≤C→ C≤τ→47226+h≤τ+2*m→ Atlas71.Lift.HasMixedLift g w t h τ C)
  (hv:dim (planeIdeal P)=3)(p:PlaneLaw P F 1)
  (hy:1≤planeY F)(hx:planeY F=1→4≤planeX F)(v:InGraph P F H):
  Port.Peak.CoveredPeak (planeX F) (planeY F) (planeA F) (planeB F) r.N:=by
 have lt:TwoLight P:=f.par.light
 obtain⟨ha,hb⟩:=Radial.seed_positive p v lt hy
 obtain⟨_,ha',hb',_⟩:=f.bound hv p hy
 have hx' (ht:planeY F≤2):4≤planeX F:=by
  by_cases h:planeY F=1
  · exact hx h
  exact q.morePeak hv p v f ha' hb (by omega)
 obtain⟨hn,ht⟩:=q.na7s tot
 by_cases hbr:planeX F+2*planeY F≤18∧planeY F≤5
 · have st:Radial.Site (planeX F) (planeY F) (planeA F) (planeB F):=
    ⟨by have:=p.xy;unfold firstColumn;split<;>omega,hbr.1,hy,hbr.2,ha,ha',hb,hb'⟩
   obtain⟨j,hj,cov⟩:=Port.Peak.coverage st
   have site:=Port.Peak.site q.data hl hu hs hm lf
   refine Port.Peak.to_forest hj site hu (by omega) pr pr6 q.subset q.cover p v lt cov ha ha' hb hn ht q.count
    (q.ne8d p v ha' hb) (q.ns3K p v ha') (q.ns3L p v ha') ?_
   intro _ hf
   unfold smallCost
   rw[min_eq_left (by rw[if_neg (by decide:¬ 1075=1748)];exact hb')]
   exact q.tiny72 p v ha' hb hf
 exact Port.Peak.remote hy p.xy ha hb ht hbr
  (Port.Peak.coastPrice (Port.Peak.site q.data hl hu hs hm lf) hu
   q.subset q.cover p v lt hy ha ha' hb hn ht q.count)
end
section
open Live72 Iris71.Certificate.Interval
set_option maxHeartbeats 36000000
set_option maxRecDepth 36000
theorem peakClosed{c:Peak.Concert}(cfg:Peak.Layout c)(ok:Peak.earlyWell c.panel=true)
  (q:Live72 g w t Γ h P r)
  (f:PeakFence r P (14875/1000))
  (hne:P≠ ⊥)(o:OpenGroup c.panel r)(meas:Measured c.panel r)
  (ctr:val c.core.sheet.law.tax.s*r.Q≤r.H)(caps:naW2 c.panel P r)
  (pay:na2w c.panel P r)
  (hv:dim (planeIdeal P)=3)(p:PlaneLaw P F 1)
  (hy:1≤planeY F)(hx:planeY F=1→4≤planeX F)(v:InGraph P F H)
  (hfloor:((11168834:ℚ)-5469532)/100000000 -
   1489907/88024/((27*planeX F+124*planeY F:ℕ):ℚ)≤r.t)
  (hfloorB:((11168834:ℚ)-5469532)/100000000 -
   1579715/88024/((27*planeX F+124*planeY F+7*planeB F:ℕ):ℚ)≤r.t)
  (chosen:Port.Peak.CoveredPeak (planeX F) (planeY F) (planeA F) (planeB F) r.N)
  :
  ChoiceAt c P r:=by
 obtain⟨k,i,hk,ht,path,bid,flags⟩:=chosen
 obtain⟨hG,hH,hJ⟩:=f.floors hv p
 have hb:=(Radial.seed_positive p v f.par.light hy).2
 let fam:=Radial.family (planeX F) (planeY F) (planeB F)
 have elig:na1I fam P:=by
  constructor
  · unfold fam Radial.family
    split
    · exact p.full (by omega)
    split
    · exact⟨F,1,p,hy,by omega,hb⟩
    split
    · exact p.front hy (by omega)
    trivial
  unfold fam Radial.family;split_ifs<;>simp
 have obs:=fullObservation meas ctr caps elig
 have fee:PricedAxis c.core.sheet.law (Peak.boundsPeak i) (WithGrade r fam):=by
  refine⟨bid.cls.symm,bid.limit,bid.G.trans hG,bid.H.trans hH,bid.J.trans hJ,
   bid.g.trans hG,bid.h.trans hH,bid.j.trans hJ,?_⟩
  intro hz
  have u:=bid.paid.resolve_left hz
  exact pay p hy u.1 u.2
 have alert:Peak.Alerts c (WithGrade r fam) i:=by
  constructor
  · intro h j hj ht
    exact(caps .back trivial (fun _=>p.back (flags.1 h)) j hj ht).2.2.1
  · intro h j hj ht
    exact(caps .front (p.front hy (flags.2.1 h).2) (by simp) j hj ht).2.1
  · intro _ he
    rw[cfg.direct] at he
    contradiction
  exact flags.2.2.2.valid hy ((val_nn _).trans meas.start) hfloor hfloorB
 have anchor:fam= .weak→ Weak.Site baseProjection billPeak.g P:=by
  intro he
  have hxy:planeX F=5∧planeY F=1:=by
   unfold fam Radial.family at he
   split_ifs at he<;>first | contradiction | omega
  exact Weak.Site.of_graph p v hv hxy.1 hxy.2
 have site:Weak.ZSite baseProjection mZPeak P:=
  Weak.ZSite.from_graph p v hv hy (by norm_num[mZPeak,weakTop])
 exact chooseFrom hne o meas elig.1 anchor (z:=r.G)
  (fun _=>⟨rfl,⟨F,1,p,p.peak_z (by omega)⟩,site⟩) (Peak.axis obs ok cfg hk ht path fee alert)
theorem PeakFence.endpoints{i:Bin}(cfg:Peak.Last i)(last:Ends72 (Peak.venue i).panel)
  (o:OpenGroup (Peak.venue i).panel r)(cap:naW2 (Peak.venue i).panel P r):
  r.H≤1200∧r.J≤1200∧(Iris71.Geo.Classified .full P→ r.G≤668):=by
 have ht:=o.2.1.le.trans (val_le.mpr last.1)
 obtain⟨hc,hg⟩:=cfg
 have u:=cap .base trivial (by simp) _ le_rfl ht
 have c:=(val_le.mpr hc).trans (show Dual.val (1200*unit)≤1200 by norm_num[Dual.val,unit,rat])
 refine⟨u.2.2.2.2.2.1.trans c,u.2.2.2.2.2.2.trans c,fun h=> ?_⟩
 have ht':=o.2.1.le.trans (val_le.mpr last.2.2.1)
 exact(cap .full h (by simp) _ last.2.1 ht').1.trans
  ((val_le.mpr hg).trans (by norm_num[Dual.val,unit,rat]))
end
end Iris71.Certificate.Corridor.Section
end
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
set_option autoImplicit false
open Atlas71.Multi Iris71 Iris71.Geo Iris71.Geo.Radial.Quintic
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Auction
open Iris71.Certificate.Corridor.Section
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
open Iris71.Certificate.Corridor.Section.Live72
open Iris71.Dual Iris71.Certificate.Interval Iris71.Geo.Ruling Iris71.Geo.Flow
set_option maxHeartbeats 36000000
set_option maxRecDepth 36000
theorem peakAxes:PeakAxes:=by
 intro g w t h m u hn hl hu hs hm h5 h6 lift N tab i j s safe hits cut chosen P hp hne r o axis meas live caps
 let C:=3*h*1000
 let Δ:=keepOnly N C i t cut
 have ht:median<value i.stop:=lt_of_eq_of_lt
  (show median=Settlement.mid by norm_num[median,Settlement.mid,value,Iris71.Certificate.rat]) safe.2.2.1
 have keep:=chosen.keep ht
 have q:Regular N C i j g w t Δ cut:=⟨chosen,ht,keep.sub,keep.ok⟩
 have loc:=s.located.row
 have terms:=Peak.all_terms i loc
 have prices:=Peak.specs i loc
 have cfg:=Peak.physical i loc
 have tune:=terms.tuning (by omega) hu
 have ctr:=q.control (D:=billPeak) s hp hne terms.frame.2.2.1
 have lid:=lids prices.2 o caps
 obtain⟨left,right,full⟩:=PeakFence.endpoints (Peak.last i loc) prices.2 o caps
 have f:PeakFence r P (14875/1000):=by
  refine⟨?_,by norm_num,?_,?_,?_,left,right,le_rfl,full,lid.front,lid.back⟩
  · simpa only[axis] using live.parent
  · simp only[r,postedRow,registerRow,ite_eq_right hne,axis]
    rfl
  · simp only[r,postedRow,registerRow,ite_eq_right hne,axis]
    change 14875/1000*degreeI P=4*Lines.B*(14875/1000*(degreeG P/2+degreeI P/(4*Lines.B))-14875/1000*degreeG P/2)
    norm_num[Lines.B];ring
  simp only[r,postedRow,registerRow,ite_eq_right hne,axis]
  change 14875/1000*degreeJ P=4*Lines.A*(14875/1000*(degreeG P/2+degreeJ P/(4*Lines.A))-14875/1000*degreeG P/2)
  norm_num[Lines.A];ring
 have pay:na2w (Peak.venue i).panel P r:=by
  intro F d p hy b hx hz
  have hi:=(live.na7s hn).1
  have high:=(Peak.all_ready i loc).high.symm.trans_le terms.upper
  have srv:=Peak.service (g:=g) (w:=w) (t:=t) (h:=h) u (by omega) hu s
  apply(q.batch (D:=billPeak) s hp).payPeak s (Sheets.frame terms.frame) tune u high
   Dp srv cfg.1 hi _ p hy hx hz
  intro J hj
  exact((Finset.mem_filter.mp hj).2:seating N C i J=P) ▸ (seated N C i J).cover
 obtain⟨hv,F,d,p⟩:=live.plane
 have hc:=live.cuts hv p
 obtain⟨hy,hx⟩:=hc.2.2.2.2.2.1 axis
 have hx₀:planeX F<p7000:=by
  exact_mod_cast (hc.1.trans (mul_le_mul_of_nonneg_left live.degrees.2.1 (by norm_num))).trans_lt
   (show(4:ℚ)*2920<p7000 by norm_num[p7000])
 rcases p.branch f.par.prime (p.xy.trans_lt hx₀) with hn|⟨H,v⟩
 · obtain⟨v,hv,small⟩:=f.byProbe live hv p hy hx hn cfg tune
   have hn:v≠ .weak:=by
    intro he
    subst v
    cases small with
    | front hf _=>contradiction
    | back hf _=>contradiction
    | proper hf _=>rcases hf with hf|hf<;>contradiction
   exact chooseFrom hne o meas hv.1 (fun h=>(hn h).elim) (z:=0) (fun h=>(h rfl).elim)
    (Peak.small (fullObservation meas ctr caps hv) terms.ok small)
 have he:=p.degree_one f.par.prime f.par.size ((v.lift.fits p.free).polar p.xy hy) v.graph.law v.graph.live
 subst d
 have hage:age N (3*h*1000) P≤r.t:=by
  change age N (3*h*1000) P≤closeTime i N (3*h*1000) P
  rw[closeTime,if_neg hne]
  exact le_max_right _ _
 exact peakClosed (Peak.layouts i loc) terms.ok live f hne o meas ctr caps pay hv p hy hx v
  ((Iris71.Geo.Radial.Sea.axis_single (M:=11168834) s.survey p f.par v hy).trans hage)
  ((Iris71.Geo.Radial.Sea.axis_singleB (M:=11168834) s.survey p f.par v hy).trans hage)
  (live.peakGraphRoute f hl hu hs hm hn h5 h6 lift hv p hy hx v)
end Atlas71.Physical.Mixed.Numeric
end
end
section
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
theorem nC2L(c:Chord r g t B V f a w)
  (hn:264940000000000000=t.card)
  (agree:∀z∈t,178295≤(marks r (g z)).card)
  (lo:a+953≤B.natDegree)(htop:1075≤B.natDegree+a)
  (hi:B.natDegree≤a+5547):False:=by
 have col:na60:=reported (group_allocated (classified_groups (shaped finalShape)))
 have closed:¬ nb1G:=no_peak (peak_report (peak_of_groups (groups_of_axes peakAxes)))
 obtain⟨ht,hroots⟩:=nmS2 col c hn agree lo htop hi
 exact closed (nm0q c hn agree lo htop ht hroots)
-- verified separately upper_large18
end Atlas71.Physical.Mixed.Numeric
end
end
