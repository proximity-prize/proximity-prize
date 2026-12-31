import ProximityPrize.SubmissionLower.FlowTileSum
import ProximityPrize.SubmissionLower.GateMass7112
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace Iris71.ClockSlices
structure Chart where
 s:ℕ
 d:ℕ
 v:ℕ
 n:ℕ
namespace Chart
def scale(c:Chart):=200*100000000^2*c.d
def level(c:Chart):=c.v*c.n*min c.n c.s*min c.n c.d
def first(c:Chart):=min c.n c.s+170000
def second(c:Chart):=(if c.n≤c.s then c.n else c.d)+170000
def mark(c:Chart):Stamp:=
 let A:=c.first
 let B:=c.second
 let D:=tall c.n
 let W:=65536
 ⟨c.scale*D^3*W^3,c.scale*A*D^2*W^2,c.scale*A*B*D*W,c.scale*A*B*170000,
  c.level*D^3*W^3,D^3*W^2*c.scale,A*D^2*W*c.scale,A*B*D*c.scale⟩
variable{c:Chart}{j:ℕ}{q:ℚ}
private theorem majorant(hd:0<c.d)(h:c.mark.fit j q):
  envelope ((c.first:ℚ)/tall c.n) ((c.second:ℚ)/tall c.n) (170000/(tall c.n:ℚ))
   ((j:ℚ)/672) (q/65536)≤(c.level:ℚ)/c.scale:=by
 have ht:0<(tall c.n:ℚ):=by unfold tall;positivity
 have hs:0<(c.scale:ℚ):=by unfold scale;positivity
 dsimp only[Stamp.fit,cubic,mark] at h
 push_cast at h
 unfold envelope
 field_simp
 linarith only[h]
def rate(k:ℕ):ℚ:=(k:ℚ)/100000000
private theorem accrual{u Q:ℚ}(hd:0<c.d)(hQ:(c.v:ℚ)/200≤Q)
  (ht:rate c.n≤u):
  (c.level:ℚ)/c.scale≤Q*u*min u (rate c.s)*min u (rate c.d)/rate c.d:=by
 have h₀ (s:ℕ):rate (min c.n s)≤ min u (rate s):=by
  unfold rate at *
  refine le_min (le_trans ?_ ht) ?_
  · gcongr;exact min_le_left _ _
  · gcongr;exact min_le_right _ _
 have hp (s:ℕ):0≤rate s:=by unfold rate;positivity
 have hu:=(hp c.n).trans ht
 have hq:=le_trans (show 0≤(c.v:ℚ)/200 by positivity) hQ
 have hh:=hp c.s
 have hδ:=hp c.d
 calc
  _=(c.v:ℚ)/200*rate c.n*rate (min c.n c.s)*rate (min c.n c.d)/rate c.d:=by
   unfold rate level scale
   push_cast
   field_simp<;>ring
  _≤_:=by
   have h₁:=h₀ c.s
   have h₂:=h₀ c.d
   gcongr<;>first | exact hp _ | exact min_le_left _ _
private theorem step{u Q x y z:ℚ}
  (hd:0<c.d)(hd':c.d≤c.s)(hQ:(c.v:ℚ)/200≤Q)
  (hu:0<u)(ht:rate c.n≤u)
  (hc:ClockStep u (rate c.s) (rate c.d) (rate 170000) Q ((j:ℚ)/672) x y z)
  (hj:j≤672)(hq:0≤q)(hq':q*672≤(j:ℚ)*65536)
  (hf:c.mark.fit j q):z≤(q/65536)^3:=by
 obtain⟨hx,hy,_,hz,hyx,hxy,he⟩:=hc
 have h₀:q/65536≤(j:ℚ)/672:=by
  rw[div_le_div_iff₀ (by norm_num) (by norm_num)]
  exact hq'
 have h₁:(j:ℚ)/672≤1:=by
  rw[div_le_one (by norm_num)]
  exact_mod_cast hj
 have ha:0< min 1 ((rate c.s+rate 170000)/(u+rate 170000)):=by unfold rate;positivity
 have hb:0< if u≤rate c.s then (1:ℚ) else (rate c.d+rate 170000)/(u+rate 170000):=by
  unfold rate;split<;>positivity
 have hβ:(if u≤rate c.s then (1:ℚ) else (rate c.d+rate 170000)/(u+rate 170000))≤1:=by
  split
  · exact le_rfl
  rename_i hl
  rw[div_le_one (by unfold rate;positivity)]
  exact add_le_add (le_trans (by unfold rate;gcongr) (le_of_not_ge hl)) le_rfl
 have hγ:0<rate 170000/(u+rate 170000):=by unfold rate;positivity
 have hh:rate 170000/(u+rate 170000)<1:=
  (div_lt_one (by unfold rate;positivity)).mpr (by linarith only[hu])
 refine cube ha (min_le_left _ _) hb hβ hγ hh h₁ (by positivity)
  hx hy hz hyx hxy (le_trans ?_ ((majorant hd hf).trans ((accrual hd hQ ht).trans he)))
 have hn:0<(tall c.n:ℚ):=by unfold tall;positivity
 refine envelope_mono ha hb hγ ?_ ?_ ?_ (by positivity) h₀
 · by_cases h:c.n≤c.s
   · rw[first,min_eq_left h,tall,div_self (by positivity)]
     exact min_le_left _ _
   rw[first,min_eq_right (le_of_not_ge h)]
   apply le_trans (min_le_right _ _)
   calc
    _≤(rate c.s+rate 170000)/(rate c.n+rate 170000):=by
     apply div_le_div_of_nonneg_left (by unfold rate;positivity) (by unfold rate;positivity)
     exact add_le_add ht le_rfl
    _=_:=by unfold rate tall;push_cast;field_simp<;>ring
 · by_cases h:c.n≤c.s
   · rw[second,if_pos h,tall,div_self (by positivity)]
     exact hβ
   have h':rate c.s<u:=lt_of_lt_of_le (by unfold rate;gcongr;omega) ht
   rw[second,if_neg h,if_neg h'.not_ge]
   calc
    _≤(rate c.d+rate 170000)/(rate c.n+rate 170000):=by
     apply div_le_div_of_nonneg_left (by unfold rate;positivity) (by unfold rate;positivity)
     exact add_le_add ht le_rfl
    _=_:=by unfold rate tall;push_cast;field_simp<;>ring
 · calc
    _≤rate 170000/(rate c.n+rate 170000):=by
     apply div_le_div_of_nonneg_left (by unfold rate;positivity) (by unfold rate;positivity)
     exact add_le_add ht le_rfl
    _=_:=by unfold rate tall;push_cast;field_simp<;>ring
def passes(c:Chart)(i code:ℕ):Bool:=
 c.mark.run ((code-2)%16) 672 ((code-2)/16) (i*69200*65536^3/(1024*4*103))
theorem bound{u Q R:ℚ}{i code:ℕ}(hd:0<c.d)(hd':c.d≤c.s)
  (hQ:(c.v:ℚ)/200≤Q)(hu:0<u)(ht:rate c.n≤u)
  (sl:ClockSlices R u (rate c.s) (rate c.d) (rate 170000) Q)
  (hc:c.passes i code=true):R≤(i:ℚ)/1024:=by
 obtain⟨L,h₀,h₁,hs⟩:=sl
 let V:ℕ→ℚ:=fun j=>L (672-j)*65536^3*69200/(4*103)
 have hV:Path c.mark V:=by
  intro k hk hk' w hw hq hf
  have he:672-k+1=672-(k-1):=by omega
  rcases hs (672-k) (by omega) with hl|⟨x,y,z,hl,ht'⟩
  · rw[he] at hl
    unfold V
    linarith only[hl,show 0≤w^3 by positivity]
  rw[he] at hl
  rw[Nat.cast_sub hk',show(1:ℚ)-((672:ℕ)-(k:ℚ))/672=(k:ℚ)/672 by norm_num;ring] at ht'
  have hz:=step hd hd' hQ hu ht ht' hk' hw hq hf
  unfold V
  linarith only[hl,hz]
 unfold passes at hc
 have hv:=hV.total le_rfl hc
 unfold V at hv
 rw[Nat.sub_self,Nat.sub_zero,h₀,h₁] at hv
 have hfin:(((i*69200*65536^3/(1024*4*103):ℕ):ℚ))*(1024*4*103) ≤
   (i:ℚ)*69200*65536^3:=by
  exact_mod_cast Nat.div_mul_le_self (i*69200*65536^3) (1024*4*103)
 linarith only[hv,hfin]
end Chart
end Iris71.ClockSlices
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 18000000
set_option maxRecDepth 32000
namespace Iris71.ClockSlices
open Iris71.Certificate Iris71.Certificate.Data Iris71.Certificate.Corridor
private theorem known:allN 1024 (fun i=>decide
  (cell fastR i=cell fourthR i∧fastZ i=twoThirds i))=true:=by
 decide+kernel
def oldCell(s δ v x i:ℕ):=
 let u:=x-215000
 decide ((u<s→clockPre 1024 100000000 δ 170000 v 200 u (fastZ i) i) ∧
  clockPost 100000000 s δ 170000 v 200 (max u s) (cell fastR i))
def checkTable(s δ v:ℕ)(P B:ℕ→ℕ):Bool:=
 monoN 1024 P && allN 1024 fun i=>
  let x:=cell P i
  decide (215000≤x) &&
   if B i=0 then oldCell s δ v x i
   else if B i=1 then decide (0< i∧cell P (i-1)≤x)
   else Chart.passes ⟨s,δ,v,x-215000⟩ i (B i)
variable{s δ v x i:ℕ}{P B:ℕ→ℕ}{m Q:ℚ}{L:Layers m}
private theorem oldCell.check(hs:0<s)(hδ:0<δ)(hδs:δ≤ s)
  (hT:215000≤x)(ho:oldCell s δ v x i=true)(hi:i<1024):
  ClockCheck (rat 200 v) (value s) (value δ) (value 170000)
   (strip 1024 i) (value x-value 215000) (value (cell fourthR i)) (value (twoThirds i)):=by
 have H:=fourthRoots
 obtain⟨h₁,h₂,h₃⟩:=rankTest.sound H.count H.scale twoThirdsValid hi
 obtain⟨hr,hz⟩:=of_decide_eq_true (allN_eq.mp known i hi)
 simp only[oldCell,hr,hz,decide_eq_true_eq] at ho
 obtain⟨hpre,hpost⟩:=ho
 unfold value
 rw[←rat_sub hT]
 refine⟨rat_nonneg _ _,(H.root i hi).2,h₃,rat_nonneg _ _,H.rle hi,h₂,
  rat_one H.scale h₁,?_,?_⟩
 · intro hlt
   have hu:x-215000<s:=
    lt_of_not_ge fun hge=>hlt.not_ge ((rat_le H.scale).mpr hge)
   simpa only[rat_min_cap H.scale] using
    clockPre.sound H.scale H.count (by decide:0<200) hδ (by decide:0<170000)
     hi h₁ (hpre hu)
 · rw[←rat_max H.scale]
   exact clockPost.sound H.scale (by decide) (by decide) (H.root i hi).1 hpost
theorem checkTable.width(hs:0<s)(hδ:0<δ)(hδs:δ≤ s)(hv:0<v)
  (h:checkTable s δ v P B=true)
  (hp:ClockPressure L (value 215000) (value s) (value δ) (value 170000) Q)
  (hQ:rat 200 v≤Q)
  (hslices:∀i<L.n,0<L.R i→value 215000<L.level i →
   ClockSlices (L.R i) (L.level i-value 215000) (value s) (value δ) (value 170000) Q):
  ∀i<1024,L.Width (strip 1024 i) (value (cell P i)):=by
 unfold checkTable at h
 rw[Bool.and_eq_true] at h
 intro j hj
 induction j using Nat.strong_induction_on with
 | ind j ih=>
  have hS:=fourthRoots.scale
  have ht:=allN_eq.mp h.2 j hj
  simp only[Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain⟨hu,ht⟩:=ht
  split at ht
  · have hc:=oldCell.check hs hδ hδs hu ht hj
    have H:=hp.width (rat_nonneg _ _) (rat_pos hS hs) (rat_pos hS hδ)
     ((rat_le hS).mpr hδs) (rat_pos hS (by decide:0<170000))
     (rat_pos (by decide:0<200) hv) hQ (strip_nonneg 1024 j) hc
    rwa[add_sub_cancel] at H
  split at ht
  · simp only[decide_eq_true_eq] at ht
    have h₀:=ht.1
    have h₁:=ih (j-1) (by omega) (by omega)
    refine⟨rat_nonneg _ _,fun i hi hR=> ?_⟩
    have h₂:strip 1024 (j-1)≤ strip 1024 j:=by unfold strip;gcongr;omega
    exact(h₁.2 i hi (h₂.trans_lt hR)).trans ((rat_le hS).mpr ht.2)
  refine⟨rat_nonneg _ _,fun i hi hR=> ?_⟩
  by_contra! hn
  have hh:value 215000<L.level i:=lt_of_le_of_lt ((rat_le hS).mpr hu) hn
  have hR':=(strip_nonneg _ _).trans_lt hR
  have hx:value (cell P j-215000)≤L.level i-value 215000:=by
   unfold value
   rw[rat_sub hu]
   exact sub_le_sub_right hn.le _
  exact(not_le_of_gt hR) (Chart.bound (c:=⟨s,δ,v,cell P j-215000⟩) (i:=j) (code:=B j) hδ hδs hQ (sub_pos.mpr hh) hx (hslices i hi hR' hh) ht)
theorem checkTable.pay(hs:0<s)(hδ:0<δ)(hδs:δ≤ s)(hv:0<v)
  (h:checkTable s δ v P B=true)
  (hp:ClockPressure L (value 215000) (value s) (value δ) (value 170000) Q)
  (hQ:rat 200 v≤Q)
  (hslices:∀i<L.n,0<L.R i→value 215000<L.level i →
   ClockSlices (L.R i) (L.level i-value 215000) (value s) (value δ) (value 170000) Q):
  PayTable L 1024 100000000 P:=
 ⟨by simp only[checkTable,Bool.and_eq_true] at h;exact h.1,fourthRoots.count,
   fun _ hi=>Layers.Width.relax L (checkTable.width hs hδ hδs hv h hp hQ hslices _ hi)⟩
end Iris71.ClockSlices
end
