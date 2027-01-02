import ProximityPrize.SubmissionLower.FlowTileSum
set_option autoImplicit false
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace ahk.hJz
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
def aqL(c:Chart):apZ:=
 let A:=c.first
 let B:=c.second
 let D:=aTs c.n
 let W:=65536
 ⟨c.scale*D^3*W^3,c.scale*A*D^2*W^2,c.scale*A*B*D*W,c.scale*A*B*170000,
  c.level*D^3*W^3,D^3*W^2*c.scale,A*D^2*W*c.scale,A*B*D*c.scale⟩
variable{c:Chart}{j:ℕ}{q:ℚ}
private theorem hJF(hd:0<c.d)(h:c.aqL.fit j q):
  aDf ((c.first:ℚ)/aTs c.n) ((c.second:ℚ)/aTs c.n) (170000/(aTs c.n:ℚ))
   ((j:ℚ)/672) (q/65536)≤(c.level:ℚ)/c.scale:=by
 have ht:0<(aTs c.n:ℚ):=by unfold aTs;positivity
 have hs:0<(c.scale:ℚ):=by unfold scale;positivity
 dsimp only[apZ.fit,cubic,aqL] at h
 push_cast at h
 unfold aDf
 field_simp
 linarith only[h]
def rate(k:ℕ):ℚ:=(k:ℚ)/100000000
private theorem hJD{u Q:ℚ}(hd:0<c.d)(hQ:(c.v:ℚ)/200≤Q)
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
  (hc:hJC u (rate c.s) (rate c.d) (rate 170000) Q ((j:ℚ)/672) x y z)
  (hj:j≤672)(hq:0≤q)(hq':q*672≤(j:ℚ)*65536)
  (hf:c.aqL.fit j q):z≤(q/65536)^3:=by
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
 refine aqf ha (min_le_left _ _) hb hβ hγ hh h₁ (by positivity)
  hx hy hz hyx hxy (le_trans ?_ ((hJF hd hf).trans ((hJD hd hQ ht).trans he)))
 have hn:0<(aTs c.n:ℚ):=by unfold aTs;positivity
 refine hJE ha hb hγ ?_ ?_ ?_ (by positivity) h₀
 · by_cases h:c.n≤c.s
   · rw[first,min_eq_left h,aTs,div_self (by positivity)]
     exact min_le_left _ _
   rw[first,min_eq_right (le_of_not_ge h)]
   apply le_trans (min_le_right _ _)
   calc
    _≤(rate c.s+rate 170000)/(rate c.n+rate 170000):=by
     apply div_le_div_of_nonneg_left (by unfold rate;positivity) (by unfold rate;positivity)
     exact add_le_add ht le_rfl
    _=_:=by unfold rate aTs;push_cast;field_simp<;>ring
 · by_cases h:c.n≤c.s
   · rw[second,if_pos h,aTs,div_self (by positivity)]
     exact hβ
   have h':rate c.s<u:=lt_of_lt_of_le (by unfold rate;gcongr;omega) ht
   rw[second,if_neg h,if_neg h'.not_ge]
   calc
    _≤(rate c.d+rate 170000)/(rate c.n+rate 170000):=by
     apply div_le_div_of_nonneg_left (by unfold rate;positivity) (by unfold rate;positivity)
     exact add_le_add ht le_rfl
    _=_:=by unfold rate aTs;push_cast;field_simp<;>ring
 · calc
    _≤rate 170000/(rate c.n+rate 170000):=by
     apply div_le_div_of_nonneg_left (by unfold rate;positivity) (by unfold rate;positivity)
     exact add_le_add ht le_rfl
    _=_:=by unfold rate aTs;push_cast;field_simp<;>ring
def as3(c:Chart)(i code:ℕ):Bool:=
 c.aqL.run ((code-2)%16) 672 ((code-2)/16) (i*69200*65536^3/(1024*4*103))
theorem bound{u Q R:ℚ}{i code:ℕ}(hd:0<c.d)(hd':c.d≤c.s)
  (hQ:(c.v:ℚ)/200≤Q)(hu:0<u)(ht:rate c.n≤u)
  (sl:hJz R u (rate c.s) (rate c.d) (rate 170000) Q)
  (hc:c.as3 i code=true):R≤(i:ℚ)/1024:=by
 obtain⟨L,h₀,h₁,hs⟩:=sl
 let V:ℕ→ℚ:=fun j=>L (672-j)*65536^3*69200/(4*103)
 have hV:Path c.aqL V:=by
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
 unfold as3 at hc
 have hv:=hV.total le_rfl hc
 unfold V at hv
 rw[Nat.sub_self,Nat.sub_zero,h₀,h₁] at hv
 have hfin:(((i*69200*65536^3/(1024*4*103):ℕ):ℚ))*(1024*4*103) ≤
   (i:ℚ)*69200*65536^3:=by
  exact_mod_cast Nat.div_mul_le_self (i*69200*65536^3) (1024*4*103)
 linarith only[hv,hfin]
end Chart
end ahk.hJz
end
section
set_option maxHeartbeats 18000000
set_option maxRecDepth 32000
namespace ahk.hJz
open ahk.Certificate ahk.Certificate.Data ahk.Certificate.a9e
private theorem known:hJ8 1024 (fun i=>decide
  (cell hKe i=cell hKg i∧hKf i=hKr i))=true:=by
 decide+kernel
def hKj(s δ v x i:ℕ):=
 let u:=x-215000
 decide ((u<s→hKc 1024 100000000 δ 170000 v 200 u (hKf i) i) ∧
  hKb 100000000 s δ 170000 v 200 (max u s) (cell hKe i))
def hKa(s δ v:ℕ)(P B:ℕ→ℕ):Bool:=
 hKi 1024 P && hJ8 1024 fun i=>
  let x:=cell P i
  decide (215000≤x) &&
   if B i=0 then hKj s δ v x i
   else if B i=1 then decide (0< i∧cell P (i-1)≤x)
   else Chart.as3 ⟨s,δ,v,x-215000⟩ i (B i)
variable{s δ v x i:ℕ}{P B:ℕ→ℕ}{m Q:ℚ}{L:aeP m}
private theorem hKj.check(hs:0<s)(hδ:0<δ)(hδs:δ≤ s)
  (hT:215000≤x)(ho:hKj s δ v x i=true)(hi:i<1024):
  hJ5 (rat 200 v) (value s) (value δ) (value 170000)
   (aha 1024 i) (value x-value 215000) (value (cell hKg i)) (value (hKr i)):=by
 have H:=hKh
 obtain⟨h₁,h₂,h₃⟩:=hKk.sound H.count H.scale hKs hi
 obtain⟨hr,hz⟩:=of_decide_eq_true (hJ9.mp known i hi)
 simp only[hKj,hr,hz,decide_eq_true_eq] at ho
 obtain⟨hpre,hpost⟩:=ho
 unfold value
 rw[←rat_sub hT]
 refine⟨hG6 _ _,(H.root i hi).2,h₃,hG6 _ _,H.rle hi,h₂,
  hKo H.scale h₁,?_,?_⟩
 · intro hlt
   have hu:x-215000<s:=
    lt_of_not_ge fun hge=>hlt.not_ge ((hKl H.scale).mpr hge)
   simpa only[hKn H.scale] using
    hKc.sound H.scale H.count (by decide:0<200) hδ (by decide:0<170000)
     hi h₁ (hpre hu)
 · rw[←hKm H.scale]
   exact hKb.sound H.scale (by decide) (by decide) (H.root i hi).1 hpost
theorem hKa.width(hs:0<s)(hδ:0<δ)(hδs:δ≤ s)(hv:0<v)
  (h:hKa s δ v P B=true)
  (hp:hJ6 L (value 215000) (value s) (value δ) (value 170000) Q)
  (hQ:rat 200 v≤Q)
  (hslices:∀i<L.n,0<L.R i→value 215000<L.level i →
   hJz (L.R i) (L.level i-value 215000) (value s) (value δ) (value 170000) Q):
  ∀i<1024,L.hHt (aha 1024 i) (value (cell P i)):=by
 unfold hKa at h
 rw[Bool.and_eq_true] at h
 intro j hj
 induction j using Nat.strong_induction_on with
 | ind j ih=>
  have hS:=hKh.scale
  have ht:=hJ9.mp h.2 j hj
  simp only[Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain⟨hu,ht⟩:=ht
  split at ht
  · have hc:=hKj.check hs hδ hδs hu ht hj
    have H:=hp.width (hG6 _ _) (hKp hS hs) (hKp hS hδ)
     ((hKl hS).mpr hδs) (hKp hS (by decide:0<170000))
     (hKp (by decide:0<200) hv) hQ (hKq 1024 j) hc
    rwa[add_sub_cancel] at H
  split at ht
  · simp only[decide_eq_true_eq] at ht
    have h₀:=ht.1
    have h₁:=ih (j-1) (by omega) (by omega)
    refine⟨hG6 _ _,fun i hi hR=> ?_⟩
    have h₂:aha 1024 (j-1)≤aha 1024 j:=by unfold aha;gcongr;omega
    exact(h₁.2 i hi (h₂.trans_lt hR)).trans ((hKl hS).mpr ht.2)
  refine⟨hG6 _ _,fun i hi hR=> ?_⟩
  by_contra! hn
  have hh:value 215000<L.level i:=lt_of_le_of_lt ((hKl hS).mpr hu) hn
  have hR':=(hKq _ _).trans_lt hR
  have hx:value (cell P j-215000)≤L.level i-value 215000:=by
   unfold value
   rw[rat_sub hu]
   exact sub_le_sub_right hn.le _
  exact(not_le_of_gt hR) (Chart.bound (c:=⟨s,δ,v,cell P j-215000⟩) (i:=j) (code:=B j) hδ hδs hQ (sub_pos.mpr hh) hx (hslices i hi hR' hh) ht)
theorem hKa.pay(hs:0<s)(hδ:0<δ)(hδs:δ≤ s)(hv:0<v)
  (h:hKa s δ v P B=true)
  (hp:hJ6 L (value 215000) (value s) (value δ) (value 170000) Q)
  (hQ:rat 200 v≤Q)
  (hslices:∀i<L.n,0<L.R i→value 215000<L.level i →
   hJz (L.R i) (L.level i-value 215000) (value s) (value δ) (value 170000) Q):
  hJ7 L 1024 100000000 P:=
 ⟨by simp only[hKa,Bool.and_eq_true] at h;exact h.1,hKh.count,
   fun _ hi=>aeP.hHt.bld L (hKa.width hs hδ hδs hv h hp hQ hslices _ hi)⟩
end ahk.hJz
end
