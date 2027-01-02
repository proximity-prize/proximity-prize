import ProximityPrize.SubmissionLower.CouponPanel20
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 48000
set_option synthInstance.maxHeartbeats 180000
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
section
namespace ahk.Geo.ahm.ahl.dZv.d3m
open Finset
/-- A strip is an interval on the first axis, split at consecutive positions on
    the second axis. Each patch stores the second-axis width in its low 15 bits. -/
structure dFH where
 width:ℕ
 patches:List ℕ
abbrev Check:=ℕ→ℕ→ℕ→ℕ→ℕ→Bool
abbrev a4v:=ℕ→ℕ→ℕ→ℕ→ℕ→ℕ
def limit(i:ℕ):ℕ:=min (88021-5*i) ((28892-i)/2)+1
def d3r(w:ℕ):ℕ:=w%32768
def d3o(w:ℕ):ℕ:=w >>> 15
def d3p(f:ℕ→ℕ→ℚ)(i j m n:ℕ):ℚ:=
 ∑r∈range m, ∑s∈range n,f (i+r) (j+s)
def d3w(f:ℕ→ℕ→ℚ)(i m:ℕ):ℚ:=
 ∑r∈range m, ∑s∈range (limit (i+r)),f (i+r) s
private theorem d3n{i j:ℕ}(h:i≤j):limit j≤limit i:=by
 unfold limit
 apply Nat.succ_le_succ
 exact min_le_min (by omega) (by omega)
private theorem d3q(f:ℕ→ℕ→ℚ)(i j m n n':ℕ):
  d3p f i j m (n+n')=d3p f i j m n+d3p f i (j+n) m n':=by
 unfold d3p
 rw[←sum_add_distrib]
 apply sum_congr rfl
 intro r _
 rw[sum_range_add]
 congr 1
 apply sum_congr rfl
 intro s _
 congr 1
 omega
private theorem d3x(f:ℕ→ℕ→ℚ)(i m n:ℕ):
  d3w f i (m+n)=d3w f i m+d3w f (i+m) n:=by
 unfold d3w
 rw[sum_range_add]
 congr 1
 apply sum_congr rfl
 intro r _
 rw[show i+(m+r)=i+m+r by omega]
/-- An executable check for the bill on a full strip. A partial last patch may
    extend beyond the available second-axis range. -/
def d3s(ok:Check)(aav:a4v)(i m j:ℕ):List ℕ→Option ℕ
 | []=>if limit i≤j then some 0 else none
 | w::ws=>
  let n:=d3r w
  let c:=d3o w
  if ok i j m n c then
   (d3s ok aav i m (j+n) ws).map (fun total=>aav i j m n c+total)
  else none
/-- The budget of consecutive first-axis strips, with an explicit ending index.
    The explicit index permits the same check on a subtable. -/
def d3u(ok:Check)(aav:a4v)(stop i:ℕ):List dFH→Option ℕ
 | []=>if stop≤ i then some 0 else none
 | s::ss=>do
  let q ←d3s ok aav i s.width 0 s.patches
  let r ←d3u ok aav stop (i+s.width) ss
  return q+r
variable{ok:Check}{aav:a4v}{f:ℕ→ℕ→ℚ}
abbrev cfM(ok:Check) (aav:a4v) (f:ℕ→ℕ→ℚ):Prop:=
 ∀i j m n w,ok i j m n w=true→d3p f i j m n≤aav i j m n w
private theorem d3t(hpay:cfM ok aav f)(ws:List ℕ){i m j V:ℕ}
  (h:d3s ok aav i m j ws=some V):
  ∃n,limit i≤j+n∧d3p f i j m n≤V:=by
 induction ws generalizing j V with
 | nil=>
  by_cases hh:limit i≤j
  · simp only[d3s,if_pos hh,Option.some.injEq] at h
    subst V
    exact⟨0,by simpa using hh,by simp[d3p]⟩
  · simp[d3s,hh] at h
 | cons w ws ih=>
  let n:=d3r w
  let c:=d3o w
  have hs:(if ok i j m n c then
    (d3s ok aav i m (j+n) ws).map (fun total=>aav i j m n c+total)
   else none)=some V:=h
  split at hs
  · rename_i hw
    cases he:d3s ok aav i m (j+n) ws with
    | none=>simp[he] at hs
    | some Q=>
     simp only[he,Option.map_some,Option.some.injEq] at hs
     subst V
     obtain⟨r,hr,ad3⟩:=ih he
     refine⟨n+r,by omega,?_⟩
     rw[d3q,Nat.cast_add]
     exact add_le_add (hpay i j m n c hw) ad3
  · simp at hs
theorem d3y(hnn:∀i j,0≤f i j)(hpay:cfM ok aav f)
  {ws:List ℕ}{i m V:ℕ}(h:d3s ok aav i m 0 ws=some V):
  d3w f i m≤V:=by
 obtain⟨n,hn,hs⟩:=d3t hpay ws h
 refine le_trans ?_ hs
 unfold d3w d3p
 apply sum_le_sum
 intro r _
 simp only[zero_add]
 apply sum_le_sum_of_subset_of_nonneg
 · exact range_mono ((d3n (show i≤ i+r by omega)).trans (by omega))
 · exact fun s _ _=>hnn _ s
private theorem d3v(hnn:∀i j,0≤f i j)(hpay:cfM ok aav f)
  (ss:List dFH){stop i V:ℕ}(h:d3u ok aav stop i ss=some V):
  ∃m,stop≤ i+m∧d3w f i m≤V:=by
 induction ss generalizing i V with
 | nil=>
  by_cases hh:stop≤ i
  · simp only[d3u,if_pos hh,Option.some.injEq] at h
    subst V
    exact⟨0,by simpa using hh,by simp[d3w]⟩
  · simp[d3u,hh] at h
 | cons s ss ih=>
  cases hfirst:d3s ok aav i s.width 0 s.patches with
  | none=>simp[d3u,hfirst] at h
  | some q=>
   cases htail:d3u ok aav stop (i+s.width) ss with
   | none=>simp[d3u,hfirst,htail] at h
   | some r=>
    simp[d3u,hfirst,htail] at h
    subst V
    obtain⟨m,hend,hrest⟩:=ih htail
    refine⟨s.width+m,by omega,?_⟩
    rw[d3x,Nat.cast_add]
    exact add_le_add (d3y hnn hpay hfirst) hrest
theorem d3z(hnn:∀i j,0≤f i j)(hpay:cfM ok aav f)
  {ss:List dFH}{stop i V:ℕ}(h:d3u ok aav stop i ss=some V):
  d3w f i (stop-i)≤V:=by
 obtain⟨m,hm,hbound⟩:=d3v hnn hpay ss h
 refine le_trans ?_ hbound
 unfold d3w
 exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
  (fun r _ _=>sum_nonneg fun j _=>hnn _ _)
end ahk.Geo.ahm.ahl.dZv.d3m
end
section
namespace ahk.Geo.ahm.ahl.dZv
open Finset
abbrev d3A(e b:ℕ):Prop:=
 ∃z:a5l,z.e=e∧z.b=b∧z.B=d0o b∧z.Valid∧d2U z (d0n e b)
def d3D(z:a5l)(ss:List d3m.dFH):Option ℕ:=
 d3m.d3u (fun i j m n w=>decide (valid z i j m n w)) (aav z) 17605 0 ss
theorem d2U.d3B{z:a5l}{ss:List d3m.dFH}{aKV bound:ℕ}
  (hc:d3D z ss=some aKV)(hb:aKV≤bound):d2U z bound:=by
 intro f hn ad3
 have hpays:d3m.cfM (fun i j m n w=>decide (valid z i j m n w)) (aav z) f:=by
  intro i j m n w hw
  exact ad3 i j m n w (of_decide_eq_true hw)
 unfold d3D at hc
 have hsum:d3m.d3w f 0 (17605-0)≤(aKV:ℚ):=d3m.d3z hn hpays hc
 simpa only[d3m.d3w,d3m.limit,Nat.sub_zero,zero_add] using hsum.trans (Nat.cast_le.mpr hb)
end ahk.Geo.ahm.ahl.dZv
end
end
