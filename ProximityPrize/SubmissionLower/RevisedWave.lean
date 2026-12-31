import ProximityPrize.SubmissionLower.RevisedPayment
import ProximityPrize.SubmissionLower.QuinticSpectrum
import ProximityPrize.SubmissionLower.RevisedCeiling
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
namespace Iris71.Certificate.Tangent
open Iris71.Motion
section
variable{n:ℕ}{a T g ρ X₀ k L:ℚ}
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000
def force(n:ℕ)(a T k:ℚ):ℚ:=
 T*((n:ℚ)+1+((n:ℚ)-1)*k^2)-2*n*k*a

theorem boundary(hn:n=2∨n=3)(hx:0<X₀)(hk:0<k)(hu:k≤1)
  (ht:0≤T)(hρ:X₀*(X₀*(1-k^2))^n≤ρ)
  (h₁:0≤force n a T k)(h₂:force n a T k≤((n:ℚ)+1)*(T*(X₀*(1-k^2))))
  (hg:if n=2 then 4*g≤3*X₀+1 else g≤X₀)
  (hp:a*(1-X₀)+T*X₀*k≤L):
  ∃α β,Face n ρ a T g L X₀ 1 (X₀*(1-k^2)) k α β:=by
 let m:=X₀*(1-k^2)
 let w:ℚ:=2*n*k
 have hn':0<(n:ℚ):=by rcases hn with rfl|rfl<;>norm_num
 have hw:0<w:=by unfold w;positivity
 have hm:0≤ m:=mul_nonneg hx.le (sub_nonneg.mpr (pow_le_one₀ hk.le hu))
 let α:=force n a T k/w
 let β:=T*m/w
 have ha:0≤α:=div_nonneg h₁ hw.le
 have hb:0≤β:=div_nonneg (mul_nonneg ht hm) hw.le
 have hα:w*α=force n a T k:=mul_div_cancel₀ _ hw.ne'
 have hβ:w*β=T*m:=mul_div_cancel₀ _ hw.ne'
 have hab:α≤((n:ℚ)+1)*β:=by
  apply le_of_mul_le_mul_left _ hw
  rw[hα,mul_left_comm w,hβ]
  exact h₂
 have hc:(if n=2 then capThree α β g else capFour α β g)≤α*X₀+β:=by
  rcases hn with rfl|rfl
  · rw[if_pos rfl] at hg ⊢
    norm_num at hab
    unfold capThree
    apply le_trans (min_le_right ..)
    apply le_trans (min_le_right ..)
    rw[max_eq_right (by linarith only[hab]:0≤3*β-α)]
    linarith only[mul_le_mul_of_nonneg_left hg ha]
  rw[if_neg (by decide:¬(3:ℕ)=2)] at hg ⊢
  norm_num at hab
  unfold capFour
  rw[max_eq_left (by linarith only[hab]:α-4*β≤0),zero_mul]
  linarith only[mul_le_mul_of_nonneg_left hg ha]
 refine⟨α,β,hn,hx,by norm_num,hm,by rw[mul_one];exact hρ,hk,ha,hb,?_,?_,?_⟩
 · change _≤w*α
   rw[hα,force,motionSlope]
   field_simp
   exact le_of_eq (by ring)
 · rw[div_one]
   exact hβ.ge
 have hy:w*(a+ (α*X₀+β)-L)≤((n:ℚ)+2)*T*m:=by
  rw[mul_sub,mul_add,mul_add,←mul_assoc w α,hα,hβ]
  unfold w force m
  linarith only[mul_le_mul_of_nonneg_left hp hw.le]
 exact(mul_le_mul_of_nonneg_left (sub_le_sub (add_le_add le_rfl hc) le_rfl) hw.le).trans hy
end
section
variable{n N i S a T g z x k:ℕ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 22000
def boundaryTest(n N i S a T g z x k:ℕ):Bool:=
 let h:=S^2-k^2
 let d:=T*((n+1)*S^2+(n-1)*k^2)
 let b:=2*n*k*a*S
 decide (0<x∧x≤S∧0<k∧k≤S∧g≤S ∧
  N*x*(x*h)^n≤ i*S*(S^3)^n∧b≤d∧d*S≤b*S+(n+1)*T*x*h ∧
  (if n=2 then 4*g≤3*x+S else g≤x)∧a*(S-x)*S+T*x*k≤z*S*S)

theorem boundaryTest.sound(hn:n=2∨n=3)(hN:0<N)(hs:0<S)
  (h:boundaryTest n N i S a T g z x k=true):
  rat S g≤1∧ ∃X₀ U m k α β,Face n (strip N i) (rat S a) (rat S T) (rat S g)
   (rat S z) X₀ U m k α β:=by
 simp only[boundaryTest,decide_eq_true_eq] at h
 obtain⟨hx,hx',hk,hk',hg,hr,hd,hu,hb,hp⟩:=h
 have h₀:(0:ℚ)<S:=by exact_mod_cast hs
 have h₁:(0:ℚ)<x:=by exact_mod_cast hx
 have h₂:(0:ℚ)<k:=by exact_mod_cast hk
 have h₃:(0:ℚ)<N:=by exact_mod_cast hN
 have hw:k^2≤S^2:=Nat.pow_le_pow_left hk' _
 have h₄:1≤n:=by omega
 refine⟨(div_le_one h₀).mpr (by exact_mod_cast hg),rat S x,1,rat S x*(1-(rat S k)^2),rat S k,?_⟩
 apply boundary hn (div_pos h₁ h₀) (div_pos h₂ h₀)
  ((div_le_one h₀).mpr (by exact_mod_cast hk')) (rat_nonneg _ _)
 · have u:(N:ℚ)*x*(x*((S:ℚ)^2-(k:ℚ)^2))^n≤ i*(S:ℚ)*((S:ℚ)^3)^n:=by
    exact_mod_cast show N*x*(x*(S^2-k^2))^n≤ i*S*(S^3)^n from hr
   unfold strip
   rw[show(x:ℚ)/S*(1-((k:ℚ)/S)^2)=x*((S:ℚ)^2-(k:ℚ)^2)/(S:ℚ)^3 by field_simp,div_pow]
   field_simp
   linarith only[u]
 · have u:2*(n:ℚ)*k*a*S≤T*(((n:ℚ)+1)*S^2+((n:ℚ)-1)*k^2):=by
    exact_mod_cast hd
   unfold force rat
   field_simp
   linarith only[u]
 · have u:T*(((n:ℚ)+1)*S^2+((n:ℚ)-1)*k^2)*S ≤
     2*(n:ℚ)*k*a*S*S+((n:ℚ)+1)*T*x*((S:ℚ)^2-(k:ℚ)^2):=by
    exact_mod_cast hu
   unfold force rat
   field_simp
   linarith only[u]
 · split<;>rename_i he
   · rw[if_pos he] at hb
     have u:4*(g:ℚ)≤3*x+S:=by exact_mod_cast hb
     unfold rat
     field_simp
     linarith only[u]
   rw[if_neg he] at hb
   exact(rat_le hs).mpr hb
 have u:(a:ℚ)*((S:ℚ)-x)*S+T*x*k≤(z:ℚ)*S*S:=by exact_mod_cast hp
 unfold rat
 field_simp
 linarith only[u]
end
section
variable{n N i S a T g t s δ b v r z Z₀ X₀ U m k α β u p₂ p₃:ℕ}{Q:ℚ}
set_option maxHeartbeats 2000000
set_option maxRecDepth 22000
/-- A zero U selects the analytic boundary, all other values use the full plane. -/
def boundaryLine(n N i S t s δ b v r a T z Z₀ g p₂ p₃ X₀ U m k α β u:ℕ):Bool:=
 if U=0 then decide (z≤Z₀) && timedLimit N S t s δ b v r Z₀ g p₂ p₃ i &&
  boundaryTest n N i S a T g (Z₀-z) X₀ k
 else clockLine n N i S t s δ b v r a T z Z₀ g p₂ p₃ X₀ U m k α β u

theorem boundaryLine.sound(hn:n=2∨n=3)(hN:0<N)(hS:S=100000000)
  (hs:0<s)(hδ:0<δ)(hδs:δ≤ s)(hb:0<b)(hr:0<r)(hQ:rat r v≤Q)
  (h:boundaryLine n N i S t s δ b v r a T z Z₀ g p₂ p₃ X₀ U m k α β u=true):
  ClockRoute n (rat S t) (rat S s) (rat S δ) (rat S b) Q (strip N i) (rat S a) (rat S T) (rat S z) (rat S Z₀):=by
 unfold boundaryLine at h
 by_cases hu:U=0
 · rw[if_pos hu] at h
   simp only[Bool.and_eq_true,decide_eq_true_eq] at h
   obtain⟨⟨hz,hc⟩,hf⟩:=h
   have hp:0<S:=by omega
   obtain⟨hg,X₁,Y₁,m',k',α',β',f⟩:=boundaryTest.sound hn hN hp hf
   refine⟨rat_nonneg _ _,rat S g,X₁,Y₁,m',k',α',β',hg,
    fun hR hw P hP=>timedLimit.sound hN hS hs hδ hδs hb hr hc hP hQ hR hw,?_⟩
   rwa[←rat_sub hz]
 rw[if_neg hu] at h
 exact clockLine.sound hn hN hS hs hδ hδs hb hr hQ h

end
end Iris71.Certificate.Tangent
namespace Iris71.Certificate.Corridor.Auction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Iris71.Geo Iris71.Motion Finset
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 23000
/-- A strip uses a clock width directly, or a supporting plane. The clock is
    tested after the proposed exit time only. -/
structure Ray72 where
 x:ℕ
 g:ℕ
 y:ℕ
 v:ℕ
 «X» : ℕ
 U:ℕ
 m:ℕ
 k:ℕ
 α:ℕ
 β:ℕ
 u:ℕ

def Ray72.test(r:Ray72)(d:ℕ)(i:Bin)(a T z j cap:ℕ):Bool:=
 if cap≤r.x then true else
  Tangent.boundaryLine d 1024 j 100000000 215000 i.gap (i.stop-215000) 170000 i.lo 200
   a T z r.x r.g r.y r.v r.«X» r.U r.m r.k r.α r.β r.u

def pass72 (r : ℕ → Ray72) (d M : ℕ) (i : Bin) (a T z : ℕ) («X» : ℕ → ℕ) : Bool :=
 decide (sumN 1024 (fun j=>(r j).x)<1024*M) &&
 allN 1024 (fun j => (r j).test d i a T z j (cell «X» j))

def Witnesses (r : Sequence72) (d M limit : ℕ) (i : Bin) («X» : ℕ → ℕ) : Prop :=
 ∀j≤r.last,r.w j≤limit→ ∃f:ℕ→Ray72,
  pass72 f d M i (r.a j) (r.T j) (r.z (j+1)) «X» = true

variable{M G C k:ℕ}{E:ℚ}{D:Interval.Terms E}{L:Layers (value M)}{i j:Bin}
variable {F : Motion} {mode d limit : ℕ} {«X» : ℕ → ℕ} {cut : ℚ} {r : Sequence72} {cfg : DualRate}
variable{ι:Type}{I:Finset ι}{w t N':ι→ℚ}

theorem Witnesses.ready
  (H:F.Timed cut mode L I w t N' (value 215000) (value i.gap) (value (i.stop-215000))
   (value 170000) (rat 200 i.lo))
  (hD:d=if mode=3 then 2 else 3)
  (hX : PayTable L 1024 100000000 «X»)
  (hi:i.check=true)(hC:cfg.Valid F 100000000 cut)
  (ok:r.checked i cfg=true)(cap:(∑l∈I,w l)≤value limit)
  (paths : Witnesses r d M limit i «X») : r.toRows.Ready 100000000 215000 i.stop I w t := by
 have hs₀:0<100000000:=by decide
 apply Rows.ready hs₀ ok
 intro b hb hrate
 by_cases hh:r.w b≤limit
 · obtain⟨f,hf⟩:=paths b hb hh
   simp only[pass72,Bool.and_eq_true,decide_eq_true_eq,allN_eq] at hf
   have rate:=DualRate.check.sound hs₀ hC hrate
   obtain⟨hs,hδ,ht,hu⟩:=clock_range hi
   have hδ':0< i.stop-215000:=by
    by_contra! h
    rw[show i.stop-215000=0 by omega] at hδ
    norm_num[value,rat] at hδ
   have hs':0< i.gap:=by
    by_contra! h
    rw[show i.gap=0 by omega] at hs
    norm_num[value,rat] at hs
   intro J hJ hp hw
   by_contra! hz
   have hl:(1024:ℚ)*value M≤ ∑u∈range 1024,value (f u).x:=by
    have main (u:ℕ) (hu':u<1024):
      L.RelaxedWidth 1024 (strip 1024 u) (value (f u).x):=by
     have hit:=hf.2 u hu'
     unfold Ray72.test at hit
     by_cases hu₀ : cell «X» u ≤ (f u).x
     · have v:=hX.width.bound u hu'
       have he : value (cell «X» u) ≤ value (f u).x := (rat_le hs₀).mpr hu₀
       exact⟨rat_nonneg _ _,v.2.imp (fun z=>z.trans he) (fun z=>Layers.Width.mono L z he)⟩
     rw[if_neg hu₀] at hit
     have hd:d=2∨d=3:=by rw[hD];split<;>simp
     obtain⟨hv,g,x,y,m,v,α,β,hg,hc,hface⟩:=Tangent.boundaryLine.sound hd (by decide) rfl
      hs' hδ' (Dual.val_le.mp (ht.trans hu)) (by decide) (by decide) le_rfl hit
     exact(H.width rate hJ hw hz.le (strip_nonneg _ _) hD hg hv hc hface).relax
    exact_mod_cast L.integrate_relaxed (by decide:0<1024) main
   have hsum:=rat_lt hs₀ hf.1
   rw[rat_sum] at hsum
   apply hsum.not_ge
   refine le_trans ?_ hl
   unfold value rat
   push_cast
   exact le_of_eq (by ring)
 intro J hJ _ hw
 have hu:(∑l∈J,w l)≤ ∑l∈I,w l:=
  sum_le_sum_of_subset_of_nonneg hJ (fun l hl _=>H.nonneg l hl)
 exact(hh ((rat_le hs₀).mp (hw.trans (hu.trans cap)))).elim
end
section
variable{N:Net Ω (Fin 5)}{M G C k:ℕ}{E:ℚ}{D:Interval.Terms E}{L:Layers (value M)}{i j:Bin}
variable{pool:Finset (Ideal R)}{row:Ideal R→Dual.Entry}{b:Ideal R→Bool}
variable{cost:ℕ→ℕ→ Prop}{l:List Bin}{d:Docket}
set_option maxHeartbeats 2700000
set_option maxRecDepth 26000
theorem first_half(A:Ideal R)(axis:Bool)(he:0<E)(hp:Parent A axis):
  (multiplier axis E*degreeG A)/2≤firstProjection.actual E axis A:=by
 change multiplier axis E*degreeG A/2 ≤
  multiplier axis E*(degreeG A/2+firstProjection.I A/(4*firstProjection.β))
 rw[mul_div_assoc]
 apply mul_le_mul_of_nonneg_left _ (mult_pos he _).le
 have hi:0≤firstProjection.I A:=div_nonneg
  (mixed_nonneg ((repeat_pair jet_good firstProjection.gu).cons jet_good) hp.size.le) (by norm_num)
 exact le_add_of_nonneg_right (div_nonneg hi (mul_pos (by norm_num) firstProjection.β_pos).le)

theorem total_gh(cert:Limits M k D)(hi:i∈Settlement.lane k)
  (sv:WindowSurvey N G C E L)(src:FourSources D N C L i pool row)
  (reg:Register N C E i pool b row):
  (∑P∈pool,(row P).g)≤value 292000000000 ∧
  (∑P∈pool,(row P).h)≤value 146000000000:=by
 have base:=cert.bound hi src.B reg.stop
 constructor
 · have hg:∀P∈pool,(row P).g≤2*(row P).H:=by
    intro P hp
    have h₀:0≤(row P).H:=src.B.nonneg P hp
    unfold Dual.Entry.g
    split
    · rename_i h
      by_cases he:P= ⊥
      · rw[(reg.idle P hp he).1] at h
        contradiction
      have hhalf:=first_half P _ sv.scale.large (reg.parent P hp he)
      rw[reg.jet P hp he,reg.first P hp he]
      linarith only[hhalf]
    exact mul_nonneg (by norm_num) h₀
   apply le_trans (sum_le_sum hg)
   rw[←mul_sum]
   norm_num[value,rat]
   linarith only[base]
 have hh:∀P∈pool,(row P).h≤(row P).H:=by
  intro P hp
  unfold Dual.Entry.h
  split
  · exact le_rfl
  exact src.B.nonneg P hp
 exact(sum_le_sum hh).trans (base.trans_eq (by norm_num[value,rat]))

def Docket.Complete(d:Docket)(k M:ℕ)(i:Bin):Prop:=
 (Docket.needed k i 0=true→ Witnesses d.jet 2 M 292000000000 i (d.parcel.cap i)) ∧
 (Docket.needed k i 1=true→ Witnesses d.front 3 M 146000000000 i (d.parcel.cap i))

theorem Docket.Complete.receipt(h:d.Complete k M i)(ok:d.ok k M i D=true)
  (cert:Limits M k D)(hi:i∈Settlement.lane k)
  (sv:WindowSurvey N G C E L)(loc:Located N C L cost l i j)
  (src:FourSources D N C L i pool row)(reg:Register N C E i pool b row)
  (a:Lot)(ha:a∈(fees k i).lots)(hs:WindowRows.serves k i a.slot=false):
  GridBound pool row a:=by
 simp only[Docket.ok,Bool.and_eq_true] at ok
 obtain⟨⟨⟨hc,hg⟩,hh⟩,hfees⟩:=ok
 have cap:=total_gh cert hi sv src reg
 have paid:=WindowRows.pay (p:=d.parcel) sv loc hc
 have good:a.affords (d.get a.slot).toRows=true:=by
  have he:=List.all_eq_true.mp hfees a ha
  simpa only[hs,Bool.false_eq_true,if_false] using he
 have need:Docket.needed k i a.slot=true:=by
  unfold Docket.needed
  rw[hs,Bool.and_eq_true,List.any_eq_true]
  exact⟨rfl,a,ha,by simp⟩
 refine⟨(d.get a.slot).last,fun j=>value ((d.get a.slot).w j),
  fun j=>value ((d.get a.slot).z j),value 215000,value i.stop,?_,?_,Lot.cost good⟩
 · match he:a.slot with
   | 0=>
    rw[he] at need
    rw[ite_eq_left need] at hg
    exact Witnesses.ready src.jet rfl paid loc.valid D.gv hg cap.1 (h.1 need)
   | 1=>
    rw[he] at need
    rw[ite_eq_left need] at hh
    exact Witnesses.ready src.plane rfl paid loc.valid D.hv hh cap.2 (h.2 need)
   | s+2=>
    rw[he] at hs
    contradiction
 refine⟨?_,reg.time,reg.stop⟩
 match a.slot with
 | 0=>exact src.jet.nonneg
 | 1=>exact src.plane.nonneg
 | 2=>exact src.B.nonneg
 | _+3=>exact src.J.nonneg
end
end Iris71.Certificate.Corridor.Auction
