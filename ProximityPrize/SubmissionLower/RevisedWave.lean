import ProximityPrize.SubmissionLower.QuinticPanel1N1
import ProximityPrize.SubmissionLower.CoastStock18
import ProximityPrize.SubmissionLower.QuinticSpectrum
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
namespace Iris71.Certificate.Corridor.Auction
set_option backward.isDefEq.respectTransparency false
open Finset Iris71.Geo Iris71.Certificate.Data
variable{ι:Type}{pool:Finset ι}{w t:ι→ℚ}
variable{M k:ℕ}{E:ℚ}{i:Bin}{L:Layers (value M)}
variable{a:Interval.Terms E}
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
def lastBand(i:Bin)(T r p:ℕ):CoarseRows:=
 ⟨⟨0,fun _=>146000000000,fun b=>if b=0 then 215000 else i.stop+1⟩,
  fun _=>T,fun _=>r,fun _=>p⟩
def limitTest(M:ℕ)(i:Bin)(a:Interval.Terms E)(r:CoarseRows):Bool:=
 decide (i.hi≤8100∧M≤100000000∧r.w r.last≤146000000000) &&
  r.tight 1024 100000000 M 215000 i.stop i.gap a.gl fourthR fourthP
   (unbounded 1024 100000000) cumU cumV
def Limits(M k:ℕ)(a:Interval.Terms E):Prop:=
 ∀i∈Settlement.lane k, ∃r,limitTest M i a r=true
theorem Limits.prices(h:Limits M k a)(hi:i∈Settlement.lane k):rat 200 i.hi≤81/2:=by
 obtain⟨_,h⟩:=h i hi
 have u:=(of_decide_eq_true (Bool.and_eq_true_iff.mp h).1).1
 exact((rat_le (by decide:0<200)).mpr u).trans (by norm_num[rat])
theorem Limits.bound(h:Limits M k a)(hi:i∈Settlement.lane k)
  (h₀:CoarseSource L (value 215000) (value i.gap) (E*Dual.V) pool w t)
  (ht:∀P∈pool,t P≤value i.stop):(∑P∈pool,w P)≤1460:=by
 obtain⟨r,hr⟩:=h i hi
 obtain⟨hc,hh⟩:=Bool.and_eq_true_iff.mp hr
 obtain⟨_,hm,hf⟩:=of_decide_eq_true hc
 have he:a.g.E*a.g.V=E*Dual.V:=by rw[a.gc.heavy,a.gc.volume]
 rw[←he] at h₀
 have hl:value M≤1:=(Dual.val_le.mpr hm).trans (by norm_num[Dual.val,Dual.unit,rat])
 have hg:=CoarseRows.readyTight (J:=r) h₀ (PayTable.free (by decide) (by decide) hl L) commonQuad a.gv hh
 have hu:=(Grid.row hg r.last le_rfl).prefix h₀.nonneg (rat_nonneg _ _) (Grid.last hg)
 rw[filter_true_of_mem ht] at hu
 exact hu.trans ((Dual.val_le.mpr hf).trans (by norm_num[Dual.val,Dual.unit,rat]))
def atEnd0(i:Bin):CoarseRows:=
 if i.lo=0 then lastBand i 3843052 22405184 14194394869644370 else
 if i.lo=1900 then lastBand i 3843052 21833753 14093261274725410 else
 if i.lo=3000 then lastBand i 3843052 21525084 14060473494387714 else
 if i.lo=3900 then lastBand i 3843052 21114508 13990900392901602 else
 if i.lo=4500 then lastBand i 3843052 20773506 13933167442508738 else
 if i.lo=4830 then lastBand i 3843052 20773506 13933167442508738 else
 if i.lo=5080 then lastBand i 3843052 20489716 13883555201530786 else
 if i.lo=5250 then lastBand i 3843052 20253020 13844039354923906 else
 if i.lo=5380 then lastBand i 3843052 20253020 13844039354923906 else
 if i.lo=5480 then lastBand i 3843052 20067924 13808193557871474 else
 if i.lo=5570 then lastBand i 3843052 19918794 13780382570888034 else
 if i.lo=5650 then lastBand i 3843052 19783121 13750637774879570 else
 if i.lo=5720 then lastBand i 3843052 19729156 13744398261140290 else
 if i.lo=5780 then lastBand i 3843052 19682854 13735170523904834 else
 if i.lo=5830 then lastBand i 3843052 19599790 13717856436992818 else
 if i.lo=5870 then lastBand i 3843052 19570701 13715633791417138 else
 if i.lo=5910 then lastBand i 3843052 19478529 13695189747088162 else
 if i.lo=5940 then lastBand i 3843052 19478529 13695189747088162 else
 if i.lo=5970 then lastBand i 3843052 19439226 13689505357871906 else
 if i.lo=5987 then lastBand i 3843052 19439226 13689505357871906 else
 if i.lo=6004 then lastBand i 3843052 19337316 13665699427891986 else
 if i.lo=6021 then lastBand i 3843052 19337316 13665699427891986 else
 if i.lo=6038 then lastBand i 3843052 19337316 13665699427891986 else
 if i.lo=6055 then lastBand i 3843052 19280416 13654050402843410 else
 if i.lo=6072 then lastBand i 3843052 19280416 13654050402843410 else
 if i.lo=6089 then lastBand i 3843052 19280416 13654050402843410 else
 if i.lo=6106 then lastBand i 3843052 19224024 13648011678825218 else
 if i.lo=6123 then lastBand i 3843052 19224024 13648011678825218 else
 if i.lo=6140 then lastBand i 3843052 19224024 13648011678825218 else
 if i.lo=6160 then lastBand i 3843052 19130323 13622641307007746 else
 if i.lo=6190 then lastBand i 3843052 19130323 13622641307007746 else
 if i.lo=6220 then lastBand i 3843052 19054698 13610028061801202 else
 if i.lo=6250 then lastBand i 3843052 18978621 13597211879389922 else
 if i.lo=6280 then lastBand i 3843052 18978621 13597211879389922 else
 if i.lo=6300 then lastBand i 3843052 18889175 13579814040615634 else
 if i.lo=6320 then lastBand i 3843052 18889175 13579814040615634 else
 if i.lo=6340 then lastBand i 3843052 18889175 13579814040615634 else
 if i.lo=6360 then lastBand i 3843052 18791812 13554280460040914 else
 if i.lo=6380 then lastBand i 3843052 18791812 13554280460040914 else
 if i.lo=6400 then lastBand i 3843052 18716297 13542749546592962 else
 if i.lo=6420 then lastBand i 3843052 18716297 13542749546592962 else
 if i.lo=6440 then lastBand i 3843052 18716297 13542749546592962 else
 if i.lo=6460 then lastBand i 3843052 18625918 13526110843288242 else
 if i.lo=6480 then lastBand i 3843052 18625918 13526110843288242 else
 if i.lo=6500 then lastBand i 3843052 18525642 13506032944921250 else
 if i.lo=6520 then lastBand i 3843052 18525642 13506032944921250 else
 if i.lo=6545 then lastBand i 3843052 18525642 13506032944921250 else
 if i.lo=6570 then lastBand i 3843052 18346554 13455244956646034 else
 if i.lo=6600 then lastBand i 3843052 18070072 13376521427335778 else
 if i.lo=6630 then lastBand i 3843052 18070072 13376521427335778 else
 if i.lo=6660 then lastBand i 3843052 17789191 13295785705847346 else
 if i.lo=6700 then lastBand i 3843052 17503830 13212985178831362 else
 if i.lo=6760 then lastBand i 3843052 17503830 13212985178831362 else
 if i.lo=6820 then lastBand i 3843052 16987908 13064834576923042 else
 if i.lo=6880 then lastBand i 3843052 16987908 13064834576923042 else
 if i.lo=6920 then lastBand i 3843052 16486589 12919891241843010 else
 if i.lo=6960 then lastBand i 3843052 16486589 12919891241843010 else
 if i.lo=7000 then lastBand i 3843052 16486589 12919891241843010 else
 if i.lo=7100 then lastBand i 3843052 15748714 12708767829440674 else
 if i.lo=7250 then lastBand i 3843052 14689447 12409920783759250 else
 if i.lo=7500 then lastBand i 3843052 13161503 11991701564536210 else
 if i.lo=7800 then lastBand i 3843052 10596270 11337662870958162 else
 lastBand i 0 0 0
theorem limits0:Limits 11912438 0 Interval.bill0:=by
 have h:(Settlement.lane 0).all (fun i=>limitTest 11912438 i Interval.bill0 (atEnd0 i))=true:=by decide+kernel
 exact fun i hi=>⟨atEnd0 i,List.all_eq_true.mp h i hi⟩
def atEnd1(i:Bin):CoarseRows:=
 if i.lo=0 then lastBand i 3892699 26455599 53688186074977495251663390515063104308197793134929807561792564498787697558 else
 if i.lo=2500 then lastBand i 3892699 25727053 870561563593051453114816846419589506779810500 else
 if i.lo=3700 then lastBand i 3892699 22969135 14834381503970418 else
 if i.lo=4500 then lastBand i 3892699 20774470 14188555861605282 else
 if i.lo=5000 then lastBand i 3892699 19306468 13758250604411634 else
 if i.lo=5400 then lastBand i 3892699 18064918 13394888854977090 else
 if i.lo=5700 then lastBand i 3892699 17073326 13109539817765266 else
 if i.lo=6000 then lastBand i 3892699 16027096 12812775831222450 else
 if i.lo=6300 then lastBand i 3892699 14898857 12496285059889042 else
 if i.lo=6600 then lastBand i 3892699 13687392 12159052817741346 else
 if i.lo=6900 then lastBand i 3892699 12255521 11783700593357762 else
 if i.lo=7200 then lastBand i 3892699 10326162 11313447845343010 else
 if i.lo=7500 then lastBand i 3892699 6365225 10685409810028834 else
 lastBand i 0 0 0
theorem limits1:Limits 12176043 1 Interval.bill1:=by
 have h:(Settlement.lane 1).all (fun i=>limitTest 12176043 i Interval.bill1 (atEnd1 i))=true:=by decide+kernel
 exact fun i hi=>⟨atEnd1 i,List.all_eq_true.mp h i hi⟩
def atEnd2(i:Bin):CoarseRows:=
 if i.lo=0 then lastBand i 4022479 21996617 14598917438159826 else
 if i.lo=2500 then lastBand i 4022479 18670195 13627271281752642 else
 if i.lo=3700 then lastBand i 4022479 16750838 13079517996366050 else
 if i.lo=4500 then lastBand i 4022479 15292935 12671207266695042 else
 if i.lo=5000 then lastBand i 4022479 14251573 12387411933902402 else
 if i.lo=5400 then lastBand i 4022479 13320483 12141529351173346 else
 if i.lo=5700 then lastBand i 4022479 12523191 11935127181570946 else
 if i.lo=6000 then lastBand i 4022479 11666457 11720036293128642 else
 if i.lo=6300 then lastBand i 4022479 10641424 11481825595731730 else
 if i.lo=6600 then lastBand i 4022479 9250723 11194225995655714 else
 if i.lo=6900 then lastBand i 4022479 6293591 10837348573091442 else
 lastBand i 0 0 0
theorem limits2:Limits 12559854 2 Interval.bill2:=by
 have h:(Settlement.lane 2).all (fun i=>limitTest 12559854 i Interval.bill2 (atEnd2 i))=true:=by decide+kernel
 exact fun i hi=>⟨atEnd2 i,List.all_eq_true.mp h i hi⟩
def atEnd3(i:Bin):CoarseRows:=
 if i.lo=0 then lastBand i 3859392 22555396 14470544086907986 else
 if i.lo=2500 then lastBand i 3859392 21759065 14344121724550162 else
 if i.lo=3700 then lastBand i 3859392 21230972 14266543877766114 else
 if i.lo=4500 then lastBand i 3859392 20222973 14015645846977394 else
 if i.lo=5000 then lastBand i 3859392 18810145 13600171111856834 else
 if i.lo=5400 then lastBand i 3859392 17622104 13251820273121810 else
 if i.lo=5700 then lastBand i 3859392 16670517 12977584463788386 else
 if i.lo=6000 then lastBand i 3859392 15668294 12693279103629442 else
 if i.lo=6300 then lastBand i 3859392 14578196 12387057599100770 else
 if i.lo=6600 then lastBand i 3859392 13457887 12079690412045810 else
 if i.lo=6900 then lastBand i 3859392 12302419 11772722656949266 else
 if i.lo=7200 then lastBand i 3859392 10874203 11415223537873138 else
 if i.lo=7500 then lastBand i 3859392 8572332 10927038227654834 else
 lastBand i 0 0 0
theorem limits3:Limits 12113000 3 Interval.bill3:=by
 have h:(Settlement.lane 3).all (fun i=>limitTest 12113000 i Interval.bill3 (atEnd3 i))=true:=by decide+kernel
 exact fun i hi=>⟨atEnd3 i,List.all_eq_true.mp h i hi⟩
def atEnd4(i:Bin):CoarseRows:=
 lastBand i 3154263 4428357 0x21f275d8018f92
theorem limits4:Limits 13706000 4 Interval.bill4:=by
 have h:(Settlement.lane 4).all (fun i=>limitTest 13706000 i Interval.bill4 (atEnd4 i))=true:=by decide+kernel
 exact fun i hi=>⟨atEnd4 i,List.all_eq_true.mp h i hi⟩
end Iris71.Certificate.Corridor.Auction
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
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
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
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
end
