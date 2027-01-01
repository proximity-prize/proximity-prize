import ProximityPrize.SubmissionLower.Sky004
import ProximityPrize.SubmissionLower.JointSegment
import ProximityPrize.SubmissionLower.FlowTileSum
set_option Elab.async false
set_option linter.all false
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
set_option Elab.async false
set_option linter.all false
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Iris71
namespace Residual4
/-- Child payments use the clock selected for the window. A projection may
    be taken on either side, but its residual must be retained. -/
def atClock{R:ℚ}(P:Residual4 R)(u s c b Q:ℚ):Prop:=
 Q*u*min u s*min u c/c ≤
  if u≤ s then P.pre (b/(u+b)) else P.post ((s+b)/(u+b)) ((c+b)/(u+b)) (b/(u+b))
end Residual4
end Iris71
namespace Iris71.Residual4
variable{R u s c c' b x y:ℚ}{P:Residual4 R}
theorem atClock.weaken(q:P.atClock u s c b y)(hu:0<u)(hs:0<s)
  (hc:0<c)(h:x≤y):P.atClock u s c b x:=by
 unfold atClock at *
 have hs':=lt_min hu hs
 have hc':=lt_min hu hc
 exact le_trans (by gcongr) q
theorem atClock.empty(P:Residual4 R)(hu:0<u)(hs:0<s)
  (hc:0<c)(hb:0≤b):P.atClock u s c b 0:=by
 have h₁:=sub_nonneg.mpr P.bound
 have h₂:=sub_nonneg.mpr P.step₂
 have h₃:=sub_nonneg.mpr P.step₃
 have h₄:=sub_nonneg.mpr P.step₄
 unfold atClock pre post
 simp only[zero_mul,zero_div]
 split<;>positivity
theorem atClock.widen(q:P.atClock u s c b x)(hu:0<u)(hs:0<s)
  (hc:0<c)(hb:0≤b)(hx:0≤x)(h:c≤c'):
  P.atClock u s c' b x:=by
 have hc':=hc.trans_le h
 have hm:min u c'*c≤ min u c*c':=by
  rcases le_total c u with hl|hl
  · rw[min_eq_right hl,mul_comm c]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) hc.le
  rw[min_eq_left hl,min_eq_left (hl.trans h)]
  exact mul_le_mul_of_nonneg_left h hu.le
 have hp:=lt_min hu hs
 unfold atClock at *
 refine le_trans ?_ (q.trans ?_)
 · rw[div_le_div_iff₀ hc' hc,mul_assoc (x*u*min u s) _ c,mul_assoc (x*u*min u s) _ c']
   exact mul_le_mul_of_nonneg_left hm (mul_nonneg (mul_nonneg hx hu.le) hp.le)
 split
 · exact le_rfl
 · have h₃:=sub_nonneg.mpr P.step₃
   have h₄:=sub_nonneg.mpr P.step₄
   unfold post
   gcongr
end Iris71.Residual4
namespace Iris71
open Residual4
variable{m:ℚ}{L:Layers m}
def ClockPressure(L:Layers m)(z s δ b Q:ℚ):Prop:=
 ∀i<L.n,0<L.R i→z<L.level i →
  ∃P:Residual4 (L.R i),P.atClock (L.level i-z) s δ b Q
structure ClockCheck(q s δ b ρ x w z:ℚ):Prop where
 pos:0≤x
 root₄:w^4≤ρ
 root₃:z^3≤ρ^2
 lo₄:0≤w
 hi₄:w≤1
 lo₃:ρ≤z
 hi₃:z≤1
 pre:x<s→preUpper (b/(x+b)) z ρ≤q*x^2*min x (δ)/δ
 post:postUpper ((s+b)/(max x s+b)) ((δ+b)/(max x s+b)) (b/(max x s+b)) w ≤
  q*max x s*s
variable{R u s δ b Q q x T₀ w z ρ:ℚ}
theorem clock_le(h:∃P:Residual4 R,P.atClock u s δ b Q)(hu:0<u)(hs:0<s)(hδ:0<δ)(hδs:δ≤ s)
  (hb:0<b)(hq:0<q)(hQ:q≤Q)(hρ:0≤ρ)(hR:ρ<R)
  (hcheck:ClockCheck q s δ b ρ x w z):u≤x:=by
 by_contra! hxu
 obtain⟨P,hP⟩:=h
 unfold Residual4.atClock at hP
 have hR':=hρ.trans_lt hR
 have hub:0<u+b:=by positivity
 have hy:0≤b/(u+b):=by positivity
 have hy':b/(u+b)≤1:=(div_le_one hub).mpr (by linarith)
 have hc:=hδ
 have hcs:=hδs
 by_cases h:u≤ s
 · rw[min_eq_left h,ite_eq_left h] at hP
   have hxb:=add_pos_of_nonneg_of_pos hcheck.pos hb
   have hyy:b/(u+b)≤b/(x+b):=by gcongr
   have hP':=(hP.trans (P.pre_le hρ hR hcheck.root₃ hcheck.hi₃ hy hy')).trans
    ((preUpper_mono hcheck.lo₃ hyy).trans (hcheck.pre (hxu.trans_le h)))
   apply hP'.not_gt
   apply(div_lt_div_iff_of_pos_right hc).mpr
   have hx:=hcheck.pos
   have hx':=le_min hx hc.le
   have hu':=lt_min hu hc
   calc
    _≤q*x^2*min u (δ):=by gcongr
    _<q*u^2*min u (δ):=by gcongr
    _≤Q*u^2*min u (δ):=by gcongr
    _=_:=by ring
 · have hsu:=lt_of_not_ge h
   rw[min_eq_right hsu.le,min_eq_right (hcs.trans hsu.le),ite_eq_right h] at hP
   have ha:0≤(s+b)/(u+b):=by positivity
   have ha':(s+b)/(u+b)≤1:=(div_le_one hub).mpr (by gcongr)
   have hxs:=max_lt hxu hsu
   have hx:=hs.trans_le (le_max_right x s)
   have hd:0≤(δ+b)/(u+b):=by positivity
   have hd':(δ+b)/(u+b)≤1:=(div_le_one hub).mpr (by linarith)
   have hdd:(δ+b)/(u+b)≤(δ+b)/(max x s+b):=by gcongr
   have haa:(s+b)/(u+b)≤(s+b)/(max x s+b):=by gcongr
   have hyy:b/(u+b)≤b/(max x s+b):=by gcongr
   have hP':=(hP.trans
    (P.post_le hR' hcheck.lo₄ (hcheck.root₄.trans hR.le) ha ha' hd hd' hy hy')).trans
    ((postUpper_mono hcheck.lo₄ hcheck.hi₄ ha hd hdd hy haa hyy).trans hcheck.post)
   apply hP'.not_gt
   calc
    q*max x s*s<q*u*s:=by gcongr
    _≤Q*u*s:=by gcongr
    _=Q*u*s*δ/δ:=by field_simp
theorem ClockPressure.width(h:ClockPressure L T₀ s δ b Q)(hT₀:0≤T₀)
  (hs:0<s)(hδ:0<δ)(hδs:δ≤ s)(hb:0<b)(hq:0<q)(hQ:q≤Q)(hρ:0≤ρ)
  (hcheck:ClockCheck q s δ b ρ x w z):L.Width ρ (T₀+x):=by
 refine⟨add_nonneg hT₀ hcheck.pos,fun i hi hR=> ?_⟩
 rcases le_or_gt (L.level i) T₀ with hle|hlt
 · exact hle.trans (le_add_of_nonneg_right hcheck.pos)
 have H:=h i hi (hρ.trans_lt hR) hlt
 have hu:=clock_le H (sub_pos.mpr hlt) hs hδ hδs hb hq hQ hρ hR hcheck
 linarith only[hu]
variable{n:ℕ}{x:ℕ→ℚ}
theorem WidthGrid.byClock{q δ b Q:ℚ}{w z:ℕ→ℚ}(h:ClockPressure L T₀ s δ b Q)
  (hT₀:0≤T₀)(hs:0<s)(hδ:0<δ)(hδs:δ≤ s)(hb:0<b)(hq:0<q)(hQ:q≤Q)(hn:0<n)
  (hcheck:∀j<n,ClockCheck q s δ b (strip n j) (x j-T₀) (w j) (z j)):
  WidthGrid L n x:=by
 refine⟨hn,fun j hj=> ?_⟩
 have H:=h.width hT₀ hs hδ hδs hb hq hQ (strip_nonneg n j) (hcheck j hj)
 rw[add_sub_cancel] at H
 exact Layers.Width.relax L H
end Iris71
namespace Iris71.Certificate
open Residual4
variable{n S i s δ b v r u w z:ℕ}
def clockPre(n S s b v r u z i:ℕ):Prop:=
 r*s*S*(u*n*(S-z)+b*S*(n-i))≤v*u^2*min u (s)*(u+b)*n
def clockPost(S s δ b v r u w:ℕ):Prop:=
 let D:=u+b
 let f:=w*(s+b)
 let g:=w*(δ+b)
 r*(S-w)*((S*D)^3+f*(S*D)^2+f*g*(S*D+w*b))≤v*s*u*S^2*D^3
instance:Decidable (clockPre n S s b v r u z i):=by unfold clockPre;infer_instance
instance:Decidable (clockPost S s δ b v r u w):=by unfold clockPost;infer_instance
theorem clockPre.sound(hS:0<S)(hn:0<n)(hr:0<r)(hs:0<s)
  (hb:0<b)(hi:i<n)(hz:z≤S)(h:clockPre n S s b v r u z i):
  preUpper (rat S b/(rat S u+rat S b)) (rat S z) (strip n i) ≤
   rat r v*rat S u^2*rat S (min u (s))/rat S (s):=by
 have hS':0<(S:ℚ):=by exact_mod_cast hS
 have hr':0<(r:ℚ):=by exact_mod_cast hr
 have hs':0<(s:ℚ):=by exact_mod_cast hs
 have hn':0<(n:ℚ):=by exact_mod_cast hn
 have hb':0<(b:ℚ):=by exact_mod_cast hb
 unfold clockPre at h
 have ht:(r:ℚ)*s*S*((u:ℚ)*n*(S-(z:ℚ))+b*S*((n:ℚ)-i)) ≤
   v*(u:ℚ)^2*↑(min u (s))*(u+b)*n:=by
  rw[←Nat.cast_sub hi.le, ←Nat.cast_sub hz]
  exact_mod_cast h
 unfold preUpper rat strip
 rw[←add_div]
 field_simp
 linarith only[ht]
theorem clockPost.sound(hS:0<S)(hr:0<r)(hb:0<b)(hw:w≤S)
  (h:clockPost S s δ b v r u w):
  postUpper ((rat S s+rat S b)/(rat S u+rat S b))
   ((rat S δ+rat S b)/(rat S u+rat S b))
   (rat S b/(rat S u+rat S b)) (rat S w) ≤
  rat r v*rat S u*rat S s:=by
 have hS':0<(S:ℚ):=by exact_mod_cast hS
 have hr':0<(r:ℚ):=by exact_mod_cast hr
 have hb':0<(b:ℚ):=by exact_mod_cast hb
 let D:=u+b
 let f:=w*(s+b)
 let g:=w*(δ+b)
 change r*(S-w)*((S*D)^3+f*(S*D)^2+f*g*(S*D+w*b))≤v*s*u*S^2*D^3 at h
 have ht:(r:ℚ)*(S-(w:ℚ))*(((S:ℚ)*D)^3+f*((S:ℚ)*D)^2+
   f*(g:ℚ)*((S:ℚ)*D+w*b))≤v*s*u*(S:ℚ)^2*D^3:=by
  exact_mod_cast h
 unfold postUpper rat
 rw[←add_div, ←add_div, ←add_div]
 field_simp
 unfold f g D at ht
 push_cast at ht
 linarith only[ht]
def clockTable (n S T s δ b v r : ℕ) (R «Z» «X» : ℕ → ℕ) : Bool :=
 monoN n «X» && (decide (S = 100000000) && allN n fun i =>
  let x := cell «X» i
  let u:=x-T
  decide (T ≤ x ∧ (u < s → clockPre n S δ b v r u («Z» i) i) ∧
   clockPost S s δ b v r (max u s) (cell R i)))
theorem clockTable.sound {T : ℕ} {R P «Z» «X» : ℕ → ℕ}
  (H : Roots n S 4 R P) (hZ : rankTest n S «Z» = true)
  (hs:0<s)(hδ:0<δ)(hδs:δ≤ s)(hb:0<b)(hr:0<r)
  (h : clockTable n S T s δ b v r R «Z» «X» = true) (hi : i < n) :
  ClockCheck (rat r v) (rat S s) (rat S δ) (rat S b) (strip n i) (rat S (cell «X» i)-rat S T)
   (rat S (cell R i)) (rat S («Z» i)) := by
 obtain⟨h₁,h₂,h₃⟩:=rankTest.sound H.count H.scale hZ hi
 simp only[clockTable,Bool.and_eq_true] at h
 have hscl:=of_decide_eq_true h.2.1
 have hcell:=allN_eq.mp h.2.2 i hi
 simp only[decide_eq_true_eq] at hcell
 obtain⟨hT,hpre,hpost⟩:=hcell
 rw[←rat_sub hT]
 refine⟨rat_nonneg _ _,(H.root i hi).2,h₃,rat_nonneg _ _,H.rle hi,h₂,
  rat_one H.scale h₁,?_,?_⟩
 · intro hlt
   have hu : cell «X» i - T < s :=
    lt_of_not_ge fun hge=>hlt.not_ge ((rat_le H.scale).mpr hge)
   simpa only[rat_min_cap H.scale] using
    clockPre.sound H.scale H.count hr hδ hb hi h₁ (hpre hu)
 · rw[←rat_max H.scale]
   exact clockPost.sound H.scale hr hb (H.root i hi).1 hpost
theorem clockTable.pay {T : ℕ} {R P «Z» «X» : ℕ → ℕ} {m Q : ℚ} {L : Layers m}
  (H : Roots n S 4 R P) (hZ : rankTest n S «Z» = true)
  (hs:0<s)(hδ:0<δ)(hδs:δ≤ s)(hb:0<b)(hr:0<r)(hv:0<v)
  (h : clockTable n S T s δ b v r R «Z» «X» = true)
  (hQ:ClockPressure L (rat S T) (rat S s) (rat S δ) (rat S b) Q)(hq:rat r v≤Q):
  PayTable L n S «X» :=
 ⟨by simp only[clockTable,Bool.and_eq_true] at h;exact h.1,
   WidthGrid.byClock hQ (rat_nonneg _ _) (rat_pos H.scale hs) (rat_pos H.scale hδ) ((rat_le H.scale).mpr hδs) (rat_pos H.scale hb)
    (rat_pos hr hv) hq H.count (fun _ hi=>clockTable.sound H hZ hs hδ hδs hb hr h hi)⟩
end Iris71.Certificate
namespace Iris71.Certificate.Corridor
section
open Finset Iris71.Certificate
variable{μ:ℚ}{N k S:ℕ}{xx:ℕ→ℕ}
lemma upperBandSum(hk:k≤N)(f:ℕ→ℚ):
  Iris71.Certificate.segment k N f= ∑j∈range (N-k),f (k+j):=by
 unfold Iris71.Certificate.segment
 have h:=sum_range_add f k (N-k)
 rw[Nat.add_sub_of_le hk] at h
 rw[h,add_sub_cancel_left]
lemma splitBand(hN:0<N)(hk:k≤N){r:ℚ}(hr:r≤1):
  (N:ℚ)*r≤ min (k:ℚ) (N*r) +
   ∑j∈range (N-k),(if strip N (k+j)<r then (1:ℚ) else 0):=by
 rcases le_total (N*r) (k:ℚ) with h|h
 · rw[min_eq_right h]
   exact le_add_of_nonneg_right (sum_nonneg fun _ _=>by split<;>norm_num)
 rw[min_eq_left h]
 have h₀:=strips_lower hN hr
 have h₁:=sum_range_add (fun j=>if strip N j<r then (1:ℚ) else 0) k (N-k)
 rw[Nat.add_sub_of_le hk] at h₁
 rw[h₁] at h₀
 refine h₀.trans (add_le_add_left ?_ _)
 simpa using (sum_le_sum (s:=range k) (f:=fun j=>if strip N j<r then (1:ℚ) else 0)
  (g:=fun _=>(1:ℚ)) (fun _ _=>by split<;>norm_num))
theorem clippedMass{L:Layers μ}(hm:0≤μ)(hN:0<N)(hk:k≤N)
  (H:PayTable L N S xx):
  ((N:ℚ)*μ-rat S (diff xx k N))*L.scale ≤
   ∑i∈range L.n,min (k:ℚ) (N*L.R i):=by
 have hp:=H.segment hk le_rfl
 rw[upperBandSum hk] at hp
 have nn:∀j,0≤L.density N j:=by
  intro j
  exact le_min (mul_nonneg (Nat.cast_nonneg _) hm)
   (div_nonneg (sum_nonneg (fun _ _=>by split<;>norm_num)) L.pos.le)
 by_cases hh:(N:ℚ)*μ≤rat S (diff xx k N)
 · exact(mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh) L.pos.le).trans
    (sum_nonneg fun i hi=>le_min (Nat.cast_nonneg _)
     (mul_nonneg (Nat.cast_nonneg _) (L.lower i (mem_range.mp hi))))
 have hs (j) (hj:j∈range (N-k)):
   L.density N (k+j)=L.count N (k+j):=by
  have hu:=(single_le_sum (f:=fun a=>L.density N (k+a))
   (fun i _=>nn (k+i)) hj).trans hp
  apply min_eq_right
  by_contra! h
  exact hh ((min_eq_left h.le).ge.trans hu)
 have ht:=mul_le_mul_of_nonneg_right hp L.pos.le
 rw[sum_mul] at ht
 have he:∀j∈range (N-k),L.density N (k+j)*L.scale =
   ∑i∈range L.n,(if strip N (k+j)<L.R i then (1:ℚ) else 0):=by
  intro j hj
  rw[hs j hj,Layers.count,div_mul_cancel₀ _ L.pos.ne']
 rw[sum_congr rfl he,sum_comm] at ht
 rw[sub_mul,sub_le_iff_le_add,mul_assoc]
 refine(mul_le_mul_of_nonneg_left L.total (Nat.cast_nonneg N)).trans ?_
 rw[mul_sum]
 refine le_trans ?_ (add_le_add le_rfl ht)
 rw[←sum_add_distrib]
 exact sum_le_sum fun i hi=>splitBand hN hk (L.upper i (mem_range.mp hi))
end
section
open Finset Data
abbrev value(v:ℕ):=rat 100000000 v
def fastR(i:ℕ):ℕ:=(0x130f7ea538984c491d04c0e5006025fb3e7dd72f7aadbf3978db6c554baf0cd48a5cb9fe2db2dfdd0d9d96cf544e24b4fe197d259c0d44812c8153eba961121dba4af0ce620256c86abe12b05373d795531f9244a91d3455253d0c221f29897b18a94954d96cca32f0543650d9db075280e1fc7193d7ac0e349d425a12e4de3b6027269325931931a3b1dbc975733ee24aee53a8f25188cc77925cfaeadc916d9401a47f9b4917239e55afc919feb9b6c8b857b7c64505d953722248097e90e30d556c859eeb8f24212c287d20ab0dcc69026603f3c7fb9e56d23f2070c851f31fd9a38f69e47f5c79d66a4b63c2ee4afb1db9504ef8ead9a3cb473f47b616393e1eda31c410638d8df1819e646e1419e8e364e1fe4b1ac91fa668d359acbd46835471d6335ee86d719519ce708c79e5ecc46258043de30707914317da7e4aa8bbe6329345c7c528aa2d82d27951663c421a8b0312a97456a23346e2a95f53eb14ed6ebd08a47f4960c50c9a7b7627a9e207113777e6e6898d0917ec4af2b124624be9976d1201f388188d2505844451d50d7a21d41c333108cce5ce8817ca808c3f49881e21eea6ae2f0f180f404875d77baa439775846e1c01862df0da3b686686a35830a433a6c2a3e19196ebd90c2fc484085e96c0d0c2dd7c88921632253bf0abc398e7852fb37a94280a6b4d6134baa54d094915fbb84762ea44c223eac49e1065feb5507d65a22883bcddb5b41c748cdae0d81230bb0664065a28303c0da7c16ac0e5ee0a9d1807b04f21afaa824ad83ec410e53237a07b9de5a50380985cb8192240efc0b1ff9c9204d776b63020f7ed9c80d9a477ec055c667a601f5e1cef009ececbf802159a6b3ff9a79b51ff152059eff2e888df7f6943c8d3f9da34e61fc35330defdbeac7b67eb1630c2bf41b997cdf9561aa2efc4f3af087df9b79eebee5ea8eb9f677d7d26fae0344a27d4241afa3e8a364a7df39a6b578f97198e627c8b016d4be2e9ce2a1f0bdd5eeef8036922e7bd3f7072bdd31e6ed1ede218566f695a55fa7b1d22ad0bd77bb0701eb07334def5284dfc77a66848efbd1c72c341e82d27966f3bb635a079b01cdd7bcc145bbe5e553f5f2cf24ee5d9f78f9ebc96bc66340961e27b9f272f0e2d5de97843f1840bc0b3dc469dfa423f9aef7733cb3778e2e3f23bb06305e9dccd8531eee0c0003b76d8a22cc3b55a3e6fdd9f7c3992eca13aed076234d7f73afb0080f1d722dffa6eb36e4ecd756e306a23aa078ed49d44edb222e9ccfe69a74b94b203ba460d45cdd17bb5deee86387cae74049dd58b9ebbda46dcea97100ce6fa8178d735028be4b9918a2359cbd80d59ae591ebdca729bec0f3b93772dcf9c9078bbd6e429c760871e7e7fd7b8dd77ebf1c637ed014e2c2146f471341cbeab883996b21c36931fd0e15ad375070808a88e3829d7759dc09b5b898dff404de76fcd3192a37d03226b9bdce6a822de8da91986f1a1212fb776a99a09bb025fc3add27c094c6e672c415b71d3deb5db8373c2d6dbc24bc036db48055e36c3ef36c9b56d00a04da5d4b0c86d020e890366abd98a1b2a3adff6d8f8beeb76c4fd713c3611a92d6dafdb452fad794a7cfc6b9dda2fa35b8b21209ad13c7186d631062d56aec1816ab55fd86381aa4d34a28d4cdda78f6a3a9103735071c3f39a7878eb9ad36b2528969894531034ae7dc2c1a4c2d64aed208e6b3368d834db13455fd0c09a1ff0c464d0a71f9106827603dd33fd9a393d9f3c319dacf45d03b36776c796033a55568c99c7a47450cde4f92c166c66b20e334d2eb96599b94e32ccc849adf266164b1c6b2f5264a1996f9475facb24b5d11656667c70b29d3c3a39943a33c6cc9c54a7fa64b6c15fd324570a955917c14658c8665969f64075826731edc3b7658ebeea3c0c707e310463582c5b2b1963584918c02b64c4c5a9e7f3f62a93e3ee313ec631698947799b4c44c6897d61fa8e13230e775dec1868d35306c2ef657fe614c1c1a1309044adc583d3ea15ac192df317609de8968b03932bff5811b99578c036d63315feff3cbf2fe24037157e6444050bedb4b0ca5f423dfe6af8b6d35517badeb302bd803e4775e94c772caf34b9dd2978f88fedabc25b06e45de7906e9aede26517576443354cbacba20d15d3a99380ae87b2b5697390d6800b97213b165c8de21602e315f2c8d70de7a8c4b81905ea15be16b502addb2bdac96e2d20998b6c0794785b35352edad8518e4656b7cc9caeb5686e5ba5a893ffb32d2f266e0568cd77462b410e5b9a59dd8bff12cd9549cb9661f2a348b2b9dff69593219851ac83a395e16371e3c1cb1635da8c5886e8d8bac2e137f5560c5a51dab00d5f68657dbfa4632bd8a47f4d5e1a6f7aaaeb7e5cf257314e1a8ab8356bc655b70440e4ad62f17835686e4a39ab2e2a5da958c72411eac0e8300a55dcbe301aad91f8a89561f10c1caaba9b0705532db0f8aa84366ae153780b5dca9673a2bc54893b9252a2f6f270950d215298a8146111153dfe009d29dac9e7c54e2d2f6bea6c2105ad5336c8c82a98646d6454b895b6f6a57048aec528df6207a931e61c3948e69a826a41f0ab4851e56866ca8dda7e3bd4644edf6ca2ce57158513d1ff00a8898c577143a457226a17e2e7d350951d123a83593a2694104d75f0a02e9198d4fed6024327e1bdf0393e66700a29edf8117c4f45e97de278e0b6cf53bc9228589d90fdab64e9eb9784273a7c453d392cf03709c43080714df7d06d3a6e710a6213691da8849af5a0e034d512eb7ca693c8bd4933f7e2e7a99a8c8ee84caad4b40a640a4b8e1315f0ac76985c80eba4c04c2bf225eda4c7a12ec7539ea9710c993b4b5ef9375259ac918c92c30bee8695c5a3a4d4ab9787c0a54811dc3d299b4e250947b0fdfc4a1440edea4f57f426d270702d9093310f075496f52eea24a3117c592473de8da91e7a1e0b48caaee11a450c8bb9921e1e2d10909ec933a48265529823fea532711f51113648f5685ca54782462d423aca713bd1cc16b55a8e0ed871746de82530235ace92f51a32f2cc48cc7c1f84463b0a02c23091be44917a5a93ce8b814330d4597dda5ca2b78f3c851519904f48a3b5cefa44f4fda6c226628d125128ea9b0888f6100c044526a71a2214e8d8591004f713c87b15d60343b02473e21c3cf89050d7c7a314866d45c8f430e2c1c4a172dd1abd0af534c768529ca265426c81db3212211c5dd086f289a483e6eb5b041cb26225a0d16dc37505ea5774282a4aa4d0412a19652a080f14d6d0366c325a816307e5540895c18820309c9e6100e46d8548022051013fe8eeb2c9fe06ff1bcfe63587007ee1a2bc83f48d1ac21f906b83c4fbe385c9a7da1e1dd63ea9057e49f408f9190f964f77ca7c62c368b3e098aa4a9ef0dc5908f6e7af7a07b244857f3d6a619c79ea15218fcf46bafba079e671a823ccb8ae4a9e51f11128f1f0fa3c478a94059e3c2d06fdf9e02b98220ef7791074776cb57173b8ed66b09db3abad6cecff762907630d1f6c3af0f9b049d64c7d58cea88abb7c74f596f5e3a53715439d160e3df8e81333d0e73bb057e839b63ddf31cc77f2b1ce59f109a272811ea4939195fdbb1c791ae27ce32c444167147e3801387cd7d641c2ae1aaa0e0bad0fd2700f552d337e0a65d79bdcd3cb18de4ab90c06ed774cc83744cc0231b8ef18c94dbdbfeb5e6da04382f36a9495779b413b38e8d96ea44b86c69c27a0360e1ef299af3b11b04d702ac26c6b33f2dff35734d6b49aa6537f08d49818ab069fed5e7834d8d55b91a5922b24cd22eec45668ca6cc8a343eb75ff9a0c1f0364cfc7296d46796b8c0233a4f417899bf48c228cd60d2a3a6663bb0fd330b8c23e1972a03fb4cafbea746653174ff1327280295192625ce8cc8987376063ffe7da631d9d0cec98d9d9c280c636704a062cf14f3f31417ebe1988dbc70d0c3d5e39d2619efda3930a98aa3e1841ce302cc176d027c606fa346f3011f52fb97f60f58c0bf1938ae85f410741e2f7abf14417aa80443cbcbd2001c5e132afe12ee3e9072975f214ddcba6288fe85ce60febb2e4d73c151713f2d27cb809768f25bb9b78182db75ffee16c8f53098b5b1ebaac5a8e233ce2d21ae7f7967e28c86cb35beb56a596354a202c8c6006016338dfbe4b10778a5e58394d3c62bf77559295e9252ec4aeb496ba057100e9e92b62ef431959eeec698ac6348c3655e79a62a2acece91e1554eb2ae8aa139201e54bff22a62a3b14175150b1ac51ca7c575c505399179fb29a7c0a9694c17e00aca578f76c852730c7472914d52221478154b28a32e1a692514dd26332882525fc942ee11438a0e4e23c850296b2ef27f03945113e5e1cdc89e9d527a84f05d8a3d275e8ab92139d17ebfc9c576ec8c4de31c97126cd47a7c935483e55c9a133ae084cc138e7c263c7101c930c2632dc97d0ba8e44ba02f7e825ac07bcb12c3ff4fec958ff1b2a4a80024e5251c0cd35127c0fba989350e44344960b3549248c8145b123457f3949113964b448424499a23fd6619611ecd87e588ed80bec04724b8311236ebc59991a591e13c8c9e495e04608103a122e085177115e84a58c8a6652f1c44ec4edfe2252c16a09117b157a088302d10643d1765a421c5726ee90d118870485fbdc3c842b788edb21389949e108abac67883c965130419e88ec320ac3725b904498ac3c8198cc4cc408678b5820204d3410ffeb2d2087f6a16bee3f6f5ab801f94dcadf0fb909d54c7d3d495c23e593170c1f09e6d3c0f739e572c7b12693583d43ff6c31e7f6cedc0f2e70fcd478e97b7ca3c2fc74731df5704c68ee9826f8076c2858383b1c8baf11d6bf24880ea4d35cb0749d8cbf23a0a4f62b1ce2f443c0e6064765c727a96c8238f91532f1c5a77a8d8e1c3673087059a95c237e8e00361bd27dec08dd84a0e0c6e3aca5fe36d9b2cb81b4b088b90d94a007d06c1dffe0c35cb909701ac4190fe8d513925e46a035016034be7c8711a3db10c60d0e16334c67eac163033b279d3019b7d21f80ccb3800c065d45a59232a78bc9619327df390c889f64ec63c021ba0319db5d1218adb63f20c464d3ca861ae1e7923094fb6a918297cc5a0c04426b505f9e57bec2f8d6030917a5d357e8bc27fdb105d90d4ea42e86e7d9d1722bbd4e8b81067d305b859d94a2d81963a616a0382a70b3fd74a7c597cb99382c7d6f44b161e4a55a0afef34384577630fba2b7a770b7159cf463f8abe5b712055720c24e2a78b1c33151c387428a7e10e4e4537053ada297823c41149c18b6c8a3e14b9685171107d62878d18b8141c976f689fe6812e84f744bca2277abfbe7139db6f5989bf0c1fc04d7a0f1b8267df32b6131f79b6089800219084b8264506258270ccf12a1e233a89414b4318498d55a3024883dcc21224f30900902e8ee40479aedae8238f5f83111a8aee9808c4dc777445ab3774e2297db802112d18a32088727492043be3e65621a1b789010b2331fe0849cadbe441d40e62a20acf99e110380167a080cc8b7983fecb3cae1fb9a7fe80fbe86a2007d022742c3e083b7f01ec7c92bc0f45c61880793d9bac43c26b2ec41dd763eeb0ecdc338c0757f046ec3a48281541ce87f5c20e5681971871c67e7d4386ca99c81bfb22da20de004f1306e14281b8369446cfc1b0f562600d6a5131186a6820f7434bf0fb561a25215b00cf56a70b066c28a43432ed15198193c8cf930c8154fd30632386d4c311e689de1855a1ed50c0e155b505f8b3b4682f531ccb01770699a10b9bb04bd05bf9ce1c02d8b45234168cede170b2a2ad078586f67ed02bc6f638415ab392fe0ab98a31b854ec3391c2a0645c2614cb568890a49d4051051705e59028494abc013ed5193209db0e34104dfc1841426901d7fa131136ab8096d3f04884a8f943c824dad7ea4123712f3609006d2198472b087ac232995822115ef466808949fa61043ceaec0c217c73a3e1088e9f1c0829de2890407ac4cb41fd391b540fb5038db07c030c9283d2f8cc0c1e2f1160c0ee3525d30757a0413839ed4db5c1c8f16d9e0e13e8d1406f035f63036b4544741af3c92de0d46dad2d0689fc0f283384f350c195d52a260c7c3df400624fd8ec0305f84c2817cbe12520bb429aad05c14671a02d446aa14163fa6d1e0aeeb796d055ee3d3282a34103b014b8da94e0a2c03d6c04fde41a30272eeb9d41337b8ee6096c2d6f3049e572f3824357f5fc11bc84e6008af56cb304404ec05021485ce1810478938a07f5a65bb03e3de95a01e68271600ed919d60073f4762d03891cfd601b95961e80d7195cba068c6af9b03302357f018d17bf800c1169c6405dd4968302d90ed070161ccab0c0ab9136a4053223f3902840156a013789cda8096925e80048b475aa023122f92010e6415900822506f203e90f5e501e0a3d5e80e674c73c06e567994034bebf6c0192befdc00bfdb18c005b373c3402b4695d00147bef8e009abebe88048dc82ba02233d3360100054d90077543f2003762afc201995dd1600bc1825b8055e500e0026f21f440118304c8007cbe3bd8036e06d00017c9ce8600a1f41c2004344090001b095ae400a5df7a0003b18390001274217800436f594000000000000000000 >>> (37*i))%137438953472
def fastZ(i:ℕ):ℕ:=(0xbe9c54b7cf90d6f972d85f1e715be1d0cb7bfa682f775635edebd6bd9d9a17afb6daf57742de9ef40bd1dfc979fc1d2f37876de5f151bc9e33f78fc762f178fdde1f208bc1e40177fc78aef78d6dddf164bb9e20976fc23aed78015d9ef61bb1dd5375fb76eeb767c5d5ebfeba9d5dd74fa722e974465d1e73aba1cba373f914ae7715edcde111b99bea172f75dee56dc4dc9d984b91aed171f54dae369775c5d08eb899c3370f2e32e16474dc1c630b8186bf6ff01e2df5ebd5bdba65b796e756eecfdedd584f5b9ad2eb71534f6de9822db5129db59e87b6935476ce5aa2d9494bdb18e6eb61145d6be175ad740b3dad7ce1b58f0896adce3ed53761da969dfb50c9c969d7f46d32d53da55565b48a01968d2a6ed122895a13f71b40737367ccfa6cf1700d9d2802b3843d566c6eeacd0ab9d990f13b30113965c0832cafdb2d94f4a5b27db9b64b9b76c8efea590d8b4b1fa2f763b28a6c6e16058cbb3db17674762aafc2c4d2125889c40b0f288761a30bac2c2005847bb9b06e6b5609ab8ac0b128d8059a7afea1c95f92026be9f8a57c3607af659c15e88e82bc8d2457810d6aee0e975d7f69eba79f4d73ea12ae5c0455c75866b865fb56fc1b9add6ec95b6b3d2b6513656b97c9ad51a1b5a608deb43ba45676c3faccc239595577eb225445633f18ac4671b5849fa6b00e1555f1052abc08bf573e14eadf61655adfeaab3a71f5631c66abdd44d56addfaab423555250eea9c3a0d527a2daa2d9fd5417ed2a7a92854e44d1a9a6e6f530a60ea58dda54a0dcaa91ff8b51fc696a371b5545d514a898d4550ee05aa154b7d419aaca81179d4fdf3569f36e0d3d5e91a789e8b4ecff7e9d182e53920bfa70220b4dc04c29af89fd34e133a67a2174cb031a98d8335309feba5f1ea74b9fa7e96b6e7d2c5ce3a5697b74a8eade9494bb528181aa4e0d43497d42e9271acd23d18ba457f41486b666904dbad1f8934a3cedaf47591768e28e351b3f13a34588546465568c0325d16f323a2bbfbf45331f689dc7fd12a563a232355441f74e87b4efd0e55cea1a833f430b54e858c74d0a0462a11df7b41f6bea83630d505b11ca09380140e1b1a8138b75015bf8a008cc93fcc2c67f0d70cfd04f39f7ddcd3eb62ee7ce1394f8ac0a9ef2b073d9fb7e7ab40dcf451399e674733c88c667885edceff47e9ddba053b7159e7656d74eb95d59d4fbbb3a5971a7426c7ce7353a9cc398b39410c671f5bece2d2aa9c3736f38282966fc3b9cde6e219baa95f370ec7a6d90b6cda079c9b1db5735f4e6a6b5cb4cd59f179a9094d34da8526927b14d1348f9a0333933bfa2666f1aacccc800997591732a43d264ba9f4c8596698e7adb318854e62828ccc3e8bd9859881306be8a6049714bf760297cb1ff2f4ef725e0f4bcbb0130973c7512e317f65bd4194b68a4496ad8692d1380e5997d7cb21139961e5452bf4fa2575a85cad960d958edd92ad5ea2551c214a918b994ff21d29b650252dca7ca4993c946f20b28962ae509c17ca0178f93ded99277579a4e5a6e49b93af934e4bf26543ae4c17a9c970d9892bd77325326da49d3c7c928545922c5ad2410112478ec6c8dfab2919af6522ed23a4548a34896dda910949121c9a4a43015c484deb8907752920a592e40b8eec804d498fe51231f80ece3e6f5847bb9878f528751e5bb1a3c2496c77236e8ebfb151d35e0239d8a7c728af98e2c8fb1c0f76a378b8946df0238d9921d1ae874a353d37c6952e78d0566f19c0d8632edb1c64b33f8c715e91898a0a309cf446011288bdd081176fcc22e4afcc5b6c9b8b4862b164659e2bf7c8c56c5948ab36dd151c48229a3554521c0c8a1e28d13f195e274da044d7000898892f12c641a24f6a6448c16988f2ab9119a49e229e64c441041885c721106dad62044d8c3f5c8387c5e590f406aa1de9ffc3aa62a872f0570e128061b8dd6c35ed2f8697d0d0ce3ece19305ac31318d86004730bb4aee16d188c2c733d856867b0a84c4a14715dc27b23984d031909542ca120fd6c22ee7c8437a3f0822e5a0facf041e27ff839ebe306f0eda0d48a7c195ebb83057f505be4320ae2f941492aa826be6b048ae4e087be1c0fc3c681d1f370356d0a06135e40af2078137a4b022205203a96ac061d67809cf9900ec806013e0440145e08001f12ffb640dfed1273fc6b697f668aafe7f449fc62cfbf78dfc7ecac54fd4789df9f2fa3f2ad927e2e9fefc0f0edf781a3bedca227d9219afad5d19f50ec7be8e3a67cf531af99bd05f29a62be3fa167c57e6cf861095f02470bdf0d6b7bba384f7257a1edacedbda1d9b7b1c252f5e920deb33d5bd52a9f7a7dac2f4abfbde8b924bd0347079decc6f36e089e63cd6bcb3b04793f84cf22f451e3bee73c63e53789fd46f0efaf9e13f51bc13e5477ffb9eefaf455debe12bbc3aff775f346ee6e045dc3b24bb7344a76be42aed2bea5d9b683bb22a2d761ce38ebe8f51d7302abad1c9e757b15eeaa5225d4a8153a80b9474d8d8ae9606f5d21e3eba2f70474362a4e81ad9dcf92a1b9ddee6739309ce6d45f9cd0539b98c32e72ef75ee58cfd9ca7601393a3d3724b6d4e444b15c7e4f338e80cb71a6ee8e2fb789c5520a3895a0a7101f88e1b1505c2bd413842f86705c89ae066361c02692b7f01346fb6a0cdf1a269bd8df8379cf086f103c4ddcd1f5baf36cb7498f76e695acdc7f1d5b856eab6f5ef56dc1facdb301d9b5b86b36a20f66d1a1acd9e01d1b317e9364deee6c71b92d88f18db0755d35f98d06bc8d48d73d0d5add0c235a4e906b1f6b0d5e9f79ab2a10355001f6a757b4d495d45a8814234fad7269cb036d340a01a5d65034a567a692001cd1ea575a32933344fb29687474ad092f6da079e533f9b7167c85a2cf3a7a99dc85db3a3744671bb08cde0df19b1495b34ce92666e75ecc86209985e8632f614c65c0a82cb2a3b595a626b29ef62651245ac9cd2ad92eb6f32478c664634c0c86eebd902e5831efd6563b3b98c70f7998d6ed8b197d2f63038bcc5aecfd8aace8b13f8146252c0ec44cea987e87eb0e6e0061a1566c2e9c51852192b08dee460ef4a2c1855b182581ab034aab603c99cc01fa797f8c0d2fdb1435f8942ebeb8a5d7cbd612f812985ed5432bd5050d79ec0c2f26e975e2097cbbe6a3d7718042ecc52a5d6b3e8ba7b99574413f2e7163d5cb5348b90f2c17167b1ae161bb5bfe770b7a15696e8b50adba78c5b47036b6321356bac11ad5e79b5a8ed6ab4c15c968c9e82d021cf59d5edeb34f2c165e4c82ca5611591c462b1db7bd62fca62c484475861dc0b06645d6011752beac5957a6acaaeef8315d2327ab8ce2c56eab48ad772d55a31b02b2e9a5562df04abfd3dd573d01aacfea755705c4aa81ad154450daa70d1754b1f52a90473d5149c52a114d753f2b70a7858b14e4b18a9b15c853329e2a604ea94b48f9a950fcb5271a66a4828a548435728f02c051afcbca2fe629453a20a88ee8450ed0a2a1786a5422d45282d2f550295d09ff098d3f1cb327cafef4f64bfe9e66e513c0857a76854e4e9f2e29cdb45d38f02027052eb4dd8a2e9b4db1135d3f8a6a189e4d1119299be1cd32b3cd263d63e4c488be982c7e92f8f88a5d8ba24b7ef589698cbd2c6715257389c4ab450a9502f91293a5ba50dcff49e8976936afa926094524a789c491bc3e91d0c4522d3b9a440b42484dcfe90344a11f999ea3d94bd477eb4e8e957e91c5adaa3714d846ae6c28cf45411917522308b5b45dceec8b50bcd15cee8229f80e450a35689aaa9d12817fa235ab4443638a88020bd0f2ef9a1cb30f4360f048656d310bd73521600dd428a54684a8ee9087a1120f43da41b25c082f84d105176a2087bbf40d8fe88144dc501af1b201a8423ffe3247f8e898fe40fe1fac9133f21ed67dd5404faccea1f3dde33e4425a7c18ebcf752b51ece65a3d64d007a59764f3d2321e5e2203c83e167896c8cf04b339ded0d53ba14d876d0ca8ecbd871d7b2163abd0807507628e928fa1d0857a39d7038733a75ce58d551c94a9338ef3207169e7ce1ea5f1c200ec380584c6f959a8de3fdb9baa80a3719ec26dbd6e8da8d899b33f6a362c5786be141cd6d3251abc681353cb566a00f10d310661a43cbe344af32681c564cf44ff19ca1833356fcc6633494cb709e994f42a3260bd664459f0c792ed18d340231681e46253298c3ab8d985604d306d074605bb7cbfba1b97d78402f6f5ea5e5f150bbbe2c9757aff2e6f0885c5d08cb7b74c96d67a12d6be705a55564b3a5001653d292c65d9e5847bb8af86c095cfa842b5cbe45633f18ab5bfd1549e8b2a506e45419aaca7241794c27fa2940c0c51f8934a2de641439573282d88e4fd04f09e8a2713ae57527169544da079c9a2691932165925fbb004b68a4495b2c1929264f24dc9d64928544912dbb120135223b91b646df0208c9667916db262290e06448c16887eb9010d7b4b216399e422ee7c832bd7103f0f12030eb23fc6b687e55b20fa38e91ef86b43d52a9c7967608f04f951db9a243ad1c9c745ee08e630cb1c740643842f846f39e10dbd7bd1b26f7635a4e9069f5ae0d13eca19d1ba232f614c648f188c65f4b18737003034aa85f02530bb314a170b0dc2d5e798594ac20afab1615974d22a70d145362b90a3c0b0141697a276854c4d431389762e81286e7e2440b4046e29b08a7e0310e598620f43d840350807cf7780f2f1101d7b21439295206eaa020d5e34019ca18031a68005f5e100b6b3d015cfa842984ff04eb95d0949326116db24207e1e03c13e506debde0c65f4815f562825d8ba03e7bbc05f5e1007827c8000000 >>> (27*i))%134217728
set_option maxHeartbeats 18000000
set_option maxRecDepth 32000
private theorem packedOK:allN 1024 (fun i=>decide (cell fastR i=cell fourthR i∧fastZ i=twoThirds i))=true:=by
 decide+kernel
theorem unpackClock{s δ v:ℕ}{xx:ℕ→ℕ}
  (h:clockTable 1024 100000000 215000 s δ 170000 v 200 fastR fastZ xx=true):
  clockTable 1024 100000000 215000 s δ 170000 v 200 fourthR twoThirds xx=true:=by
 unfold clockTable at h ⊢
 simp only[Bool.and_eq_true,allN_eq] at h ⊢
 refine⟨h.1,h.2.1,fun i hi=> ?_⟩
 obtain⟨hr,hz⟩:=of_decide_eq_true (allN_eq.mp packedOK i hi)
 simpa only[hr,hz] using h.2.2 i hi
structure Bin where
 lo:ℕ
 hi:ℕ
 gap:ℕ
 stop:ℕ
 k:ℕ
 fee:ℕ
 widths:ℕ→ℕ
def Bin.check(r:Bin):Bool:=
 decide (r.lo<r.hi∧215000<r.stop∧r.stop≤5411000∧5196000≤r.gap) &&
 clockTable 1024 100000000 215000 r.gap (r.stop-215000) 170000 r.hi 200 fastR fastZ r.widths
def Bin.follow(M:ℕ)(r t:Bin):Bool:=
 r.check && decide (r.hi=t.lo∧r.gap≤t.gap∧r.stop≤t.stop ∧
  (r.gap=t.gap∨(0<r.k∧r.k≤1024 ∧
   r.k*(t.gap+215100)+1024*r.fee+diff r.widths r.k 1024≤1024*M)))
def Bin.finish(M:ℕ)(r:Bin):Bool:=
 r.check && decide (diff r.widths 0 1024<1024*M)
def Bin.first(M P:ℕ)(r:Bin):=
 decide (r.lo=0∧r.gap+215100+P≤M)
inductive Route(M:ℕ):Bin→ List Bin→ Prop where
 | last (r:Bin) (h:r.finish M=true):Route M r []
 | step (r t:Bin) (l:List Bin) (h:r.follow M t=true) (tail:Route M t l):
   Route M r (t::l)
variable{M P:ℕ}{L:Layers (value M)}{r t:Bin}{l:List Bin}
def Witness(L:Layers (value M))(r:Bin):Prop:=
 ClockPressure L (value 215000) (value r.gap) (value (r.stop-215000)) (value 170000) (rat 200 r.hi)
theorem Bin.pay(h:r.check=true)(hw:Witness L r):
  PayTable L 1024 100000000 r.widths:=by
 simp only[Bin.check,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨h₀,hstop,hmax,h₁⟩,ht⟩:=h
 have hd:0<r.stop-215000:=by omega
 have hg:r.stop-215000≤r.gap:=by omega
 exact clockTable.pay fourthRoots twoThirdsValid (by omega) hd hg
  (by decide) (by decide) (by omega) (unpackClock ht) hw le_rfl
def Reserve(L:Layers (value M))(k f s:ℕ):Prop:=
 ((k:ℚ)*value (s+215100)+1024*value f)*L.scale ≤
  ∑i∈range L.n,min (k:ℚ) (1024*L.R i)
theorem start(L:Layers (value M))(h:r.first M P=true):Reserve L 1024 P r.gap:=by
 have h₀:=(of_decide_eq_true (show decide (r.lo=0∧r.gap+215100+P≤M)=true from h)).2
 have le:value (r.gap+215100)+value P≤value M:=by
  unfold value rat
  rw[←add_div,←Nat.cast_add]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h₀) (by positivity)
 have he (i:ℕ) (hi:i∈range L.n):min ((1024:ℕ):ℚ) (1024*L.R i)=1024*L.R i:=
  min_eq_right (by push_cast;linarith only[L.upper i (mem_range.mp hi)])
 unfold Reserve
 rw[sum_congr rfl he,←mul_sum]
 push_cast
 linarith only[L.total,mul_le_mul_of_nonneg_right le L.pos.le]
theorem advance(h:r.follow M t=true)(hw:Witness L r):
  r.gap=t.gap∨(0<r.k∧r.k≤1024∧Reserve L r.k r.fee t.gap):=by
 simp only[Bin.follow,Bool.and_eq_true,decide_eq_true_eq] at h
 rcases h.2.2.2.2 with he|⟨hk,hk',ht⟩
 · exact Or.inl he
 refine Or.inr ⟨hk,hk',?_⟩
 have hv:=clippedMass (rat_nonneg _ _) (by decide) hk' (Bin.pay h.1 hw)
 refine le_trans (mul_le_mul_of_nonneg_right ?_ L.pos.le) hv
 have hh:(r.k:ℚ)*(t.gap+215100)+1024*r.fee+diff r.widths r.k 1024≤1024*(M:ℚ):=by
  exact_mod_cast ht
 unfold value rat
 push_cast
 norm_num
 linarith only[hh]
theorem reject(h:r.finish M=true)(hw:Witness L r):False:=by
 simp only[Bin.finish,Bool.and_eq_true,decide_eq_true_eq] at h
 exact(Bin.pay h.1 hw).cap (by decide) h.2
def Ticketed(L:Layers (value M))(fees:ℕ→ℕ→ Prop)(s:ℕ):Prop:=
 ∃k f,fees k f∧Reserve L k f s
/-- The second cutoff is available from the previous window's pressure,
    before deciding whether the next lower witness exists. -/
theorem Route.select{A:Bin→ℕ→ Prop}{fees:ℕ→ℕ→ Prop}
  (h:Route M r l)
  (test:∀i∈r::l,A i i.hi→ Witness L i)
  (priced:∀i∈r::l,0< i.k→fees i.k i.fee)
  (init:A r r.lo)(hi:Ticketed L fees r.gap):
  ∃i∈r::l, ∃j∈r::l,i.check=true∧j.check=true ∧
   i.gap≤j.gap∧i.stop≤j.stop∧(i=j∨i.hi=j.lo)∧A i i.lo∧Ticketed L fees j.gap∧ ¬A j i.hi:=by
 induction h with
 | last i h=>
  have hc:=(Bool.and_eq_true _ _).mp h
  exact⟨i,by simp,i,by simp,hc.1,hc.1,le_rfl,le_rfl,Or.inl rfl,init,hi,
   fun q=>reject h (test i (by simp) q)⟩
 | step i j l h tail ih=>
  have h':=h
  simp only[Bin.follow,Bool.and_eq_true,decide_eq_true_eq] at h'
  by_cases ha:A i i.hi
  · have pay:Ticketed L fees j.gap:=by
     rcases advance h (test i (by simp) ha) with he|⟨hk,_,hz⟩
     · rwa[←he]
     exact⟨_,_,priced i (by simp) hk,hz⟩
    by_cases hb:A j i.hi
    · rw[h'.2.1] at hb
      obtain⟨a,ha,b,hb',hh⟩:=ih (fun a h=>test a (List.mem_cons_of_mem _ h))
       (fun a h=>priced a (List.mem_cons_of_mem _ h)) hb pay
      exact⟨a,List.mem_cons_of_mem _ ha,b,List.mem_cons_of_mem _ hb',hh⟩
    have hc:j.check=true:=by
     cases tail with
     | last _ hu=>exact((Bool.and_eq_true _ _).mp hu).1
     | step _ _ _ hu _=>exact((Bool.and_eq_true _ _).mp hu).1
    exact⟨i,by simp,j,by simp,h'.1,hc,h'.2.2.1,h'.2.2.2.1,Or.inr h'.2.1,init,pay,hb⟩
  exact⟨i,by simp,i,by simp,h'.1,h'.1,le_rfl,le_rfl,Or.inl rfl,init,hi,ha⟩
end
end Iris71.Certificate.Corridor
end
section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Certificate.Corridor.Sliced
open Finset Iris71.Certificate Data
abbrev Check:=ℕ→ℕ→ℕ→(ℕ→ℕ)→(ℕ→ℕ)→Bool
def follows(A:Check)(M:ℕ)(r t:Bin)(p b:ℕ→ℕ):Bool:=
 r.check && A r.gap (r.stop-215000) r.hi p b &&
 decide (r.hi=t.lo∧r.gap≤t.gap∧r.stop≤t.stop ∧
  (r.gap=t.gap∨(0<r.k∧r.k≤1024 ∧
   r.k*(t.gap+215100)+1024*r.fee+diff p r.k 1024≤1024*M)))
def finishes(A:Check)(M:ℕ)(r:Bin)(p b:ℕ→ℕ):Bool:=
 r.check && A r.gap (r.stop-215000) r.hi p b && decide (diff p 0 1024<1024*M)
inductive Path(A:Check) (M:ℕ):Bin→ List Bin→ Prop where
 | last (r:Bin) (p b:ℕ→ℕ) (h:finishes A M r p b=true):Path A M r []
 | step (r t:Bin) (l:List Bin) (p b:ℕ→ℕ)
   (h:follows A M r t p b=true)(tail:Path A M t l):Path A M r (t::l)
variable{A:Check}{M:ℕ}{L:Layers (value M)}{r t:Bin}{l:List Bin}{p b:ℕ→ℕ}
def Paid(A:Check)(L:Layers (value M))(r:Bin):Prop:=
 ∀p b,A r.gap (r.stop-215000) r.hi p b=true→ PayTable L 1024 100000000 p
theorem Path.valid(h:Path A M r l)(i:Bin)(hi:i∈r::l):i.check=true:=by
 induction h with
 | last u p b ht=>
  obtain rfl:=List.mem_singleton.mp hi
  simp only[finishes,Bool.and_eq_true] at ht
  exact ht.1.1
 | step u v l p b ht _ ih=>
  rcases List.mem_cons.mp hi with rfl|hi
  · simp only[follows,Bool.and_eq_true] at ht
    exact ht.1.1
  exact ih hi
theorem advance(h:follows A M r t p b=true)(hw:Paid A L r):
  r.gap=t.gap∨(0<r.k∧r.k≤1024∧Reserve L r.k r.fee t.gap):=by
 simp only[follows,Bool.and_eq_true,decide_eq_true_eq] at h
 rcases h.2.2.2.2 with he|⟨hk,hk',ht⟩
 · exact Or.inl he
 refine Or.inr ⟨hk,hk',?_⟩
 have hv:=clippedMass (rat_nonneg _ _) (by decide) hk' (hw p b h.1.2)
 refine le_trans (mul_le_mul_of_nonneg_right ?_ L.pos.le) hv
 have hh:(r.k:ℚ)*(t.gap+215100)+1024*r.fee+diff p r.k 1024≤1024*(M:ℚ):=by
  exact_mod_cast ht
 unfold value rat
 push_cast
 norm_num
 linarith only[hh]
theorem reject(h:finishes A M r p b=true)(hw:Paid A L r):False:=by
 simp only[finishes,Bool.and_eq_true,decide_eq_true_eq] at h
 exact(hw p b h.1.2).cap (by decide) h.2
theorem Path.select{B:Check}{A:Bin→ℕ→ Prop}{fees:ℕ→ℕ→ Prop}
  (h:Path B M r l)
  (test:∀i∈r::l,A i i.hi→ Paid B L i)
  (priced:∀i∈r::l,0< i.k→fees i.k i.fee)
  (init:A r r.lo)(hi:Ticketed L fees r.gap):
  ∃i∈r::l, ∃j∈r::l,i.check=true∧j.check=true ∧
   i.gap≤j.gap∧i.stop≤j.stop∧(i=j∨i.hi=j.lo)∧A i i.lo∧Ticketed L fees j.gap∧ ¬A j i.hi:=by
 induction h with
 | last i p b h=>
  have hc:=h
  simp only[finishes,Bool.and_eq_true] at hc
  exact⟨i,by simp,i,by simp,hc.1.1,hc.1.1,le_rfl,le_rfl,Or.inl rfl,init,hi,
   fun q=>reject h (test i (by simp) q)⟩
 | step i j l p b h tail ih=>
  have h':=h
  simp only[follows,Bool.and_eq_true,decide_eq_true_eq] at h'
  by_cases ha:A i i.hi
  · have pay:Ticketed L fees j.gap:=by
     rcases advance h (test i (by simp) ha) with he|⟨hk,_,hz⟩
     · rwa[←he]
     exact⟨_,_,priced i (by simp) hk,hz⟩
    by_cases hb:A j i.hi
    · rw[h'.2.1] at hb
      obtain⟨a,ha,b,hb',hh⟩:=ih (fun a h=>test a (List.mem_cons_of_mem _ h))
       (fun a h=>priced a (List.mem_cons_of_mem _ h)) hb pay
      exact⟨a,List.mem_cons_of_mem _ ha,b,List.mem_cons_of_mem _ hb',hh⟩
    have hc:=tail.valid j (by simp)
    exact⟨i,by simp,j,by simp,h'.1.1,hc,h'.2.2.1,h'.2.2.2.1,Or.inr h'.2.1,init,pay,hb⟩
  exact⟨i,by simp,i,by simp,h'.1.1,h'.1.1,le_rfl,le_rfl,Or.inl rfl,init,hi,ha⟩
end Iris71.Certificate.Corridor.Sliced
end
section
namespace Iris71.Certificate.Corridor
set_option maxHeartbeats 24000000
set_option maxRecDepth 32000
def nv1Y(i:ℕ):ℕ:=500000000*min i 979+(0xbda7ebcbbf8901b9e81d3b793937b508d51b2504fbaf6fc57ac6b70da946948a603cb3a2a53849f2ca629b9b9bd97f36b394353be906212d8c7ad8c88805e8847360d80548b37c247a477e3bdf7392dad6f324b66ac281a6643e7961b6e045d1bc875872f7453bcbea4ef96bd4a2947f454c98140639dc3b6e975366dc0031615042c497de27267c621f605b1c77d6616e85bb1147b6b0b9607105d36b20000000 >>> (28*(i-979)))%268435456
def b0_0:Bin:=⟨0,1900,5498181,5054000,979,6189812,nv1Y⟩
def nv1Z(i:ℕ):ℕ:=500000000*min i 944+(0x15feb266af3848bd728a446b534243586302bab02506d4e0f7c2a1c8be94e28ee9a5a9e4e5219b1c68ac6e09424b1549f8f6c24ef7edce711d24b352c31798dca3fcb8d9e025548a9d270365391aa12447e5c12e3798de117f4c568a08316c407e71a1845839081a1dc8202fb6bff9a3d1f7784bcf786f6179a39c0bbbf485dd551ca0e64ab3570f15d4b75c49bdb1ec456d471d6367f2342b2d37f918d5d778c206c325eab1abae274ca567b7b26af1246e55204c22959ba39410aa6e9b9bf1d4b556e7a46c8b451963f3687aa598414db151f614a9cf0cf8ba734348f370b4731a37da74c73be025e179542c4324014ba85489a8612047912fd20ea4aa0f03512c6c76928305eadb153bbe4892170043d130421882cc50938d41831587b40c607260000000 >>> (29*(i-944)))%536870912
def b0_1:Bin:=⟨1900,3000,5567433,5106000,944,6171796,nv1Z⟩
def nv2a(i:ℕ):ℕ:=500000000*min i 908+(0x2151c5b984ef2a7a1210825840bafaa0e224e882fc754e09a1db881cd6d7a04aff588084a9d5ff5f7a47f25f5cdf9bcf207db3f529f3d167d7c309e41eda3bf67a9d77d5e7396d678fbbc25e096e44774c6e69d9bfd91759068c5d2b771473c865c9cb8062a71f50731c41d0a27016dacdbc8f7cc6e2e5e19b4d99476c3c0125acfcf9c6a4028a9a4fb2ba683b2fc99cd5859662d6971948d44a641721798c238b761f89d8d83996585fd21df17aefca15da3de2972279e75b6e15756941b805930f75d603edde56ecb409571fca654a1788d4de52c6524f6f49448fa824ff6c01d3b1fd8a4d9790ad31965034b32048927f399248c63d591e3836a46545b111464a5343dc7c050a795b2415ebd150076c943edb39c8f65d5b03c520c60ec2d77039c34de8e1e77f4372ed380d7870ac3492b074cd067f631ee93d0c2663d22f3459a8b7342c22c63a528abe0a72298a9aa0a06be5526a9478c94d61b623bfb8c8891f7b920cdfaa87d483611dd418ec71507901ad21edc653870717c81748590046b14b60c844ca8243119c087840302fd0e7a14a833988ec0b503a2c26e164b081e81c01a0ad3d04e4f3cc0d14fd201a3985c0000000 >>> (30*(i-908)))%1073741824
def b0_2:Bin:=⟨3000,3900,5621133,5150000,908,6142362,nv2a⟩
def nv2l(i:ℕ):ℕ:=500000000*min i 879+(0xac47bd5aafccf91ab8c84b2ac640d9aa9b55dea85444ea9874a3aa3cb305a85833729edff5ea71290e299a10eea5b95f6294188cfa44ec6ca8e4debfa2d46b868846fe4a14b9a8e82087299fb563427b962589e12a7e274f35709c6428666e22ceb9aaa8a326726f5698e65d7e6001e7e9718215258b584e954046aa514377c935f32be49ad40a917540d241f43b28f82c3ba3a19a378d88070a321e9ae8b85500a2a042b3897ade8221cb4978768ed5a1974d8a854fb3421101ab8832f6312087286981082c41ffc82167eda3b39f7032807ca5b9a9ee243c17a6acec1e52bf5a78299f69dc1ae4375e24e81d2f18f67394fd09c9b077a7141ca3dc05816b6ee8d3cdb6e8e066c8a35f5ad6342c6a260b8da3c7a6c67bc6e359a16708654d7665904fffa62d93b7d8674af9605fd3d97c84d7f5de154ed7280ccc5b5dd3456868de858d562a55e3d5aa564815fd53fe8b853b5ff8d49ab9d7511e0d953f3dd214e7f1e7534b43694bd944492a0f123492c90951f4ea9f466b4a4114046bd43951de1089d51040b7bf4cfd1980e3dd33830f1792163ae791d0e5bc56d37f4d514d9e344134fb0a8ccdee0ae31fa3a80c1dccb82ef26cd0b5afa522be3a92ca966b5928cdf6dc9d0219c25b15cfc9081ed6228de25483e64b01f638d6c772f4c81c3264a06a5d0aa18fa6df85d6f9d315bbaf5450671b212762e5843439ac0f29f07436053140bd6fae028abf32087d52a81b37f45051cfca40da947c01b5fd880000000 >>> (30*(i-879)))%1073741824
def b0_3:Bin:=⟨3900,4500,5676475,5192000,879,6110417,nv2l⟩
def nv2w(i:ℕ):ℕ:=500000000*i
def b0_4:Bin:=⟨4500,4830,5721957,5226000,0,1,nv2w⟩
def nv2H(i:ℕ):ℕ:=500000000*min i 844+(0x37c099dcdeb0afc37935d63ddddf4c37592ba5dce328337169adadbcb3b736cd8bb0da9bbd9367f12a2d958285362be759d802e6a75d48e58d69dc4a35796c95d52a282351ad202d3a930fb4b8ffcad21bcc8b4542c3fd082c29b3ec857acedebe0b3823333cd3052f33155809cb7803332a6127fc9b641bb2347db5c7eb75271c0b1f7c617f9af14ac531c43c22d30d2cb46c2583c7b058d65cc06c8c22fdcf715be795192f5f3cc1bc7ec7a6edfb587ba7d24dee5e6e86b8749bd6ddb73f5b6655bbad56d13ab44f90a2cd090feb23363dac48bd42b010fc2ebbf5f70ade87e26b348066abba0c3aaa82882a985c6f2a1a5fb0a74bcd2a98b2d71a50c3c1e8fa98e7a2c72f9a868a8d6a07cc20e7d563b39e2d0caa740cfa59bd8277a6aaf28a997e2972613d200971f288657b736694bb39c64e1dbe29252715644710638fe4e28e3ab15a88d72a00a30df03e8afbbb9e26fa486888046821d036b88600513e12faae4837bebce08e04f680f32595feb48b57e660d6df4779c87bd4b1b5ea29bb7793e9b11dfc4e0976a247e5d54730773ffc689cab0e3a715724edc0023126ea870a1b53b4e76bf3b6d5aa5c6f8692b90b19ef9b3c664fb195937d7e2636d77ad87e7ebb6084ea297c3918f5d96100170712115aa0efdd64901e657a5904158962a654a3f7614c835d6519c2b414057cf24e8e31ad34139674b7a104527b6c94485fcc6d1b417ce453f6b5d0eb3c5f4218f22d020db833eec65b0f54f66c3bb9caa0e878e4438812588db8a42735427accce8392931fdcea4c164e542eb32528b42e4aa2b628250a6dfd25280be9ec99798b324af5fa88bfb83b214ce70c7e65c9d1de4839070b86b11a76387c62f3747170209045516f271387f8404722f131008092039177c60c823e882af49f308f69b381cba649056521dc0e68d6d01cdd4fc0000000 >>> (30*(i-844)))%1073741824
def b0_5:Bin:=⟨4830,5080,5721957,5226000,844,6061837,nv2H⟩
def nv2S(i:ℕ):ℕ:=500000000*min i 832+(0x3c4bec37f0deb573c1f1a0cf00df687be576acef1595a3ba38b91ee0065b7b5b3431ecd3e65fb0d8206eb9387b7abb2abaea41adefa64b15ee8e02017a0a79cfe770402f9acd322e5f32ae394bfdc9e469cafb8e82f80e2d4e61788195e1e13525378185833df8b1ad77ac98b5ddd7476b73e7596dc1a1cab6ce09aada54000b65b6cf9d8854ccb5e6b532d6ae557b56ff601d4cf65334f74158d2e8c0a747ca7acd0faa6f34003821cf05524b38200b6cd08f8973020e68cb05cbeb2806d4ac8fbfaeb1fd28a2c6ebb1371784afdc4d517a70f1de40c2b8549f069ebbac0958c3afe07c2fbe6ce08ef5597e7bc3e71ceec946b7ba0a5e7ae3b900cb7d0c382dac7af3b591bc66d1c0e20b34d6346c8a4ff2b103d10ebf74680aeb51d86b62f79aac615f6aacd68ccaa08ac6aa369f67a7ab195699ea082a548ba2290570ffa2e1a1ee86b158ea075e31e7cf92b19e058f5a732ecbd9b90b7aa69527de99176c665f648189699bd5a556514c9417b9c24b547379191704e4132d758f06ef3237007848c7844262cbd8c489e57c762268fa2874d7d4217fce9484af776a0d78d8b820b784202dcfd07f618cc5f8298967cb1c18ded5eaf979fc22e1e27c9ff7740bcadd74ef5974653455cbd489571838845c0419bc6e9bbf31b4964746baddf99a8d2a5468b9efb59cf6ce365bff5959102da062bff70984f6df85fb9f9b978d2f4e5cae030d6c972f6599c18456043a3c56843e7953d865e53667a8d47558925042d1453abb2034d1947312e093d049e9e0c1213ff0f46b4a239145f4ce43798fbd07676114038ad4cfa583d33cf1fec0ed31f0739a587d4dff489736534c24d2a016632fb4f28c534a4f2f9d9440b7b24272c3a1eb0aa18fb828d0f1909c68dc825620fec8ea1f1521ed7cb080c44571e733ab072cfe401af34ca064c4d79176db51c56a32a613e276ac486ae68105193c03a1c1560cbb0eb02bb6c04091ee9c01d3af01057d271c0ea8ad301d5c8d80000000 >>> (30*(i-832)))%1073741824
def b0_6:Bin:=⟨5080,5250,5757804,5252000,832,6042608,nv2S⟩
def nv2V(i:ℕ):ℕ:=500000000*i
def b0_7:Bin:=⟨5250,5380,5788228,5274000,0,1,nv2V⟩
def nv2W(i:ℕ):ℕ:=500000000*min i 815+(0x2171b9f1c2cf7194856e54ed0a6f94ea13f1f1a425e9444847a50710868a69e0fadea041d00051835215d10603c4aa0abe223c12d93168204d52b035958f6054b023407b91dd8099e69b0076307dff6b19b3fbc7ee37f15c9f2fd626b6df92d2c53ef209af7d7b9746fa23bde5f29bc833e1d6be37bcd96e8f6be6bc1ebbeeb03d3f95a57a0d8cf6f335c9f5e49ce133c5945d2783ce388ef8c8899dd3ac843b6b1867765cc454ebc4e091d59ce0c3a758fb6746e293ee7e0b195cdc6c45b9791a877271e786e3e19671c5bb8b2b87618647068b7aedfc8f3c5bd7de6db76cdcb76e533b3adb980279b510361b65db10d6c3200ecd74fd7c9ac74937b548d6d36a058800d2f16b45a3ace0e342e88b267ce42bcce7d9b9d9abad07b30efb94658c9860c9f5325d919febd31ea5f876340e6cec558e701885d99a30c0e06260eb83ccc0a961617ef5226af92a6585e8cbe10bbe73ba97567b442e5fd6695c24de24b71304196bb66622d2892ca59b42726b22d3e6561e23a92becfb34573ad762ad3664e957ec21f2aad2d2b54b928d6a82ee9a54dd4fc62969443a522f51b0a3173721439d9b6a8215a254f9d7d909def1911394387ea6d4bf574d01636898b121d52ebc1fca582649f4a59d586935c5b05240747a242a61b447a702b48df120f51925b59a2cccd1144e917568862d7c50de4124215ff0e1420603d88296d66102406099fea058b3f17445a7cb38894f66e2ce9e6e4cc13c1cef7476b91ac8ea6dce89cecd13e39171a4270a7b680de3f9709b659d0a3605d87e6a7f828cd1e3d2d99d8b98832e93c9c6440a334c55ac9398462f7d2fc157de5deb3a70b8a4bd196ae07222c8e3a6e577f6800abc1ecd15104821294ff36250fd49989eb292d136cf9a9260690da4a64fafc9176e5c11c4227222b2200a43b69624840f18b1015c8c21f52ad4a3cf23354767b5b40e61f2741be8441c3617e92c68bbd9f8ca8a4ff1872ef3e2f27ccc45ad0be48ae9e57a14f2b8ac2821f1c04cba2ec8925b8a21167a9ba21066a6c3e784f6075c22e10dd1cb1219d547cc300b417858d284d0a3124b4128e9994217323e03b8ccad0685be0c0b326e5012b013181df138102cf9df403c0d36c03c229700000000 >>> (31*(i-815)))%2147483648
def b0_8:Bin:=⟨5380,5480,5788228,5274000,815,6013080,nv2W⟩
def nv2X(i:ℕ):ℕ:=500000000*min i 807+(0x230e885ac609252d8be1f5751757592e2dc29aec598d04c8aef1b1d1552e9de2983dc2450aeddb89c852d312f108de249a4ae44694d9c887cb7c71049fe621f2e173c3b82ef0871397e50d6a85b21955b1bc2fa109c85916ccd0a5ab3be131fc99c2309fd383f94a47072034c20c96de5415d1484824d757f03bf46b205c2e28c0805d8a808fb021003b39e9feaa19fbf9b38b97ec1624efc96bac1f7519b13eae41377ce3b424f8d3ff15efbda083db9f8a07af79e2af4f4e3f9e7f1bee3cbecd2478fdf47af0fb0209dff10a23bbd1dc976f76e96ece7bbf1d7be3023ab53d8374e4ad20e8bc48e9cf5b8c439a7757b72c63e16e479bcadc6cb363b89406c4709ca006e0210d79be0f0d4b77b2bb56e684496dbb318c5b528c14b65d18ef6c299278d730a70dac19d9ab539fe3e69e0e70cd29a6ecda2e3bb2b412073b678e97a0cdf116ed9987ac832e55be26532f27ec93538cd9006da3b1b4210262ce3fcec46761e5866259b307e789c6060c24abf8815297c9b2c12f4482405deab7eeba97cc5d72b24072e065b495b6c5a66b596f8d568a875b2cc41f1b58e5df92b08604895e7e9c3ab7de757565779e0ab6552bd543523daa3398a853c0632ea631bea149c299d28e3dcaa511e18aaa0e78a553f22fe2278e843a4e70a09e9b87116934570582633a5a54bb827189610aadd295f5bba4d3561d48ee734e906b04291def6392360bc0f460660188a95225912382ec21e867fd4312de5e84a86e5d06536af206a64ab4014034a7ea511d0fa4169e9ee6bc263d09e2a6788b33a0ee027851d5d77da39f48ef8725af840e196ddc9bcea09636d419926c1481c4d4fedd69a3a3e9b33a892b465b7f01cc83ab5f98a0599f307209885f456124bb4aa241700f8de2d308c4858bcf0d0ae2ed94155c231929e4283e521eb94ca0e78e693b1dea4268ce9de4b6ad3149374f1e1202316a232adcc844a154fc85d7308104d20ed1fbe0bd23dc25458780e7450e92b2561c46811c36cde5106a1ae450cd2ea7118c446162fc419a85bfca4f0b0dcdb71537638a28a503604db3d800943604d119fe1982170b2343f409cf0773a60e0dfdc7d41a2734fc30a310d859ea28b0a511d3812c8996821db4e883c4590d0699e8360b54ec1412e96eb81e4cc9c02d82ebe03cc38a803cd88380000000 >>> (31*(i-807)))%2147483648
def b0_9:Bin:=⟨5480,5570,5810954,5290000,807,5998248,nv2X⟩
def nv10(i:ℕ):ℕ:=500000000*min i 800+(0x48f1d51e91bbfadb2317afca455720a488d809590dc3ebf2134026a41529b148063c078fc1af171ee8f6fa3c941494769b7098e7fd3ab1c549f4a374be2d46bcf18c8d1f20f91985858631935d84602b6398ba48e7d1684920e2b7a9ae453cd8be8a13728b1357e502250ce5bc46ca775886e3a13100403421e52afbc3931f7f86b6c0870c8c6bde1752917c2b1086084ee7fc108f3ebb21011dd441c704208316ac95053cd0260894f9640d5997081304903016907f200df9b7bfdd3a597f3c305afd7a3941f8f4f0ebede48e27d3b1fc6f971d169f0d7bbb3dd91a5f7b2dbc66f551101de88a6753ccdf9e1791497d6f1191001e00f1893bbd2a0b76f033a0eccacd01d767b9a3aa6e68074c103e4e8672951ce96035b98b64f772877168e3eef165c59b84d386ad6257043db4cdf62df15bc79a933745666a6df6985cdac39c31b331bcd361b3e6d6b9ff82ad611c485a9c4f0e34ec838e694043fcd14de7b9a0345f033b9585366d7bf86cc788aa996810c03281dcba6466a99ac79228a98cabea031462e7e61ed3ca0c29b348182b5dabb006695b5f6baf24bd94197d789fb122ec2a7415ce2342ab87d3bf96e6a32c2d7b007d5a50fb8cb3569dad6413b6bac2eec6957b610faae1b2dbd5991acc2add4753551001eca8c98b654ee36a9298620b5525efaaca3620e2144099ce28298de24fa325569de509153904e7ea6c7a3214cd6556898395ec12d89521a553a29749eb81ae925e14b521c77e1a3da00c146f5709e8c6c5a5115d8ddba25ac7de43f4365e8664573d09bdbf0a0d6018940e7e5d48046309cfd766b11f4bb6bc3dd090aa7a12093cf1032649dbbefe23aae477273c801b0e46430c9c26b4dd378119aa6d683874d799c689a8c0d0d344915d866f2ca20caa41fd98ebff5e310649966067d16cbd83713974692462db8c1a059c76770b037ec0959bcbd62a6089e05311a394a2c1be513ebb1b426fdad724c469bb095211309236492c239036c0456664408756127107b972d20182f7c3e71104c7960e1f0ebba0501c95a0b23766b1a46b41a480cf668df190892ca304758c05cf87a80b2bf4d315710d92291314f84e85820895c47df11cf184c21c9f4883fe8d708787656e0e22b9aa1a6c0490312293285ad50a40a6bf7d812f951202232ce183ce0c6706aad87e0b71e55413199d901e99b6102df60d403d5cb5c03d715880000000 >>> (31*(i-800)))%2147483648
def b0_10:Bin:=⟨5570,5650,5829464,5303000,800,5984774,nv10⟩
def nv11(i:ℕ):ℕ:=500000000*min i 794+(0x12d8d00fe5a7bcce4b377d9796391c912bfd173e57000da4abf01dc9538ea6529e1ff825299f654a2cc9a7940a68a727723efe4d975474988518e92b9a01d24c1c08a4819d6ac8d53854914ce01b21dba32642354624815b5bb8fc829fb1ec72dea3bf6ee4474b50328e2e4d791b8994b63568788467727bf8c8164c91826c7f22e914afc59a1b3f8ac3145b14a1e26e277746ec4b4dd2d88f4af5b10fd699e201f3a843c8004787174e350d3b7616188d298c2d3ffba852bdd59095dce1610c47db41d944a38333274b0565f82608c828940d829f8812ddbd501554836009abbfbfd0ff547f1c9530fd2ce945f83e7bebec40b127cffdc02f8ede4d1efb56c73db18bed7ad82a54f4992861e7015c23c99ba3778a5edeaf02f89f9de23ec63b7cc8d776698a20ebb1cb9dd51e9833a5ae61374235966e7209e15cbf2b93b9343c3171d3ae74e27ca351c2a18c8b808f1fd6f7ad548ddc67035b92c35f36d92b3a6d191402d8fe8e49af93c3435a508fd6aaeab90d4257cfda5d92ea346ca9fa683bd83ecf3bb2c59bfd60db3302ac765c0d23cca419e15920133131efa618633dce10c537a64987e570a30ab34ec60b2fceac01e2c297daad81af62eeb85e2075a4baf4b679734e3bcae1608be5b83e38cb5b60ba968c5e412cc39ee358dc54c8b0617d615e11f092b6bc6e55629f442aaf76059533308a2a0e9569536ceac4a578052d4829cb828ac1e1b509f1aa49fca8c993caafe1a737c3534db39bfe99edffc130e6ca725bdda404abd05da93fb4ded24f6608243e6cd047bb6bc08df29d9118da0bf22b9845144aedffe87d412a90c92139212f2978419773b8819fcef5001eb9d1f9f64713e7537007b55f210f3803cd9e0a3ce13b4838e474f699a4e6b6d711c6fb9f7381087826e81e16cd9c2bef9acfe26534ce300c67f7e368cca427c992abc7a31813ee86158b7f8bf5b41717804e192e29bfaa5aa475dcb1e838a95d09cc22ac7bd2453db3268a44b376141bad9c275b41784cfd017c968464b1261857423e456144609f5a88893e5210a228c8206303cc3f02203c7a79da98edd9bc01cd752cc37e5914c6c3664b0d13e23e19414ab030b457c45dc9a0c0b44ffd915a0f284296e817c4f33a9e8970f7e811f650d622141b4840749948797cd7b0e416ba61aa530ec318c85f05b983660a82487a1321cd38227b85083d61c4006b8ec680b89fa181341a9f81ed9a6702e55c0c03ddc09403df06580000000 >>> (31*(i-794)))%2147483648
def b0_11:Bin:=⟨5650,5720,5842549,5311000,794,5972854,nv11⟩
def nv12(i:ℕ):ℕ:=500000000*min i 788+(0x4de9c6199bac1bb936f88fda6d1a4b1cd8617ba9acdd863351819d6691caa34cffbcaf99b532f732d10d2e64666f54c644a3a98758da3304141c65f2792fcbb8b6a797174c972d7725ca59793c1caffc740959f5dc12a7b906e536b61dca3b4c2c94111101275495fa4d09393c96c913e926ece972406b296465b239489491af90ba6e5f20955e8e3f67accc7b413818ef5675b1d03615a38341cdc6cbb7848d20ec0b195303ee30c4d19c5dc03668b3dfc7b1586314a291d79844e56853894d7257119e8c6e21413bd43e84795875009590d9d7fe21932d5342e4f5da85466563098448fa10f4ac6c1dbbda3833116f90554003a0888e2440cce11481109ea9010d9f99fff15d13fb89b597ee56fb2fcb207a5f72fd26be9f21c47caff210f842033dee45ce5bd80a4aa7a70842cf3be4ad9e534b963c5d501878277c2cef2786fddbfddd43b354c6475d52906ea7e5249d2a268e3a08bea87379d374e5c33b55c92373d38d7c9267115bea8e0f6c5f5bf8200cb7a28b9d6ea928f6dc196c91b5bf003b66923916c344c5cd72ba119abdb521352bac8769b75ef6d22dcdfda1d7c7ab3ea403d67329368cd2056e197b525232a4f6d164a61932c80399498d74229b15be0a56211c8f8c2d640cd830f211b00de0a55f730c1ebd9352d9787e678aeba6f125cc976d8b83ac9456dc2a092d61a0fe5a1532c8b2ccf64562dc6e9ac038a7557566786ad4a281957cc6c42aa03e915486fa28a7998ced4c47898292b271c519a0a4ca1ba2dd9407dd19a7b091834ea223189bc4e9cd348862da63087694b9f577e95b9e605286786824ab11ce4891b9368f9945651c1b813a3203925457958e2896328a90fa4936a1900559425646148317ae710302f961ffa7dd53f288f667cb6f384f636ebc1e5fa9923bf04292764112d8e9409f89cbf8f1338ad6c666fb625a8dc204671b1a3475356018ec6916439cced60ee996f9f6e3208535e626182d0c16224897bfd55a2ea626445b97f7f4b3c4aff160adb372b399b7254b9b65ca5fdd719450b5ae27c2bc124dc6d010980dbd81291691d244190b646bf55e489f484310ccf99120b621523fa357747bb249d0f036ace1d20754e3872e3486d472ae0d34c05219809380312e06cc5eb341b8b60fd5715d6824029d4ce744ff6a6c098824dc12224768226745ac411170507aa399c0e63e8541ae576f83203b3085c73e1c0a9b69f0134f6bf822cd81b03df34a806c8d0ba0ba52d70136eed601f21f5502ec20be03e6c33c03e805680000000 >>> (31*(i-788)))%2147483648
def b0_12:Bin:=⟨5720,5780,5849591,5316000,788,5960591,nv12⟩
def nv13(i:ℕ):ℕ:=500000000*min i 784+(0x4f8b4d899eef424b3d7f18a27a27e524f27ddc19e118ce13b9fd8c2762cdcfcea1daad9cf9a021395a4d627179c20ce06cfa29bbad00936cc388a6c3e69c4d5baf4a9a5d7aa93403fdde6693e8a4ca33ce998e68a51310a6e16608a2a34bdf475397594c772de5990a5a2c5b34b11196695b827952a99f7925382d6d4a39ada59404f22f272aff7a4c94243c959c98092412235239b762e4565878c8720d53906de9451feda2f23dfb5b5c782fe678e8c46b11c236f5e36594b6c68d0d968c9d1383183e7d3e2e827cbc5909be48aa10aed144036122679a9dc48dfdbf8898d0571029d64a1e4137f43857d748684f3df0bfc759215db461c2775cf48465f5b307b90d3a0d49b95c163d741823c48bb03607d1a048e45fc04b2186800854aafef38f85fbaa76e3f2d6bf47dca77a4fa72fc6df29fb39be0ae2787b83078cf5df6bd5e96f44dbce3ad4a79325322f13977f5e01a58c3bb7f16976d8a2e8ec81aef1d6a20603a87d0fd747639dee7b8943dcd074e9b9536baf720b562ee2dea1edc34b224b81adeee6f9831aaddf4499db96e60636de46296d1d0246d8f9f571af71d9a359dbb0c6a99fa82d3f008bda556519345955a3680f49b6ced6e0c59b1c7fd33112c8b657d0ee8c9ae2a7990c1b3131c48b1762e11228c470c2b9863c11db0727e0d603a48ecbf1dd7217b8b92a2f1b1a685d88dca6b9b5b98970b0d712dbe741e5accf4c4b438b7dd65ac7932c5c9e375806b6e2ae9ab5515a4d3cc2aec4a66551d2bcaa8c228f54e913caa9736e135228bbbaa2d3dc5d42a9cf327f5266e4f2979a29ccff4cd36973db26717c7b4c1f774696b6953d2a59ccf24e878b1490ac54c9087de6d1df1bd7235a22fd45eb734a8a43ef0d115f4b9a1c682cf42c18fea83eae3f904a2b02202d9f223f8d28e27d7cd828f7bc2031e8f7e7d3c4e4b0e76f9e4f0eaabcd99cec27033905028270622210dd71e711b439e6f35b15a8469b5a5b8d00e9839995ea2232535da462f484a8c28209f17e30f202eeb15c45c1ed258b4cc627162b121b2b788c1c5534a0e0a6edc54946df77227fbc9464e36012898e653c12abc33b2474d544472302f08ab62cb90e4794020e3b78c3ffbb4d47c5d6ce0f181d061d48770238c024646ddc2ed0d46b1d019a31a1031705e305f328b38b703aa415f3a69c2a0c6dc0506098a0994ba44123a221422945dbc41666be87b4333d0e7691701b0837dc324418105cea7e20aa8f93e1368050422f9ae803e41a5306d15da20bb3cd4413873ed81f48c7502efc24c03eb97d003ecd7280000000 >>> (31*(i-784)))%2147483648
def b0_13:Bin:=⟨5780,5830,5856352,5321000,784,5952223,nv13⟩
def nv14(i:ℕ):ℕ:=500000000*min i 780+(0x513ab474a24e22e5443d091287a432150d7763ca170dddd425ebec683ab3845051b8cea0598353401a646e7efa96acfb6ffa39f1b5c0f3d8daad279c20704f0c3a889dbec1493ac6ed3e741a8f3ce542b269c489a7337cef7466e141194d909f419abc331534abd53e67b9b45ccc2e0fb991bf0493161fd626113cdd4bebea419769a77d2df4e37a5a28e164b0c801495a6cdcb2a674b5652fe300ca25426e93d4941b26bb7ae64b9811e4936b64e91f3f92b22f35aa643fa309c8414c4d9005d58b1f108b723c27af4474565348e0ae3fd1b1475f6342346ec64355418c03c789170055e22bef5b4453b669689f10ffd12d54252238e0a3c42ddafe87d33d390e9433f21b0137ac31aed5885aac1e30a3e0a1e124a96ec202d2b08378057305d38eba096bb2040e5bb1b813b65d3015579420065ef8bfc3d26b7ef538b4fcc47159f73a979be9d40c37ca5ccacf82110e1edead793d722b0b7a4d6a10f36be5a9e477c58bc42b35977ec53bceea572e1dae262ebb0ef9427582c7b2e9ce3249d12b9ee39d71a237310ffa4e4e69545c754584389b315d70973166dfef05b1bd5d5f4b75b588a6e158f58dae7e6adb3477713617a7ab6b8c48bcd5d19545a91356d34d0354e68fb89fed0ac35419ebff43b38498fc6661ba08cb732bd594431923233a5e363bd2708c624b165899b858b0dd60db610dfa4cc0c117797ec9da82f81ddc75e545b1cbb48abb973ceb182e212f9c5b906ef2b5bbb83568aa9cf2cb84db958b5e1f8aff4f6395cf99cbab40d33d55c4394caa0c3fd9511d6a929c3f4de52c7cd78a40e0c4145164fda841bba04fc0b03e9dfa7e6538e491726ba2ffe4caef24e97d1b7212c886ff252d59e84992a3449193d525200227d239b40d0466bd1cc8b40f5611351f1fa203ebb5433a8baa84d932dd067803a206761243ffeddc07e5ca6fcf9748ec1ec5a7423cb8d42677cb6988ec47c221d1ec3ce39687a2e712590c8def1c999b72bc2f360dda726a6b3194d172ce319c1956e32a8fede639c5f70c3caf63180b543f2f39f0b05cb92c88b5fa656964ffd0a2bc0b89255c1a9e4a8013d4948f93e9283d5e904eb5e75099df9ce12ca1cad24afea2c4795f38c8b95a1190ff9ae1211862564061dc387d2364a8f3011cd1d76cd843919adfc6e890078d5b847d19cb31a831bd747c5fc68b40b81f5ba1615943c2a4d3a7850dc1a209a368191255fa4a22c909c841c9c0487bfddf20e8c686a1b30eb6c328f8f585d7596d0ab8e2d01384e78c232d97303e9dc7706db6d3a0bc5057c13a3e6101f768cd02f40b0e03f14bd003f288d80000000 >>> (31*(i-780)))%2147483648
def b0_14:Bin:=⟨5830,5870,5863532,5325000,780,5943701,nv14⟩
def nv15(i:ℕ):ℕ:=500000000*min i 776+(0x52eed409a5b674a74b0ddb62954641cd28bc6eea4d99efb4930846e914f51852064e83a3c2d55346ed585e8ca1239516be67da28555634461f6e6876b562d0c17bcda1297387419cb2fa81c6e0bd009ce849fb414613ea653227bc39c64f46ab5e9e2881933b84e02e756ca8ece795bbb9c891ed1383ccdca6eca57e4da2d8fb9ad7c07d34d18dc267e328dccc3e7aa9915dad73145e24a60bc59dcbdd276997449e1b2d9c1006595a406caef1ce89565087129d5fe4e51c084149fa387e9377f1e925f54d1649f2462c8fedabe917e14df21fb643641f23e247fd57b68f7813fb1de97eae39c2ce4c6f5f95a8d667eb319c0b2e63166134c5e901508b49d49f1581f90a28ddeffc4d6aa5689228827112e2ff6202c16ac3bf295986f100850cc62112175210842a2ae5384b59b6b084a83720e51435418164fc8270ae5d03bbfe5e052af66405b755f802287bcff1b2b59fbe0567bf3104507dcb6fbafa6897e1f27278fbe0233d07b6ba90af5a4c6d9e8e25ecbccf23637903718af0d031bddf30f683b97f054769302caebeb49b1d55f1e83a5cb5f6741a9282e6f67851cb6da67b91d8dd1719a52f0e1f22081c15d511b7da8fdb6f12733edcde9f1db72ed53b693d2946c831fc0d7bc4b75ace2469b549285269eb635ed2879501a26e1acb3f94c4c674900d6cd3d801d97cf5b832a422f4649c0dc4c7de5e198d06a963149c01f61e4b154c26a7c5582149d52fea36b05f2310dabce224a176f9c932e8598ab5c512538b72cd9456b6c1f92d0f7ba559623b20b149a7615f9b0502b94020e56689c86ab511591539f3c92a1334ee53645b34a54346d947790b1a88d1cc0505587d89f205c153b28b152701c1784d3c321898e8740d2eae6bd25712a8b4a1868a6929babb5220a73923db5efc46ea394c8c3a1e25153cfdea240655b43b1b0f685c3e4d508463d020a043d2406edbc47f39179cfb265fb1efb00243d21c50e7899ccd0eddd91f1d509fba39ca777871e6195ce06bfcf1ba127a43668fcf66b1e10d4d2d1c7299ec9c9c32fd5ed66441c588c50f1491833030d2f87a5c45d514880b72406b96745f162c07d9da564ca9a8a910bcd94b0b48f287e02a84f33f7d89ad554212e8070a24ea272a480740c88c71e76911a59d2214c4ddc40c691307de68fb8f47affb1da47cc43971f4dc6f336428d700c5619f2b968320976a4605879f0b93717d163708de2a8d20745155e4809b1e1d012716fcc22fcfb68422bb5a07cb5f7c0ea1f2721b590fc832d9fd785dfec770ac894a013a165042360ca803ef8a8406e559c60bd601c813c029c01fa3b3a02f844fa03f6ec1c03f826e00000000 >>> (31*(i-776)))%2147483648
def b0_15:Bin:=⟨5870,5910,5870652,5331000,776,5935025,nv15⟩
def nv16(i:ℕ):ℕ:=500000000*i
def b0_16:Bin:=⟨5910,5940,5878223,5335000,0,1,nv16⟩
def nv17(i:ℕ):ℕ:=500000000*min i 770+(0x155ffefeeab63807d554bdeeaa7446555474dee2a7f2be7d4ddc26da9774ba9526096aea39af37d44d6780a84ca8e94ff8d7fa9ea8d45d3ab0ebca7003b6d4d5145a6993d96052fa49caa5983bb54a74d686936cba1d23d486aa4189ca3476ab75a8d435bfd1758b87a28423c94438093a86cb022d0a42f15a0dce3bb40e0ae46800af7ecfca0ec99f247afd3d67b6127909093cee7da9a9d5c37ed39cf9cfa71c9f2fcdfe23339b852f03361a73f66a51aa64d0d620499a049573249fae662a38cd4c15fead97ae4e8f2e5fb2be5ac28124b1852da95afebf72a5ceaa252b10fdca14ad0493a5b99b2642c95a4a7174d490b528c91903e33221254a24205accc7fc81478f6ff20f1dcc76a6396f7fcc6e870bb8d4541651972026a30b0895c5cf53198b108e291503b72627ca3f044b155fd88d231831082432e1ebdf5a438ea314868a7cff0bee461a158ce5c426760a08439bb8d074852c60c382f2413bb1e081e032490290f0b602c0dba400bb7717f7e2136fdc89d91f927e1fbed78f9b7d13c3caf8efce29ef6e27a3d9f568a7aa15168f406ef5de59482b3c6326927826fdd8ef0e6709db9bbb8bb23185675a4f994ea06949dd1848e239df42f8731b722ee4efd1d5c74fab2b897bc39708a9280dfca3c01bcfbf87374c19be6df0bec8da91414db27f66db5fb354d6b4c53f0d5432cada7d8c99b4a5145d689d79e8cfe04d0d9d08bca3349ca2f65e456baca68ed95920fd4731e9691d63210eaec4dd560586ee9eeb08402ae604d9ecebf251b697b5b496af0d36845d5d5e06b93f4b3d6f85105ad911cda5a6286bcb34456e16384a052c0fbe75575d2a30ad34604d575a3c32a89238e544d5894a70f875d4b06229a8fd53db51332116a0d5e9f93e888e8276c569c4e0e91f89a87a42d31e1b71a5d6329c4adfb8a09424d05d2511d04a43aee3e47a6a19a8dad873918190ab229a8f7c446358ac8721dfe50af793da0f51bf14115e8dc8081f020fdad9691f4a98df3dbe5c8679cdcc40f03b3ac9d9b0b303a5cbd5073058748e2a0a5f9be6778036f1144c6c293304d4ddfb11a2ce218337b69e66538e008c6f35aa986e4efa2ffbc6005e349dd0b8e0e3316aac1e22c722fee571c7ac4aaa6b0e94e23e4828deae7c4ff084309c44ddf9314c761254147fc48b0c6888dbb82b91426028219a0242415d4d2c7f0ab588f6b0b5c1de8e2ae39f622ac70328b08d8ecb821a2dee30327b50ac61331620bada2eb166929502aece00c520c68189c793b0129a9822234ad8b842be90707dc9fb70ec23e5e1b9541f833499d505ecc8b70ae01f5a13cc224423ad9b483f8103a06f43e120bef7f6813ea95981fe779802fe9d1c03ff5e64040095f00000000 >>> (31*(i-770)))%2147483648
def b0_17:Bin:=⟨5940,5970,5878223,5335000,770,5921720,nv17⟩
def nv18(i:ℕ):ℕ:=500000000*i
def b0_18:Bin:=⟨5970,5987,5885756,5341000,0,1,nv18⟩
def nv19(i:ℕ):ℕ:=500000000*min i 766+(0x15d08191ab97410ad716d9afadf8941b5b7dab6eb604c1256a010c8acfc05e3596a48dab1aed83560ff4b6abd1e5a557039816acbee5ad56de37daa860afb545d3282a7560e6d4bd6d0fa91eab6d518209baa187cad5400c020a79fb7f34e7947029b612fcd3395cdea60bf4c54b4808f294ebbf4d2685eb5a465737b47f22fce8e2ec11518ea0f1a2add1cf447ac9ae872ffe4d0acd332a0e65d7d40e451be7ff43194fc385de9f102a773d30d7f2787f4e2ced3322a9d2c216339621b4a70d4afccddc3f839b3b098935799c1268f73c04cdf076b993d8fe13178a8be60e97a0cbdbd83697344c2d2d60678e58ada4b4ad2f721951fc4e52931ddba5045b7b49c4a1e49300721b24edf50247b37a448b10feb90d6bfd320957ffe3ef88724798734d8ea30fd31c293d923616532c67af9928c65bb1717a9dbb62d0e329c558cc538a1f13031317f9ba23e15d4c43211bc87cf62610e742a2e1a90f284306ecff8576ee3109bef45a111dfb9c1d77ea78315f65104f8d5a607896edc0a3e4ed80acb61d002242a5fdd4313bf6c3bf17e3b64dcfb3ba809f3ff1883e309dfa7bc2363ef6456b79ea0aeca3cf1239d79415aa6f13fec3ddff86943bade3f476b8ff90ec2b83e1d5c83eb3a66f4b474294fc2e70886b5cb7a59eb91c1fad71913ea2e1d329e9c1050bd37cc24a16eeea87cdc88c281b665d09b676f0e46c41aabcd7299f31ab9d43bb51c97a8698a6b4ed1b60aeda0abf95b3bd2b3b66c90e62cc2e4d4195927ee3258bd1763fdb684c68672618a2049830e6212f610fc974c0a54fd57e537812f6b36065e175242baaf21d9725ca12adeb0c505b14622eb4a40a69663c07bac65ac4d58070974ae84297159f1ea82adb1db354ef5744a84f9cdd4d7e848294b67c651cd59e8a20680d140e20d0a7b691534ea11ec89ba8efb1341cb81a61ca0c14b6ab27c95370241272eb67247d9c0f482a20d08eb0cfbd1a1835d22d988dd44df74d888166df10cd961021306c6d418ab8ec8167f134ff726029f824bb03e2bf6c27aa56ca8f1e358d9dcf2b453ac3377473cef228e42c6e29c170f7b375083786ce4925cd64dc0e1a59fc5933d3e2ba65e65cd8c8476f91897f59f304d5c965ed4600cba1996a16d0fecb2cbcf7e857aea96cabc450715051b172922bb06507545709d47b5713344d84257eabd049283f988ea3dc3915e98d521d0cfb641c7a2887fd8d998f83ff971e192bb03a5377fc70e6c0a0da4841f1a57c45232cbc8e461cda2c0bc0288c168c9dbc2b309d54528d8fc09d6eecd12b7bbb62381fca4432695e87e8d89d0ed921a01bbfed683398c2105f5e78d0af0d28013ea758023e41f903fe1cfb06fed1000c019a141408b8702017a1f03031f7804055fa4040695480000000 >>> (31*(i-766)))%2147483648
def b0_19:Bin:=⟨5987,6004,5885756,5341000,766,5912655,nv19⟩
def nv2b(i:ℕ):ℕ:=500000000*i
def b0_20:Bin:=⟨6004,6021,5893760,5345000,0,1,nv2b⟩
def nv2c(i:ℕ):ℕ:=500000000*i
def b0_21:Bin:=⟨6021,6038,5893760,5345000,0,1,nv2c⟩
def nv2d(i:ℕ):ℕ:=500000000*min i 761+(0xb2cdac8b654d764ac9de1d15921448bb208ef1b6396e1c6c62a2f558a34e01b0ffe867616d536ec1ac39ed80e9ed7afcd58915ef6f7b2bc9f02ad7691e9bae7b05435c445522b71ef4b56b5e5d4ad0e6357595f20e6b13d78fd5f6eb93ab8b04db564de0baab06886552d90f7a9f377495315523aa482f7ed45ade0da849a95b4fb9169e9db99d0537fa11da68f21074c3c107296aff0c529c808da4c51af948a09b468f6a73151b205f4a2ec9e7544e8af5a87eceae50c0a550a1068a534115f94a803a9144fc8c1fd9f139e313d29ead67856303cecab2389d1480cf3925c6b2704238b4dc6c1ad9b09c4e5350aa9766800d304cbd336898f3ecb330d9904e5f93eb84bae434596d36cc12c935e2e56fd3c5ca9a272194a8ae112838dfe24e3e55249810fbb92740fd123cacf4e4558a104863296f9035e8bb1f49d6123c4d6bdc7409cd48dee88431ab68fbe331de6446198f358b9e377716118b7629cb28e44ee22f6894539cd115b4d9a205637743be77f286e3cdcd0c9450ea16c002f428aabbf847a2d9307bd07960d096bdc152d9f182088f5702d5dc32033343b40171c487f8f25c0fddf326df93e4eabed78ae77d0e2054f8d967d5ef2b44f3d943c7a7a85abb8f3c4d459e4fad3d3c4d465777f5f1f6eea1cad5daace6d3b02728f755de84ae96c87b5d037e1b39b2835072bb6f10e42264adc599442b85d65e2700ea316dec3af29bad1a73b7032d2a6d57a9b2d950b0e9afe19c9b5a3eb286a96a67ad3c9b051a4c9af8343fb11267cbbb76ce2ef0a9997201e32d0706664e4999ac84f564d8da856eb155eccb61ecf700c25adc7581b4fe1afd635925eeaf154bc51a4a57598397ae5152d95bde988cb633ce49695246dacc74c3d58c7fba8b00176f15ce3607ab3828e855a728c2a9baba55504bbce29a3ef90527c2d12a35fb27d438b8f5a80aa6844f4715029cf077e536a3080a66c53b04c07ec38966d216d2992540a4c8fca248bebda68fd5c4a11c599daa320a68d456b9386892a75a50ef90c921735651420e776e826b47550170c5e9fc1107f3ea7725a7b984b58f3c0ec51e09d95a3b368caa74b19228e5e9a041c4db4de37bbce346db72b2cd7eaffe9a8ca6c034373e4066a924a8c9c527618c6b27230a8e3925f878bf4bb7830d16fbdb2b2d10c47858526d60ad04345952c23df296ee6be5109d4549e6948613578f4d25c34fc649adcb588fa7818117e1ffa220e047c423e5c1080bef2a0f9fd8371e4f096a3abb8f5871afad08dbcba1e1a8662aa33256d346279c068bd4c79b16b413fc2b7bfcf4531d3ae89e8026612d820b823bf4518439a29487f66c0b0ef28be01bef4b7833f096d060005e80b03581a140c153424208d68404d131070a87b80c15a6c8142a15b8204ceee03081cb6040c0400040d37080000000 >>> (31*(i-761)))%2147483648
def b0_22:Bin:=⟨6038,6055,5893760,5345000,761,5901104,nv2d⟩
def nv2e(i:ℕ):ℕ:=500000000*i
def b0_23:Bin:=⟨6055,6072,5902014,5351000,0,1,nv2e⟩
def nv2f(i:ℕ):ℕ:=500000000*i
def b0_24:Bin:=⟨6072,6089,5902014,5351000,0,1,nv2f⟩
def nv2g(i:ℕ):ℕ:=500000000*min i 755+(0x2e09c6275c001ef7b7d126a76f389262dd8b4cd5b92bde1b6e4bfe76d41f6e6d969d4bdb08b2d2b5c5fb416af0b9bed4a2ae9da6b821eb4837fb3685c684ecf5cd5559bf4a77b32462f565915be2c9ae0cad906776ab1acfc2b62976b22c3a492bd842a940b020476d5f74169ebd4a96257750e86ae8078675c2b7b92b6a7cc3d69e8ee3accf433958c0d0d2afc248855bfe277ab0e05315536ae22a89efa2d4d99fbaa93ddd7b518f3846a141fb3d3ec4461a75fbd254dcc3df699aec4bd2f83b4aa57471e549ef4b8691e852ed1fde0a1a37cadbf45f9b8fe89f13f050fd84daa1790c7741ecb42a81cbd234ff76ee89f6a17c33dc94876797a1404eebdde99d504a63399064b270fdd54cddb0a709b2c128d3542dfae6858b8d4cc5278b98fdd3e130e17bde5f8c3a64baa639596c5e8ed2c6cea3e5699b3e4a8ae8d79484a46b27e5ccaa4d826234966de16923a5249234cb7e2444768c483e67058fe738811ea2351e3ae9d4ac711a4a38d8b97d119e6c366316a9f4c5e0b5898b27ac4f151ad8c627cab08c4abb63188bbadf1103ee3321e0ae08c372c12a8647d0f10b53496a142bf97c235ef5283cc463f06586bbe0a2eb8dc0f557fa81493bc3014ea4960013d0c3fb1110d7ebedcaafc3648fdf5dbe8d3e692f337c2d51acf70f4e1deb8553a3d1d2dec7992bc7ef1d4eef1e1063583bcbff6876edcc5eec85ed41d65df8aba75b1c7743ea75ce7229449cb8d31c391a5767718571c6e1ab2bc5c0946ea37ba01ce6ec24e44dc1ff841b57436cb654c1bc6bf55df2d6752979a9fc945b4e187a369065392d091e47d9e2bae3b3661fe2660cef22ca99f3d59231816b1e5915863094128c48d7805860e4ddb05fe3e15ffb591ebe6c8f8979c24faaed51ee55ce34598b83757156d4dbf52d45495559c11440b1ede99160b0d1cabb069b85694d1f2ab90604d53ebb8f2a168630535e8ac0a51ed30d46fea382877a47c501e49f89e99581539e9bd5a6d3ca024cd41a3c9800044d2cad2f9a52afbd1498005809152eb491f4920ca37d3ea6462215168a921f6111bdb4fa1ca96f042ba51b483bdb1bd040b0dea01308d43f48c3867cd5b260f6314b11e5698303bcd721e75da3038e83089c9c95489e384864966ecb392cda08e561acf1d7a34b9a18267a8da34cbba774990419e031212efc60731f38bd4556d973440af2d7f12aa592a135caea999f155f949429d351c651cdc0cc9fe7547938617ff261df1164a5e30f090fe98d11a7cd2d225ef4fa42db6c4881ef7798fc4b6281e9661703b457aa472ba0010ddcd4cb1ac43a12339c630c635e3ff0bf02ac116e882222be02bd053dc43709feb98613033c802410da8844341578808826d0f146bc01c2e74303465bfa060d869d0b1c12161438fd0424714a1840dc714071a316c0c3078b41456bbe020944a5030ecb560414ea4004161ab00000000 >>> (31*(i-755)))%2147483648
def b0_25:Bin:=⟨6089,6106,5902014,5351000,755,5886918,nv2g⟩
def nv2h(i:ℕ):ℕ:=500000000*i
def b0_26:Bin:=⟨6106,6123,5910261,5357000,0,1,nv2h⟩
def nv2i(i:ℕ):ℕ:=500000000*i
def b0_27:Bin:=⟨6123,6140,5910261,5357000,0,1,nv2i⟩
def nv2j(i:ℕ):ℕ:=500000000*min i 749+(0xbd77acdf7aa1d3f6f487c285e769ab5bcb3e51f78ed6c86f0d8961ddf9473cbbac37ab76c6b2feec6088e5d655c4eba7b3db974539c36e75a0b0dcc0b8dfb92aaeb971a496b2e1e15e45c0e70f1b7bff78b6ec34962dc07d225b5078b7b63ea5056bb63082d5d94e05a882f4db4a940ed688202c6cf5e9a159b69b3fb301b729652a5c1ac89e81b58dc89a6b1498b7161b21acac19e76057fa9ff7af81f8a75e1b96faba62f05d71166fdadac04895a68c602b2efb21d621520fabc88cb1569b521eab47efbd52ac3f8a9d84fa152b4aae2a36e6f1542e1276a7dbf3254eb611329b659d8d32b88c8a5d409214aa0a002932fa04d2236996a3c11315467553128ace60e5115f066a1a384df42350c02824396ed00352c59f7bc6e73de096767990cfb4eebc12b9d4a37cf3978ab4670b7745cdcf67b59b0f2dd734fdf31a67b8cee4cae6ebf98caf7fd3071089e5e960e1cb88fb5a967ddee32bd27a265550491ca5f2fbc9428259d2722cb4e4be8820c9312b8d91ca0a552262761e425fa8a47ff0c3c8f63c6d71d91ec2a38b69bfc6c8ed318cf5910718b1975e2eee2c7c58ee8098a7f9b4713c1dae625071d3445114c4880214d50ec313be1b02254c30f89eb857d2a1309b5995210dff0ec1ca5cb482f104cd0499be0606a1228c081a121805da282ff6eb92dfc41c46bf3470567dc0abe6fa2fa6c1f1b95ecbde21cb87b19792cf4dc2ef1e7085393c8ab8ff78682f52ef749ad9dc2f3353b2e570975acf1ace9f9304dd12e88139cd07e372e7e1eee46a31f9c606d5b3866dbdd70192060debbd78dba8849a36f2ca456d287270d8d558b9aeb10a4b5769aa86a2d84d6d2da62c9a2b0ecdb3f5514467286798cccb153d96882f5b26ef5bc641929bcc6a78db98a370c330e38f4060ffd96ec06fe8197dbdba2af53248e5ddc83f4ba243e85711c6cdadbdbc005aaf35ceb3c4a999645354a2c235b885777faaead51405d57629eeaa8408bd5436dd9aa6ca18814a4a76528dfc8df50ebe8e4a02f46553d0b02da736a0d74d9726369980dce12fa469fa58895424a389ea292beedf92216ceba3d5aa6e46d05aa48be98a49146251f221de464435e62268500c1690687123206146e63fe2bc8e7e04a1d8f8852c09e9fd5743c5d70ba76f53920ea5cba09cd9935338ce85166fd293d0dc0dd4c9b0e83863535ff8a689cbd84cd98932993ea8da3193e5966153c104befd0a3176a05e32de83c4459f7a830b03b4d495909d022a33084052887c28a1536e413b2706326744dc44b06453092457d491cf820022ac10ae43710ad883118910fe7d3a31eda547c3bc8d3e873b79ee0dfb66ea1aff1c52340da67c6437ca88c0a3d44171a6afa2c3f880054921690a1457f8132c42ea245e7d3444c68c28819b8200f34a6441c6a8a3834d5333861a5eb00b3396da1463b28024be12604164c73072916300c49f8f414812f1820d820e0315257c041d5fd4041e8da80000000 >>> (31*(i-749)))%2147483648
def b0_28:Bin:=⟨6140,6160,5910261,5357000,749,5872377,nv2j⟩
def nv2k(i:ℕ):ℕ:=500000000*i
def b0_29:Bin:=⟨6160,6190,5919024,5362000,0,1,nv2k⟩
def nv2m(i:ℕ):ℕ:=500000000*min i 742+(0x18785859f0e7068161b6a0c2c338abe585ff09eb0b0a0a96141109fc23ebc0383f1329706bfc52e0b27910c117c2718191065b01dd4336012221cbfcf736f7ef1e416fc83468df63910fbe6bf1f17c1e9c9af6c50d45ea8ee13bcf12323791e43bef0af8525de3b4dbbb61c2fb75f5e8d6ea4c13bdd14fd84b9bfdcdf72a9608ae3a1eb05c3da0c8b80d09b36f3bafcedcb6c2ddb5e4c3bb64a934d6baf4a5ed58f47ada778e93b4798a63680639fece2f60e5989df97b29ad4e564423882c69a6045895a584b0af37c76064c1aabed3229579b38cbaeb75df75c6f2002b6dc278569ae6d6acb3dd735862765aaeb7a32d594f415aaa53b21543fc6e6a6678b754899d86a88bedab5007f89e9deda22537919efa6685fd14bbbdba2954b7d2d2639ad1a43af233475c2c9e8c828d0d1494d2aa203fcc142e9977e8394220502a5a189fc3cff13e64b9c27a817064f06e7569d7ab5ab39ce2436714b93fcddf17ab9b28f21d35265c8e67f39314cb30b4198cec46b306ddebe5e7a6104b82dff6966c673b2ba51dfe54e0e02ca4eb1969402113126cc85b64b27e3c49169a19918ff55f21e47a5e4150316c7dab1cc8f16439b1ced5a1e375a828c69b0f818c9528d517e77d7a2d47857c557c8ae8a0ccf5312d337be2317de6c410f18e877d5efb0db0d79218cba8a42c661e384e5f93f087d16520e59e87c176e35b824471830334f62e03bf900c022566b7f98d61efdd8c0cdf8fd30e3ec8cd0e7ce34a9af868bc71ee1355e3d6a586f7a23f0eaf2e52c3de30283dbc0708f8775ae986ed4e5069d7cb39cba9eee5c748256f0e78c5c4dcc258a6b925fa48718de44ae19e6409c03f78037a7f43c6e8f51acdb9c33adb43104c3624e3fb6b86ae62d585e955a7fa6c1b49cd0d6687408d2cf5ba15d9b9be5cb30fc1a965576e82c91d76658f15a65317dbcec6230ec2cc2cb81818267df0afe6c8af5f008dc0bc65da2d7592be2ae4aeaa45bc65e76b5ec968168966f3acaa2824588268d6af5fcb395b731b0ab0486365534b6c0a8bf8bc54e28e7da95a098e51dd5178a20bea5d40b7f97a7aab6944e7c41ac9b44f8153320718a5f691694b118f78946ac4e125626f6243d9de6479d426a8d7d5f99177e103227fdfa4441f6196867cd62509736f5a0bd59fc4097f3927f693574fb42a621ef6100a3d06fe747842897cecebcc19d2a04b1396c87e87108dd58de6ef701b593a9c35c8952869bc3b44cfcc3ae1983b43f321b2b02625cacb0c103aa417a973dc2e644de25aea3a3cb21555e95ca7b822aa401cc5364ebc0a3014d393e6cd1126da4a6a4bccc86493c79e191fe6a3a23072b064421d68c8468550901154821f2aa6963c641c0074e37d38e1f8d441b44bfb834939dc865392060c2915ad175578b42cb0605855694720a2deec8135cd38a24ba67784573f8b082e19710f5ad1e01cb1b65835593b3062996620b4f751814964f98251913884206630073abe480c68353c14b38588212894c031cae40042768bc042893d00000000 >>> (31*(i-742)))%2147483648
def b0_30:Bin:=⟨6190,6220,5919024,5362000,742,5854962,nv2m⟩
def nv2n(i:ℕ):ℕ:=500000000*min i 738+(0x18ed849b31d1623f638b6061c6e23dbf8d52569319b0fc1e315fa88c5e8a8818b453f2b156849a62879784c4c21c0788e5f493108798ee1e77c5ec37a47c18647cdbb0b2f9e7e1392cf4c2174c278375970f0573908607ed08ec09d0cc980766176ff605775fb9e242bf0e447f7d4f3a3ef8ff551deeb79bcbd6cfdd97a03f46ef257b85de146f5bbbbad111769793caeb6f36ddd35706eb9f90779730c8b02e44a7b05c4f0b6eb828b1576f64e312dced6ac5b61b7f6b64ab43d6ba2550ed55b5665a6ddc13b45fd4cd67c65c22cd97199d973d016b268bdaf63d2424ec5a33305873e149b06604a75fc729f2bd81d5dd76e53feae582e615ba614ceb534f725663651bac3fb157576fe97eacbe58055534b50aa1cf81d532577d2a41f8dbd43e3809a7f0632f4ec77c2a9b5a08453245833a5ba4a554a56a226926f173d205d4daa37afde745d38706895fee850e2d3aaa132c7ab413ebb5a802da96cfbb775a9ee1ebb53c98c49e76d94dd4e8fe0099c88a90f37e21e9e6d63cec4d602b889a273a47331b3c5263ce0e1cc2c759797bdd5eb2e4489025a18ded4af4d824954caef7295e68fa504506449b96b7392d3f53124693a3e46533d7487a464a9053d56f1f6555223c4432747377e198dcc79f11a530ce6321889445f127118b3e0a811532aff627d0dc944a7391f88a809971001fb8e1d653d9c3587f8686080d4b0abcf56612d11f5c204baa1835e03870563e65a081512fc0abfc6280aa0fc4fff71489fd31a323f4e55e87dec53defa76c2e5f227542bdebd7917b24f036f4e33181e6f6a4e3c84910b785403ceef30ba91db7052abb0f951c75619e30e946e1a9cf928983992998a7265232ce348e5c9c38c89db810990f6f5ea214dd36e521b75e8f336899afe6c4e2956d710fc1dab08d16b4fda6366933c678d0d745619e8b851336cc132660f8640ca89da0d91e6db931d6f20462e1749ec428d1a5851b034b03c3e635fa99cd8bdb44265782827eae9cabad5c68097ab72c41016b0e724acf83eeb591cc470b090e10d5dce08eab4efcd755c7d706a9e234c950670faa9a0e9db526949eca3204d5542d9a8427ee0a1e4f01254c9c4b3ab93525f232636617c4b8f70bc95630be5274c0ae2479f3944814335a8e67ced5194c0dc22b8c3c3448f73c28759907d0b2614420f2d5284101381680385cecfcda3619f282aae3d69860e79043f5cee688941d58c70439c862ea71bd4214dfd121e1b84aca4361dd38a6a636ea0d11412a99abddd43269dc5c62f6cdacc2316c917ce5caa2eac81765b776730b3293f215ec2b0a2ae5c68a53e54268a3fb98814054aad2715aef04c4065d494a88551219bd1d233c3da64488d744853010e102983b91f5975583cbe9be875924538e349fb71b6d585e34e1b84865cf2b18c3b12271777e8c02cf2304855e6ca00a3cdbec1379283424f0073045d92828839fdc60f7118261cdb3fb435a64ab063278500b5fb9ba14b3dbf8254e35a04264c0107450dcc0c79dd9014d0ebd8215792c032114f0042d457c042e6f100000000 >>> (31*(i-738)))%2147483648
def b0_31:Bin:=⟨6220,6250,5928088,5368000,738,5844791,nv2n⟩
def nv2o(i:ℕ):ℕ:=500000000*i
def b0_32:Bin:=⟨6250,6280,5937195,5374000,0,1,nv2o⟩
def nv2p(i:ℕ):ℕ:=500000000*min i 732+(0x66703f33ccb9f7e79916951f315b993e60efad8cbe12de3974215532d779b7e58c0449cacfa7bb9509e48b28e03aa64f48edbc9983bc5928b034b23c414e644d6d04c84311998fd3777f1e3b9b76399500cc6d4f3838cebd8771856521e2d9fafcc551197389da0e87121f1cce210b048c3b9da3d86a275630b9e203e13e6411c211006d83486c4b04d9b90e063d6c2c057f86d7fcea696fdd708fdf81a49ebe8fec0f7c375caaf69a4e3de984f8bbcb9d42578846baeef271cb5da84584bad6843574b76acae78084cdcb1e512b8e6b2ab70d1ba46dfa92f5dbb5807fb6eafec56cd48e7ed7a371ddab36032b4e3f4f568c0f80acf715d959abc46eb2d212236497e9cec714cb2d89ee6b4b0b5c64d605a3dfabe8f63d578cfad3ae8f767f5c08b9bab5e2a86d6762fc5ac5f7e7757a41046ad0ff73555ab054aa2631e7532ce562a41890a543aa3b5a7e3dd8f4ea3cf529afd9b0d3162df3a598c8154a09589a91c0261d1ed705aa34532c9455e015e88612d350c089c3a0e95a3b40a2408a7ee199f4f8f96db9e8576c33bd684de7542460ce5ab2629c19bcf936fb35be6b83fcd4d21f55999a65e113210b40661a77cecbe57733972b88332d175a9257ad793caa54df594a966bf280f7ed64d969a2c9618e5e9220229922f9716a43637e9c81a4c008f8fe2551dd57cb63913dd1c6cf46d88cf7822f189faaae2e9e1ef457f4cf88a550c831355c002240053e442a55f987a8a57b0df8042e193b09342d0735184f26f9b0886bb6e0e4ec5dc171b5ac82328bdb030226f6033c0ac400e2cfc7f6919c8fd6a8535f8035383ea5e8887c96379ef7b43975ec75851bd3002c079a209a8f1c6dbf5e090cad3bb22c0976a3de4eebc58b49d4843933a2f5c3f739bc474e5b064c9c8500a0b8a79a827089ca1edf878409bbf473a371aed7f6d6dfc74d94b02f9af71a91b5895b806a4867d8d2faf9f9a2c7da633f2ea6c671917eacc977ff195f734a32579fd463e0179ec620aa6988ffe2430b780ed609d7136bf968d997be20b0af12929d5d512e58b8f93c816e9dd452d68d97c59fb580cb248c8e16133611abba59d7569bf6c8ab85436553a2d22aa0717b75333127ca4aebba145ec461a84f16dd4fc0b2889dc54019380fd97a6925acc4c44ddd696c8de612a0da6fa4d0e6cc48bf9ad68fb9a31d1be5c76230abde54530ef7a889799fd0d9851b213fe2eb4198e1528162cde4ff255b31f7058793df775767a1b48d8f08cf791d9c20f83a4cb0a272c11410e1cf38d1bc33e9c369897206b5437fcd2ec2f799e5b36932db2ce663d4bc50c3e3ea9980381362f1475885c42a80cb4b677c961ca9ab2b447440549e0174a563e3414312e46276b2bf64ce6ce3495ec3801241105923889f38451d1338864f7f9904c510f1f9cd04a3d40d4e4768dc278e52f16a1ba7c11a355216f066a707c0c54f24517a9734c2d50dc74569b5568a52545713a1e83c253d280c466ab04884b18310f9120fa1d16fbb436151c1863f3e410b771e4e14de58d8259a9b7842ec6d20753e0c20c93406814fb2ff8219b20f032768960435b2c80436da200000000 >>> (31*(i-732)))%2147483648
def b0_33:Bin:=⟨6280,6300,5937195,5374000,732,5829233,nv2p⟩
def nv2q(i:ℕ):ℕ:=500000000*i
def b0_34:Bin:=⟨6300,6320,5946880,5380000,0,1,nv2q⟩
def nv2r(i:ℕ):ℕ:=500000000*i
def b0_35:Bin:=⟨6320,6340,5946880,5380000,0,1,nv2r⟩
def nv2s(i:ℕ):ℕ:=500000000*min i 724+(0x6a2a2f06d42df0e5a7fec6df4f2c8ea69c92d98d355bea1a62b92af4b4b57a69469516d244fde9a3f4fdd346b74e168af8e39d10e75f3a177f17f419eeaae808e797cfba47bf9ec2684b3c1a8ae6755504ace4d39c19bdcf2a33639a61e69689f4ccca815398cd741f300717765cdd603cb347367959844e7298afd1e4fc27d4c98cd9159240c18322cbae864223f36c7d51da38ec99b231bce4956340b7efc60e69f58b35086b14970866258137dc439b6118784e4eb0d297c96168bf80c257d4d183bac68b0588b3de0731a35c0697c0f7fd80c7afdb754fdf7775a6be6f4a8b7bddea1ef5b7b385e7619fcbc69cc4177cd6f2aed8bdf15d6f474aba597dbb73a78dcae535aed5c6336e0b83ece976f6d1f76dcb6ca9db521c66b61a23956b1ee8bed410b215a3c26acb3ebd82366bd9c4acb44c26d921805db1b43fb36249dd56c2543b15802508daf73a6c75dc441b2b940416d6debb2bad2a53cb592d536eb009e4455b6e166aad887db5485924aa6b21e4548ae200a87e7f554fcd74ce9d39d83d35ad98fa61c72674b05696693a1eb35226e2bca3b2957b462dd72289eb21e50ef1675a141199d41471e8680163a3cfb38c179ec82ccd3c519a2a7623e6ace7459999c47fa4f374d9f426c14cf0cd3193a899c0aae3323b7e2261e991bcbeb4dc7973265012d1b82aa57a2c45caa183d1949cbd0927eba3ba4d391ac49530e0a91fd529922a7d59242a794c47ffa12e8f5402d31d504e3a37eebefc6a74e9e8ca0f01917e551a62d0f1fb454a26f289e43b35126720b6220937443e83a08871e03910cd5f99216dd80b42819717844e6745073217be0b8c71b41135b368169b18701581bf5ffb73013f9775f07e6f6dcafb5ea3f9f3ba62c3e16a10f7b6b4e7ef5517c0de79643b3c90e3b3785d61a8ef30bfcddb4b094bb06448f7545b47ce8fc8939ced8e6bb976c9f072245362e2b4f0c1c2400c237e279c36ef94a06dc5a0d65b580a6d3649599b6bc4a362d5ebf4bda89ae1534ab6eb5688669c6cf6abb1d9b8ee3a3308bdfc653ea6e2c8d673958e5cd3431614c0d61ed63cac22f2ffd8104d362fb51d3c5e92a900bb750119738704f2e0435975b2e7e80b4a7f69d65e386d2c4e98e857c0ebbcadc81f29581a75caa944ab85449f7aaa6d5886d4a2becba8d54e5550c9a8c29fd03f1d3c18049a711a6d04d40051098b84f1d2dded4c2549570449ad122c918dc3611f8072a237c61944610d5428a50a61110fcf23a1aac8f2426b531c83010089025465c1fd48f583ebc90147b9edb54f386de09df9b6d53b049032742a3e4ce4946a59c1a41473743571c6ca33098d57d18b1a3630623378e8246509b8a8c640f58984d85ac2fa5463e5d5ddc44b6e00c2966042802bc8740e559fa07ca75a666146e681227e273ea4dcf09e497b00d09277f77123f347d845ec1c5487e1078107cf17f1ffaf18a3df6db1477ed5c10e7d56fd1bf9727235ef48e067d50fe0c79288717eecbb62dd567e057982708a70669713dafe3625a939b84736a48086311830fbe0a901d6abf7836b08a3065129810b97f11c1519f9b42605d8f043aaea10768b1ec0cb6e8701536909821fa0da03304ce004418b500442b0200000000 >>> (31*(i-724)))%2147483648
def b0_36:Bin:=⟨6340,6360,5946880,5380000,724,5807926,nv2s⟩
def nv2t(i:ℕ):ℕ:=500000000*i
def b0_37:Bin:=⟨6360,6380,5956931,5386000,0,1,nv2t⟩
def nv2u(i:ℕ):ℕ:=500000000*min i 719+(0x363d6e73ec67aeafd8a0e4f3b0d97a7f60d03d0ebfbc79cd7b7b83daee9c96f5cbd6956b73a861d69cf5b1aca0dec7580779fead8af9ad55f0a33aa15ea8352d4cf2ea2eeb9ed404ef59a75514df4d3ad646978be60d292eb0fa466156b474794d68b7c1b3d10bed8fa14e56d7410510fe7ed1f71cf7221c79e11e60f3a7ae196719bbaccdc735179ab3ed1f33af01de63e4ba6cc0c7f5b9736f9772ca64d6e55b6380ca431b49939d27572564cdfe4717efcc86bf6338fe83e4f1dedeed63810751c687da9f8c19c4871644a04628a573ac49777c988330cab0e6b713618dbdecc29b670b84353fd70664a1be08b8140c0942ffb80216556fe32315df83df59be824b6b7bf86842f5d5e9ade770feabc6625e177bb1c12ed5166fdd654535ba40216b736a4032e4a61f15c4eacdbb81097316f0682dedbd56695b33707fb5d7d8a76a90837ad2e0756da13b64cb39630896608d466c9c86a7d8efa167b14be3bd616ffcc2c08e4ebd7c7524aaef931fd5cc6799eb73317ad69ae717ac9e5675580cbf2aadb7a98556a7bd4aa3b8837534339aaa41cd91d4362aa8a7d0fab14e6a4e469a636d7d2fe0c0ea55ede0f49825bca908c21351c236f9a2e55f7f448bbb328697a38d082c0fea064a9893f86c0467c869994f3fbe739ddce43f3a73ba0672599f0cdf942889b4e357b3552f31a68113ac4caf419798b8179b3022190e5da58a0cb608d0f961833e52add60c653124084a0ce9d4936e7b812585105a4857e8c48b4690790bb104920196aba3d7707247571b048dfe12991a9aafe632701a3c5f50f718b37a16715091d1e27439b3c48e554c8867da5d0f64ed1a1bf1fe5c320114b858327c3098b1eae101d663c1a44352828916d5039214b2042185a40238e1e7f853b0afd857c11f7fe95b3e9df8b57c77a236f7657009ebb4cc1bd1389b679605966f1320a4ddf445b6bb844758763f6cd6eaeb62f5d2ad731b9f037757314e80ee49190b9c5f03ffb8575f8f6fe0d5e4de24a8f1b90cec036b9c4d16ca34086d7a4bfa1ac039e9b5176c16695c3184d111e7a59ed47ceb37059ee660bb1daca6c32a9917fa9b31c492a062b1c9f0c3b3b139840545830141a2e5f4e81aabce872d576656edae5ef4555be1e064b60a85f568a0422aca52497586becfeaf19f8295ab5da1aae6ae3754ecade4a816d5fd4ca64f52923943e5164290ca1012b353e71b8ea75bd9804dd2640299d902a530182c1a58f80984a3763e2929e665d2199bca23be8bf046932d668b515f9912f67c921e8fdbe42e5c4e483f1f6d9042e7c8a00ed80b3f2f2e567c8033e0f541cbc1e301cb33b6f6d5c74fc1dc4e6307801c4ccd6237a6853a6d65badcd6fa8da9a64eb9c33d478e465bd10ecc7a017e187878ba2ff94af25e0224f8b821207168775ec2c14fdb85634fb84a87db001491e43c282793304e55985c98b5cde9297c48c24310d104663fecc88c98079099179e20316cc63e60318478b8ccc8e95de0c1c28b378364a32ac6883b6d8c8e184c1816e2002e2203e0582a41a0a81c6b613fbf8fc25e7a63447ac6f10870e97e0fd7f8c41d9b1a34370a3ff865b80b80baae16e153c5ff42643b4404418c580774b2d80ccb77081558cad02230c3303356c9604485e84044981980000000 >>> (31*(i-719)))%2147483648
def b0_38:Bin:=⟨6380,6400,5956931,5386000,719,5794279,nv2u⟩
def nv2v(i:ℕ):ℕ:=500000000*i
def b0_39:Bin:=⟨6400,6420,5967102,5393000,0,1,nv2v⟩
def nv2x(i:ℕ):ℕ:=500000000*i
def b0_40:Bin:=⟨6420,6440,5967102,5393000,0,1,nv2x⟩
def nv2y(i:ℕ):ℕ:=500000000*min i 710+(0x1c320ec4f85a8ca1f09decaae107d55dc19e9d63824be3ff029a780e010aad7bf96a3f37e0def96f9cab14deed06e9bd3d5d637939a676efe2822dda87861baa5ea9b73ef61a6e5198b4dc490e91b7daf9d36e4221a6d991e0cdad2a22bb4e38833683eaad6cd62f1dd947e663b1c494db61ee44a6c09e082d7aae015ae81e8335b580a0eb350841d5fd2305ab1e7d7b5481a08ea5851bfd43ff4e9a79cc0974d6fa59e97449ead274630da3feb4c74625f426889670ad09b507fa0460e4b3ea7d3367980e10ceb57fb99c74442736f8166e6a09655ccc39987988a9cc72f19358e5a34c4ccac6320b948a375b270d5d9e4a07388c8bdcc7b907412cb1ed67e163984842c6aade058c4913371676534628b0093c48dd017880a06230dee6df6178cd5bc267021983b7a5df05403a0e061db0ac036cae17f529c2efc6d039df46523abdfd79e37adb8496f375fb0de26582cbbbb58197652ee0eea5c3895d020f36b970a8d771b95caae120bf4dbd9971eb71daa776d0f4ac6d7c47f75aad0d5fb4c296df68552a22ce48588597c8d6eb25fa40b638b64dec4ad1b2d84830efaff504655eb25e2abaf38a957100fe3ad82e72b59ca72feb11c5db55d440cfab0978b954d3fabea72840c5494d8e7a888e2d34fcf47b29d17d5e5351ec23a6014cd94abca77e92ebb62520b8d62a372dbff459c638288a4724d0c1b714a0dd20fd406c6b3e7e3ab274f7343419e3dc3dd3b28ca6273a9ac24e1feaf49b94a65735d1b9ae68f1e7a4cc7bf0698e1e9c130677b065e13e73cb6acf8f9625aded2aea4d6253102784a092bf99360115d255a6d1e47e71ff48a2e30a909131491fb8140e3c9942ec73802e98db929b919f7d0a630f82bcc5bfc8ea8ac07d3114019a7e250208e443fce2a87be1bc70df8018e18e52e242bafe2084b2132107db20ba0ca1d0941315f55819c701f01ab115e0038222bfa2f7ef7e7d3ed8fb67eb49f3a851c3e0fcdb37b548aaef511c4ede6f28b93c77e61178225e58eea8b35dda16f923adb462774e6c3e6e82cca69cd15c17b939f2c371a1c4cee19e1cb9bfef0943793f0666e5369f2dafcbbc1b2a2f2e35e9434d6afbbba4d448b7e5a5319e9b439ef6d679ac1aecd822079979b2a8b285f87d6430835ec6a903d589dfb2eb0cd61f360bd0786bfbd6f697bff5222f102f0d5d405480b8bf6fa96dfa20aad4e62cc59ba7036b1af10315fd0354ab87fffd562b6024aa8c5bc95181a5329bd093852932962a3575c6d430e83f27ed80e24ef1d0a29c101b4d3476e37a619692e4b475a3094b6a0d125bad452440c4214793ca008d4af4b916da6592263939343d723ae85cd1e0d07d5a4f2081d92f40116a767e3d231cf8ac9ec9e9b96773c42a14a769b09a0e95f5e31cb0ccc3386acac66ee6d6acd9edecf9ac17d443489e93a67208eb4ca5853c98cda904309ffea25f483590ba9e99f96d550e62cad0cb6575dce84aac0c5d14d875aa28b114e44f615c509abedc912d717ee24ac18544752e11c8a98e2390d1382b209e17e83f325e8c7a4ed9d0ec6d6b81c87143e36ffd5bc69e0c548cb7f3cd18670db62ebb474c594ea5a8aa48f81143e046e2664b35848987ae888ca9cc100bf8441dfc197837be440067042850bd0e8da158178dc26bfff0044f5968078cd5980cf4d02c159da918229ee11033fbda804561da404573e700000000 >>> (31*(i-710)))%2147483648
def b0_41:Bin:=⟨6440,6460,5967102,5393000,710,5769073,nv2y⟩
def nv2z(i:ℕ):ℕ:=500000000*i
def b0_42:Bin:=⟨6460,6480,5977931,5400000,0,1,nv2z⟩
def nv2A(i:ℕ):ℕ:=500000000*min i 704+(0x73abd541e7317743ce06655b9b3d191f34b6cc5e65a9fc9cc3626f797623a472c9ab2fe54ba245ca033f7392d5d337233a0fde417234fc78a62ab8dc606ef18e13e8e2c534edc4d9717b884b05f70dbae16e15a94c1c1f8ec7382742b0f01e2de9dfda7237beeeac4f7c4c3d5ef56d280de471df3bbbf012f75db4bfee868d73dca25dbfb86d41676f27a2bedae1d30daed9a41b4fc192b683655c6cce1c5ed929fa3bb16dbb03610b9816be70b8bd75873e9adc3ff1f59aaf406af9578cd579d89daa00786f521771eea055df3d38edce5a624839b4a53b38e90b702dd1981e57a23151cf4262083e80bd5e2cf9627ed9e27f0c33a447bbe706ceabcd89754b9a0950ef31fce1e65fc9372cb72754595d64a33298cdf6e4ed577cc9518bd9918f9fb320f5f13e3d94944c72713d18d3602cb183971f62c09326c4f3600388ca15870f589eb61a35bedc2b6bc63844c6ca706549ad6081c747c0716edf7fbd913efd2e731df5bf624be23b8137b1e0216f3e72065e32070ebbcdd3f3766e34eaea7f89ddd041666b96ffa4371ae974ae0f886edbd23ea4b70a5f0f6cdf8f96d752e0e5a9c9888b49d330768017d9acd8f54559633b44b228a3d56314bb42c3ae924d8263ca6afacdc6f5e199d2eb9b141856e5b134ad2a054559107312af97ff2d5a1ac4daaa0448953f98846a5635fcd45a4041a80fbe5d4ed519369b12f25530f276ca57743f5499f38ea909d638d1bf3ce4a2d4ffad4455d6268600f20506a7a3ca029137d3ef934167b3e228cf10efe09d739fdf398992f27055741cdb2ad819ab4c3e13407302e65476064c4fc22c97ec9d472e7246aa5a145bccae83c47951b489528cb0ee24ebcd63497c29aa923b1daf22fa9a2e42fb871c7ffedfb8f403be11d00037636fcb6ec67ee00a8c3bb90116f231622ad77d644f90694892da25510d13e1a1e8c0e0436e67f08616045b0a9d423a121a99541df0a1782f4ead9045654f605834d0404af2aa7fca60e0fdfc8c19f8c65403eb226f27c9670def78ffc29ebe3d6bbd14abe87959249cf110b871dedbfb23b7286377612854cea7ed309d1aee4e39cbba4372c29b92e3da5cf1c45cb56b8204c2a6f696f86dd236619b6e58c1b6703fc76c0708c0d659fd75a94986534bb98b5689b6e58cf7e30ed9b88bf7b3025a546526a6ecc8900d898da3511b14487c661a8b8aac18f9f6d7f995322f8223fa5e21a950ba7cf1e1716adba2dbb31a75a917e34b3580f5d6317ff3abefb35356f83c48ac21018d54a0d0caa1fab4e5355e814a4d7d159460561ca84b1bbb4faa85c89d7c86ed3745c23a672068f4bf61936960f29c5286200ba4946d934838a5d88e8fc0a1195a2a722b2526244722ed486fe51b10a2e4b6a0cbb67140a2b6fc7f5ae264fade6e39ee09b0c3cca40d877a577aceb6a9c69cf1015738e8ce986fde15bcdbd2de21afcea4f34fe62246804c044cc173a7990456ce310afd2260197a68bc37b76170747892d0ea0e8581c46b4ac3459b9505bd1429094e8a500d27309c0d25512ffb7e024fb06de47ec1d608bc21ce10f5383c20e3ca6e3fb92a3c7b534220ee63e561cc3998a37744e446ac095d0cd2ca3f189a74402f1d89745a0a17a0abadbe614685a6226b4db50492fc67089e731e102d4b841e3a42e43831a00867d8f990be946fe15adbec4270fa16845830f0079c4bf20d0f4d1415c9c69022e569d03465948045eeb8c04600ac00000000 >>> (31*(i-704)))%2147483648
def b0_43:Bin:=⟨6480,6500,5977931,5400000,704,5751808,nv2A⟩
def nv2B(i:ℕ):ℕ:=500000000*i
def b0_44:Bin:=⟨6500,6520,5989223,5407000,0,1,nv2B⟩
def nv2C(i:ℕ):ℕ:=500000000*i
def b0_45:Bin:=⟨6520,6545,5989223,5407000,0,1,nv2C⟩
def nv2D(i:ℕ):ℕ:=500000000*min i 694+(0x1e2012cc3c369fddf8562f44f0789aefe080b62fc01146b77e27c5fef82a9e7de7b547bbbd8c3bf75635a4ee607f39dc251a3bb70ac39f6b88186ed1d9929d9910cf3b1c7711760cd515ebbffe59d6c9cb8fac21b16f5554e85ea4b81fbd3d64933a62636af49362afe8c2d363d0bb7ddb9fde3b0f3c824a4e727f489cd7d2c7b9950cf3f2f46933e57c76ebca1e4c0b928390af218dacee3c19e6bc6a144f78b7b162f1360596e1f876d5c308179f843b352f04c5f2de021e1f3bf5475d77cc73016f5c4bf4de3ea129bb87d4837521d666e6622c3dc4f5c4db7a378376d4d9c4ed6a2fa1da54a6adb3a87e8b654cabbec68b5c0d84f02c7af97e4ff5d20f176b61f103d63ee51dab728e6354cc272ea561735d424b687a739471b4c4fdb8694558f0d200d5e1a2ecc85f43ad784682fe263cfd399879e8dbb0b3ae647ae715dbeecd9d507b9a1cb9bb31fb78665f76a9dcb5e434d959a52a728ee212e4d4b097c916b4f59107091b1fbf43963adcd71c6c6e36d8c6356c7166fce7e282de7dc46f084d87afacc70d00a036153ff09c20f593d82ec749f037288260214893bfa808657e1a10f2f9c64865eead2fabd3944bd7938de3aeffc96fddb0b4a5bac33a657449335ee6161f25c7302a8b84612e16f4b622adc138205b31d0ddb5c1f5576a3fb7cad1f557d59ed3209b33706cb65267d4ac7bc30a58a537eeb0a56a435fffab3abd66929d7596bf5ae0b6ff35ac6da8eb2eb41b5608ccf4ab67ca3f557ac3e2a84985fd4b364b4a8ba9a2b501ba8869d81e0ad359432ea603ff514aa9c6fa9294cd651fa77aba34417eb45255b0e8782c27509710cea07b00f33f8e9e1e7c4c3174f2f1ca39da8d63739e5c72e70f18744dc2a8a49acdb267341f8be265450204c49112697d26b892e2438da5944d4b4ac7dafe94cd9f112815e1364d1eab2c941e6ea91bf59e721f49e6640d2b7947b73b168ea7a8371bc088623461291c627dd528b8695731579b5be27ca2c3c493d317885c2c650f203bb21b0deacc2fb218c8528773108b42e3e0e2c8c2415dcd8981eb7f5f0235a0260126353bfbbdb9a7ea54de8fba4a311f3fb08dbe1550087b55eb38f5014795e6ab279bc6a2ed477fd5f30ee4b9d35d936b003aba7bc1749bb138e783b27dcb9dbec39063a537130e83ae0a9950dbde06e8b74d6dd36dbd0aaad9bd518daffed84359019506a401e8cd2bef3d5a1f9133b3ce3fa766ba297ecbae86e593cf3503207e37d632b30b2c48c14f9858151ab03d07465f9338f6bd57a771770f7b92e6dad455bf246b8b61147016879c3cac99d78d58485e0aaeb8fb9d59c039daac18808549582a8a74ecc954ae2ec128e4c07150d9b7f29fd2c07d3be1e74a703825c4d1500fc9844dd512cbd371a51dcf304947608090a528611d74e5e2333a8304570d8f288f3a66d0e08fcca1450e7841916c7681305b94fe7983d1f5202fe3da91ce6795b4b70eec681e1d5a869639b7ebd871747904deeffcb9b5e99ef35bdda98697be6c0cef5f8e995e3d9431baea2e6171969cbed87a2975971f22daf1b6059558a00ae9783095503755299a6eb85127c1dc9e3315293428de7257ce47a48e83e9c8dab312913075b621567cb24097003c7cffd6b0f19eeae1d27372a3834062c6c310470cfef89e18ef13702fbf4f705b3eb840adf933a14ae10e02738daa04a28ef008bbbe1610642e921ea0a5d438efa4c069378af0c116b7015f6aec02792d4a0466c26107b5c6280d3af2a4161278f02359a6e03513d2e046d6e54046e8b200000000 >>> (31*(i-694)))%2147483648
def b0_46:Bin:=⟨6545,6570,5989223,5407000,694,5722205,nv2D⟩
def nv2E(i:ℕ):ℕ:=500000000*min i 688+(0x7b857780f6e4e41ded6da49fda0c800fb25799bf60efe51eb9f765bd6360d1faa44dccf5013b3de96f1ed7d1aef81fa0ef3aff3ce275be6f92cd3cca5285f96a2acff27dca41e44b6f2bc730af0f8b899dff114db69e16e5b6bc160d30f7fbfcfdef96861fde67c2bbbb404d7f73591abee051809db3befabb4d7231f6664849ec6254a3d7ee3437ae2b977f58ede4deaafa2bfd4813917a742b83f4afed96e8ee27a1d0f72dffa020b2d73c9f609e71ed843cd51e8af98c90d0f2dd63efe54284ebc992fa1b913ecb5f1ea9461e359e139c5bbbd1f89848c0f0f1d863e16589fbc1cd615b819c9b76ff3773fdf660975bdc8f32f798902beeefb03cdd5bdaa9b9af61cf714b933ede6bbf9db476bdbb581840f68e5efaecd8cd7ad9292089b1401c0b605992eebc612fcd7015305acebda3b57a7d5e6aaeb6a5d4d055bda8855fe74ed1f42e992df0fd2967441a40d40ff45d90f8e872afb7d053f4219f8405eb3cbe337674e4965ce0915ab9aea2ccb33825776625ca79cbb6148196402ac32a26619e4f94f31c95b282391866cdf20ab283e3c8f1e2c6f884538cbd58eb17117396294cb2cc48e598587e54e3b0d59ff3615cf221c21cd52982fea64b03857b6e0217c76bfa421fb7e09b546f9948dfdee27e94bd2468377906ca7eef87d34dda00bc1ba9dcddf73f630e6e55fdf2dc5a3637b81076e56ed82f6adb1d3d85b110b5ab57c421569aba412d0bb1c6d9c390e9b2dee2b7646c1496c632644d87147c8b037ee435f196b52bb8398fd71a4041ad8784ef59b3e7f6b0af38855be89eaaacdc58f543bc786a5b5bb8d45e33b0a80acdad4eb1446e9a9795b52f94bdea53eb993491496b28f5535ed18fe030a269a4714365f42a83ef06c5021fdd49f85f8813d8eba6a7820a7ecea42f839c87fc91378e05966c15c7a4d21a50f99808b9d317a6d2a5fe52cdcb9a64d9966fb2372b5409e6538f084ca0e74e193557c33251af316471387dc87ddad09031f4b31ecf3eaa3a72d6c46e89bf78d0526331871014e2dad1dbc54ebd5989cf1a9512004e7620c2831c3b043ae868fdb1f0b7d385e13b32ac420d33618347708704e7d03a067f3694065909d7ff5e300fe402625f926c63beb95f487c9b3a36f7864939eba9f773d08a30979377d5af0ba4799de08e60bb535f4b75cab320e9dc2e75d043abf3999973e7254e1d2e2ec0a29c25a616b7db4ddd6ed60f48dbe9e635b44d1d1361885ee6b4e40f4d4d5cd45a61bf3e3451420467bd7be4cdafc93d97c6f92b285847c6423c4b8c677e339894e3ed30b54f8860811fc0bf2e23a57ab1d55aee0a52d5cd590ecb7d292396bf1cbdad07874359211bdab06535fd5d0e3002b29f7755563c3c8a8e6154d4e070e42947f747519d8baca15535e93edc71c276188154dce762a99b29cf52f8e648a576ab1549f6859a91fe4ef5201cef4a38761544615bc048a384fd91088199a193abbd422c1b2c8260a30500cfea09f9b8b183e39a4927a774b54f0f465f9d9f00093a3e596a727c4b10e0f591c1b9e0b13363a3aac6a6fa404d0d370b9998ac98322d490a6251577cc08e053178ee4da2e1784f85a216634b0255061580b3fa29f8eeac51dfd0809f9952c136e19fd25d1861e498c96348eea0bb115716c921a14b0a4127b6a87e1779a8f3baa251d683cf438b130c46d219a40d1bd3be19265b22302902f85c086a20af7932114dba4a4278f2b504acbe5288cee7c3108818541ee3a760396c06486a1d0fb0c2bb4d41626744c27e8c7904704e0507c6788e0d578ed41642225823a5e04035861bc0476f34c04780f000000000 >>> (31*(i-688)))%2147483648
def b0_47:Bin:=⟨6570,6600,6001005,5411000,688,5703943,nv2E⟩
def nv2F(i:ℕ):ℕ:=500000000*i
def b0_48:Bin:=⟨6600,6630,6013322,5411000,0,1,nv2F⟩
def nv2G(i:ℕ):ℕ:=500000000*min i 679+(0x3ffb15f5ffe33262ff9870f3fec9c1ebfcb3679ff7886d3feb1f5b5fcdfd68ff8accc87ef20219fd9a8b95fa9dde17f4053b2fe58e354fc606efdf81aba93eee292d7db12b39fb0a8211f5626b5be959f8b7cfd33b6f99cfc55f27c8dfbe3794327c3e9138f81ac41fef6e7aebdd4a5687b7669aff685fd0fec3c316bd6d4b007aa59e2cf4e04edde8e8d0dfd01e36d79cce18df32b0cdfe576de1fc92bb6278ecc603f1674e19e1e86e57c2012a27805c5aeef95fcb7de3f430bbaa1f27f7184861edb7e095da7cdd4bb310f5af624a7a6ebcda69fd6a28b3fab50b9ef52b31a8e9d7e62fd2b1722ba36377c742c2b53e7d7250dceaa95d79b4b27f7327d1fae5cbda77ca8ede4393098e0f21e5c92e3b67183c65f1c278aa040ff10ffcb6e1974af7c21c0c638210b196ffcdf6cdf6ebecbbdc65ae3795c2ff6ee52dcbdd3d1d63b95ea4fb7083effedc90d7ddb02b07db4e57b1f67890cc6ca8a131d8bfbc1bb05b629f5e6c8bbeb8408f3d6747f1dabc0d6eb552f5f36a5b6280d42133e7a7164aa74bd2685e92ec97ed1c610cfa25c28ab4256793e7fe57becf63489d9d92d4cf38bc56466ca2567ccf90ad398baac932f04b77e592491eca87840993d407d3253049f6456d831c80ede398edf39371b3fb086317e6b0c58f40ef89dc8ebb113384ee1d5878cc308d18184cc51ff070c586e08fccaec07bb3497faec8c6fccab4adf46c711bde7d5977a8305b6f26a59dddf98878bb4af2cd7544791ae7e3bacdca784deb8a48e296ff2f8eadd375475b50cc4cb5f4c7636a8ec3e2d265a2ed9f56e1ab33bbcd36518160ec76f1d0d89578fbb0798b915f8f28febc5434bd730fb05adae4f7f59f433eab115574d5c801c1aada236954476bdaa5b2edc545a9a2ca7fd21094e7dc03e9a00225d2e04d53a5009685487ff8c68dfb31cd15e8374a1faabf5426f778e81d0da3cfd80e3e9eeb6dbf3c4c550275814bc4e4cf39e9bd2e7913616a82a690cb3d4cbd392d98b1246f2fce86b65c733d1cb28e42c95862eb92974051a4fb50fec98ff993925210352307369242d2521c7f27e088f14d2091c882d2635cb273465075ed8bce7cdb15f6f9da289fb0bc4a9e561887f18c30f53aca21b500e1c2fed0408526ad5f089e54720ddc5cac14f3a2981c541c901d6ff4e0044b813f9b267f7e5adcaafafdba45f28939fbde2986b7ae78440f41291a5e4a9fa8bc2592e3776b3e54ed1590c5d6a71013a6418a773e61052e606c24dc8808f7389e2c437057ff36dee63001ba368bd36d3d0126cc10fa2d7b3e2f9abc917135050645692145dcd06fe3959d38418b331d0da6578a5cec91a39798e841a3315a31a661c7330ac1b2eba57facaebaf7e2a565e0cf0d8ba3a007970b20b8ad9dbc6b5a49e224b2af7da961943bc2bb8e941567e0994ab1368595253495a9cfb20c52a9697ca365c51142ef3d127e217dc4ecc03ea9ba697c133681e8a5f01b9a4ae5da9e93d5e3cd23bdf4423f9be1146f6ef1e8bf3ac1913f0c3ba1feffe542ff42a283fff2f504009159fffe19c3efed6227bfaba34f3ed6081dfc639a3af5aa5c73e4032ce3b73391bf4862436e3bfc26bbbcea8d35e0bf19e8495e32c9169463821d04c2e1ea197d7ad502ea5aece5b36ee20b242cd915c2b1e42a79883a52da416ca180b4f13a956e52644a25a4a6c15d8909b9de918b9c012206fc8241ec69e87f938550f6980cf1dc095ce395b3bbc6e686728d4304c619716d2030b888fc5d1a3e88b1827431519812228044ee04ba905b08e8e78710b8d04e1f3e8a483a14b6286b544bc0c4f58e616673794285d487847d3ded07dd18f40d7e52c81682b480240d21003620e5a0483d7880484f1500000000 >>> (31*(i-679)))%2147483648
def b0_49:Bin:=⟨6630,6660,6013322,5411000,679,5675843,nv2G⟩
def nv2I(i:ℕ):ℕ:=500000000*min i 673+(0x82eab7d282d7c62682c0d62182a71974828b2261826d49ab824dcbf3822cd5bd820a895a81e7023481c256cb819c99f88175dbcd814e2a2d8125913f80fc1bbc80d1d33580a6c03f807aea9c804e5958802112e37ff31d277fc47d967f95393a7f6554c17f34d4867f03bc9b7ed210d07e9fd4b97e6d0bb47e39b8ee7e05df687dd181f87d9ca3507d6745ff7d316c757cfb19037cc44ddf7c8d0d267c5558dd7c1d32f47be49d467bab999a7b7229a57b384f0d7afe0b667ac360367a884ef57a4cd90d7a10ffdd79d4c4b6799828df795b2d95791dd40978e01d6478a20ac578639d427824d5eb77e5b5c577a63dcf77666f0277264a4d76e5d09b76a502d07663e1ca76226e6175e0a968759e93ac755c2df47519790574d6759c74932473744f8641740b9bb673c765807382e448733e18b472f9036672b3a4fc726dfe1172280f3d71e1d915719b5c2a7154990a710d904270c6425a707eafd87036d9406feebf146fa661d16f5dc1f46f14dff76ecbbc516e8257786e38b1e06deecbf96da4a6336d5a40fb6d0f9cbd6cc4b9e26c7998d36c2e39f56be29dac6b96c45c6b4aae656afe5c276ab1ce006a65044d6a17ff6869cabfac697d4570692f910c68e1a2d568937b1f68451a3e67f6808367a7ae3f6758a3c16709615866b9e751666a35f8661a4d9865ca2e7b6579d8eb65294d2f64d88b8e6487944e643667b463e5060463936f826341a47062efa510629d71a2624b0a6661f86a9a61a57df2615244b160febf1a60aaed6e6056cfee600266db5fadb2745f58b2f85f0368a55eadd3b95e57f4705e01cb075dab57b95d549ac25cfd945b5ca644be5c4eac255bf6cac75b9ea0dd5b462e9e5aed74405a9471fa5a3b280259e1968c5987bdcd592d9dfa58d33746587889e3581d960557c25bdd5766db9d570b157756af099b5652b83955f355545593a7b95533af8254d36cc95472dfa65412083253b0e686534f7ab952edc4e3528bc51b52297b7851c6e81151640afd5100e450509d74205039ba834fd5b78e4f716b554f0cd5ed4ea7f76a4e42cfdf4ddd5f604d77a6004d11a3d24cab58e94c44c5564bdde92c4b76c47c4b0f57584aa7a1d14a3fa3f849d75dde496ecf934905f927489cdaab4833742d47c9c5be475fcf6c46f59147468b0b5c46203dba45b528704549cb8b44de271a44723b2a440607c843998d01432ccae242bfc178425270cf41e4d8f34176f9f14108d3d4409a66a7402bb2773fbcb74e3f4d75373eddec3d3e6e1c6a3dfe05ca3d8da8663d1d04483cac197a3c3ae8063bc96ff53b57b1503ae5ac213a7360703a00ce46398df5ac391ad6a938a771473833c58d37bfd383374b9b3136d71c9e366257d235ed4cd43577fbaa3502645c348c86f03416636d339ff9da33294a3c32b25499323b18f831c3975e314bcfd130d3c256305b6ef32fe2d5ad2f69f6882ef0d18a2e7766b72dfdb6142d83bfa52d09836f2c8f01762c1439bd2b992c492b1dd91d2aa2403d2a2661ac29aa3d6e292dd38628b123f728342ec327b6f3ee2739737a26bbad6a263da1c025bf507f2540b9a824c1dd3d2442bb4123c353b52343a69b22c3b3f422437bc221c2fe0521423abf20c131f2203fe39d1fbe4fc21f3c76611eba577b1e37f3101db549211d3259ae1caf24b71c2baa3b1ba7ea3b1b23e4b61a9f99ac1a1b091d199633071911176a188bb64618060f991780236216f9f1a016737a5215ecbd761565bb0b14de730f1456e58013cf125d1346f9a412be9b531235f76711ad0ddf1123deb8109a69ef1010af820f86af6e0efc69b10e71de470de70d2e0d5bf6620cd099e10c44f7a70bb90fb10b2ce1fb0aa06e810a13b5400986b63408f97159086be6ac07de1628074fffc906c1a38b0633016905a4195f0514eb680485778003f5bda20365bdc902d577f00244ec1201b41a2a012302330091a42700000000 >>> (32*(i-673)))%4294967296
def b0_50:Bin:=⟨6660,6700,6026227,5411000,673,5656634,nv2I⟩
def nv2J(i:ℕ):ℕ:=500000000*i
def b0_51:Bin:=⟨6700,6760,6039762,5411000,0,1,nv2J⟩
def nv2K(i:ℕ):ℕ:=500000000*min i 673+(0x81b13c62819e61ee81878f21816df3e1815221968134707d81151cdc80f452f480d234e380aedde9808a64658064db13803e51ed8016d6c17fee75a47fc539407f9b2b167f7053ae7f44babf7f18674a7eeb5fb57ebda9e17e8f4b397e6048be7e30a7187e006a9b7dcf97537d9e310a7d6c3b4f7d39b97b7d06aeb67cd31dfc7c9f0a1f7c6a75cd7c3563927bffd5d87bc9ceee7b9351077b5c5e3d7b24f8927aed21f27ab4dc357a7c29207a430a677a0981ab79cf907f79953866795a7ad6791f593778e3d4e678a7ef32786ba960782f04ab77f2024277b4a34d7776e8e97738d42b76fa661f76bb9fcb767c822c763d0e3875fd44df75bd2709757cb599753bf16c74fadb5874b9742f7477bcbd7435b5c873f3601373b0bc5b736dcb59732a8dc172e7044472a32f8e725f1048721aa71671d5f4997190f96f714bb63171062b7770c059d4707a41d97033e4146fed41106fa659546f5f2d666f17bdc96ed00afe6e8815826e3fddd06df764626daea9ae6d65ae2a6d1c72486cd2f6796c893b2b6c3f40cb6bf507c46baa907f6b5fdb636b14e8d66ac9b93b6a7e4cf56a32a46469e6bfe7699a9fdc694e449e6901ae8868b4ddf36867d337681a8eab67cd10a3677f59736731696e66e340e66694e02a6646478965f7775265a86fd1655931516509bc1e64ba1080646a2ec1641a172863c9c9fb6379478063288ffc62d7a3b3628682e762352ddb61e3a4cf6191e804613ff7ba60edd42f609b7da16048f44d5ff622fa5fa3063f5f4f9e5c5efbeb905ea7ee1b5e53a63b5dff142d5daa382f5d55127d5cffa3525ca9eaea5c53e97f5bfd9f4a5ba70c865b50316a5af90e2e5aa1a30a5a49f03559f1f5e45999b44e59412ba858e85c26588f45fd5835e96057dc468257825d9657282ece56cdba5c567300705618013c55bcbcf0556133bb550565cd54a95354544cfc7f53f0617c5390bc215330cd7752d0959652701496520f4a8e51ae3796514cdbc550eb3732508949f35027141e4fc495c94f61cf094efebff34e9b689c4e37c9194dd3e17d4d6fb1dc4d0b3a4a4ca67ada4c4173a04bdc24ae4b768e164b10afea4aaa8a3c4a441d1e49dd68a149766cd7490f29cf48a79f9b483fce4b47d7b5ef476f56974706b052469dc32f46348f3f45cb148f4561532e44f74b2a448cfc914422677243b78bdb434c69d842e10177427552c542095dce419d229f4130a14540c3d9cc4056cc403fe978ac3f7bdf1d3f0dff9d3e9fda383e316ef83dc2bde93d53c7153ce48a863c7508473c0540623b9532e03b24dfcb3ab4472c3a43690d39d245773960dc7338ef2e0a387d3a43380b0128379882c13725bf1536b2b62e363f681235cbd4c93557fc5a34e3decd346f7c2833fad4733385e7b53310b5f4329b3f363225838231af82de31393d5030c2b2dd304be38b2fd4cf612f5d76632ee5d8972e6df6012df5cea72d7d628d2d04b1b82c8bbc2d2c1281f02b9903052b1f3f702aa537362a2aea5a29b058e0293582cb28ba681f283f08df27c3650e27477cb026cb4fc7264ede5525d2285e25552de524d7eeeb245a6b7323dca37f235e971122e0462b2261b0ce21e2d6fd2163b8b920e456032064aedd1fe4c3471f6493431ee41ed11e6365f31de268a91d6126f41cdfa0d41c5dd64a1bdbc7551b5973f61ad6dc2d1a53fffa19d0df5d194d7a5518c9d0e21845e30317c1b0b7173d39fe16b87ed716337f4115ae3b3b1528b2c414a2e5da141cd47c13967ea9130fe45f1289059c1201e25e117a7aa310f2ce6a106addb00fe2a8720f5a2eaf0ed170640e486d8f0dbf262c0d359a390cabc9b40c21b4990b975ae50b0cbc950a81d9a609f6b214096b45dc08df94fa08539f6b07c7652c073ae63706ae228a06211a200593ccf505063b050478644b03ea48c3035be86902cd4338023e592b01af2a3d011fb66a008ffdad00000000 >>> (32*(i-673)))%4294967296
def b0_52:Bin:=⟨6760,6820,6039762,5411000,673,5656634,nv2K⟩
def nv2L(i:ℕ):ℕ:=500000000*i
def b0_53:Bin:=⟨6820,6880,6065387,5411000,0,1,nv2L⟩
def nv2M(i:ℕ):ℕ:=500000000*min i 664+(0x85b3ca1585a10290858a47978570c79a8555134f853782858518513884f7ab7384d5b32984b2837a848e32a88468d35884427571841b26af83f2f31883c9e54983a006b883755fe28349f874831dd76782f1031a82c38166829557ae82668aee82371fc882071a8b81d67f3d81a551a48173954b81414d86810e7d7a80db281f80a750448072f893803e23948008d3b07fd30b327f9ccc4a7f66190f7f2ef3817ef75d8a7ebf59017e86e7a77e4e0b2e7e14c5357ddb174e7da102f97d6689ab7d2bacca7cf06db17cb4cdae7c78ce047c3c6fec7bffb4957bc29d247b852ab57b475e5c7b0939257acabc127a8be8217a4cbe467a0d3f6f79cd6c84798d4667794ccdf3790c03fe78cae95878897ecc7847c5207805bd1677c367697780c4d2773dd60576fa9bb076b716807673471c762f2e2775eacc4275a6220a75613018751bf70274d6775b7490b1b4744aa6997404569473bdc22d7376e9e9732fce4972e86fce72a0cef57258ec387210c81071c862f4717fbd587136d7ae70edb26670a44dee705aaab27010c91d6fc6a9976f7c4c866f31b2506ee6db586e9bc8006e5078a86e04edae6db927706d6d26486d20ea916cd474a46c87c4d86c3adb836bedb8fa6ba05d906b52c9986b04fd626ab6f93e6a68bd7b6a1a4a6669cba04b697cbf76692da83168de5ac6688ed77c683f1e9b67ef3069679f0d2b674eb52566fe289b66ad67d0665c7305660b4a7b65b9ee7265685f2a65169ce064c4a7d36472803f6420266063cd9a71637ac6466327a7be62d43f1762808c8f622c906461d84ad26183bc14612ee46660d9c40360845b24602eaa035fd8b0d95f826fde5f2be7495ed517515e7e002d5e26a2135dcefd385d7711d15d1ee0125cc6682f5c6daa5b5c14a6c95bbb5daa5b61cf315b07fb8f5aade2f55a53859359f8e399599dfd375942d29b58e763f4588bb170582fbb3d57d381875777047c571a444856bd4117565d415c55fcf995559c69d9553b923e54da72dc54790bc954175d1a53b566e55353293f52f0a43d528dd7f4522ac47751c769db5163c83350ffdf93509bb00e503739b74fd27ca04f6d78dc4f082e7d4ea29d944e3cc6334dd6a86b4d70444d4d0999ea4ca2a9524c3b72954bd3f5c34b6c32ed4b042a214a9bdb6f4a3346e649ca6c9449614c8848f7e6d0488e3b7b48244a9747ba1431474f985646e4d7134679d076460e848b45a2f35f45371cfe44cb0174445ea0ce43f1fb174385105b4317e0a542aa6c00423cb27741ceb415416070e540f1e8f140831c4340140ae53fa4b4e13f351a403ec53b0c3e55174f3de4af113d74025c3d0311383c91dbae3c2061c73baea38a3b3ca1003aca5a303a57cf2339e4ffe03971ec6f38fe94d6388af91d3817194b37a2f567372e8d7836b9e1843644f19135cfbda6355a45c834e489fe346e8a4d33f846bb3381bf4e330af40a3293e4f5321c921431a4fb6c312d210230b502da303ca0f92fc3fb632f4b121c2ed1e5282e58748c2ddec04b2d64c8692cea8ce92c700dcf2bf54b1f2b7a44db2afefb062a836da32a079cb5298b883f290f3043289294c42815b5c327989344271b2d47269d83d0261f96e025a166782522f29a24a43b472425408123a60249232680a022a6bb872226b2ff21a667092125d7a520a504d42023ee961fa294eb1f20f7d41e9f17511e1cf3611d9a8c051d17e13c1c94f3061c11c1621b8e4c501b0a93cf1a8697de1a02587d197dd5aa18f90f64187405ab17eeb87c176927d616e353b8165d3c2115d6e10e1550427d14c9606d14423adb13bad1c61333252b12ab35081223015a119a8a1f1111cf541088d0f60fff8f030f7609770eec40500e62338a0dd7e3220d4d4f150cc277600c375bfe0babfced0b205a290a9473ad0a084976097bdb8008ef29c70862344607d4faf907477ddc06b9bceb062bb821059d6f79050ee2ee0480127c03f0fe1e0361a5ce02d209880242294601b2050401219cbb0090f06600000000 >>> (32*(i-664)))%4294967296
def b0_54:Bin:=⟨6880,6920,6065387,5411000,664,5628975,nv2M⟩
def nv2N(i:ℕ):ℕ:=500000000*i
def b0_55:Bin:=⟨6920,6960,6091823,5411000,0,1,nv2N⟩
def nv2O(i:ℕ):ℕ:=500000000*i
def b0_56:Bin:=⟨6960,7000,6091823,5411000,0,1,nv2O⟩
def nv2P(i:ℕ):ℕ:=500000000*min i 632+(0x963c656c9629bf1796132de095f9ddaa95de5df095c105c495a2109f9581aa2d955ff417953d09419518ffbe94f3ea0a94cdd7ea94a6d6fc947ef32c945636ff942cabd794025a1f93d7497293ab80bb937f064a9351dfec932412f892f5a45f92c698ba9296f44e9266bb189235f0d69204990b91d2b70491a04ddf916d608e9139f1d99106046590d19ab4909cb72a90675c0d90318b888ffb47ae8fc4927b8f8d6dd48f55db8c8f1ddd608ee574ff8eaca4058e736bfe8e39ce6a8dffccb98dc5684e8d8aa2818d4f7c9d8d13f7e38cd815898c9bd6bb8c5f3c9c8c2248468be4faca8ba755318b69587d8b2b05a78aec5da38aad615d8a6e11ba8a2e6f9a89ee7bd789ae3745896da2b2892cbee888eb8cab88aa0cba88683fd0882626a487e3c1e787a11248875e1871871ad50786d748ae86937404864f57a4860af42785c64a2185815a24853c24bf84f6aa7e84b0ebea846ae9898424a3df83de1b6d839750b1835044288308f64b82c16792827998728231895f81e93ac981a0ad208157e0d1810ed64880c58ded807c0828803245607fe845f87f9e0a527f5392d07f08dfd17ebdf1b27e72c8d07e2765867ddbc82c7d8ff11b7d43e0aa7cf7972d7cab14f97c5e5a607c1167b47bc43d457b76db627b2942597adb72777a8d6c087a3f2f5679f0bcab79a214507953368c790423a678b4dbe378655f887815aed977c5ca187775b1887725656a76d4e5fe7684338376334e3975e2365c7590ec2b753f6fe174edc1ba749be1f07449d0be73f78e5d73a51b0673526d5272ff76eb72ac380d7258b0f37204e1d771b0caf3715c6c817107c6b970b2d9d3705da60770082b8b6fb26a956f5c635c6f0616146eaf82f36e58aa2c6e018bf36daa287b6d527ff76cfa92986ca260916c49ea126bf12f4c6b98306f6b3eedab6ae5672f6a8b9d2a6a318fcb69d73f3f697cabb46921d55768c6bc54686b60d8680fc30f67b3e3246757c14266fb5d94669eb8446641d17c65e4a965658740296526ea7564c64eab64656ce16404452b63a2d79f6341245062df2b53627cecbb621a689d61b79f0c6154901a60f13bda608da25f6029c3bb5fc5a0005f61373f5efc898a5e9796f25e325f895dcce35e5d6722825d011d055c9ad2f85c3444695bcd71695b665a065afefe4f5a975e545a2f7a2259c751c9595ee55658f634d7588d405a582407ec57ba8b9a5750cb7156e6c77f567c7fd05611f47055a7256b553c12ce54d0bca4546522f953f945d8538d254d5320c16252b41a2352472f9a51da01d2516c90d550fedcad5090e5635022ab024fb42d944f456d224ed669b54e6723554df79a0d4d87cde54d17bee44ca76d154c36d87e4bc601294b54e71d4ae38a624a71eafe4a0008fa498de45e491b7d3048a8d3774835e73a47c2b880474f475046db93af46679da445f36535457eea69450a2d4544952dce441fec0a43aa67fe4334a1b042be992542484e6241d1c16b415af24640e3e0f7406c8d823ff4f7ec3f7d20383f05066b3e8caa893e140c963d9b2c953d220a8a3ca8a6783c2f00623bb5184c3b3aee393ac0822b3a45d42539cae42a394fb23d38d43e603858889537dc90df3760573f36e3dbb836671e4b35ea1efa356cddc634ef5ab1347195bd33f38eeb3375463c32f6bbb13277ef4a31f8e109317990ef30f9fefb307a2b2f2ffa158b2f79be0f2ef924bb2e78498f2df72c8b2d75cdb02cf42cfc2c724a702bf0260b2b6dbfcc2aeb17b32a682dbf29e501ef2961944228dde4b72859f34d27d5c00227514ad526cc93c526479ad025c25ff4253ce33024b72481243123e523aae15b23245ce1229d967422168e11218f43b62107b761207fe90f1ff7d8bd1f6f86691ee6f20f1e5e1bac1dd5033d1d4ba8c01cc20c301c382d8a1bae0ccb1b23a9ef1a9904f21a0e1dd11982f48818f78913186bdb6e17dfeb941753b98116c74531163a8ea015ad95c915205aa71492dd3614051d7113771b5312e8d6d7125a4ff811cb86b1113c7afd10ad2cd6101d9c370f8dc91a0efdb37b0e6d5b530ddcc09c0d4be3510cbac36c0c2960e60b97bbb90b05d3e00a73a95409e13c0f094e8c0a08bb993f082863a70794eb3b07012ff5066d31cd05d8f0bd05446cbe04afa5c9041a9bd603854ede02efbed90259ebc101c3d58d012d7c360096dfb400000000 >>> (32*(i-632)))%4294967296
def b0_57:Bin:=⟨7000,7100,6091823,5411000,632,5523864,nv2P⟩
def nv2Q(i:ℕ):ℕ:=500000000*min i 597+(0xa961816fa94ef5e9a938866ea91f5cd0a904078da8e6dd1ea8c81892a8a7e548a88664aea863b178a83fe191a81b0755a7f5326da7ce705fa7a6cd01a77e52c7a7550b01a72afe0ba7003374a6d4b219a6a88040a67ba3aba64e21a9a61fff21a5f140a3a5c1ea6da5920076a5618675a5307fe6a4fef011a4ccda0ea49a40c9a4672706a4338f65a3ff7c65a3caf064a395eda5a360764ea32a8c6fa2f43200a2bd68e4a28632e9a24e91caa2168732a1de14bba1a53befa16bfe4aa1325d3aa0f85a1fa0bdf64fa0833313a04811aaa00c93479fd0b9159f9484349f57f5bc9f1b0ebd9eddd03e9ea03b3e9e6250b69e2411979de57ecc9da699389d6761ba9d27d92a9ce8005a9ca7d8179c67612a9c269c559be58a579ba42be99b6281c09b208c8d9ade4cfd9a9bc3b89a58f1649a15d6a299d2740f998eca46994ad9de9906a36b98c2277e987d66a49838616997f3185497ad8bea9767bcaf9721ab2296db57c29694c309964ded719606d77095bf817b9577ec049530177c94e80451949fb2ef945723c1940e573093c54da2937c077d9332852492e8c6f9929ecd5c925498ab920a294491bf7f8291749bc091297e5690de279b909297e69046cf8b8ffacedd8fae962f8f6225d18f157e148ec89f468e7b89b48e2e3daa8de0bb748d93035c8d4515ab8cf6f2a98ca89a9d8c5a0dcd8c0b4c7e8bbc56f58b6d2d758b1dd0408ace3f988a7e7bbd8a2e84f089de5b6f898dff79893d714b88ecb121889bbf38884a9bca87f9471287a7c14a87560aab8704236d86b20bc7865fc3f1860d4c2185ba993085679efd85145dc184c0d5b5846d07118418f20d83c496df836ff5be831b0edf82c5e278827070bd821ab9e281c4be1b816e7d9b8117f89480c12f39806a21bb8012d04b7fbb3b1a7f6362587f0b46347eb2e6de7e5a44857e015f577da837827d4ecd337cf520977c9b31db7c41012b7be68eb37b8bda9e7b30e5187ad5ae4a7a7a36607a1e7d8379c283dc796649957909ced678ad13c87850189377f2dd5e779562517737a79376d9ad4a767b739d761a60ce75b909b975576e7074f58f0774936b917431042073ce58c8736b699a730836a872a4c003724105bd71dd07e77178c692711441cf70af79ae704a6e3f6fe51f926f7f8db76f19b8bc6eb3a0b26e4d45a76de6a7aa6d7fc6ca6d18a3156cb13c996c4993646be1a7836b7979046b1107f56aa854626a3f5e5969d625e6696cab156902edf36898ee8c682eaceb67c4291d6759632c66ee5b2566831112661784fe65abb6f4653fa6ff64d355296466c17c63f9ec02638cd4c5631f7bcf62b1e12a624404de61d5e6f56167877860f8e670608a03e6601adfe15fab7a6b5f3bd38c5ecbeb4c5e5bc1b25deb56c65d7aaa915d09bd195c988e665c271e7f5bb56d6b5b437b315ad147d75a5ed36459ec1ddf5979274e5905efb758927720581ebd8f57aac3095736879456c20b36564d4df455d84fd2556310d654ed91065477d0655401cef9538b8cc6531509d0529e461c522741ad51affc88513876b150c0b02b5048a8fa4fd061224f57d8a64edf0f894e6605ce4decbb784d73308b4cf965084c7f58f44c050c504b8a7f1e4b0fb1624a94a31d4a195451499dc5004921f52c48a5e4d74829940347ad02b1473030e346b31e994635cbd545b83899453a64e544bc50ba443dfc1843bf67014340917542c17b74424224ff41c28e164142b6b940c29ee8404246a33fc1adea3f40d4bd3ebfbb1c3e3e61053dbcc6793d3aeb763cb8cffc3c36740a3bb3d79f3b30faba3aaddd5a3a2a7f7d39a6e12239230248389ee2ed381a830f3795e2ad371101c5368be05436067e593580dbd234faf8bd3474d51733ee70dd3367cc0e32e0e6a63259c0a331d25a03314ab2c230c2cadd303aa2512fb2391c2f298f392ea0a4a62e17795f2d8e0d602d0460a72c7a732f2bf044f42b65d5f32adb26282a50358f29c50423293991e128addec42821eac82795b5e82709401f267c896925ef91c12562592324d4df89244724ee23b9294e232aeca3229c6ee8220db017217eb02c20ef6f20205fecee1fd029901f4025011eafdf3a1e1f58361d8e8fef1cfd865e1c6c3b7e1bdaaf481b48e1b61ab6d2c11a2482631991f09518ff1d51186c088f17d8b24917451a7816b14115161d26181588c97b14f42b36145f4b4213ca29971334c62e129f20ff12093a031173113210dca6831045f9f00faf0b6f0f17daf90e8068860de8b40e0d50bd870cb884ea0c200a2e0b874d4a0aee4e360a550ce909bb895a0921c3810887bb5407ed70ca0752e3da06b8147b061d02a30581ae4904e61763044a3de803ae21ce0311c30b0275219601d83d64013b166c009daca300000000 >>> (32*(i-597)))%4294967296
def b0_58:Bin:=⟨7100,7250,6133795,5411000,597,5396420,nv2Q⟩
def nv2R(i:ℕ):ℕ:=500000000*min i 523+(0xd5441c01d531bb90d51b824ad50296b1d4e785acd4caa4bcd4ac2e48d48c4d32d46b2288d448c8b2d425555dd400dab0d3db6826d3b50b1fd38dcf50d365bf0dd33ce38dd3134514d2e8eb1bd2bddc6bd2921f38d265b934d238af9dd20b074ed1dcc4c9d1adec41d17e81a0d14e8893d11e048cd0ecf8cad0bb685bd0895624d056c4e0d023b728cff02f73cfbc3019cf87bb56cf52d34bcf1d7a02cee7b16cceb17b67ce7ad9bcce43ce21ce0c5a3dcdd47fa4cd9c3fdccd639c5dcd2a9691ccf12fd5ccb7697acc7d44c5cc42c2f1cc07e52fcbccaca6cb911a73cb552fabcb18ed5acadc5485ca9f6628ca622339ca248ca6c9e6a357c9a8682ec969dc06c92affb5c8ebd40bc8ac59d3c86c91d3c82c7cccc7ec1b79c7ab6e92c76a76cac72934d0c6e7a94fc6a5d4edc663b84ec6215411c5dea8d2c59bb72ac5587fafc51502f2c4d14183c48d3bedc448f2bac4046671c3bf9795c37a86a8c3353428c2efa092c2a9cc5fc263b807c21d6400c1d6d0bdc18ffeafc148ee45c1019fecc0ba1410c0724b1ac02a4571bfe2037bbf99859cbf50cc36bf07d7aabebea857be753e9bbe2b9ad1bde1bd54bd97a67ebd4d56a6bd02ce22bcb80d48bc6d146bbc21e3ddbbd67bf0bb8adcf4bb3f0738baf2fb09baa6b8b4ba5a4084ba0d92c4b9c0afbdb97397b7b9264af9b8d8c9cab88b146fb83d2b2cb7ef0e45b7a0bdfdb7523a95b703844eb6b49b68b6658022b61632bab5c6b36eb577027ab527201bb4d70c8bb486c805b43652c3b3e5acfeb394d6efb343d0cdb2f29aceb2a1352ab24fa016b1fddbc7b1abe871b159c648b1077580b0b4f64bb0623a96b00f39e5afbbf46eaf686a65af149bffaec08970ae6c32ebae1798a2adc2bac8ad6d998fad183528acc28dc3ac6ca391ac1676c1abc00783ab695606ab126278aabb2d07aa63b5e1aa0bfd33a9b40329a95bc7f0a9034bb4a8aa8e9fa85190dea7f8529ba79ed400a7451537a6eb1669a690d7c0a6365964a5db9b7ea5809e36a52561b4a4c9e61fa46e2b9ea4123258a3b5fa73a3598415a2fccf64a29fdc85a242ab9da1e53cd2a1879047a129a621a0cb7e83a06d1992a00e77709faf98409f507c259ef123429e8f14529e2cc3db9dca31ed9d675e999d0449f09ca0f4019c3d5cde9bd984959b756b369b1110d19aac75749a47992e99e27c0f997d1e2499177f7c98b1a025984b802d97e51fa1977e7e8f97179d0496b07b0d964918b795e1760f9579932195116ff994a90ca39440692b93d7859e936e62069304fe6f929b5ae49231777091c7541e915cf0f890f24e0990876b5c901c48fa8fb0e6ee8f4545418ed963fc8e6d432a8e00e2d38d9443018d2763bd8cba450f8c4ce7018bdf499b8b716ce48b0350e68a94f5a88a265b3389b7818e894868c188d910d3886979cb87f9a3b187898e8c87193a6386a8a73c8637d51e85c6c4108555741884e3e53c8472178284000af0838dbf8d831b355d82a86c66823564ae81c21e3a814e990f80dad5328066d2a87ff291767f7e11a17f09532d7e94561f7e1f1a7a7da9a0437d33e77f7cbdf0307c47ba5b7bd146037b5a932c7ae3a1da7a6c721079f503d1797d572079056c00788d42757814da81779c342677234f6776aa2c477630cac875b72aec753d4cb574c330257448d53e73ce3c027353647372d84e92725cfa6171e167e17165971370e987f9706d3a936ff0aee26f73e4e86ef6dca56e7996196dfc11466d7e4e2c6d004ccb6c820d236c038f356b84d3006b05d8856a869fc36a0728ba6987736a69077fd368874df46806ddcc67862f5a6705429e668417976602ae44658106a464ff20b5647cfc7663fa99e66377f90462f519ce6271fc4261eea05f616b062360e72d8b606316965fdec1425f5a2d8c5ed55b725e504af35dcafc0b5d456eb85cbfa2f75c3998c65bb350215b2cc9075aa603745a1eff645997bcd559103bc358887c2c58007e0b5778415e56efc62156670c5055de13e75554dce254cb673e5441b2f653b7c007532d8e6c52a31e2152186f22518d816a510254f55076e9be4feb3fc14f5f56f84ed32f5f4e46c8f14dba23a94d2d3f824ca01c774c12ba824b85199f4af739c84a691af749dabd27494c205248bd4472482e2982479ecf7c470f3659467f5e1445ef46a6455ef00a44ce5a38443d852b43ac70dc431b1d4542898a5f41f7b8234165a68b40d3558f4040c5293fadf5513f1ae6013e8797313df408db3d603af63ccc2d7c3c37e0653ba353a93b0e87413a797b2539e42f4d394ea3b138b8d8493822cd0e378c81f636f5f6fa365f2c1235c821353530d65b34994b7b3401808d3369758732d12a6132389f13319fd3933106c7d8306d7bda2fd3ef8f2f3a22ee2ea015ed2e05c8832d6b3aa72cd06c4f2c355d712b9a0e042afe7dfe2a62ad5529c69bff292a49f2288db72427f0e38b2753cf1c26b679cd2618e394257b0c6624dcf438243e9b0023a000b323012546226208ae21c2aae021230bd120832b761fe309c41f42a6af1ea2022c1e011c2f1d5ff4ad1cbe8b9a1c1ce0eb1b7af4931ad8c6871a3656ba1993a52118f0b1af184d7c5817aa051017064bca1662507a15be13141519938a1474d1d013cfcdd9132a87981284ff0011df3405113926991092d6ae0fec44370f456f270e9e57710df6fd070d4f5fda0ca77fde0bff5d050b56f7400aae4e810a0562bb095c33df08b2c1df08090cac075f143806b4d875060a5954055f96c604b490bc04094727035db9f902b1e9220205d49401597c3e00ace01200000000 >>> (32*(i-523)))%4294967296
def b0_59:Bin:=⟨7250,7500,6201420,5411000,523,5081485,nv2R⟩
def nv2T(i:ℕ):ℕ:=500000000*min i 358+(0x5283b3a8693f93edb49e6a41ca4e6ffb2d26ccf17e932d5edf4978923ca4ac878cd24e11aa2922ca5f348f34971a4679dfdd22a8e77e9108a0a1485d8adca41af9db520364fda8fc8e78947ba9a80a3c8076f51d935bf28e71f0f5470c7885a36fadf3d1ac69c4e8d06bc5d46548516a3128fb5d17d4c2528b8977894593c400a2b12611d14c15b8289fbcd8d44cafe45a24bcfd65118f34c2885f11d943fad4e1a1e2d97e50e40944e86b459d54323cc31a1768244d0ad75e0a84fc8d3b4246534ca106ff7ad07552bbe833871114162c901a0947ec8d03bb5d968168af3f40797f59a01f27d25000b26267f8ddc153f8abe1f9fa71d5dcfc45932a7da87a613e96c4cc9f2c7e3bcf86b940e7bb8fe7d3d9dcbf09eaf65eecf47dff0a79bfd0b33ca006579e2fed36cf07d952277bd4f213b9da1ea9dae2a7bcec6b055675b1cf3b3a96c8669d2a3221ce846ef16739d9ef3398b9fe99ca416cece411e46a718105c5387c4b749c1be9a6cdfcc6ba66f5c457f3768eb459b91ba784db7700c66d2f9af136519d329b0597e64d71216be6afb3e8735367cee9a778f8a4d29e186668bf64bb3417a44099e7ae0fcce1b695e667c3e8732f52b3c9955ff4d4c98a66d26431f9bf31cf286f98c28e5b4c4eb681a61e0c15f30a5b100982d65a3cc03ebf425f88bdcf2f78d8d697968ef3cbb84b98a5d2a151f2e48b2b496fe138b4b6bd9fea5ac4eb472d1550539663fc26cb1e9b7465859623f2bdec27795c8510b4ad0940ea55e79a412aa51904952b1a10ca81c7ac6536fb1dd29686311948c5ea94a3239fa650f1c61b2828aef493ec25ea49e1ee78a4e6df2a526e60a58934a7693c990e87ca4be451d525a0824292a75715493f2b34a4954fcd5245823219202cd9348ecb537a46bf9847230c8127915c7a0dc899494be4422292721bcc27690b41783c844d69d2417c89d72068ee9a9009abd747ef601523eced1711f1111058f5d3cb3c798e88263c19162d1db534b88eaecf8cc7417298a395b6d791c5564508dfe69a3c6e900f223695ebf71af1aa078d4c1009c68f9611a33c8a58d198a0fba8c97c7a346353464230f3ad7b181e9ef28be19529c5d9de4122e17165316af60e58b297d2e457d95ec22b32f209153c5e7a8a6f841a45205d952284751f913c5a04c89b3ae3344c2375aa255446f1124b2eb188f5ff9ac4632548e2259e13710cd11bc88367c52c403295d61f5830950f4b51428775283dc3a24584e1c4ac22f0dc16de786ae9e48433e3348619283f4d0c2f342d85e5056242d928dde15fdfca50a991b6385197d5b42732715e12cc00a508ff26b3844c07c3420c2eb5a0f92515f0761591b837ca61341a44076e0c50f48905bfb56c82ab59aec13b5d0860907ef87041a3e4c81d823e340d1850ea05b747650270f638810305ea4066b923e025f00e500c3df86802c00e9bffaf9d85feff2072ff12fc637f5315f3bf8e47b31fb97aa34fd5e4ed97e784608bf20a3321f828a20cfba5d8d17d9b92183eb20cca9f4b20b8cf9e99c0a7cbcfafe3e4284e8df133ea0af8299a277bdc81883dd20bf15edae4096f665d4a97afa2671bd60a23fdea211204f49e4cf07a15ea67bcee4828de68c60e2f2d3043e792fce06bc7afdf8de2f02f8af103fbb67847d1ddbc06c3f59df4c8018ef313461775df66bbb919a5c9dba1546ced5aaf2676723c22bb1b81655d7eeae34eb806cd67584a3663aa4793f9d4348edee9a26e2174952c8bba2c82149d072f7aae7c0b3a173a3d7dcb9b39c079cca9e9a2e5db3dd472b0a594b939c7345c8d9659ae3f20d1e71bb95e338bf03b15c5016c38e20521cc70c4a8eb3843518e9c121fdf0e0147c116fcbdec337c6b0d59bd3b1b02de201c086ed137753749218a1b94cc382dc2801b46dd4b300b6caa3aa1b556f750da2c2d006cd65158364b372ddb159b626d82c9dc46bd6126435cadc07dad54ff8ed62953be6ad3f601b54992255a948d2e2d4224e9669cffc0134c7596d1a5352f52d2178ddf68ca242a344431c19a11a13e4d009111667c26e3833c01aff59cf77f74cdf6d7a566b8d9ddb33b14fe198cd70b4cbe0e0de65ad66c032b51f8f5949be624c9c72bfc64a0147bb22e3a7fd9062de22c7a9b82a6390e2a2b1a6659798c2256e4c588847c627fd0bcb11da099187da4e72c3638ff3616cde47b093eb421838ac2b0c13ad97c60580ab7b009454ad7f33b158bf0e5fed5f415574af7dae66d7ad517fcbcde220c5e28bde02ef126451766ef406baaa1e885d0e434e2e63ac8e9720142b8b87253fd5bf1e50b2dd540e856d8c0130b636c0f55ad3a2592d45e2f21690f2c62b3f763e659b37a70acb59246d648ac11ab1b43b3158916c802c244e7c95ffebc02af6d4525576d77ac2b92172495b6b1996ad227ffd56479b0faafeebcad56cfd630aad3e9df551fd5bc2a6acbf6d522cee02a88180e153f626b9a9d5b72bd4d825d18a62b430352ca8d05293face6948d01f54a3d12e31519d0793a8a8aca0944163074a1734046506d954ea810b5cd93f548c109f1177094f3c35182777c7dd13a8b2d969cabd02c4e08e5c6a6dde239135ba104e9a42494d4cd3a62626430446930e12f5897d4dff94b9c74fb25a72d6652c0085ae956391a64a6350fe250a5cf3927180e2292ee5bba492838df246c9244d2227c35a90753b8147eb2b42a3cdccab11d2f9fd88df82e3946ac26c3a32e0b72d182f9df28b773106456b29f3228d4de311327b7da88f240fd4428335821eb933e50e17e79886695b1d42e3416fa148dac150900270683dc7c4c419c52aa20a523a3503e06fd6814ba1604053657020006d174feb8bb927eb6c7183f08781e1f5ab649cf98903987c1dea1d3dbb89061eb3fe62cf451411a798107033c6c966f9e0c4484cef116d2076e01a483b1b9e969d6387cc0e9c98084743b205539c89fac9cb9c7500e47973f67192157a387397d71c0f02224df213ff46ee4f5f3371c85319b63374ecd9c0dcd66c33bde335c365ca1ab665db4d45842bc697e6957346837a41a088cc84cee769a066c4f446330af8b89959ab104c96e494a64075a8c31aba6f298a9bfa78c3ecd94e614597ee304a403117f8c97c4be6311125e7fa8192ee6c2479746c7764b8d0e7ca5bb586a12d812afd1693b8778b336547658e72efe2c19780a95df9b5b4ad934de656149c932aafa71d952a6ef60a7e7caae533dcaa42943b5d5947432164a233c1365062b45c27d5a1c493bce38349c7727aa4d8354cc2665686f130481fd896b1f4004a9fa6e824f3074c124b0c3ec90e41bfa47b7a588237e7bc3919080f948b0d951844cb4b672207c33010d4ded88852e54ac41da9326208edade1018248087f464fc23ee577431f13c0088f5a508d079557b2c3bebf2201d966fdd0e9b61934735bcb8438edfe011c16e7798ddb561fc6d59351c35eb95081a9523ea8d1a2cb70674dac0a32e4b1381911222e0c57e3d5c613924242fd94c73178adf300b9479f045b1b90f82cc96077160257cc8acfed72054f4e5d229b4e6e3147788cd8a0a3cbdc4ec515b8269bd92f12ea6eeb0943662d4488c1364237e30b1115b06cb087b6811c4249d14e205be69a0fc94d0207b240b243bfe419a1d34f3f30e353e0f86e7ee4cc35a956261a0951a10c9ed660061c6f14c2f4b007816d8f85d0b06124c854fc134428e331ce13a3e0bc096aee190481e2ca82271db0a106a032407cd65f403b2d1ec41bf6ecc00d2b57d4062d75f702e28ca341572572409e7d6dc048b1a25021110eec0ee40a1a069f782002e64e69813e5cc0c084bf51e03523355013f0e99806a6e01801aa075600000000 >>> (33*(i-358)))%8589934592
def b0_60:Bin:=⟨7500,7800,6318141,5411000,358,4125714,nv2T⟩
def nv2U(i:ℕ):ℕ:=(0x2c89b71b1b2225c51ac873b0d2b216d3dcec840d685b2092658ec806d0fbb1f9e9c66c7c73bf8b1e96a552c783044fb1d7d7a6ac73ac74cb1c552dbec6eef66cb1b1f4956c69fe825b19dcffaac64de0edb188f472ec5f91890b1736eb2ac5a1bd95b15d496aec547f773b1468dc0ec4ebe82db12f43a16c48dad68b11771ffac42d6143b0ff1f026c3cb1afab0e650276c366ef59b0cd0a5e2c300f127b0b3521e6c299316ab0992b782c22fbfabb07e9a22ac1c4aa28b063a1882c157fdfeb04844cf2c0e9c74ab02c86e22c07a114ab0106a762c008e670aff3f2116bf965080afd720102bf22589bafb9f6a7ebead0752af9c77ec6be3664b3af7ea5d1ebdbe7856af6082306bd454965af420ec5ebccadea8af234d38ebc4f3e8daf043f19ebbd26f2daee4e5e5abb547655aec543062bad5598aaea557d4aba551e12ae85259a6b9d3c8f3ae64ad91eb9515efbae43f0e82b8cde4c4ae22f0bceb8495eb6ae01ae24eb7c3d10cade02a28ab73d3fd3adbe65c6eb6b5aef3ad9c61f46b62d222aad7a1f9c6b5a39d16ad579fa1eb5192331ad34e2dfab48db7d6ad11ea282b4015e41aceeb6472b3741993accb48016b2e5ecd1aca7a014eb256dae6ac83bf396b1c6e6a7ac5fa620eb13612cfac3b5577eb0a46206ac16cde5ab011d6deabf2100baaf7e73d4abcd1c876aeea3b55aba7f3f1aae552fb9ab8296ddeadbf5348ab5d05dcaad28a83aab3741796ac9130b7ab114a3caabf8eed8aaeb20aaaab5fe4a8aac4c5446aac61423aa9e38872aa2b7f38aa777aed2a99027caaa508cedaa8f40fb0aa296efcaa85738b4aa02218baa7b9a497a9daa5092a71b550ca9b2f9e0ea67c4bbea98b207c2a5dc8a4da9631941ea53c1250a93ae496aa49ae555a91282dc6a3f904dea8e9f4732a3567269a8c139b8ea2b32f68a89853096a20f3d46a86f40be2a16a9d66a846032f2a0c53bd2a81c8ab3ea01ed9e0a7f2d24ca9f7778f2a7c8da5369ecf1a6ea79ea32029e25bfafa7742d0969d7b6a0ca7497863a9cd01ad5a71e8582a9c23d355a6f354b7e9b7694d0a6c7e653e9ac86083a69c3aa529a1937a8a67051f9699691b71a6442c9ca98b80d0da617cad9a98060da3a5eb2cfa297531e58a5be53462969f404aa5913e04a95ea7493a563ed7be9534bc48a53661f06947e187ba5089ba5e93c68a36a4da9adea930e1282a4ac5fdc29254b263a47deadee919a6ad8a44f3c26690df3cdca42053f0690232967a3f1327b28f66316ea3c1d802a8ea855dfa39244c2a8de997a8a36278f5a8d29f7b0a33274d528c6976dea302389aa8ba81613a2d1c47da8ae5d62ea2a118b5a8a22b809a2703578e895ebc7ea23f1afd28899e460a20dc977287d43082a1dc411b2870da1b3a1aa821c6864638bfa1788cada857df66ea1466100684b4db87a113ff46683eae8cea0e167afe83201f03a0ae9a6ce82547ee5a07b25dfe81847620a04706b4a80b3859ea012ada3a7fe1adab9fde1abfa7f0eee909fa94e1aa7e3b48949f7447c5e7d66bbfc9f3f07d2e7c91490c9f098e51e7bbaf0049ed3db52a7ae3b1219e9deee467a0b8ca19e67c9162793282bd9e3169f62785893af9dfad1926777dbfad9dc3fff8676a206ec9d8cf535275c5699f9d55b154e74e7e7f69d1e346367409821f9ce67e6c6732a38499cae8f7b2724a0a9f9c766799e7168f9499c3e06d2e708704719c056d3026fa42c3d9bcc9abae6ec070cf9b938f7ba6ddbd24c9b5a4b7b66cf650d59b20cec1e6c0fec889ae71956e6b28a5849aad2b41a6a407be49a730488a69576fc39a38a532a686d813b99fe0d45e6782b06299c33cc7e6696fd4f998833bda65aa6816994cf22c664bcf0c999117818663ce977b98d5c586262df5c3b9899da79661ef3f18985db6f5660fe401e98215afd6600c5f5a97e4c693e5f199cd597a7f9bb65e25f898976af475e5d3172ab972db6c525c3c0b1396f040aa25b45c1d496b2922625a4e96f39674ab39a59568a7196368be52585d9c4f95f83428a5763cc8c95b9a403656691b25957adb74e556d8817953bda7c25471135e94fca11825373bcf594bd2f46e527584d2947d8506651766aef943da254a50766f4193fd872ea4f7591bc93bd3391a4e73d255937ca77a24d7130fe933be2e524c6dada892fae5ce24b69484392b9b031a4a6400be9278420aa495dd70792369b54a4856cb0991f4bc0a6474edcaf91b2a426646460be4917053a36453c5890912dca7b24431c29c90eb08a76432649ec90a80e21a4219ee679064dae2e410cafef90216ee3e3ffe8e688fddca1da3eef89b48f99ec87e3ddfa1b38f55d61ae3cced6448f1186ce23bbd27448eccfe9923aaa94928e883d72e39971e098e43435223882c3838dfe102d6376d84da8db8a3fb2365761e68d72feb1235405a7f8d2d2044e34286e7a8ce708abe330f9dad8ca0b7db631f5e7eb8c5a2dc8230db4d078c136a6662fbfccd18bcc6daa62ea3671b8b85378862d861bb48b3dc7f3a2c67ea698af61edfe2b48d3098aae3c4022a28d55e8a66200722907f1338a1dca27227e6265189d53a92a26c37481898c713ba259fdb8a89436e13a247b5b3288fa310be2355f33e88b0ba15e222fa37288670922221086b90881d1e20e1fe04b5987d2f902a1eb7428e878899b761d8d50ef873e002ee1c62763986f32c5861b36b22a86a81e22e1a0a047c865cd57d218dc6ceb86115255e17adeb3085c5949b2167e7f0385799c3ae154e281b852d6922a141ce62e84e0fb3fa12eab8f08494527ee11b7a01584476ecd610839b5083fa501760f4eaa5283acf64920e18ccca835f614e60ce2026783119112a0baa4ad782c3858120a71a5c782753e852093812e18226bc08e07fd91cf81d7fdf6a06c2223a81890438e0585c3ca8139ceb920448762580ea5d60a030a38f0809ab018a01cb0bce804ac6c9e008aee627ffaa15cdff49e04e7faa3fb9dfe07e1327f59a1c89fcc4f0ac7f08c7709fb810e597eb7b0991fa3c39d67e665d28df8f672be7e14cd069f7afb8aa7dc300189f6680b347d70f6449f51f69f07d1eaf705f3d5d4777ccc2b811f28b4a5b7c796a5b9f13fcb2f7c266be45eff356867bd32fffdeea5ebef7b7fb691ded578afa7b2bff7e1ec0833347ad80aa79eab7e4287a83d7f11e9669d637a2f673d9e8145e6e79dab86f1e6c126d07985cb671e56cf6107930a0075e417cbb378db3630de2c1a73d78858dc45e16a882f782fa6a21e0126e0b77d980aa5deb9585177831bbc9dd5f467d772c77b81dc04380c76d5947bddaa82c79767e71e65d94b233d76270fd55d7ed1bcf75cf6e26dd68e15a675778cb81d52e1037751f6b665d3cd0af474c70a0ddd26b054f746e688a9d107feb6741586b85cfa3f69973bc6472dce3eec64736301949ccd8df8273095df85cb71cf5c72af79781ca09bb5a725553ed9c8a0a2e171faed31dc736855571a0451ddc5cb621971455b89dc45f388d70ea304ddc2f20811708ec3419c183d0017033143b9c0148fb86fd723129bea446906f7aef9d1bd32f3e06f1e79b01bbc096fe6ec1c1211ba4d2f3d6e64c5c4db8d8bbf06e07876f9b7633c666daa05f49b5ecafec6d4c41279b47515d06cee38db1b2fc6d5b6c8fece19b182b5d66c315d0cdb007ee866bd2892ddae8c16af6b7371159ad0f2d936b141493dab9132716ab473785aa1224876a548d929a892031169f462b11a710cd486993f2a15a58e826269333d315a40b219568d2422e1a286aa13687101635a1011b0c680f7a9d59f7a73ae67adada719df2b325674b9a4b59c69d89966e9405399adfe33166869f8999954d2116623b7b5d97c8a45c65c088a0d963b5930655d1211d94acefab64f953cfd931d66e664954da0d918cbdf96430ff4a98ffaf3f963cc689218e6807f86367893b18cd3f9056302610958b3ec62d629cefbf989a86e7a6237352058810f0f361d130ec986784c9d616ae2e5184de807761044ac9983438b81609d6859d81a76cb760363b53d800a230f5fcec37557e6bad805f67007b57ccc0afb5efef221d7b2b3a6f5e969824179893ac85e2df23cd77e60aee5dc5002557641a9c55d5bc1969749c16305cf23648972f54f0c5c885df25714d53345c1e384a16fa4217f5bb3c50516df9b8c15b4903d816c4e17ca5addf47656aa13d665a729692568f3285c5a06e9dd96743d770599aee08965934964592ea2c3563e17cf458c207bc1622e70d858551ca09607a23c557e7e11d95ec4946b577a54de55d0dc176570c778d95b55a98d569e48d41599c4b53562fc85a957e1a56855c0f5c815625b6655551d0c2954687ce054e258ee952a9f76954728defd50ea248c54026f6894f2902d15391fcfa54d6690b95321364454ba2ccc052b01ae5549ddb55f523eaa7ad4817490851cce4a0d464f8629515ac8f1d44866b2950e85706d42bbf66950758e77940f0264650026eda93f22f9164f8ef7c4d3d546d2a4f1b28c953b8480cc4ea7017a139b332414e328167937e07fc64dbda8201360c67924d487530d3436e7d84cd2e8255325ffec04c5d008753087aa6f4be6bdde92eade9014b701fb192cd2b88b4af9258452af6171a4a81ced99291802b64a0a1b3252738795e49920a0cd2557790749199ae612374ffa348a0cd39121910b174827a07e11fab994247ae142bd1dc4a7fa473427b711bdc350e46b9da92119f23e41463f2c2c51806c14f45c41bf411619bbea4548a9545142b2bba44ccd3b61123b0e5e44509a7f91049616a43d3fd14d0e5622694356fad710c614edb42d9932510a6ae435425bc55a90872dfe041dd90d0906793f3b415ef4dd5047dff9940dff0d4102811e414060840510082986e3fe0adbd4fe826b4d3f606d468fc8093ff3edfc1e78fa7d0f983e5eaae34f877db1d3ddd27798f670f3873d5b36e6cf46855bf3cd8d8634f25dfe9f3c560b238f051eaf33bd2ce590ee4417773b4f21304ec3480d53acb02d1cea2323a83a4672624e80ffc7939c16f01ce5fb07c0393bf7cc0e3e441e238b60bd80e1cba733382faa384dfb133f137a8d1f9cdd94e447372182248db76b44a3699b9bbcd9569ffe361177bd0d734a34c3588bb200d510ba0834ff82d6cd2eadfee3475cdcd4d0c310a333eb9aea0ce9947b23360e90bccc6d808b32d5b70bcca3fb684324a03bc0c80fe4d731bdcde70c5de06a0313114504c3aa16dd30a3d5b38c174106e301610c48bf3bee102f87c42ecbd01aa622ef8ee950bac53fdd2e698e918b886a8d62dd9a2b48b645df7c2d4929854b402ddd92cb821808b1bd9dc92c268918caf7619022b945eb58ad2c490b2b01a0b28aae0273b2a6e4d604a891acbc29da63020a640d2802945dfce8a3ed914928b0c1ef0a197e19e281b077e09f3fbbcd2784ae8789ce517e626edb50789a87edb9265618e9c982834d325bdd808c95c5e4792524f02c89360f3a6248b5f0a490f9590823f1224308e8f0af82356376288c21ff7922ba9bddc89b22c30221e4d128873f866421814845884ca02f220e38aa08825196492045113107fd634671fa5d8e747d57d0cb1f05de9307ad65e731e651ee287851cfd21dc39660475ca16c41d21416f4733f24841c7e1c49870b0e9a51bda22fd86e1f56021b35516986b8a58b01a8fa338c68f1dff119e913dfc6655d92119419e97463b630a718993e5846112d1dc17efedd545e6ba6f61745a77505bc098ee169a654b859118f6415ee21124565e707b1540d41f453a720b61492775bc50eb82cf13e3033784e2b778013326f9d04b66dd521280b3e20489d905811cdc6b5445cf69e211199e0b042fc402810642f0404023e5df0fad6dd283d4629bf0ef54d9703a62d5eb0e3bc03703779af3d0d80b62c4348a746a0cc41e4703194dcf30c05e56182e9897ca0b45f60002b9549a40a8437d58288a8ac409c08f2302577e41b08fadbe18225ccb5e0832f89dc1f389da90768b8df41c0a97d0069be6d5418d1cb0205cc3fd28158d0b2404f96eaf4123ad1b40423022a00ed909b303485ac880b64a7340268838ec07d8ad550181c6928042af155008fc0d8c00000000 >>> (34*i))%17179869184
def b0_61:Bin:=⟨7800,8100,6589798,5411000,0,1,nv2U⟩
theorem nt2s:b0_0.follow 11912438 b0_1=true :=Kq
theorem nt2t:b0_1.follow 11912438 b0_2=true :=Kq
theorem nt2E:b0_2.follow 11912438 b0_3=true :=Kq
theorem nt2P:b0_3.follow 11912438 b0_4=true :=Kq
theorem nt20:b0_4.follow 11912438 b0_5=true :=Kq
theorem nt3b:b0_5.follow 11912438 b0_6=true :=Kq
theorem nt3m:b0_6.follow 11912438 b0_7=true :=Kq
theorem nt3p:b0_7.follow 11912438 b0_8=true :=Kq
theorem nt3q:b0_8.follow 11912438 b0_9=true :=Kq
theorem nt3r:b0_9.follow 11912438 b0_10=true :=Kq
theorem nt2u:b0_10.follow 11912438 b0_11=true :=Kq
theorem nt2v:b0_11.follow 11912438 b0_12=true :=Kq
theorem nt2w:b0_12.follow 11912438 b0_13=true :=Kq
theorem nt2x:b0_13.follow 11912438 b0_14=true :=Kq
theorem nt2y:b0_14.follow 11912438 b0_15=true :=Kq
theorem nt2z:b0_15.follow 11912438 b0_16=true :=Kq
theorem nt2A:b0_16.follow 11912438 b0_17=true :=Kq
theorem nt2B:b0_17.follow 11912438 b0_18=true :=Kq
theorem nt2C:b0_18.follow 11912438 b0_19=true :=Kq
theorem nt2D:b0_19.follow 11912438 b0_20=true :=Kq
theorem nt2F:b0_20.follow 11912438 b0_21=true :=Kq
theorem nt2G:b0_21.follow 11912438 b0_22=true :=Kq
theorem nt2H:b0_22.follow 11912438 b0_23=true :=Kq
theorem nt2I:b0_23.follow 11912438 b0_24=true :=Kq
theorem nt2J:b0_24.follow 11912438 b0_25=true :=Kq
theorem nt2K:b0_25.follow 11912438 b0_26=true :=Kq
theorem nt2L:b0_26.follow 11912438 b0_27=true :=Kq
theorem nt2M:b0_27.follow 11912438 b0_28=true :=Kq
theorem nt2N:b0_28.follow 11912438 b0_29=true :=Kq
theorem nt2O:b0_29.follow 11912438 b0_30=true :=Kq
theorem nt2Q:b0_30.follow 11912438 b0_31=true :=Kq
theorem nt2R:b0_31.follow 11912438 b0_32=true :=Kq
theorem nt2S:b0_32.follow 11912438 b0_33=true :=Kq
theorem nt2T:b0_33.follow 11912438 b0_34=true :=Kq
theorem nt2U:b0_34.follow 11912438 b0_35=true :=Kq
theorem nt2V:b0_35.follow 11912438 b0_36=true :=Kq
theorem nt2W:b0_36.follow 11912438 b0_37=true :=Kq
theorem nt2X:b0_37.follow 11912438 b0_38=true :=Kq
theorem nt2Y:b0_38.follow 11912438 b0_39=true :=Kq
theorem nt2Z:b0_39.follow 11912438 b0_40=true :=Kq
theorem nt21:b0_40.follow 11912438 b0_41=true :=Kq
theorem nt22:b0_41.follow 11912438 b0_42=true :=Kq
theorem nt23:b0_42.follow 11912438 b0_43=true :=Kq
theorem nt24:b0_43.follow 11912438 b0_44=true :=Kq
theorem nt25:b0_44.follow 11912438 b0_45=true :=Kq
theorem nt26:b0_45.follow 11912438 b0_46=true :=Kq
theorem nt27:b0_46.follow 11912438 b0_47=true :=Kq
theorem nt28:b0_47.follow 11912438 b0_48=true :=Kq
theorem nt29:b0_48.follow 11912438 b0_49=true :=Kq
theorem nt3a:b0_49.follow 11912438 b0_50=true :=Kq
theorem nt3c:b0_50.follow 11912438 b0_51=true :=Kq
theorem nt3d:b0_51.follow 11912438 b0_52=true :=Kq
theorem nt3e:b0_52.follow 11912438 b0_53=true :=Kq
theorem nt3f:b0_53.follow 11912438 b0_54=true :=Kq
theorem nt3g:b0_54.follow 11912438 b0_55=true :=Kq
theorem nt3h:b0_55.follow 11912438 b0_56=true :=Kq
theorem nt3i:b0_56.follow 11912438 b0_57=true :=Kq
theorem nt3j:b0_57.follow 11912438 b0_58=true :=Kq
theorem nt3k:b0_58.follow 11912438 b0_59=true :=Kq
theorem nt3l:b0_59.follow 11912438 b0_60=true :=Kq
theorem nt3n:b0_60.follow 11912438 b0_61=true :=Kq
theorem nt3o:b0_61.finish 11912438=true :=Kq
theorem first0:b0_0.first 11912438 6199157=true :=Kq
def lane0:List Bin:=[b0_1,b0_2,b0_3,b0_4,b0_5,b0_6,b0_7,b0_8,b0_9,b0_10,b0_11,b0_12,b0_13,b0_14,b0_15,b0_16,b0_17,b0_18,b0_19,b0_20,b0_21,b0_22,b0_23,b0_24,b0_25,b0_26,b0_27,b0_28,b0_29,b0_30,b0_31,b0_32,b0_33,b0_34,b0_35,b0_36,b0_37,b0_38,b0_39,b0_40,b0_41,b0_42,b0_43,b0_44,b0_45,b0_46,b0_47,b0_48,b0_49,b0_50,b0_51,b0_52,b0_53,b0_54,b0_55,b0_56,b0_57,b0_58,b0_59,b0_60,b0_61]
theorem route0:Route 11912438 b0_0 lane0:=
 .step b0_0 b0_1 _ nt2s <|
 .step b0_1 b0_2 _ nt2t <|
 .step b0_2 b0_3 _ nt2E <|
 .step b0_3 b0_4 _ nt2P <|
 .step b0_4 b0_5 _ nt20 <|
 .step b0_5 b0_6 _ nt3b <|
 .step b0_6 b0_7 _ nt3m <|
 .step b0_7 b0_8 _ nt3p <|
 .step b0_8 b0_9 _ nt3q <|
 .step b0_9 b0_10 _ nt3r <|
 .step b0_10 b0_11 _ nt2u <|
 .step b0_11 b0_12 _ nt2v <|
 .step b0_12 b0_13 _ nt2w <|
 .step b0_13 b0_14 _ nt2x <|
 .step b0_14 b0_15 _ nt2y <|
 .step b0_15 b0_16 _ nt2z <|
 .step b0_16 b0_17 _ nt2A <|
 .step b0_17 b0_18 _ nt2B <|
 .step b0_18 b0_19 _ nt2C <|
 .step b0_19 b0_20 _ nt2D <|
 .step b0_20 b0_21 _ nt2F <|
 .step b0_21 b0_22 _ nt2G <|
 .step b0_22 b0_23 _ nt2H <|
 .step b0_23 b0_24 _ nt2I <|
 .step b0_24 b0_25 _ nt2J <|
 .step b0_25 b0_26 _ nt2K <|
 .step b0_26 b0_27 _ nt2L <|
 .step b0_27 b0_28 _ nt2M <|
 .step b0_28 b0_29 _ nt2N <|
 .step b0_29 b0_30 _ nt2O <|
 .step b0_30 b0_31 _ nt2Q <|
 .step b0_31 b0_32 _ nt2R <|
 .step b0_32 b0_33 _ nt2S <|
 .step b0_33 b0_34 _ nt2T <|
 .step b0_34 b0_35 _ nt2U <|
 .step b0_35 b0_36 _ nt2V <|
 .step b0_36 b0_37 _ nt2W <|
 .step b0_37 b0_38 _ nt2X <|
 .step b0_38 b0_39 _ nt2Y <|
 .step b0_39 b0_40 _ nt2Z <|
 .step b0_40 b0_41 _ nt21 <|
 .step b0_41 b0_42 _ nt22 <|
 .step b0_42 b0_43 _ nt23 <|
 .step b0_43 b0_44 _ nt24 <|
 .step b0_44 b0_45 _ nt25 <|
 .step b0_45 b0_46 _ nt26 <|
 .step b0_46 b0_47 _ nt27 <|
 .step b0_47 b0_48 _ nt28 <|
 .step b0_48 b0_49 _ nt29 <|
 .step b0_49 b0_50 _ nt3a <|
 .step b0_50 b0_51 _ nt3c <|
 .step b0_51 b0_52 _ nt3d <|
 .step b0_52 b0_53 _ nt3e <|
 .step b0_53 b0_54 _ nt3f <|
 .step b0_54 b0_55 _ nt3g <|
 .step b0_55 b0_56 _ nt3h <|
 .step b0_56 b0_57 _ nt3i <|
 .step b0_57 b0_58 _ nt3j <|
 .step b0_58 b0_59 _ nt3k <|
 .step b0_59 b0_60 _ nt3l <|
 .step b0_60 b0_61 _ nt3n <|
 .last b0_61 nt3o
end Iris71.Certificate.Corridor
end
section
namespace Iris71.Certificate.Corridor
set_option maxHeartbeats 24000000
set_option maxRecDepth 32000
def nv2Y(i:ℕ):ℕ:=500000000*min i 956+(0x12cfd9d795b775eca61e65e4ec4417250b2e4914539e47f94cb63a3e8f11a3babb8b9e60045091dfe21e8ec10dae1f2852953cc1b8c74e06c0dc8ffcb6f17e126f23e1b5a09e94b526f0ce3077673c09ba3c8519c9dcb3ce0dcb9c6e5eca5b6245149a8b03f6d01273f65e046531d8ac1585f2436be841fd5d01f342d5e2ba961c55c8ac4218e53cb8fd28b87c5d3c457689959a804a43707a3eaa3651589a7c85d5d86406edf19ef729c8eda567a71c003b36525a999e03964c4a63e05d18e922be930c949fe94c9a41a00477d6c020e69da0f0413b06c8d6e430708451546e2f0927a2b43d45c36189ad8909433e9831977300c720860000000 >>> (29*(i-956)))%536870912
def b1_0:Bin:=⟨0,2500,5668776,5311000,956,6273645,nv2Y⟩
def nv2Z(i:ℕ):ℕ:=500000000*min i 907+(0x89765bce247488088b0747a20d88d787b0f6ea1c8a7db868c443a17baf8b854ab47a1282b2b83f1146a0cf11e0828294460710f978101810200ea41d7f6f9b55fa832dd7dce469df3e0bca7c1ea479ed070d77a61a661e5f998378981939debb54676c2ad89d74ed4674e1fd3dcfb659672f68fe9c7f3e247100de29c0093736f0153f9b7f7f236cf852d1afc18646ae63315a76744e68cb456d9eea62e66a7d3c9964bfbd647c223d8d8d15562486fad84aea1a600cf6717bb181c5dc9ecd572968765b7f8581695e768592defdd600a06b56d558615699e475475e8e14d0eb21520fc8c5436908d4fa31d4939a97964d30099d2fd08cd4ab6af2125dec5248372d811bd49df45b1a2dd11b28ca43262bdd07790154094e3dcfd2759d3dfca978f2b58153b5bfe64e8221bc38b2fd38dd6d9193601bf90d29847233485e0cc7a29d33079ac50bc223322d954a7cb07f9cb2aa86484a4bb10d27b307d498d4c3f24b5413c8ccce8521af1cfc80a3adc1ea0a6d474594241b89ea0067edd1e186af1445b6186a1543c6e84eb488f121474d841e6ff90edd048834f90f90b9d7f1027eadc80855ed241abc88a050657280d6e34a01aec51c0000000 >>> (30*(i-907)))%1073741824
def b1_1:Bin:=⟨2500,3700,5776996,5403000,907,6235818,nv2Z⟩
def nv23(i:ℕ):ℕ:=500000000*min i 863+(0xc7877bd31ccbf2fc6cc432b1963077c5db145715533ecc4c708b310ca2a3c397f1eb0bdeefcc2524f5b06a008cc0f91ddb011786dbf8e8542fb4ce5dbe1429fef545f82bc8b5906ef076c7baf521bae8951f6b952665ae1f250eb7a3e6dedb21c89b5ea48aad425ef4b4261bf6cd00e1cb257dfcac5b47ecb0800522be4271aae9ef136b6ac3a8acb4ff4aaef3350aac28232a7189d5a8c7c5829f1d94ca6c50e829703251a4ba9cfa8eca435a2a8abd28673d28a08f71ba7e00a569e6f218a75718079c47eaba6cc71b49a19f9b2640221e97e578225b2335f95aa8d3a522aef893695de24919de191220cfa3ff08948ed4bb8236af7188c8188b62d571098a28924623e7da487c9f46e1a623ca8565ca0610c6a0a82fc2cae07156a6808d34ddfd4ef987e18f9f5f373a977b9f9251e983d1d79211365df7fc6a769d91bdd567d867415211dcb3c5487187d475c0fd8566ef5be05b6aa9756c5dcc0dac3ccbf69bedceda1b3307671902c1970e0c1646c4f0d8c4da3d61b8d2cd81723a85efe9e71767c10f5c3dc1f16b6b66059764ccd600e24f568f0525546306953a0bfd1489c03150ab85893cb93cb4daf5eb130bad454aac535524a0e9a47a26b41186b9b14491ade50c1b061417a2280ffaf46d3e5bcff8f3287893b36bd08e686b5b380af01cd9ca17634d86f68ccf2b62319f40f0c000a972e5f6a7cb2f40812b18f19ca5cce7d27cbdbac988b5dc24782de08b2f7e6211ded307db95d21dbd1e7470290d21a55c650627ea0716e7e93c54ba28c13738b8846dbb710ff8b16438e35ba0c775ed02ad126508ef97ac1ca526405615fb40e5f6a201ccba7c0000000 >>> (30*(i-863)))%1073741824
def b1_2:Bin:=⟨3700,4500,5855717,5411000,863,6183711,nv23⟩
def nv24(i:ℕ):ℕ:=500000000*min i 829+(0xfb21af5beb3e708fa6beebfe7efa89f98212f3e3ffc15f8768d93df9abb7f750eb83dad6f15f615848bd5c25ccf4c73b2bd066b6af3682443cacb38ff1f9d5c7c4f582cf07d9137beea198eef45c9bb8acb7bed5f1263b24080aebbe6befaba8237ea1308efa4e5f3be85d74a39dfbfb9e69e29b796ec094e4d5953f8fb7b97e30418f788607f0e12a0cff80e7a99df47c14f794e6a7dd5d7edf7195d8fdb6b889769bef5bd9721c0761caad5d771721759b9dafd569bf8b518d4a1d35b35834945b87d14601cf40e3d75cf2a4f5338684cdcd08464b2fd3b4ecae00c8b2726a27c8b1c5bb1e61a01c67d9387158530ac44395c70c91d03c203eaa70387f45bfbeaed2fa680cdbd73fd86f13283ebb23f0b2e7e7befb8cea116de881eab674264ed513ff4b41496eecb8bb93b1b0088ec1efa0faf468fdeb840079acd840baae7d3aeaa652e32a4a785aa7ed6a9a9abf2fba571078a90c47e2a2f015fa86b7b39a06aa6467c991039de0c82a7268d1e9b528ada682734698bffd065dd337a962808c65366bde9389c3da48e11ef90e53cf23e4294e8e3a8252338b57d8b89a1d628bb9e788d2a8f61dd39de8615a4ca12d389d8352a21207bb9498089ad35fc8bef07dbad245f144c8e7ada0c59e58557a77e70fc1d9acead74edd79dcdbb9d071ee6a6dc1b18786ee8ce69b58ec306bdd09a1a95367268cb21ed9cff8b065b31cf1909344b62950019840ea985f70d0a97771ce45c4693b96abcc6e59164e315defa6d55e004d9510a80a52a3bc3d440d6664f6178cd36f86974c193ed129cb9ab48cb12711c870a74576f7b10f2ac88421cf26901b6e3f3ebd0654f42b6b83b573710e6886d637eb881cd8cdf743479fcd8cafc16631029878bd12d772d855e28af1246f2a0250f4a0fa70b267973c092cb60322eac96484852081f5654947627bc41bbc17ec67b33de181c16005927af3147651304a8519c10cacbd83bcb86d0d1988442cfaff3096288941e138b705a5cee80f1533d01e35d3c0000000 >>> (30*(i-829)))%1073741824
def b1_3:Bin:=⟨4500,5000,5925411,5411000,829,6131332,nv24⟩
def nv25(i:ℕ):ℕ:=500000000*min i 795+(0x26526950cc90bba798f0b50d3173de1e61f97e0cc1f628a97fba2072f6aabf65db0aab4b902d8096d217512d03103258bb3f8caed0642958358192a55935a5341d734a3a37749416c5ad276f127a4d5b1db497a46799290e5832457b7de4715e9248aee4f590f4d39321153ee6407cd4ec7d94e138f44db0b1dabf0b63997e8bc6fa73288d82c2411a1f2676326d78ec61314008baff517167193aa2b02a984523cd5d89cd9eb312a573f2235bc04c42d223287dcba370ebca9621b7c5b6c32f81d385de1deb0ab8d0ce1367970422b4c4583d28341069b509a0b202814120d55781ba8c7f0265633202a8703c01066f47f96c91cfe181f29fa028cbbefa42dc7d67b8f8f9b47d4df13061cbddea3ff7b2dcee4f53b5d65e833a3c3cbdbf8d78e972a6f0ad89fddf0dde23b97c5cf769b0296ec0bbb79d5c0795ba6ce2d37442d4e2e7569a7dcc4cbf9393d3efe71e138a6e28ec1f9c2b3e053808ff7f6f7676c6ddb4c0e1b8f6f3fb6d046b66d02d2b2d8c91b8daf16fe5359334846a868b08d3cc4cf1a514f0e3451e6916801da0ecebec7a19af1ace330c788b6574f632c9a0f6a590ae04f31c2eeaf62df7d04c470c1f986422843073fc85603eaeaebf2957817ba7c3faf1f3f945d9256f8b9caf25170df99badc4cfbe5adaa506b455ef7565ea611ac64c3ab5817c592aecaa7415ac8c89aaff30e35549e322a9296db14f7b76129942be25271262ea366dcf143d3fa4281aeb674f75f7869d6ac21d37d04ee269907ea4c6f55b29757cb412b9effba5117274495d54d6912e20051f405ae2384349e464007d68aede59112b4a9621f157644317805c84973ea505fc2fb2058e3333fe3cefe7e2a4be4f9172df1ebadfeb3ca5033a77a72bc4ec05e011d1754ed395b2b98710dfae0dec87e69b6e4924360655ac6a5ed3f4d15f3d819bfc30732a68e366399d008c3ca4e9980bc8a52f3be11a5cbf0684b609dfb96525fa42bc6597855ce8d4ca81e1be94938d4e284601b24ec878c49a072b412cf569024bae37647acdbf08bc53319105c001212507ce407bc8907d585650f36cde81d84771a39354f206ec0b540d62843c19d9392431d97ee05ffe6de0b88e6ac162355282a68660451119c009a9f89d1262d1ca22e2118c41fa59207c5bd330e97b5341b468d9432b8bcf05dc374f0ac205061395e510234cdce03ed699406e1c66a0bd0222413b6ccc01f9566a02f6fe1203f54df003f69e600000000 >>> (31*(i-795)))%2147483648
def b1_4:Bin:=⟨5000,5400,5980873,5411000,795,6068081,nv25⟩
def nv26(i:ℕ):ℕ:=500000000*min i 764+(0x5a164252b404edaf67a9d2eace7bf38d9b22e4bb325c3d965c76532ca7a1b1592b4465b20bf283637de6d2c5becd0588f29fbb0caf2d960eb531ac07a3ad57e2db3faf6b33095e1e2962bac5a95d72920c8adf1a6d95b1f4b5eb4b122cd663cce3ac61a21d57f4d496ae47e9755942cf0aabd8ff154a34682a792689d4bb3d50a9074a5f512e1d8ea09733f53d9c4f2a7404a2b4d982486995b99cd2f06567a569c34149e3a71691e3fd251ffa4f9a384b6dd461292828a3410dd107f55da191ffaf42268bbe824effed009b84f9f925a513e20ff027a378a3cf0542e39d866b633a032b1a71f0197cdfadff29b6ec41b35ce29da697ad0f4cead1f0994be59f3182f66a60d9994cbd5544f971e43b72d227256580e2a14aba9ca194e646dd28ad697e4f1a113c99adb7592a44de72424952645feb8dc8763d099058af5f1f889e9e3cbd6c4474ce9e58e03ba9d1ada214633575bcc61f074f8ba5b8af1619ac5629cda04c4ecb7b2893eed191147c44220213db43b61af486cf96790c64e4061653258c27b4ebb8457ef1507717e1e0c6438e413c6eae81d82d47026dfd76025549f3ff994a77f5083ecfd5ac621f8271dcbeb2d8e37cc122c0f8383619edd9b1e3d68057d7a28f74af302643de362f0abc17cb0f7785c0aaedb678f9d8c028fbac2154c74d79e32e854cb61cdf206d3966f96f721eb9cee2ddae41c2f92dbb8068ba86f5b3b60dd517061b7d6395b6a0df316c8d48e6d7b05ce1ac89be3b536066569b506aed1fabb85a1144a3b3c612cb66ccf2b4cc1a249595321283245a50163c962b4c60d9e01890e3cab0bfd1bc60bb0c2cbfeb93117cbf6f42f34a1a15da2001eb9b425457045ec2ada41cca5a7e4e7ab36773f163a1f11ac0e4acf57500638ad059c9556d3b822a7332d554173564a68ebad149db77aa8d2db8d50d3e92aa002e8993cb962ba72d4b3f4d862dec99623e492f6da94a58287d14a2e0f4092acd2ad21f878323d296c646cb97fe8be2bb151459f96221d7d47435ed25085040b8d0692544a063402d3fe7c7c07e10d6ccf8a1adb9ea3e3fd3c66812c77092e44ea8827f1cdf6ced38db06dc6fed223cdc45e2f9b15deec3545608c68bcc1e4cddafca19473da331a5956861781b50bf4790817738c742dfbac1a5a1f3b98b08bb85959ace872a47aacc52b22ec8a1a78bb93bd06bf2689972a4b310008929b20891da37cb22c17674439bb99c83668ad8ff2641f1eef4d783bf264e87409dd08e058df91b13209434350a6c648527a0c13b75d172cf3b82c63b1e454d879c8a1ce224133cca80247e62484503e1088210ff20f42a8181c8521cc35076968620423e0b3e8f561477f5e824e31d7841a7a4e073082b60c56e3681497067820fb93e031884540421ee5c04232c400000000 >>> (31*(i-764)))%2147483648
def b1_5:Bin:=⟨5400,5700,6034815,5411000,764,6000688,nv26⟩
def nv27(i:ℕ):ℕ:=500000000*min i 728+(0x6a986a15d509c9f9a9b4edcb52955416a35c9e0d42deb39a7d9b26f4ea2e84e9b0ea7fd31862dba59924ab49fa2a1e9173664d1dc55e9a310be3b44ca7a9e86d942fd0820e13a04ebfb33f2cb14e7b6c06dcf0e69b59d5be45f393092ee6f48588cd84ae399a3e2d4b32e130fe6282b39cbe73c3f96fa086f2c46d25e552a9a1ca37e5d19392e3232567ee46474c44fc8781d53900b7c1b1e49bc0638f1a18c6a911778c66150b16f08b962a22f00c4cbbf2188a492db0f5fffce1ae72d0c2e0fd4d84c8936b079b35fe0b4459dc0e9856380d37cbeffa4e20dfb3fb08bee5f93b7cc68842f77f634deaddca9bcd6e79578a2cafeef2cd3a5da22bd0babccf6774693bdee6af138dc9122f1b8982283701ab89ede07d325b7af6b4b669479f6bb809a6d538998da5fd6d4b4309bf36741e516cc42cacd93feed2b1ee749562b8f166c327ac9581b6686afa31f875e1dc752b9e86a156f26293ad4ee4955970f3a2b086175d5c504d0aaf2062154b2f88ea701b3fd4936c97a88cc1b94fe44efa9d5c2d5d35db70ea61f50a34b056776939660bd223ff65a3a9e8534616ab1a89b11cdd0e65f06a12cbacb41187c4e7fad235cfa4edc59ea7f6f33c0b3772758b2a24e5fc2059c1bc8e136ef33626b4bdc64d16f0db9988275b31c3856260ead184bc97e8696ea9d592c832bca565f9d3ca76c9199442972b272deda24baac6ec91ee43f91903baf21c417ba40cce66c7c1e2ba8ed3aff71c45f35a35c68c8465fd66c8c0d175d16b3c6622a9843644f8d06b893c93ab110dd3aa1f428f4438ce10e866245350b545b2213c5eeac21c17fc837e4af305879a16080d0f240a10b3480804528ff7ba091fbeae013f1b7e4e7d729e4af95b3a91ef9fe74bd90da107a5acc6ef32685e1e32c5f73c0125b57738ddceecdd9e79d6907fa3a6c6803740cdfc6e6809eb5c9cc7bcb8d2a75e70d6dee8e00f9f49bce0847b733e9c16d96e6fed98ab779afccc79359034d26a4d0322d2f1fd11a29170033e78dd866f93dbccc45849d952ea62b239f9cb639ba094c585615187a48fdb0877d51603434ccbeb1a52d79f3508aed01cc75cc302fcb7ca61156c1b0962d13dc4159481328b0cfa4cd5e1bd962b52bf8d55c36ccaa9c17f054ff5dd7298cca39523516e0a29ffd7d41a930927c1ff954e9d17e89b6b2ced3335ebb25f262b04afb75e894231935249c262a41df6674750367a8cc7cd4515dbf56a244bd5a439b5ec48559533906f56d3a066b9f63fdcf3887dd7b460f7e89fd9e83ee753c14f91c7642f938e8b59dd9c9c5cdd384373786e9b2978d95c7651ab007073468663666e04c30c9dd37018beee9d3083d4925f1267a4ba37ec196c9151c2c95c1725731817caa6ca0914ce7bd7289e2f664f3d9ea89a7b5e012cf23f8249d20ae4736c3808a642cb10cb0e7d209297303f1cf3a87a2713b0ec23c3f1c7e948e36f0324069c418e8cb4adf018611a162eb081c0593b4108aa2641f143a28d8265de420488c8fa888b5f351009c1901df85ab837b8074066f9f770bcfe4b8157fe65426bda92044f2509078c92860cf48748159d75a8229efec033fcaec04563d4c04576c080000000 >>> (31*(i-728)))%2147483648
def b1_6:Bin:=⟨5700,6000,6083532,5411000,728,5910461,nv27⟩
def nv28(i:ℕ):ℕ:=500000000*min i 692+(0x7b938399f70080b3eda3a6b7da75bc6fb323f3ef627b6afebcf26ebd691beafaaf48aff5163087e996f623d1fa5dd7a17d341f3dec491e71814e3ccde3817970b16af2899a65e4608917c755bea78bc9472f11b7c4fe178ea0fc170754f7fd3f62ef97a23fde67201fbb393fff733f4aeee006309db2f86fbb4b8436f661a877ec578939d7d57de3adf3dc3f5871b28ea9e8139d45bb82fa6f12c2f4a4e904e8d674dbd0c46e439fb4716f3bb93f1e7005cf1cd117d4798413fe72cb89eae51d0d01c9447c63909aa7ff1d52978e32d3b77c55ecbdf88c3528f0d8c4e5e1318791c161a01780bd950efd6a498df2a7dc1bd4e09a3788b80c6ecf08d4dd189aefb924fb67702eee5edc22b1adafc4f19b4e74f9367a98706cb03f39d8d5ff4bb095cb535efccb9eb99742bd6a60743ac3121df562a1a66a7df4bad46cbab3a7b9f6fb4d32b3d695de81bd22a665ba330e0eb4417be3e8397259cfdf50e19e966a333ada494e710b4c0cd8bbb9599eb12f7317b50665e3ce29cb2fe307952f522327fbbd264b2db41c8cbff8f906396771e5c693e37df6c8c66045c58b884757149e200624539bfc3ece6dd869dc59f0ac1a01e108bb99c17210ff81a46c2b00c79c6dfc8925bbeefef8b7c9c906ef6b0bd5de84d2c4bc66ab6577868302ec7da1cdd3d9066b9d66b2172628e4ee22e004dbf28b3eb73e0afb6d2cbc46d7b84225aa2915eb49b954f67e2d19acd1a771594d9a5fb1ef2e47628515c6c2552c657f3b7b7af38f8675d13cd06b768e90d694fa12ac7914a7578f388eac562df55317162a9afa29551f796cea11d76b53c92ceea6dcc06b4c4d239295bf399d25c3b5aa4008b21469018368a3be8350eaaab1a11b1e8940c0abca7e93ef84f7488729e2c95573ad49cba729db00cdf1f73f9b1fd60734b6459e66575434c67f67998096ab32e849d0259ea6234ad9248394e9601d283fbbfe4d570b74945877191bfc23f21e7ba36409d7e8c7ad25018e8c9c651b7cade233bde74c61002988b4ff93114feabfa26b86eec46e25488809e2a30e6dc82e198d3c3c2c791d884ba621f07ca14f60c3c73a411c4cc3816180790113a3bdfec6375bf6c5a407dff45fcfa4a84cdf12aa783db7be417a93ba6cf36ec775e369e21bbfe7c77771ee50eec8079fdd5840363a40985b73a0ccb0e57fa9c1c779257b87e1521701977a4de6c6335b94960f36b6f5cf6c88ebd6d746b1f5aaf4cc834eb3d2e68ef2ec2d00ea0c99c7b7d6331aedd8654c457ec8c439a98ddd87131460a3061a034b8c16785bd7f1afb8af6c946a5deb00c4b9f88d817033eb6ad8e8e8f5a2cad9ab27758bd612865dababfa7856653ed8aae3ee7951f878a29c4d9d35294b7c4a33e551d42a430327d92e254ebb1b529b869261332b97b25e8f8c84ad86c2693bcab6d238eb9223f43af246ecac948be0a4bd13cd9d2a1faf5af42f7dea283f2823903e84b51ffd29e73efa04107bf24740f3deca11dfad8603af31e5873dff6a0e3b11eb9bf401ba36e32ea66bbb9290d35f4d719e8a67332ca35e863851cc8c2e959797d8c6ea2ea834ca5b3c9684b24f44e95c4635a2a7d2bb252e20064a19110d93ab7bdf26491ac84a755aa890aebd8118e1076220c01f841f6a5007fa84a08f6c20ff1dc5e0f03965deac6e7db4b8d45ad3a1976b72430c306785d2efad8b1ab4c8151e83c6280e1aa84bbc18d08eb373110bd45d81f4719243a250a286b733de0c52fc20166dff602869c99847eaa1e07dfa52a0d82ca54168a50d0241992103633f4c04857694048698d00000000 >>> (31*(i-692)))%2147483648
def b1_7:Bin:=⟨6000,6300,6141469,5411000,692,5807336,nv28⟩
def nv29(i:ℕ):ℕ:=500000000*min i 636+(0x98e36c7798d0670598b95e1e989f84f898836e929865741f9845d28d9824b69a980242c397de929597b9bcac9793d3fa976ce8a6974508a4971c402b96f29a0296c81fc6969cda179670d0c196440ad896168ed695e862ab95b98bd1958a0f589559f1f49529380694f7e5a594c5fea6949386a2946080fb942cf0e193f8d95a93c43d40938f1f4893598204932367e692ecd34492b5c656927e433c92464bfe920de28d91d508c7919bc07691620b519127eb0090ed611890b26f2290771698903b58e68fff376c8fc2b37d8f85ce628f4889588f0ae5938ecce43e8e8e86788e4fcd5a8e10b9f48dd14d4d8d9188658d516c368d10f9b18cd031c28c8f154e8c4da5338c0be24b8bc9cd6a8b87675e8b44b0f08b01aae48abe55fa8a7ab2ec8a36c27189f2853b89adfbf989692754892407f388de9e798898eb858852efb3880cab9c87c61fd5877f4cf08738337c86f0d40686a92f1786614536861916e885d0a4ae8587ef07853ef67184f5bb6584ac3e5c84627fcc8418802983ce3fe58383bf708338ff3782edffa782a2c12a82574428820b890881bf902e817359fe8126e6d980da3720808d4b31804023697ff2c0237fa521b97f5748857f0934dd7ebae7187e6c5f8b7e1d9e897dcea4647d7f716d7d3005f47ce062487c9086b67c40738b7bf029127b9fa7967b4eef607afe00b87aacdbe67a5b81307a09f0dc79b82b2e79663069791400d178c19ca7786f0051781c160177c8ddfb77755884772185e076cd66527678fa1c7624418075cf3cbf7579ec1875244fcb74ce6816747835387421b76e73caeef47373dc07731c7ee172c4d7be726ce6d87214ac6871bc28a771635bcd710a461270b0e7ad705740d56ffd51c06fa31aa36f489bb46eedd5276e92c72f6e3772016ddbd5cf6d7ff2cb6d23c9286cc759176c6aa2c96c0da66f6bb064386b52dc556af50ef46a96fc446a38a47469da07b1697b2629691c000968bc957e685a6c1867f7f91767953c92673236a166cee759666b4ed166076d1e65a34256653ece8f64da11dd64750c55640fbe0a63aa27116344477e62de1f646277aed66210f5e761a9f4a96142ab2f60db198b60733fce600b1e0a5fa2b4505f3a02b15ed1093e5e67c8075dfe3f1c5d946e8d5d2a566a5cbff6c25c554fa45bea611f5b7f2b435b13ae1d5aa7e9bc5a3bde2e59cf8b815962f1c258f610fe5888e943581b7a9d57adc51a573fc8c656d185ad5662fbdb55f42b5d5585143e5515b68854a612485436278953c5f65553557eb852e4c0bc5273bc6b520271cf5190e0f2511f09de50acec9c503a89364fc7dfb54f54f0234ee1ba874e6e3eeb4dfa7d574d8675d34d1228694c9d951f4c28bbfe4bb39d0d4b3e38544ac88dd94a529da549dc67be4965ec2c48ef2af44878241e4800d7b0478945b047116e23469951114620ee7f45a84672452f58f044b625ff443cada343c2efe24348ecc042cea4434254166f41d94348415e2ad240e2cd1240672a0c3feb41c43f6f143e3ef2a17d3e75e9853df8ec5a3d7ba9ff3cfe22763c8055c33c0243e83b83ece93b0550c83a866f873a0749293987ddb039082d1e388837753807fcb737877ce63706b8033685ae1036045f0e3582cafe3500f1e2347ed3bb33fc70893379c84e32f6db0a3273a8bd31f03168316c750b30e873a730642d3b2fdfa1c82f5ad14d2ed5bbca2e50613f2dcac1ab2d44dd0e2cbeb3672c3844b52bb190f72b2a982d2aa35a552a1bd76e29940f77290c026e2883b05127fb191f27723cd726e91b76265fb4fa25d60961254c18aa24c1e2d2243767d623aca7b42321a269229657f3220ac84f217ef37a20f2d97020667a2f1fd9d5b41f4cebfb1ebfbd011e3248c31da48f3d1d16906b1c884c4a1bf9c2d51b6af4091adbdfe11a4c865a19bce76f192d031b189cd95b180c6a29177bb58116eabb5f16597bbe15c7f69815362be814a41baa1411c5d8137f2a6d12ec4963125922b511c5b65e11320457109e0c9b1009cf240f754bec0ee082ed0e4b74210db61f820d2085090c8aa4b00bf47e700b5e12430ac760220a306806099929e90901a5c30869db8e07d1cb42073974d806a0d8490607f58d056ecc9d04d55d71043ba80203a1ac4803076a3b026ce1d201d213070136fdd0009ba22600000000 >>> (32*(i-636)))%4294967296
def b1_8:Bin:=⟨6300,6600,6213066,5411000,636,5622715,nv29⟩
def nv3a(i:ℕ):ℕ:=500000000*min i 559+(0xc57404e0c5613999c54a79e5c530f47fc5153a40c4f7a30dc4d86af0c4b7bdffc495be36c47286bbc44e2dd5c428c62fc4025fb3c3db0821c3b2cb81c389b474c35fcc71c3351bf8c309aab7c2dd7fa9c2b0a12fc2831523c254e0e9c226097fc1f69388c1c68354c195dceac164a411c132dc55c100890bc0cdad57c09a4c33c066686fc03204b6bffd2390bfc7c766bf91f285bf5ba71cbf24e744beedb4fdbeb61231be7e00b7be458252be0c98b3bdd3457bbd998a3abd5f6873bd24e19abce9f715bcaeaa3fbc72fc67bc36eed1bbfa82b6bbbdb944bb8093a2bb4312ebbb053834bac70489ba8878edba49965cba0a5dccb9cad02cb98aee63b94ab953b90a31d8b8c958c8b8882ef3b846b524b804ec22b7c2d4aeb7806f84b73dbd5db6fabeedb6b774e3b673dfebb63000acb5ebd7cbb5a765e8b562ab9fb51da98bb4d86041b492d055b44cfa57b406ded4b3c07e56b379d965b332f086b2ebc43bb2a45505b25ca360b214afc7b1cc7ab3b184049ab13b4df1b0f2572ab0a920b6b05fab02b015f67bafcc038baf81d29baf376412aeecb854aea1cfc5ae56aac7ae0b49baadbfacfdad73d4ecad27c1e4acdb743eac8eec53ac422a7babf52f0caba7fa5bab5a8cbbab0ce67eaabf07f6aa70f172aa22a341a9d41db0a985610ca9366da1a8e743b8a897e39ba8484d92a7f881e5a7a880d9a7584ab5a707dfbca6b74032a6666c5aa6156475a5c428c4a572b988a52116ffa4cf4168a47d3901a42afe07a3d890b5a385e9f9a332f885a2dfbc98a28c3671a238664da1e44c6aa18fe905a13b3c5aa0e646a4a091081da03b81009fe5b1869f8f99e89f393a5e9ee293209e8ba4659e346e639ddcf1509d852d629d2d22ce9cd4d1c89c7c3a849c235d359bca3a0e9b70d1419b1723009abd2f7c9a62f6e69a08796f99adb7479952b09d98f765a0989bd67e9840036697e3ec869787920a972af42096ce12f59670eeb49613878995b5dd9f9557f12194f9c23a949b5114943c9dd893dda8b0937e71c6931ef94192bf3f4a925f440991ff07a6919e8a48913dcc1690dccd3790793c9a9015664b8fb14a5e8f4ce8e58ee841f48e83559d8e1e23f18db8ad048d52f0e68cecefa98c86a95e8c201e168bb94de28b5238d28aeadef68a83405f8a1b5d1b89b3353a894ac8cc88e217df88792283880fe8c687a66ab6873ca86286d2a1d78668572385fdc8538592f5758527de9684bc83c28450e50683e502708378dc0a830c71e1829fc4018232d27681c59d4b8158248c80ea6843807c687c800e25417f9f9e9d7f30d4997ec1c7417e52769e7de2e2ba7d730b9f7d02f1567c9293e97c21f3617bb10fc67b3fe9227ace7f7e7a5cd2e279eae3567978b0e279063b8e789383627820886677ad4aa27739ca1d76c606de765200ec75ddb84f75692d0c74f45f2b747f4eb27409fba873946613731e8df872a8735e7232164a71bb76c2714494cc70cd706d705609aa6fde60886f66750d6eee473d6e75d71d6dfd24b16d842ffd6d0af9076c917fd26c17c4626b9dc6bc6b2386e26aa904d96a2e40a469b33a476937f1c568bc672068409a5c67c48b7d67483a8466cba775664ed25265d1bb1d655461d964d6c6886458e92c63dac9c7635c685a62ddc4e8625edf7261dfb7fa61604e8160e0a3096060b5925fe0861e5f6014ae5edf61425e5e6bdb5ddd347a5d5bbb205cd9ffcc5c58027f5bd5c33a5b5341fc5ad07ec55a4d799559ca326c5946a94a58c2de2f583ed11957ba82085735f0fc56b11df3562c08ed55a6b1e8552118e4549b3ddf541520d8538ec1cd530820bd52813da651fa18875172b15d50eb082750631ce24fdaef8d4f5280254ec9cea84e40db134db7a5654d2e2d9a4ca473b04c1a77a44b9039734b05b91a4a7af69649eff1e44964ab0148d921e8484d569747c1490b4734f93f46a86731461b92dc458e7c3b4501234c4473880a43e5aa7143578a7c42c92828423a837041ab9c4f411c72c1408d06c13ffd584a3f6d67573edd33e43e4cbdeb3dbc05673d2b0a533c99cca93c084c643b76897f3ae483f43a523bbe39bfb0d6392ce3373899d2db38067fbb3772e9d236df111a364af58c35b697223521f5d5348d119f33f7ea793362805d32ccd3433236e32531a0affb310a39bf3073806a2fdc83f52f4544572eadc18a2e15fb872d7df2452ce5a5bd2c4d15e72bb442bc2b1b2c332a81d24529e834e9294e541828b42fc92819c7f4277f1c9026e42d952648fafa25ad84b72511cac32475cd1523d98ba4233d066722a03d55220330652165df8e20c84ac6202a72041f8c553f1eedf46c1e4f4f821db066781d1139431c71c7da1bd212321b3218421a91d9ff19f157601950905a18af84e2180e34ee176ca07316cac7661628a9bd1586476d14e3a06b1440b4ac139d842512fa0ecb1256549211b2556f110e11571069883e0fc4ba190f1fa6db0e7a4e790dd4b0e70d2ece190c88a6030be238990b3b85cf0a948d9809ed4fe90945ccb4089e03ed07f5f587074da17606a507ad05fc281f055302bf04a9978003ffe6540355ef2f02abb20302012ec30156656100ab55cf00000000 >>> (32*(i-559)))%4294967296
def b1_9:Bin:=⟨6600,6900,6303086,5411000,559,5312092,nv3a⟩
def nv20(i:ℕ):ℕ:=500000000*min i 429+(0x8e936841c7450f08a39fb83071ce48b268e6493eec72afb94e391a33771c6cd58c8e25a1a4470a1f6ce3809358d1bdface78ddce1e3c6e4bb3d636d6689f1b42a44d8d8ca32346bbc8a6e358881bf1a98a7f38d362f10c68fda4ba34239cd919e392c58cda5d66466152b0a32aa8d411924b21e8c79c85e46307970a311f6895185cff438c14e4b9c5fd855ea2f83cbb3178d3cf08bac0e8145c8a20e22dd9014516b6083a8b3f90714591f31ae2c20192315d7e3008acfa8a9c559964522a59f78114f33ac68a5c8bc4451fa4d7228875f1714086d5589e666f7c4e434a0e26a8f8671317cc17896d619fc4a758ace24bf56e912219e7a88f19e5bc46921c5a22cafcf9112623c788733be844299edaa20cc5ec51025948187f255c5c3e8dd4fa1ec3e4a70f202380876f04bbc3a6e93961cb1ece70e15fec686e95f404363cd9021a96cd410d075037866179ccc31f945621872d4050bf43e2185d7671f42da46b7e1646490f0adcebb6854b3875c293ed28614116ea309c1797284bcfdbcc24c8f76611d4820508a20563842cc5b4c20434dfa0f8fbc19077eab79839a9e15c1bae42160d4351d3065785b8830693a8c170a38460aef74a9052cac748270b265412578eb6089452e903fe367481d9058040d969daa0632180902cc391e813f9783408c7b82603c8eceb0196c89480a47259403eb2c5e0158f817005df7d680079f5f3ff014421fee25df2ff21d8d47f69276e3fa0a4549fc6540eefde27c8b7ec912e73f50671f9f9e1c1b0fc9ff3197e2769bebeff608fdf757ff34fb5a4bc87d843380bead945fdf4c816f2fa1195267cdf71fa3e5afac1df2315532f8c522e37c38aa0fbe074fa11ef91c494f7743fa87b8fab6a3db28a015ece966e0f61ef9497ae47ce2bd5cad461ea3856eaf4c55d0e7a37250b3d05bcafde77eae74f36777b77987aa33bcadbb5e9e4bc863ef205558578d6126dbc54ac53de1f1f61cf09f024578226390bbfa9273ddf1f14f4ef34894e776ca33b3b9f70875dc43f8dcedc5f59276b4d6d9bb43493e9d960b720ec53519e75fb03a63ae61f305d675644aeadca7a0753f2eac3a87f4dcdd3821430e962016d74815ccbba28ccaedd086d9fce7e3688573c192ba39c8a8fbdcd83c834e660e61872ffd506b9678c06dca78f0c8e4da830b723c2819390577fedc766650ee35047f87176903738a1e9ee1c443da60e1bbf0e670aad974b83bccd21c110e424e0216f566fdd159137d4a9611bdd5bd14de82d6436f0d465e376c80809ba926c46dce0292c6e3b6d94b7035309db746f866db396b596d678cd2b69921c91b3f367c0d98e9fe66c91a5a0362ded7e9b097c03ed7dfc9ba6bb9b96ab5c1b6dedad34076cd62ceb916adfc98ab5547e931a9c84280d47607fb6a03d742b4e6453a1a654765ad2bb215d6925e3c034770b681a2d8a788d0fc39f56845f01db406d1a799f54da4ccf3953da6763fd613395987959bc91296cd7270fa66800c7d3323605459835540ccba7931f659a1e51b2b029a659499a20cc9d8bbf064b233aeb23bf4d4d90f5ffaec805ecf063c84d5131c6c23c98d4a6fccc62f278362dc6be6b150923258996f4f6c4546ce961ee900bb0d96502185db9182c275be4660feba4d30613af0982184780c0931c99600ceb282fe8143a17e4d18cabeac88c95f19230baf6df11497a7a06fabcc2039b5e2362572ef2d1ae1769f1378bad38dbc5d2ba95d2e76b62dd72bc3f6cb8e127b85c31f85fadf99eb356ed18bc6b6ead2025b364f95ad7b8b5816adef942b4f08cf05a38af26acfc7c2e566e48868b2f258c05939172e2c7c7142562e2398eb0f03596583787bb2bfb6a99d5ed80cd0aeea237a573400ce2b79683395ac6021cace0225d562e825d2af66a08d56ac1930aad2321755270c502a72700c5528a5192a8c05267541d9e84a9ed7a2b94e60aaa6a6aa82f7531238cc2967884d14a2f2394a490c3575204daec28e09a52d45f5bb5ca27312ff50f5849da858b017d41b470d2a05171554fe43590a7cfc97253d6b42969e2bdda34ed0ed672745e6325391a2f209c0257204dbbabba26bb0622934c134bc99d4dceb4ca47016a62f290853060518697a36e0e4b8b39ff25a24ea392bf78374956e097e4a7008ea251476ae12786c84c9334ae184952dc452485a0dd9230e1dae90f75aa84833b37223f5cce151e8d810c8eb60de247128dc92364fa6451a04efb28c70c66445ef6a96a2d3290b5157466bc8a2782ba44ca491da2405876910dbe32287da415943a3289621ac8840d0c3b61b0858900a3427a082f2117b80050792df0c8333bee5414ee70ba081e745502e257ae80da7a564021c4451feb159acfe29c7e47e7d31183ef29eea1f5342878f9692bdc7c1be13c3dc176001eba6d8c4f4a07f8e79b688ba3c8e48809e2096250efcfbed4774d257a3b59155d9d85bbc90eaf6e55a74dfb54c3a21db7c1ce9ddea0e615eea4726e35ed38e899b81c4cfbf44e12cd60c6ff8a50637ad4ee39baf154fcdc3b96c86d7f002c366ff9c69b10295f0d7422be06b0144dd3530991d1a70377f0d2409030687f708333ef2b9999cf3f074cd36be6c65f9807332abafe4992d3f4b0c824b124636f71ef3166249b988a3797cc30a62b860e14221301e885217e62735cbde7cd605e4eee222ed4d99097410d684b8bceb2a5bb872f22d8916d5169ae96c8b389b5f8591dcd7c2c3b3e9295f3ba7acae4e2780567efa982aeb4f32954b7fc68a90a395253dbf7062999471194a2387c8a3bde4cc5134bf712845248293f7e3c509e6923224e89506d26eee5cd134c80c28990bed5c4bd9a6782596892d12a00e91493a63c544925bdfa243c0cd391f28c4888e3808b8466d934522df6ee71143f8fa088c14b0843b122912180ad80909453b108341fb9440f06802201fc6af0fe39b7347dba127e3e2b5fa31ebcb8750f31cf40c782987ba3b6205671d5780c90e7eee13072905308389455291bf01d950dcaf6dd86cee6bf835c24aab1a868cb80d15e88e86743c9f032ebe198191acc038c5fc20d06190641a3011157f17acd93c0ba8823985bd4316e2d31e1d7163cb21a8af027ef4560f28b82a4e41ff14ca544a0a36b201c5041408a2766313a1355bd69097c1f3ec4a6a6f402479aaae11deeb0808c06e6cc448aab042188a9691065daaa08039e4b83ea1e9c41e93285c0eea89c38745ad93838b021381b99225c0d6cf5bc06869af6c32b546e0189a92210bed1bec05c6651fc2cb15002159772470a6af99d85050ab1c26a431a8128fbd4c08e68c0c04428a484208de0a00f836d8f075fd063037ee27741a6e517c0c727d5105d6c3bf02ba11cb41445788e095ce6b3044b632c81f416c840e1349e60642a3b602bdaba8812cefeac07d7b9580323ae3a012d9a1e00649ba680192ba7200000000 >>> (33*(i-429)))%8589934592
def b1_10:Bin:=⟨6900,7200,6432432,5411000,429,4622383,nv20⟩
def nv21(i:ℕ):ℕ:=500000000*min i 122+(0x2396ec7a68e5719cd639462def8e4b5095a391231518e3d5418638d6d9ed8e2dbe35e3895ce2d8e1cdd15e385001028e0ae1956380613cb8df7edb1237b87af58de41aaca37678f328dcf7c2e6371396c08dba2204236bccadd8da41936636635b428d8d6cbce3607706e8d7625f9a35a92d458d5e4d0e23548b0318d45e91be34e614008d2d00726348170858d1398b36341adb188cf9b6efa33b266fb8cdf5fbc2334825a78cc49744632dc270c8ca961586326e79c68c8dc178a31ff2b498c71bae06318e48028c55508da311bdb7a8c388547e30a7f06a8c1b5ba5a303290d48bfdd612e2fbbc6188bdff6d422f4398ff8bc1c00aa2eca11cd8ba333b7a2e4f384b8b8453bf22dd313d38b6521eae2d55ab5a8b459fec22cd705788b25cf5e22c5728718b05b1c7a2bd61a378ae5489be2b53e0758ac4953d22ad080928aa398fce2a4bffb68a82551de29c662cf8a60cad52293fae978a3efb4a228b7e7928a1ce797e282f121689fa90cea27a5324d89d7f7f36271a4c3789b51e012268e63ac899203e9626017c62896eaa952257399ea894b12e4624e4bfb589273dafe2454f11689032bc8223c4314188deddf6e2332834f88ba54ff2229fea408895919da220c68f988709488e2178024b884b5e71e20e2b8ed8825f0042204c8f82880049e561fb5889987da6cb761f1da6ae87b4591661e84ec29878e0f9a61deb5b62876790d721d50f69e8740dd5be1cb5c0148719f5b461c19b9ea86f2da68a1b7ce63a86cb8bfce1adf470d86a40af1e1a40de5f867c57c4e19a1ae1f865472f021901b830862c5ceaa1860fe6886041628e17bf829485db9f1ca171d467385b2f833e167a4bbb858a21db215d6941685611c7b6153221258537e87c2148ce63b850e7962a13e6a01384e4c582a133f47a484bacd4561296de9084909111e11ed666d8466114d21142e0cd843b4e5a210974f3684104899a0feab32883e5006ae0f3d0e1d83b9762b20e8e6186838daa3620ddeaece83619ce560d2df75983354e9120c7c3c838308bf9020bc97fa582dbf03720b15c20e82aee0d960a610509828191c8e09ab49db82540356608f491c4822635d0e083cddfd81f82986207842fba81c9dec2606ca882a819b55d0a060fe877816c8efb2055451c6813d8a8a20497c537810e48c5603da43e580dec9f2a031bcee780af0e57a025c6750807f1637e019c0e2d804ee1d6a00dac487801e7175600188b647fedc5551ff5563c57fbcddb59fe914ea77f8bbad5dfdcc4d057f5a5cf3dfd065fd37f28c44c1fc3f88037ef6f11adfb77c6847ec4e39b1faaf1c407e929c075f9e58a1f7e601a98df91b11047e2d5f87df84fb1d07dfa6b0c9f7836d607dc73d5d9f6b6448f7d93d6b15f5e838337d5fcc561f515ecfd7d2b1acb5f442abf37cf62bd65f36e756b7cc0ff8d1f29949bd7c8b96049f1c3293c7c55ef515f0ec14387c200b879f0140b007be9eaba1ef3b0ddf7bb38cfbdee611d207b7cf25eded8639097b461af49ecaa61df7b0f06ce1ebcd97e57ad7b5fb9eaefdb5b7aa0288d1ea112c807a685e91de9318b907a3058189e850f8c479f8152f5e76f745379bf95e39e68cfe747986da431e5a9975b794de25a1e4c53f397914ae351e3dff63e78db3ddf9e2f9bc9878a191649e21292727867a8cf5e12a77f7782d84299e0416d4e77f3237d5df57729e77b886d3dde6c880c777dae365dd80adba774299acddc93e3c87707493f5dba62a5676cbbcf5ddab78182768ff4d71d9c7e9677653f0e9dd8d7621f7617b1349d7e5ebc275db35bcdd6f38667759e7e885d600322375618b9c1d50bef0975245cfc9d416bd2c74e6f2ae1d3209c9a74a94cb49d2298d63746b6b139d1318f94742d4dcddd038a33973eef4e69cf3ec85c73b0605fdce43ff047371903b5cd48473a7332847b1cc4ba10372f33d1fdcb4e0c6272b3ba2adca4f895a7273fb9c1c95017ec72340173dc84fb81971f3cbb21c74e69dd71b35a561c64c2d377172ad5edc54902227131c4cb1c444e89870f0a0995c33fe09270af40c75c239ea06706da552dc13304eb702bce395c02b31376fe9bb77dbf226edb6fa76d0a9be18bdca6f64e2ee5bd0e1df56f221d1f1bc028f4b6edf1b985baf611ba6e9bde555b9e8a52f6e5865515b8da49946e14b0869b7cafed46dd0bfefdb6bac4d86d8c93871b5a99b886d482b461b49782c96d0387261b3847a816cbea7201b27082926c798b2d1b15b9ae16c3433459b045c34e6bee9f619af2efbb96ba8cf78dae1744006b62c3831acfe9c026b1c7b775abe5039a6ad5f74cdaaca7aa46a8f36f9da9af00f96a483a751a89296726a0101b3da7753ae669b98cac5a656ee2b6971db53da537b0176929ed9f5a417807c68e1c3839a2f65f2e68995cf55a1d44bfd6850b9e85a0b146ba6807da5099f8d4f3367bebe2199e6865366775654ed9d42888f672bcfcb19c1bb90a66e1fd88d9af3f6706697ee7a999cb408a664da292598a19720660319c219776f9f965b853fb1964b68da656d512e9951ee3866522114d593f169c064d69447d92c2fb4a648ada0e5919397e4643ee290d90633f4e63f2adbf18f31f14563a63b8858dffad8763598bdb98ccc73ce630c9ea798b9843d562bf73da98a631d5462720b629892d00036224652d987f5eb9a61d68129586bddfce61885f42d8584dc536139ff671844ae0dc60eb61825830fed1a609c8581181d400be604d6b4f580971b775ffe12d897f593cf45fae7c0897e1a64e15f5ea6c9d7cda92e95f0e930757b99c6b85ebe40ab97a57fff55e6dafa0979153e495e1cdfd0177d1815a5dcbd1235768cc8cd5d7a8383d754714475d28f6da57400636a5cd72b0f572b8b5d75c85200ad71700b2e5c32d5b4d7026630e5be04bf4d6edbbd155b8d82b1d6d9018de5b3a79d316c4376055ae7313ed6af5d4225a93a8db569a732cf5a3fe08e9685791a159ebd83dd6706f02f59978fce965b54e0c5943072596462aacb58ee3e275630f05fe589934b8161ba5f355843eabb96064b5fe57ee601595f0e09e7579894a8d5db65a7b5742885855c5da74556ec3b0655b03efce5695ac95159a9339d563edce65584d723955e7cbdb556f0ab265590795515592dde85538e534554340a0054e10f59152d42eee5488f7a3551734c3154309df295011614753d8022614eae6dac537f241c94d4a70d9532603b454be56a4852cca0cb54a7f596f5272fb3f549183dc5521912ed547b016bc51bee7b214646e3c85164796a544dca45a5109c7f21437157e150aed32494204fdca50539add5409795814ff81ef6d3f291e704f9c5f4b93db998014f405bb593c49019a4ee4140e93ad75aa14e87882f53964a2794e2ab7f0937f0d8844dcda32ad367bfc234d7049b5d35060cb34d12ab68d338f09924cb4c81ad3216f2194c569fa21309dc5a24bf831d4d2f2383844b997e8852da82b144b3a8591d2c2bbba54adb46c612aae348a4a7bc1f91292f95114a1bf6fe927afdc8949bbe5a9d262f0a3d495b8dcd524ad1d7748faef3b5232a157f489a09c5921a5f19a4838dd3d52020b10e47d7697351e9a531a4775ae3791d12d6ff4713ab5991b8a3bfa46b160a8d1a008147464ecdf391875a61f45ebf308516e9a9ba4588cfb45155c8b4c452563c4513ce4a0744c1af04d123ee51c445db141d10ae5bba43f96a4690f1cad0c4394d9dd90d89d83c432fffd110bf5dc7142cadbea50a60b8d042656df2908ca6c7b41ffb5b210732f6934199b2f05059a563541336574904008a7c40cccd055026592804065e968100c96d573ffeba620ff2c1a153f973fb80fd8d97ca3f2f792d8fbede5853ec766860fa4d02503e5f07838f8aaed333df65be80f707a5363d8d63750f563295b3d241dea8f3bd78a13cba8b084f21692083c50aa8d4f06e74883be67c37ceec51f193b7bffc50ed1a90ae3b1134f18eb6ec83a3aa61b79ce9c1c4aa3a3ab3184e81384e939cefb87ce66407e03962f4820e4b34c7338f69dbf4e30151823889f6f78e14e15ec381cffe20df99988c37afb834cdde3d83837421fa54dc2cd3c436d435e80da748a013665fab08d8baf9bb35f76db14d70021b935888e9c0d54400c235195d21cd386959734a9d8f28d1c7def6343a01bccd007db9833c9d72ecce468a33335958f54cc83e97832e886bc4cabff8153277602e4c8fab4b33205e4f58c7341df7319414ba8c56c32833121ef254c3a2f0f330af73dc0c1d857de303ca2840c00c65d82fc97ac20be3f19712f55fc394bc7071332ee2268b4baa06ba32e6df9594b8cf07422df974428b6fc428c2d8496e58b5281bf72d0f60df4b35291f52c99d1cb4b17ba2f22c23e9444afa34d562bada6e38adc98f842b370a40cabee67d62ac012f20aa11d4a32a48c08c4a833d43c29d112a34a65464ed295908c90a47384fb28e0a28e4a29132a52867df818a0ad6c2327eebf30c9ec82faa2775412789ce17b6426fb64f049af94d7926812a13c990fa40726069019097247d27258b9684c9537d6e925103cdac9349af592494829cc915a04792418674a88f68d445239bea6208d761cb1231f0b5f88b81dbab22a1c9bd0898c0f15222424f288794b4ce21a61c768859bcaa82127afbc883a14e7120a8de37081a53deb2029a75547fa796d11faa0a8547da856d51f2a0731c7ba77b9f1ea99cc4079a502cd1e28caa2477a0e9f61da790310759b2ea41d25ecd187393ce591ca3dfe30718ac68d1c2168c206f8014ab1b9e86c846d73b6161b1b394cc6b65a8231a977fa3c6955e81f1a13591ec67447349198ec50bc653146d31909c2b64631c5fe51884516686105bb9a17fe706185eed56ff17781ee945cd32f1616f15c3c05ab740d0166a279485899891215e2802a8567a04b3155a653185458b07a14d1d5d98523589201448d14f050108b4e13bf56ba04de9b39c1335653ec4bc0fe9412aafbfd4499668ab12201a10c4769ee481194be910453b8bbf1108e8904430b3d50107c971c840d8ff2a0fefc93ec3ea4cd660f627dfb03c6ea40b0ed4b45043a367f0a0e466b38037fc5a3d0db7a1a6435c0316a0d28568983382003f0c9888ca03141c2510c08374a42eff731e0b7760e6c2cbb0e0a0ae6047502a748e5f0a5420c44282bef4c09c1b49c825e12be2092ebebe823943f15089b3de38214523bd080730bdc1ef3d490077295f6c1ca04c2706dd6c3041a4a84f50647b202c17f2794b05b165fe815982359051a86aa0133b7d2504831282810dc808f03eb07fa80e7b274e0352657b00c176af002b92961409b144d4021f520000748ae2c0184dd9d804dd9ffa00e9ca7400270130d004e16b0c00000000 >>> (34*(i-122)))%17179869184
def b1_11:Bin:=⟨7200,7500,6663449,5411000,122,1918148,nv21⟩
def nv22(i:ℕ):ℕ:=(0x2ae55978cab90da162ae2d6d07ab8532142adfa054aab775e16aadbf5b27ab67f6012ad7f0f93ab5746f92ad3a125cab458139aacf102caab32c64eeaca453c7ab1f2f286ac545ce1ab0acf2beac01636baaf5b5f26abab9fe7aadff0596ab534170aac98934aaaf86ffeaab289c66aa9b4e01aa9afa15aaa3bf97faa82e12bea9da8cebaa6a4543aa9771fcbaa512bec6a911c730aa379a25ea8aa961baa1d9475ea8419dccaa031ef9ea7d6edfea9e83d756a76a951ca9ccf35d2a6fca06da9b143e22a68d1c37a99531f82a61c13daa978c05cea5a991eca95bf19f2a535a050a93ec822aa4c04844a9214623ea4499274a9036dbd6a3d1870aa8e540e9aa3582db5a8c6c186ea2dd8db7a8a7f158aa261adeea888d20a6a1e494dba86965322a16648ada849ac512a0e6cf42a829a8d62a0662e33a8095c1ee9fe46ad5a7e8c778a9f618a40a7c7ec2229edd9151a7a6cb4ba9e5884b0a785661929dd268d4a763bda229d4b4205a741d2f369cc3145fa71fa70e29c39e3d4a6fd3aeaa9bafb430a6da8f76e9b24891ca6b7a598e9a98661da6947e2de9a0b4e9aa6711a0ba997d45d9a64d79ffe98ee4f04a6299ed22985e6d2ba6058942a97cda342a5e13a0ba973bf427a5bcb1e1696a9629fa597f172a9615f15aa572f96869581a2f1a54dca66a94ec79eba528650ca945678bba502c9f4a93bfa1c1a4dcf9b4a9327f74da4b6f4dea928f7b9fa490bc00691f630e5a46a4fa3a915c193ea443b04e290c136bca41cde82a90258b62a3f5dac068f891925a3cea582e8eebe1efa3a73f4328e4de79ca37fa87668daf2bfca357e18f68d0fb0d4a32feafe28c6f77dfa307c52fe8bce82cda2df708f68b2cd343a2b6ed84a8a8a6adda28e3c75689e74b2da2655dc56894375bda23c51d56889eec0ca2131904687f99dc9a1e9a543a87534a12a1bfef41a86abee1aa195f75fa86038b61a16bbdfca855a235fa1414375a84afb785a116882668404493fa0eb8c68e8357d9f0a0c05094a82aa6af4a094d500681fbfda3a0691a012814c934da03d1fe9e809c2d3ba010e70ca7feaccb39fe46fb9a7f3872f29fb7ba3fa7e8521319f8ac6ec67dd0d8a59f5d960c67d1b9a7b9f3027ea27c6567dd9f027ccfa7bae41ef9ed4950527af629d09ea670d1e7a3d209b9e78107be798327659e497447e78c83f3f9e1a9c79e780c69379deb89546774fa6559dbc3b18e7691f79c9d8cb208275d35e0e9d5cee61a7513daa79d2cf064274536e609cfcb84d673921a2d9ccc4659a72cfdefe9c9b9ac4e720cbdc19c6ab5c9e7148b7609c3997a2a7083ccc19c08408866fbdfec69bd6b0b326ef74e4f9ba4e85aa6e2fbc389b72e7b526d6749599b40aef8a6c9df68a9b0e3e5aa6bd3c49d9adb960f26b08b4619aa8b649a6a3cc6a49a759f3d2696ffc2f9a42511ba68a255ca9a0ecc16e67d3d43999db105f66704783f99a71e25a6634429a9972f598e65633407993e96e7a64914d3f990a0240663be8efb98d537d0e62eaf9f098a037c6262168ed1986b024c661414e4d9835978f2606b391397fff7b9e5f944fce97ca22f765ebc932997941971e5de403cb975ddb52a5d0aa259972768c2e5c306f7596f0c1eb25b556bc396b9e6f365a7997df9682d8032599cf468964b9541a58bf81f996141ed5257e1412a95dc74e3a5702329395a497932562256cb956c8708a5541ae6495344368a546039ef94fbccd76537df9fe94c32378e529aef1e948a4770651b719dd945138e0e50d27ac59417f7ece4fed125f93de84b6a4f06e13493a4df5fa4e1fe7c9936b080964d3826a29330fed464c4f9e4292f6c3e1a4b664f2c92bc575124a7c39de9281b942a49915ed89246e9d5e48a5be96920be929647b9599491d0b75c646cc304c91955174245de25839159b3da644ef4385911de076a43ff8a6a90e1d74e6430efa4a90a59867e421d933a906923c7e412b554f902c797364038409c8fef996f63f4455338fb283c023e4f93268f753869a3d59fa838f37b76fa3c638b598efa00d563b6c45b48ebc149de3a7429a08e7df2cc2397b37288e3f9b62638816e548e010e62a3786cf2c8dc24bcee368b59b78d8353a86358f0dfa8d4425f0a3491ebfa8d04c2a8a3393f3ba8cc529d0a3295253b8c855b6923195807d8c455771e309505818c051deae2f93b4448bc4aed362e918cc48b840a2a62d8e8efc8b432fef22c8abae88b02201fe2b8610818ac0dabb22a808fbf8a7f5fbea297a389b8a3daf28228730b0989fbc8f52276b070089b9ad22e26622c7389775bade25587b558934d492e244df39888f217ce62342952d88af255c622366003886bfd3862129540988289f5e2201b712c87e50bc8a1f0cb75887a14272e1dfd2679875d4357a1cecbe7887190e7121bdb7f3f86d4a3b9a1ac968b68690032ae19b67ac3864b2cbea18a2b54d8606206e2178e183885c0de32a1678a369857b6604a156256c18535b7dca144b322284efd3b321333356c84a9b97fe121a60808463693ae1100b33b841ce2db60fe62d7b83d62658a0ecacf1c838f33a960dae97f983480ac4e0c9187ed8300aba0e0b739ed082b91633e0a54dc7b82714a73e093540c58229485620814cb8381e10fd0206f37c8a8198a0d6e05d153ae814ffb5f604ae50c281071f5de038a739780be0cc720265bbff8074c38ee014029c9802b43a8e0019bcc37fe18d089fef274bb7f979fa19fdca517d7f4d7b665fca152d47f032049dfb77788b7eb88e3e5fa4cc26a7e6dc5361f921303b7e22c5231f7f4c1c47dd78df6df6c776ca7d8c1fa29f5994f137d407a179f46a4a637cf49d469f33a687b7ca8891fdf209a91e7c5c3d93df0d80c0b7c0fba929efa591047bc3000c1ee7237c67b760def5ed3e000d7b28e42b9ec08e9977adb82afdead2f41e7a8de96a9e99c1f5b7a40184a1e8646b0879f20f3c9e72bd6dd79a3ce2fde5f2628f795555111e4b80dd47906a3cd9e37cd86078b7ba525e240c1e67868988b9e103ca1878193e665dfc5f0a777c9abce1de8735427779e0aeddd4797987729dcf3ddc07175676d9a0889dac5b42876892b579d9836db876387d4b5d84043b175e7964e5d6fc35ba7596764a5d5b7437b75451d295d4716c9b74f38ad45d32ab0bd74a1bf349d1e30f85744fba329d09a889573fd7bb6dcf511b8f73ab03a99ce06c812735851f21ccbb8dbc730566789cb6f6c2c72b24123dca2262fd725ee1da9c8d471c9720b48835c785982971b775045c635d5b7716367439c4e52a09710f1f269c39394b370ba9c921c241154a7065df6b1c0edab607010e7965bf9956886fbbb4f7dbe4416506f6647735bcedea486f109eec9bb96d1fc6ebabb461ba3eccf76e649c62db8e5dac56e0e42259b78bfaee6db7ac6fdb6312cfa6d60db23db4d5706f6d09ce229b378c4d06cb2854cdb21b29a26c5b00835b0bc9e656c033fa65af5d22996bab42955adfcb5bd6b5309301ac9b574d6afa93551ab3906c56aa1e0e39a9d5c39f6a48f1b99a8718d5269efc5b4da70c635669965cb2da5a6451f693cb6905a43f322068e2d32a9a2d729cc6888b25d5a16e2b92682e54045a00436e067d3b7fb19e994b226778de1c59d2d67c4671dc64299bc08c2f66c2704819a52b7ca6666dc06598e3e9fa660b095659774222265aef810996035fa56552a80dd9491a1e364f619259931ee83b64994b2f591ab3208643c3e01d90367ea563def17318ec0cd686381655918d4a1dab6323998998bd26ec062c58dd918a59bffb6267421c188e010ac6208b62658765602161a9e9cb585e9ada6614adcdd9846cf88660eb8f2f982ef4008608c0093181708373602c30d957ff0c20a5fcc1fd297e6ffb0e5f6bcd4f57cee2dbf5f0b391f17b6b595a5eaa6310579e77d195e494af21786298355de7f091d76dca9e45d8653bcd7555b1595d24743f573cdadc55cc251e5972449e565c5fec7ad70ba823a5bfd43ca16f2f58995b9a579cd6da3209a5b3727bcd6c15d9625ad3b3f2d6a8782135a6ffc07568f819cc5a0bffc1167679fa859a7bee7165d612c25943393f56443723058de6e8f562afbd0658795e9b5611af2545814092755f85112957ae6df695dee189157488ccb95c56079256e2656795abcdd32567bf78bd59229874561542f855787385555ae476c155eabbd1554704a59544d21df54df7a62952ae69755477a85f9510e9183540f8e5894f6d98f853a72c08d4dcb7ebf533e812a54c2841bd52d58d7614a83e0d6526c50a4d48de5aeb5202ca6e14737aed65198fa881458fdb70512ee0a8543e6df8d50c47c835423cb9fc5059cdccd4091698a4feed436d3ee4ecfe4f838f7313d37431d4f17ff3253b886aa74eac2323939d862564e3ffaf55382728e14dd3865453674bcfb4d66c4ed134c11d524cf9b66a5330c488e4c8c5a75931563d554c1eb0b792f9efa454bb0b8d752de67df94b42727b12c2cc7084ad3dd4792a71d4004a64f8e0128b5a36f49f5c4e7526f833da498640fd9253983c149166cc252379919e48a647d3921b85be74835d1cdd1ff5e10c47c50a4c91e321f764753f0e951c6d158a46e2853c11aa6c1a34670c6db918df221a45feb55c91716353f458c50529154bf95c4519974f513806cb444a689e2511b38d834433279a50fe55a0043bf700390e15d058434b62a8d0c44eeb342d6ff1310a72b330426244c8d089f1be741ed334f506ca26e74177ca29504f3d238410208d7d031c1bd9408beed99014301c340157bab8ff6881e33f9eaec7cfd8c9a1e3f2787a70fbaf48533eb005bf4f9d08a533e3828838f7f05de73dbfef658f60ec0d13d4759d3cf42bb0c53cce673a4f2472b6f3c551702cf0612e703bdb68940ee79b75d3b615b524ec90c3c33ae6ee9eceaa651203a6c21d7ce8ba5ce639f0f4588e6cce47f39756579ce4dde54538f974904e2ed5c85387d20ee0e0fb4781380069e18df07a36c37834eb60dd126d6d3705ceb34db1ba2993687e91ccd9233ff936099d32cd7294286358aea31cd52da729350bcf520d3306abc348c4bc78d1318a06340c5ec28cf3101bf338c076e4cd2ece8c330b44f24cb2aed00328a16704c925599b32087b068c71e10c9318671cd0c5150ee33103f9d74c30a5029308112334c0fdd0cb2ffdb9e98beef8cdf2f79effd4bcdf80652ef5b36b0bacda7442e7103298b8b9fd4a2debde294b6a47e2c2d6643540b48d25832ce0318ccb273eecd2c59a7af4b058d56b2bd2a48fcae3bd49f2b4b26fb4ac1ce78c2ac32db68a9fc09352a3ab77dca7d9347a29b1c3050a5b4641929284ef6ca38d92aa289e59f48a164ba9e2813e29589f39d6402788e76789d0cdfb026fd66ecc9addd0e226715f9d098aca39d25e4cfe38967951762557b62009443d3d324ca10a50920c23e3243bddb788fd23a9f23ad1b8ec8d9610c5231dc852c8b579ed7228de21c08916dd1721fd66f2886d3c383216c54cd8848e49d320daa9914824667722048630f07ffc137e1fb57f03c7daf44c01f21fb1707b5ff1a91e8dd4d98790e104c1df909c3876b996581d639733c746279121ccd7a6dc7208ad4e1c36b097c6fac27691b9f36b906d4cdb3f1b0709b806aeabc231a6e265746885bcd719d489340661dcf7d193a2ec2063b2e590189f1349c6144efd4180332e445ed3de4a1766897785c5fa01d16c912b2459e82394162aca07c576d55fb158baaa9854ef238e14ebaf82c526d7761144ad33004fe83b4213a90ffa04d5f579b13065fca84ad2b34a1262bc2484842337b11be1e17c45adbb7611187e35043152c671071d47d84078651e0fca185383dd741c40f21406343b319b7e0e77428c8388748060dcc13c4c35d8192a0d1fa7f3c3323dc320c71f1c9c306a59200bc2e28982dab51cb0b1269c902ae680b90a60751e0281b97a709acefb40254a3dad08f7c1c4022720cc50840cfdcc1f928e730787f9e881cab372b06cd19d0019bb5fc70610017d416c23bc9055077da013beca46048e3402410afbd0803c8d50c80d934c0c02ffd28c80a66dc4502325b06807262a1f015ef838003c885e90081eb21c00000000 >>> (34*i))%17179869184
def b1_12:Bin:=⟨7500,7800,7576609,5411000,0,1,nv22⟩
theorem nt4V:b1_0.follow 12176043 b1_1=true :=Kq
theorem nt4W:b1_1.follow 12176043 b1_2=true :=Kq
theorem nt40:b1_2.follow 12176043 b1_3=true :=Kq
theorem nt41:b1_3.follow 12176043 b1_4=true :=Kq
theorem nt42:b1_4.follow 12176043 b1_5=true :=Kq
theorem nt43:b1_5.follow 12176043 b1_6=true :=Kq
theorem nt44:b1_6.follow 12176043 b1_7=true :=Kq
theorem nt45:b1_7.follow 12176043 b1_8=true :=Kq
theorem nt46:b1_8.follow 12176043 b1_9=true :=Kq
theorem nt47:b1_9.follow 12176043 b1_10=true :=Kq
theorem nt4X:b1_10.follow 12176043 b1_11=true :=Kq
theorem nt4Y:b1_11.follow 12176043 b1_12=true :=Kq
theorem nt4Z:b1_12.finish 12176043=true :=Kq
theorem first1:b1_0.first 12176043 6292167=true :=Kq
def lane1:List Bin:=[b1_1,b1_2,b1_3,b1_4,b1_5,b1_6,b1_7,b1_8,b1_9,b1_10,b1_11,b1_12]
theorem route1:Route 12176043 b1_0 lane1:=
 .step b1_0 b1_1 _ nt4V <|
 .step b1_1 b1_2 _ nt4W <|
 .step b1_2 b1_3 _ nt40 <|
 .step b1_3 b1_4 _ nt41 <|
 .step b1_4 b1_5 _ nt42 <|
 .step b1_5 b1_6 _ nt43 <|
 .step b1_6 b1_7 _ nt44 <|
 .step b1_7 b1_8 _ nt45 <|
 .step b1_8 b1_9 _ nt46 <|
 .step b1_9 b1_10 _ nt47 <|
 .step b1_10 b1_11 _ nt4X <|
 .step b1_11 b1_12 _ nt4Y <|
 .last b1_12 nt4Z
end Iris71.Certificate.Corridor
end
section
namespace Iris71.Certificate.Corridor
set_option maxHeartbeats 24000000
set_option maxRecDepth 32000
def nv3r(i:ℕ):ℕ:=500000000*min i 955+(0x2667ecd131b0b4e97e4b144b68fa725699eeb28cc3cd93137df48d8442640fae991d7e8918d3320845cd8fc627dfd07109470a869273242688dd60c1a7050266a757f57989beb9dc91ee1ff30f3294a47799eebbacc08bdce3d05ae2ff5dc6f69871b6a67a31aca87a0d20255b66d23cb324ebab1898bd1cc045af95ddd3bdadc91dd56507c3eadd8e8b5491dd4291921153f36e229ac8aa04af62b52441a73d182f42e871f874410f3819f451f38f00399872e67e436e15751a253a04c6b56465e142aa2c60b7214d8a6449b7ed62480f71721295e90f2257b46d66cd030d0e3a1570f2a09399e7c3dbd5fa18ca94909551ab831f67d80c89bda0000000 >>> (29*(i-955)))%536870912
def b3_0:Bin:=⟨0,2500,5673371,5228000,955,6178572,nv3r⟩
def nv3s(i:ℕ):ℕ:=500000000*min i 906+(0x22c9026d8acacfea297889889e3d146257a93488d04d5620e7c88879c6c161be1898864e5a96167b09484e9f56a10c108b8371ec460abcbba81e83e5e047524f804e795dfdefd217ea5dd11f7314987cef7145f03d5127b2c13f5e9171c8795c8301e1c16dc77816301da3eac9759b4441d290f7473aaa679caba30471affbb5c2bc0786fabaa75ba9802e6d9e0f79b24f83f6b877f21a9e3cd5696846a1a15606c6740acdd98a74096510f33d8fd876562d9565186ea916609a0e597dde6af5e534fc174b4cda5c054b896b6e77159b02f95620c19257542705588e5b254f15a6d4ef5dab5287f01d45432cc50180c413b76de14da1d11d31917424b255f3127936da48a2d5651d7d431461a5111134f671438bee3d090a47140f7845cfea95d83e5b0e3cf426b133bb634d8e982ac83909124cdebdb5e3653bfb0d3d82fd33965534c89db6d30b661ecbd0cce92dcde49cb159da02adceb00a5850ed27e38234998ea0524e1b6d08d76bf921d794c8813d9b91ec5279c74e36141baa7a5068683bc188797705bcc545155c89104f0fd27122958e44232dc20eee1030353595b0baab7d82818220085f58701adaa2a050bfa280d7d37a01b0a4e00000000 >>> (30*(i-906)))%1073741824
def b3_1:Bin:=⟨2500,3700,5783539,5314000,906,6140397,nv3s⟩
def nv3w(i:ℕ):ℕ:=500000000*min i 863+(0xc77532af1c82ce6c6b9fa071919e2ec5c8cb33150a1a3c4b4bf8f108105ac385a8c70b95cb3c24006370656e43c0e6d4b700ce624bf7c3c1efb03c14be01e0daf4fcd39bc790fe2eebe47ebae2d896e84bfadb9401d36e1a92c5b7919dbadad8a40b5d7ff86d3dccabb413d2d2ccb7bd3b24596a6c56b5a3b06dbbfebdf94d1ae8ca812b66315faca2b626aeaa107aab0390ea6cf78ca8b57c5e9ed4703a6b2c55e96ba008a4a853d68e811eca29662ae862aadfa07d28967db780d9e5cd86675285be9c35a1966c7df6b9a07b08e63b8fd597d32efe5ada1169598441651e1caf935714be48d0b98910fc3d63fa764b8ec2725e36664cf8c6f3f922d0dec08a164922239eb5b87b7ab4a1a19181855380e2107d7c182e9e38a06cc45d807aebb9fd05d4f7e06b0d1f32a84e7b8d492de93aad4790eca41df36a21768b4899d51eb3d7402d7f9caf32ff71758b51c0b460d6ee374e1b66172c6c4b82e9abf3a7669ac93c9a16a0be6706b99d96c4e78645a05e98c047f461a689a9812915f5eec554d7632ec65c2b78cd6b22417596403a95ff752356896531544cdaa539b4a09488681950a63ad13ca46964daa3ff930a6b2d4aa76185248d7da479da7491858e84448d18b10c091034175bd00ff9e11b3e579b24f3180803b32b9d0e6770d738071f74d9bb3b534d4d248cce4aa2319bd84cbff37152e5c3750b2e7a7c2b15f4e0a5c163327c916589880b8c2475a0f48b25bcf211b99a87db08341dbb054c70211ec1a53e88c6277a1a16e647d854b41d81372278c46d6a370ff78bd038df43b0c7678ac2ace0e308eef2001ca31210560fb880e5e5e001cc98d80000000 >>> (30*(i-863)))%1073741824
def b3_2:Bin:=⟨3700,4500,5862566,5376000,863,6089585,nv3w⟩
def nv3x(i:ℕ):ℕ:=500000000*min i 829+(0xfb0d1cb3eaec25efa575c17e79d5dff96d804be3ad76bf861faebdf4870df73c58dbda84a6bf600f1e3d570122f4b2a883d0146c0f353919bca78ee5f1e5431fc4a3382f068fe8fbe97ceeeedfc9f3b85a6d1ed4a7fbbb1ee360eba9d947ab55d8de9fe7647a493a91e848e1fb9da9b0fe689970f9699beae4c102978f656ede2ef864f880e346e1157a5780955efdf332ea778fc1fddd48ec3771438e5db56f5ef696cab1d95d895f617862bd75cdf6f5967905d5552ce3513aff7d346a2db48f36ddd1316f2740918cbcf15bcab3816023ccf3b3a32f816a4cacb79e326d457dc89d33131e0f557c66900df1532e60c42f031f0c3f859c1ef57ff0335a9bbfaa1c2afa15c23bd5f6adef0e0394bb0f5e0ae795745b8ba0e6ede35d40b65f93a6d4c1b4ab4000446cb396e9b19b75e6c19d565af31fd36b7edbcfacc3ae12ae2af04aa509b8aa4553b0a7d8d7f29a6ce51a55c74e29072338a2db8352866568fa056139e7c46c599dcc358272168749b3df83267d4e9c98ab6a5e5d80ed09613761e531473493753132488ed4590d0aa4a3df04a48e25efaa33390d38b750f2e286953d88be164e1d815348601122212813f3833e0f6a076949f80751a8dfc39a467da63f9df0f27e47ad18a61e563a6d77deb985d98beaa74e5adf5cd9b50d71e66e35c191f2d6ee1007db56fe936bd56adda9354bb68c3b32d9ce231565abdf119076b04628df3f983f2dde5f69f7317756cf05c3fedc96aa2978590fdca95dd64ad55d9c89950f1fb9529db62d43f5bbe4f5ba9d536e19d24c13a7dd29b5b0448c5b4691c720584571d3790f16aca421808ed01a3b4e3eb85880f4192ce3b52c5d0e67722f37e75460d8bda4c34760790caecbf930fee294bd048012d81e898af04f2c29ff1ca8a0ee238267681b092c01dd22e81a84847aecd1f53e9d8761e9b11bb9f24c67ab331181a36745920bea1474b8b44a7f47710c97b6c3bc6d6b0d1880e02cf77530961cb341e112b705a55c880f1401d01e336dc0000000 >>> (30*(i-829)))%1073741824
def b3_3:Bin:=⟨4500,5000,5932535,5411000,829,6037593,nv3x⟩
def nv3y(i:ℕ):ℕ:=500000000*min i 796+(0x4c23278a981e21212fdabdbe5eda6384bbd84aa973b6ee72df097b25ac7ff34b346a3f961d04d32b9d824655f8c7aca95bcda94d6b657290003d6509dcdfc9e68fcf937118bb2626defe4ad0cc3c929b89f91f136c5231b1eaa44a21704861120d905a73bd1fe2faca3e1d251478def868eaf45f91c8309ba374a88b46b152008cf1902318fed8263030f4345cc04068b22d1d315593dd228d5ce9c4deaa198944448d1194910a213d8f2c3e9ccf28756ee370db2c812196bfa0c2ede056855bad7909b58f7a116448e41eb47c98353425d059e5a260929487c0e259eb813e5481016e6ca200bd6dabfd362f07f1d77bafd26e5ddf822e59bebea6807cf12f8af8c8c595ef5ba1e3da461227ab9f1d0f454f16de6696213c84c961787828ecefcc38f1dd4dbb43b6010ad762c3570eb2f58d1d40a1e3ba36641473d66f78e67efd69ca9fdc43907ecdb717727cee1bbc4f1c1102b3b7d4d0f36f0ea8d0dce64131b75c290b69d33686c9d373ed7fef909ad84de6356134b36a2312dad30669b5a38b412b420f30567a076f4cdfd07c19970368b2dc8a8565159ae8c8e340098f349493194158762828730c3b84dad84d42b3b04699f15fe4a2dcbe76b1017a45564aef34d685d3b28fab91e01956f888bead9a48205a86494eb3ae9db1649e8632c3ba10c57c63128ae28dec95987f5caad76dfc54fb0b98a88d19e94e4582aa96dc3ab52250196a2dba00142c08c027f8def34f32a10a9ce5998136c9057a6787f9b4c2f069a96d8afb12aa3cd024f26c90492009c490b50af11e51320a366af974605bdc28a7ad10911d17ee21d551d242e0348a842a25590524f92a03e5bd33faf7efc7dc32914f84be231ea1d59f3c73acda7745fb38eb4676e9cffc6b6392cccec70b2b8dcde14f099b58362435daed0a6a097d38d0b784c99ab2a7e327e1a28634a61d0c32e65a97f8a9ed2f1660665c757e74b579c209640ba342ba3cb16558ae96ca799c5b948360b5282664ce4e8ab780998e99a12c0a275249e376a4774fc188b5863d90f88424210b4c244049c9547cf747f0f2b0a1e1d6dab8839092ff86e6b66e8d58386f19c55d8831b33fa45fb4df60b8012db161269882a4806cc50d3cdb89a29cda1254d65422c792d041c84c107bfd9a10e8caa3a1b31f000329272a85d7cc270ab9eb00138729a8233257803ea771c06dc9dec0bc74a2013a80ee01f7dcfa02f4c7d403f25ad803f3ab280000000 >>> (31*(i-796)))%2147483648
def b3_4:Bin:=⟨5000,5400,5987856,5411000,796,5976866,nv3y⟩
def nv3z(i:ℕ):ℕ:=500000000*min i 766+(0x16429c2a6c7b529758dea311b18759916299728ac438821d86607a3b086e373607dcaf2bfd13cc57d3a80baf580fef5e0d614abacd3e1d72f031dae06eb635b5c265ab54e3edd67bb8afac99c70558753c7eaf680e1d5bc012eab14a561555feceaa927fb2d4f1637ca97a570b52216d1ea297b27d41cfff7a7ccf6d54ebdae9e9bbe9c3533fb5baa60e29ab4b37cd2694a29b6525a3778a43f432147924efa8d487fbd16d181ca2615bf743cf4d4285b44e2d078d2f7a07560e53ff08ed27de97174f7dd1469e7c1ca93bf79a9a75eadbfce7c6e179c763f3d37e5c4ea6dbb2044d74f91d9a64630d33bc3926655c8324c67b8cd984710eb2f7c011e5cd10934b54ebf1961ec3012b260a9a541a8194a3ccaec93ebe73326bb2be24b3a8e2c91f88b691aee0fd223c27324232aa547fd53a08f680ae51da9ad82390430346d655fe8d17b7bf190460f22fb05d2c5aab6a88abe33a1144cd69a2638557447a996c885bc4c10f8398261c9d271c3461f6785f0ac1b0aa9252e12dfcc9c20d6758837d261105bdf44a09012f0c0d08dde81016ae700c27415ff0227d3f8fadb47e7daf2afbb70bf9f4e3826be4adfdf7bf22420f69c1ce9eaa5fdbbd023bdd795ec926f170cf51e0454fe3bb4c76676c118d8ec2fe599d5b87563a61cc95741866ece6d90e8dcaffeb83909612f7164de62e16c9f19c01c59f37ab99e76ea6a81cdbeae7fdb50e603b6488a6f6bddeb04d6543621a9d696534e0458f690acc3cd0a8d2f19e758d73372dd38662d6f3ccae9048992d5652b1fac16e6334ff42c4e79d9586c7c6e3077b42b602c32e6bed0a3617a8f13d2eef467c5d18a9fcb8a438816e2b900ad6180c159fa74fcb2627d5d619d7b4abce6ad256d1a35eac0b906d54e5119aa360c12539e43a6a59f8e4148028b228986b69506063709f1e91a93af61cba6f58f584d180f889888b3cd2dbff7da54d7df449c553e691de0c3920604ae23a03cf246683bc68b1eb11512d741621edd1ac4300d1b0844ab70d0525040203641223f8f1f787d62317cf749b8e9e7990063c132e5876653280e9458399cb7c2b4388d06e66f53cb00db188559af0dd4234fcb128682e0abcccc2dd11924e37b3162349060f40054be44a781753d8e72dbd980a59a5b960af9dff6157dc0cc2a0ee20a52434284a0cefd613a29e322656187a4acca76091d7b8611c273e4229340d64341f2a882b84550fdd44741ec660243ba32e347370b768df3123b1aef7afe33f0630464012048c03df5e170e95902c29993854698fb8a0fadcb1323b39e244ed82c44aa14288167f420f2ed8921c60268034c2ba6061855530b300774145d8a1424b38dd0415315d072742e80c470808147c985820d149403148d42041ca4d4041de2980000000 >>> (31*(i-766)))%2147483648
def b3_5:Bin:=⟨5400,5700,6041241,5411000,766,5912655,nv3z⟩
def nv3A(i:ℕ):ℕ:=500000000*min i 731+(0x347a41a968e0fe39d192a95fa2bb0eff448f18ee8730ed9d0a50bb1a0c1d91b40681de67e84aaacf84c4cf9e6d7a033b9a7d0e74a4431ce4091979bd5a243364d6b6669d2046ccdf92539906bd9b3096cd565e34e17cb6624a99608ae6b2a84f62e51e7059c9d7491f92e0fd73242223b644fb75cc83536b18f93ce231d7616f63780c25c681a40b8c245c171686ec6629827e6c4bdf087889542f70f599aae1b0a1f8c2eb3cff84e8aabf07f241ee0c1f8cdc10a7be7812064db0054606dfcc97e3bf1c7c2f7d3dfff2f882f6d5ed0dbeebd21f0d97942d5faf080a22ddcf15dabb1b769b7530169ae84faf35cc78d07b90997f97106cec6dff2286dbba80f0b6ecd0696cc7eebad769e175aa82a7eb4c58ec968744e86ceb87f8d990bd0cb294374d640cb1bac5df808d8746736b05925055f91ca5abce0407d7535387ae14ab2d5b043b3eb3bbfe1d62da900abc71623566499feaa73de855038b87a970ac4b51b370a2a108f06d3d51c4da711aec14cf13ef2977c2ea52a27a19a4aa59f7481e7ba28dce825d16bc18ea23ae635433b95528400c5150310d669fc388073e48f3627a13c21cef276a29d4470a13946f6a270083814db014b69abdce333435fa0665deda14c69fdad982fcc2b2f1653265b9850c4b202cea9599f52b29e5cdb6512cbe1c9d167e992f9c85f24a03392469712b487d64d2904f294b1f45c86a3bd7ebe472437148d9a3e5719d6d82a30efdfbc5c5f1388adb2c271453ab3625df7d4c462a4eb881215ab0ebc86a61aa74d442fa6312853f1c4f0911ac960f47d25c18d3bd78262600b03535c4a03c189cc01b3eb67f7bff84fd76fef9f7e96da3e9c49c37c762816f76632adebbd9e13d15896d79661b94f14103dddf69187bb89b430764be8e8eb078fddd2ec16a39f8d12673279e0ee4b9f245c646cee3862e7026ff94838de584505b97974536c7fc0d6cc0f3c4d7e2a081ac8436e3528162e697eac56d1591b9d9f6743c33833af366327cd8cabbcbdd9222c5431d96f9262dc6f90c40ac57584b6e32302ab8ee5f7c8e1cbd461b557723c2a2e771b9d5c12e180b66ddf39696986b2cbe9be9589f722eaf8221bd5b884ffab013dd85522480ca882f2694d803d0293f0527519b6a7aa1705fb93f516a42777f5584e0ae0549a4a772d30fbf23a5ac11a94a70affc93114545227fed723db5d2046ccdf628bc4d5b513dd72ea205da8c431f740884653339051497aa02b8c813f6872f87cf267bcf6256f19e4c75603ba7e0dc756c7c5ce7100b11c68975737ddc1fa6dd37970d7d47bd9a7ff462340a1a2e66276688c872d0418928e51302ced045e684a88b8eb15b16a066c42c463da456962b94a93d58114a97f2f28560ee04eb10f289969a2092add8da245c633446b8fa10896ffce90ad74e820593cd03eadf084795070b8ea8544d1c4c9d8c368ff610690b0450c9e77db183686f42e5f0da4589fbd48a8fe03d1416fa4e261b39a4480ea02087c8dfa0fedf8961dc47be43757b03066481710bbb8278155ad59c267aef98447bae1077f98600cde478415785fa02263a68033a3a7c044ed1d0045000500000000 >>> (31*(i-731)))%2147483648
def b3_6:Bin:=⟨5700,6000,6089489,5411000,731,5826605,nv3A⟩
def nv3B(i:ℕ):ℕ:=500000000*min i 687+(0x3f339fc1fe53fc43fc794b2ff889cddff02fd947de79741fb8f0b49f697ceffec1824cfd5ed42dfa72f2e5f44c1e93e75c795fcc31e32f9338245f1be0bb3e2236aa7c18891cf7d7bc5feef9cefbdc8282e7b617a11f663ecdbec072a4fd687da67a9f8d09f4db07e3e8eb8fa7d03d84c79d3ed6ef33f3b51e5ab115fc9ab230f8ff8086f19236c5e248ddc7c2d6b897822fc86efd553ebdec785bfbbc5277773ef657ee09aef5db29285fb47a7edf653ea62ec303677d76f8f9bacfa2ea7562426aea49b605d39c43a7a5472b1746a59a5e856ddc3cfb098ef9d64067f36c7fb2e65847dfcbadba2f95530417268facae44e7ca5c794b00b8d1625f71600961e239f587c36666d784af3827051e376e01b1f9dbf23b32b7c1fd91ef3ebb8fddf25d7dbacd5577736980aee26bf8bdbc008c3b663fcdb6a8d8526d0a1943d9847351b1e84993618d202ebe8ef17d73fe849ad5acec75869721eac3645ad4f2aceda8bc144f4f23855699999b4d29d014fa40c97db45bc509e86bad6dd03f20e59f4cce3b3c34b95e739bbb1cdd9430f9a7d2447328d9596603decccb6b9b7f959dffab28c7ad4e4ca2f58c8f65aa390afbfb71ee3bc1e38cc469c679ade98bb2bddf14e2722e24bb3afc3f5c00b86a74e570ac47576107119cc16ab955818dc08f008a6285fbef17abed8befb7c65efcef6323945e72c167bc3dd5f7772b10baebb26a45d218691b998e0a171dc2b32e10ab24dbcb530db6ea02b76c7985dad63b9d0da70381db4315e576703642ecb45afe5910463db16f141b617a06a2c0296a657ab8d34aea3433b5bddab02b4e746c56421c1fabce099d562e8c76a97fba254d4017aa8ef83ef506ce3c29df334dd3614b2ea607cdb94a98e76a924222e51ea0695a311ce43449de812862dfacd063b73ca002c38f3e7afc5679de79f4ed8925c9cea11113844c76e6d68736cd489e5599c7c35731fb621a60cc17ecbb3e127969be6332b9ee3a65409956ca1a6079936684c7252f61fe4721170c87c219d9027a98d1eacf1c63a12c57c6d929948cdf5e631817a6662cdec6f45317d11898dac87116f921a1f853f54385208086329cb10ab4c60a1206506c1d4180982ce370903e7523e046219bc01e678b7f608332fd0745bdf698b8dbe6412ab7be98856f614aea5e8aa498bca51cd078694d26ef0f9a15da96e59bae1892874dfd7e0e7f81459cc5ea52b9195aa8714d2e54e0ce28d5be019e9b74c940f6db155e4d991e21daf7fe6b357b37e96a0c5392d24349fda0d990a33a54890665e2bf8cae2697d920eae131cac82d62a6e34ec36f48e5831f4f4afebb8be5ee67d80bbe9efd5740b8322e081c135b1cfe12b452653164d35712c1ff3d1574a683caca8af3d5576d74aa334171536ebedaa4ecd38945f60ea284206484f8a04849d1ed71d365106da64c43814b9c3b7c953ebe552687c852451fa2147a565b88d4c8cfd169a5a6a2532b0843a584e88548464d0688c34204fd6f53f9c9a767d31ecf4f65307f1e47fe7e3b8aa78075098314e5f92c71c3ba21d376face66ccf0a44d57b33c1a2ac228334bab46648283a0c4d91fc18155ed32f1ea2f45c23efb4b412f1595fb78352ae8941453b34ea4a328a8913dd0e4426a97e7e4b30a004921a44511ba20d8226161d4429be2fc80e7c2a8f92afab1e103d7e39f5163c6f9120c8d66ba5b19b610a6313c37fc5e165ae0b3640681552da40287146084c776c50901413610e699061f943db43ab44f906c7bc0d0c714b7816a51bec28ccfe30489b01a07f2efe40da3dd2c16c171002471c6e036b846004907d8404919fe80000000 >>> (31*(i-687)))%2147483648
def b3_7:Bin:=⟨6000,6300,6146641,5411000,687,5700863,nv3B⟩
def nv3C(i:ℕ):ℕ:=500000000*min i 663+(0x88d29f3988bf99c788a890e0888eb7ba8872a1548854a6e18835054f8813e95c87f1758587cdc55787a8ef6e878306bc875c1b6887343b66870b72ed86e1ccc486b75288868c0cd98660038386333d9a8605c19885d7956d85a8be938579421a854924b685186ac884e7186784b531688482b964844fb3bd841c23a383e80c1c83b37002837e520a8348b4c683129aa882dc060682a4f918826d75fe82357ec081fd154f81c43b89818af33881513e1381171dc280dc93da80a1a1e48066495a802a8ba87fee6a2e7fb1e63f7f7501247f37bc1a7efa18557ebc17007e7db93a7e3f001c7dffecb67dc0800f7d80bb277d409ef87d002c737cbf64847c7e48107c3cd7f57bfb150d7bb9002c7b769a207b33e3b27af0dda67aad88bc7a69e5ae7a25f53379e1b7fd799d2ebb79585a1679133ab578cdd13b78881e477842227577fbde5e77b55297776e7fb27727663e76e006c8769861d9765077f8760849aa75bfd770757721c9752e293374e4ee27749b711e7451b28e7407b2eb73bd72a77372f232732831f972dd32697291f3ec724676ea71fabbca71aec2f071628cc07116199b70c969e2707c7df3702f562b6fe1f2e56f94547b6f467b476ef8679f6eaa19da6e5b924d6e0cd14b6dbdd7266d6ea42f6d1f38b66ccf950a6c7fb9786c2fa64d6bdf5bd46b8eda586b3e22226aed337a6a9c0ea86a4ab3f269f9239e69a75df06955632b6903339368b0cf69685e3313680b48c367b810bd67648b466710b8a266bc991466682cde6613744265be6f8165691eda6513828d64bd9ad8646767fa6410ea3063ba21b663630ec9630bb1a362b40a80625c199a6203df2a61ab5b6961528e8f60f978d460a01a6f604673975fec84825f924d655f37ce765edd07e95e81f9f15e26a4c35dcb08915d6f258d5d12fbea5cb68bd95c59d58b5bfcd9315b9f96fa5b420f175ae441b65a862f065a27d73659c93a73596a58eb590b32cb58abc840584c197657e9aa245786f1555723ef2056c0a39b565d0edc55f930f955950a0855309a1e54cbe1505466dfb254019558539c0257533626c252d002ad5269962b5202e14e519be42951349ecf50cd115150653bc14ffd1e314f94b8b14f2c0b544ec316294e59d9414df054ab4d8688794d1c74b94cb2197c4c4776d04bdc8cc44b715b674b05e2c74a9a22f34a2e1bf949c1cde7495538ca48e85caf487b39a4480dcfb647a01ef14732276246c3e9154655641745e698734577863545082d6844988e184428a85043b87c1b4348098342d750944266515741f50bd64183801c4111ae31409f9620402d37f33fba93b23f47a9673ed4791a3e6102d43ded469e3d79447f3d04fc813c906eab3c1b9b053ba681973b3122683abb7d7f3a4592e439cf629e3958ecb438e2312c386b300d37f3e95d377c5d2337048b64368c742736141772359b754a35228db534a960b8342fee5833b6369a333c398432c1f71a32476f6131cca25c3151901130d63884305a9bb82fdeb9b22f6292762ee626072e6974692dec7d9f2d6f41ad2cf1c0962c73fa5c2bf5ef032b779e8d2af908fd2a7a2e5629fb0e99297ba9c928fbffe9287c10fa27fbdcfe277b63f726faa5e62679a2cd25f85aae2576cd8924f4fb602472e43423f08806236de6d622eb00a62267d57521e465442160b01420dcb5e5205876b71fd3f28a1f4f295d1eca1b311e44c8051dbf2fd91d3952ac1cb3307d1c2cc94c1ba61d181b1f2be01a97f5a21a107a5e1988ba121900b4bd18786a5d17efdaf11767067716ddeced16548e5115caeaa1154101db14b6d3fc142c610213a1a8eb1316abb4128b695b11ffe1dc1174153510e80363105bac620fcf10300f422ec90eb5082a0e279c500d99eb370d0bf4db0c7db9380bef384b0b60720f0ad166810a42159d09b27f5e0922a3bf089282bd08021c530771707c06e07f34064f487505bdcc3b052c0a81049a03410407b6770375241d02e24c2e024f2ea401bbcb7a012822aa0094342e00000000 >>> (32*(i-663)))%4294967296
def b3_8:Bin:=⟨6300,6600,6217726,5411000,663,5625851,nv3C⟩
def nv3D(i:ℕ):ℕ:=500000000*min i 600+(0xaae29599aacfca52aab90a9eaa9f8538aa83caf9aa6633c6aa46fba9aa264eb8aa044eefa9e11774a9bcbe8ea99756e8a970f06ca94998daa9215c3aa8f8452da8ce5d2aa8a3acb1a8783b70a84c1062a81f31e8a7f1a5dca7c371a2a7949a38a7652441a735140da7046da3a6d334caa6a16d0ea66f19c4a63c3e10a608dceca5d4f928a5a0956fa56bb449a536581fa500833ea4ca37d5a49377fda45c45b6a424a2eaa3ec9170a3b4130ba37b296ca341d634a3081af3a2cdf92ca2937253a25887cea21d3af8a1e18d20a1a57f8aa169136fa12c49fda0ef245ba0b1a3a4a073c8eda03595429ff709a69fb827159f78ee859f3960e59ef97f1c9eb94a0c9e78c2919e37e9819df6bfac9db545dd9d737cdb9d3165679cef003d9cac4e169c694fa69c26059c9be270a49b9e91659b5a68849b15f6a19ad13c589a8c3a449a46f0fa9a01610e99bb8b1099756f8d992f0f0f98e86a1e98a1813f985a54f49812e5be97cb341997834080973b0b6c96f2955396a9deaa9660e7e39617b16f95ce3bbb95848734953a944494f0635494a5f4cb945b490d9410607e93c53b809379da73932e3db692e265a59296529d924a04f791fd7d0c91b0bb349163bfc591168b1490c91d74907b7737902d98af8fdf822b8f9133fa8f42ae698ef3f1c58ea4fe5a8e55d4718e0674548db6de4b8d67129e8d1711928cc6db6e8c7670758c25d0eb8bd4fd138b83f52e8b32b97d8ae14a418a8fa7b88a3dd22189ebc9ba89998ec08947216e88f47ab288a1893e884e4d5187fac72a87a6f7068752dd2386fe79be86a9cd138654d75d85ff98d685aa11b98554423f84fe2aa184a7cb17845123d983fa351e83a2ff1c834b820982f3be1b829bb3878243628181eacb3d8191edee8138cac780df61fa8085b3b9802bc0357fd1879f7f770a287f1c48007ec141567e65f6597e0a67377dae941f7d527d3f7cf622c37c9984d97c3ca3ae7bdf7f6d7b8218427b246e587ac681da7a6852f37a09e1cd79ab2e91794c396978ed027f788d89fa782dd00377cdd4c2776d985f770d1b0176ac5ccf764b5df075e7cd147583f686751fda5a74bb78a27456d17173f1e4da738cb2ee73273bbf72c17f5f725b7de071f53753718eabc97127db5270c0c5ff70596bdf6ff1cd036f89e97a6f21c1546eb954a16e50a36e6de7adcb6d7e73c76d14f5706cab32d46c412c016bd6e1046b6c51eb6b017ec36a96679a6a2b0c7c69bf6d7669538a9468e763e3687af96e680e4b4267a1596a673423f266c6aae56658ee4e65eaee38657caaae650e23ba649f596664304bbd63c0fac96351669462e18f276271748c620116cc619075f1611f920360ae6b0c603d01135fcb54225f5964415ee731785e74bbce5e02034c5d8f07f95d1bc9de5ca849015c34856a5bc07f205b4c36295ad7aa8c5a62dc5159edcb7e597878195902e228588d09b15816eeba57a091495729f16456b30f10563bea5355c48331554cd9b054d4edd5545cbfa453e44f23536b9c5652f2a74152796fe851fff65051863a7d510c3c735091fc35501779c74f9cb52d4f21ae6a4ea665824e2ada774daf0d4c4d32fe054cb6aca44c3a192c4bbd43a04b402c024ac2d2544a45369849c758d14949390048cad728484c334a47cd4d68474e258346cebb9d464f0fb645cf21d0454ef1ed44ce800d444dcc3143ccd659434b9e8742ca24bb424868f541c66b3541442b7c40c1a9ca403ee61f3fbbe07a3f3898dc3eb50f443e3143b23dad36253d28e69d3ca455193c1f81983b9a6c193b15149b3a8f7b1c3a099f9c3983821a38fd22933876810637ef9d72376877d536e1102d3659667835d17ab435494cdf34c0dcf734382afa33af36e4332600b4329c88673212cdfa3188d16b30fe92b6307411d92fe94ed02f5e49992ed302302e4778912dbbacb92d2f9ea52ca34e512c16bbba2b89e6db2afccfb12a6f763729e1da6a2953fc4528c5dbc4283778e327a8d39e2719ebf0268ac1d425fb5545256ba63e24dbb4bb244b80b723bb0a2d232a511722995571220817342176965c20e4d2e32052ccc41fc083f81f2df87a1e9b2a451e0819521d74c59b1ce12f1a1c4d55c91bb939a11b24da9d1a9038b619fb53e519662c2318d0c16a183b13b317a522f8170eef311678785715e1be63154ac14e14b38110141bfda2138436fd12ec2d191253dfee11bb4f7511227ba6108964790ff009e60f566be50ebc8a6e0e2265780d87fcfb0ced50ef0c52614b0bb72e070b1bb71a0a7ffc7b09e3fe210947bc0408ab361b080e6c5c07715ebe06d40d38063677c105989e4f04fa80d9045c1f5503bd79ba031e8ffe027f621601dfeff90140399d00a03ef800000000 >>> (32*(i-600)))%4294967296
def b3_9:Bin:=⟨6600,6900,6302780,5411000,600,5407867,nv3D⟩
def nv3t(i:ℕ):ℕ:=500000000*min i 505+(0xe4cb0d4be4b878eae4a1fe4be488c7eee46d64a5e4502b1be4315683e4111254e3ef8010e3ccba7be3a8d78ee383e9afe35e008fe33729bde30f7117e2e6e115e2bd830ee2935f63e2687da7e23ce4bbe2109ae9e1e3a5f6e1b60b34e187cf8de158f794e129878ae0f98368e0c8eee6e097cd84e066228ae033f112e0013c0bdfce063bdf9a5242df6622a1df3179b8defc59cadec6c500de90bd6ade5a4502de235daaddec0933ddb44959dd7c1fc8dd438e1bdd0a95dcdcd13888dc97778edc5d5450dc22d024dbe7ec53dbacaa1ddb710ab7db350f4bdaf8b8fbdabc08dfda7f0007da419f7bda03e83cd9c5db42d987797fd948c3ded909bb44d8ca608fd88ab498d84ab832d80a6c2ad7c9d149d788e853d747b206d7062f1bd6c46048d682463fd63fe1add5fd333bd5ba3b8ed576fb48d5337308d4efa368d4ab8cffd4673061d4228e20d3dda6cad3987ae9d3530b06d30d57a7d2c7614fd281287ed23aadb3d1f3f169d1acf419d165b63ad11e3841d0d67aa1d08e7dcad046422bcffdc831cfb51046cf6c1ad4cf22e841ced978f3ce8fcd4dce45e5b1cdfbc280cdb16419cd66cad9cd1bf71cccd0e93ccc85a192cc3a2075cbee663ccba2733ccb5647c8cb09e432cabd48ccca7075e6ca236bcec9d62ad1c988b33dc93b055cc8ed217ac89f07dfc850b8d3c802349ec7b37b86c7648dd0c7156bc1c6c6159cc6768ba4c626ce1ac5d6dd3fc586b953c5366296c4e5d946c4951da0c4442fe1c3f31045c3a1bf07c3503c62c2fe8890c2aca3c9c25a8e47c2084841c1b5d1eec16320bcc11027cfc0bce761c0695fabc01590e7bfc17b4cbf6d1f12bf187c70bec3939cbe6e64cdbe18f038bdc33611bd6d368dbd16f1e0bcc0683dbc6999d6bc1286debbbb2f87bb639402bb0bb47fbab3912fba5b2a42ba027fe7b9a9924db95061a3b8f6ee17b89d37d6b8433f0db7e903e9b78e8697b733c742b6d8c616b67d833eb621fee5b5c63936b56a325ab50dea7bb4b161c2b4549858b3f78e66b39a4414b33cb989b2deeeedb280e468b2229a20b1c4103bb16546e0b1063e35b0a6f65fb0476f83afe7a9c6af87a54daf27623caec6e0b7ae6620e2ae0522e0ada3e6d5ad426ce3ace0b52cac7ebfd3ac1c8cfaabba1cc3ab576f4faaf484c0aa8f3948aa29abcea9c3dc63a95dcb15a8f777f4a890e30fa82a0c75a7c2f434a75b9a5ba6f3fef8a68c2219a62403cca5bba41fa553031ea4ea20d7a480fd57a41798aba3adf2dfa3440c00a2d9e41aa26f7b39a204d169a199e6b6a12ebb2ba0c34ed3a057a1b99febb3e89f7f856b9f13164e9ea6669a9e3976599dcc45959d5ed4599cf122ae9c83309e9c14fe339ba68b759b37d86e9ac8e5269a59b1a799ea3df8997a8a23990a9630989a62279829ee1097b939f3974845d896d711c796659dc695f3e9dd9581f614950fc271949d4efb942a9bb993b7a8b2934475ec92d1036d925d513b91e95f5d91752dd89100bcb2908c0bf290171b9c8fa1ebb68f2c7c458eb6cd4e8e40ded68dcab0e38d5443798cdd969c8c66aa518bef7e9c8b7813828b0069078a887f2f8a1055fe8997ed77891f459f88a65e78882d380787b3d24e873a2d5186c049138646259685cbc2de855120ed84d63fc6845b1f6c83dfbfe18364212882e84342826c263181efc9f881732e9880f6541480793a6c7ffbe1a37f7e49ba7f0072b27e825c8c7e04074a7d8572ec7d069f747c878ce27c083b377b88aa747b08da997a88cba77a087d9e7987f07e79072447788618f97804ce947783451977017c86767f74dc75fd2e1a757aa83f74f7e34a7474df3b73f19c12736e19cd72ea586b726657eb71e2184b715d998b70d8dba97053dea36fcea2796f4927286ec36cae6e3d730a6db73a3a6d30c23b6caa0b0c6c2314aa6b9bdf136b146a446a8cb63b6a04c2f6697c907268f41eac686b6da167e27d4e67594db066cfdec46646308765bc42f66532160d64a7a9c9641cfe26639213216306e8b5627b7ee061efd59d6163ece860d7c4bd604b5d185fbeb5f55f31cf4f5ea4a9225e17436a5d899e225cfbb9465c6d94d05bdf30bc5b508d055ac1a9a65a32869a59a323dc5913816658839f3457f37d4057631b8456d279fb5641989f55b0776a551f1657548d755f53fb947d536973ab52d712e35244721e51b19156511e7085508b0fa44ff76ead4f638d994ecf6c624e3b0b004da6696d4d1187a24c7c65984be703474b5160a94abb7db64a255a67498ef6b548f8529848616e0847ca48fe4732e372469b3d5c460356b5456b2f7444d2c791443a1f0443a135c543080bcc426ea11041d4f589413b092e40a0dbf640066dd93f6bbece3ed0cecd3e359dcc3d9a2bc23cfe78a63c62846f3bc64f143b29d88b3a8d20cb39f027ca3952ed7f38b571e13817b4e53779b68236db76ad363cf55c359e328634ff2e21345fe82233c0607f3320972d32808c2231e03f54313fb0b7309ee0412ffdcde72f5c799f2ebae35d2e190b162d76f0bf2cd4944d2c31f5b52b8f14eb2aebf1e42a488c9429a4e4f02900faec285cce7c27b85f942713ae28266eba2d25c9839625240a56247e4e6223d84fad23320e2b228b89cf21e4c28d213db85820966b231feedae11f4707851e9ef1021df6974b1d4dfa531ca51a0c1bfbf6691b528f5c1aa8e4d819fef6cf1954c53418aa4ff917ff971017549a6a16a959fa15fdd5b115520d8114a6015c13f9b134134d1cfa12a0449f11f328141145c74b109822340fea38c10f3c0ae30e8d988b0ddee1a90d2fe62e0c80a60a0bd1212e0b21578a0a71490f09c0f5ad09105d53085f7ff207ae5d7a06fcf5db064b4904059956e504e71f6d0434a28d0381e03302ced84e021b8ace0167f7a200b41eb800000000 >>> (32*(i-505)))%4294967296
def b3_10:Bin:=⟨6900,7200,6406731,5411000,505,4995010,nv3t⟩
def nv3u(i:ℕ):ℕ:=500000000*min i 302+(0x5fb3ac7d2fd78a3077ea6183dbf4696525f9c86e7efcaa755f7e36c43bbf0b7192df7d6e1eefba6bd4b7dafeb50bec5b851df597f866fa7f42257d186543be782a805f31de602f93bb60f7c73810ebe24392f5f072d4aef7e09e4f7bc34590bdcacea0ded9d6af2f67104697b091793bd6c8f435eaa269fef4ef1d7b7a45fe4ebd09f60bde7856b4ef35c9a37797ac566bca363065e4494526f1bad27d78a80ff5bc3923afde0f0456af00adf5f77ce6414bbcb78185dd7c565eee4dab9f76ee3250bb5a96425d9ef1722ec83fedb7607dab8bae6ac725d649ec8aeaae8533751bb066ba6fe2cf5d28e0d36e8cdd4f17429fc1bb9f65c965cebc8a66e6e272957332fe21b97a38fcdcad656a2e4ecd3fd7236efc6b8fb93e35c6dc4afee2ed62d971360485b87a865edc2cf2b0ee0e47e8570306ae0b7f72720dbeafa812ded27d8b6f264d1db7718ad15ba7e6396dcb7aeed6e17d1e0b6e9c456db63bf192da945b116d051c9bb65fe50ddb1e8da16d868c4a56bee4dfab5d3fcf9dad859ac2d63529456ad38438b5461aefda912a80ed3f9c21b69b4db64b4b64cb75a4906e3ed1b6c45368926d9db4249f2559fff523acf6c6189676c5347b3911e38d9b5fb266cd1ac82b6642a33bb2fbd52f596b1e742cac223c7651572e7b264ce95d91f643f2c8629d4f63e4d677b1cc145bd8d2d16c2c5fc5b5562b0e0ecb131afded8856a98ac38f823f6179a438b095a9f8583734222c11c3483603f315baff80b0ad7e8322b6bea292c35f01986daf58db075798689fabc22bbf15dc0e8b6aeb82178d747db38ab99ccd815c7d30c1ae15e58ed6f68d826b710e3755b367e64ad722e1dd6a482dceb47f187d59ecd089accce7ec5651a2986b1e600b1589f31f2ac258fb1d5fdb237aaf445d2b574d50bbab7c17c155a8b2c6eac9a476d55f73984aad0865a5552a75daa9e7d7f3549cf86baa22e17d54fb92f52a72d264d533e991ca9732ef1d4a37869ea46a492551dc26d1a8c17447544a5a7cea19f56555075ac5ca80db6d9d3f03bd5e9ecc62e34f0b3429a757fbd3d3951f04a9bf183234d9cc84ba6a04833533906822990ecaaf4c2a7278a5e6a0c852dbf4b1696244c754ab43c14a52b0a3b527debe1693321ac7493a2e33a46d890c521eee4d69038475947bc519ea3ae2196d1befe1ee8d36e351463aaed5a2ecd811d15e1d6ca8a2dff4544b54e13a229b09250fc4e3d6871dab4b432c3753a164af0ed099928868405f6fd419f7251a09dd75cd035ec34a80e6f175400f068e9fd52d35cfd15d1b67dc0a9633e7afb529f0ab436cf6b70ad67a8bbd733cddbc859e3aae12cf032f6967747c2233b3ac6739d68b6ec4e99f5d2e73fc05af3993f0879c94d0334e2fc49fa70a88db537e93d839bbefb424dc49c79e6d4d5f6d363aaffa9ae7395ecd587e02269ea7fc934884a5b9a0d8bbacceb69cee667ff36d32d20eee9931f375cc7d606d6630dbea93117ffd198547199cc0e6260a5f93e58b2f5a1f0497750722cb9e702425c126bd92d986e5f9693b4f84b2d8a29a5889550f2bd2ef9995b07bf1cabbb0daa54f8a46b2a09a44994cb5cd64a48e498e51605ce9283c8de493e4585cc9d525bde4dc08147266badc392fb6f2d4960749ba4a1914072497051d9210a1e0c8ead17ca466a176b22be950e9123f10048743ca3e42b38d7f20e25e9390355d07c7fcb64d63ef578131f02628e8f44e663c7843eade3b2fd8c11d1ea1c58e528d74c70ad5f3a3762b0ed1b371ce48d5e528cc6907c462338e01c7194bd47b8c6835f1461531c6a2fb1cc49175cc9028b7037dac598f68fa2bce113f1569fad88a765875c51bcab6227e2d14113736a43897a97e1c49dae47e23f00cb11179176e887cf631441ea14d21ff5c3c70f7b0270877d736d439ea3c861bf3f68b0d792b45867c0f90c31db5b6217eaa4d50b7391d58578ca8cc29bd70d613d9ce51096a35f08473a446c21907bf60fc1727d075d174f836c9c97c19547b720ba190a9054c35968263b34fc11096db6077a27ff033790528158e832408af50ce034b3779011f26fd804c3af9c0046226dff14bde6ff02f8f87f3dab53bf7cddff5fad6b9eefce305927e2d38e53ef468671f6912a0afabf4c027d1ae3473e6b0129df2440c90f897cb6e7c06aa0abde0a80e5edef5faaf66c82e67af08cb43d555cd59e9932158f43d716679d88abfbcc91f3c9e52f4f76f20a95d578bea39dbc3beefa1e0c3e7b0efd3ef0577a2d6b53badcbc09dc50e790ed997bb676852363bb1eb53d9d7d64c7aeb5b3a96756588fdba8eab19dd35413a6e9192a3a744406cb39fdacf85ceca3a28e6d3492973209c0d396bba781ca38bceae48995d271fb47f8b8d8d332dc59f98b0e23c0e9270d409b9b844f6bcdc0feca16dfeab1b46faae07337b024a69bc564d92dd957d6b6e7fcb3cb71a5c7adb7a61f72db3c6fdc6d52c92636839dc01b2ee3be2d8df87166c23d93435ebe7f79ae2e9ee0d67ec1156af2fa62b5533a9dda9674446d41a1bc069c02ba2b4b9952a5a49827c8d1b194ec688b6bdc341ef70fd9fc144f0cf452a596754b9ecb3835fbbd9ae29720ccd4d9b4661c14a832e6ce96d95fc1996ca60a09664e17ad9324943055910dc768c7e87c8663a4eb3fb1aabc6598c179b80c56c6af362666492310b3a121871990a8c2ec693d6125e57cb06abb5f18213a178c06874ad5fe36ca1afc93f9d17d05c866bde08a765e9ef898af26c615d77efffbcbb54a7b95d5887eeae834e0f572d2419ab8c4c9825c101927added6c9d6dac87fcb630ecc85ac5aabc2d395f805687eccaeb3990e6d59793b1aac92e768d63490954b0fd2b3d582ac8a72beb6db415e0b376aae5d3ff056da51ba2b42f18c958c5503aabb949275587d4a12a997218153774ce6a911436d54334f9fa9eeee7714e212668a6652b3952dcc0eea94365c4148c2d58aa3b4fceb518426ba2896d7145435c52e6a100b4cb50297f24a7e9417753ded96f09e484f0b4eccc843273aa3f65387699e69b8bc7c54d6e001fa68afd94532f753d698cb1afc4c0d24b9a5da4d5012d6fbca69606449a4aaa3402a5289220d27dfcc06933d407449452be22475caf892247797a90700a4347de0a31a3c1f6c291ca6bc508d9e9daa4674ccbf230d1464916fd8ba68ac8f6304509714b225722bc9114bde6487ef0f43439bf58921a020a310b91ab3e8510e437422c572020e80cea105cee8b6822e704540ba93a9a02ee65c500038d167f47ae8c3f46a8b09f74abbd8fa2f8e6c7c5c9a0d3dd093b31eb95bcb4f452e298796d2daf3c5852209dfcf53b4ee6d7f3a7679643c3adde15a9d3f76bc8e87f59bc7381386239613eb41c80def6ce28867487084a4ae37e267709bc12c89cdc889cd26d83a391366158c41b005e0d8d67fef0a6a7e2f5d34de0fd39a3e7212cd06e526467744243335889b3997b67218ca53bb106465d65431d0c36918b73bba4c4301d026152e5813046b9e797f1ee54cbe036be85e3b69982eba6a12972b7d608b7cd9b2a5b1f5c452d2bd0bb9663e7444b18e9df057feb7122b9aeaa2959b2a5d4ab46671054d973622a07b47494d145004a4f4e91e51af8a7628722ace14063578c9e9a16604e80f56726da4a359339fa0809835e0d24b4dad2825400f20926c90e5c91c83a184815aa8323a375ef119df84008b51139444d8e61d22047aee10ce2e3a084d05e444197586c20631a530ffd30ec47e460adc3e50f9be1ebf50400f2afe65077b209b63b05c2351d1918c00e5794a7071144ad237b5a9c51b706fc78d82f1a986a6cbdd03460a83419c551338cad1358063bb51f63106b5171817b8c88bd5f79185cfff6262da7c7d41667a2330afd9c294563a98da2a43d79a14b509040a23fee4c4f6b282a26dadb6a12ffe8b609491d7d8489191c4236cca0a11483ca4886cf59e041adc2e21ff99a0d0f8e0012878f84e443abfa8561c8141ca0dd12e2386b0c8de433c72e721903b75d0c11c1de85d0bf0c02cc4411a1580f0a90a4fb62d84ef64de425b6cbb211f8e350088b05d9840cb7b5c1e9eb9220e6b84b506c3ab8b8328b4e2c177bf3c80ad8c9f604f9a1ca024359a40104e657a0740a7ed032ce2f9015ca32740915f78003a3132c015d695900748e88801d2929800000000 >>> (33*(i-302)))%8589934592
def b3_11:Bin:=⟨7200,7500,6565748,5411000,302,3707416,nv3u⟩
def nv3v(i:ℕ):ℕ:=(0x2ca16c9ceb28126a6ac9ee9f49b2757ea4ac9bb378cb267aaa72c9808d69b2584291ac94041d5b2479389ac8fb449eb235cdca2c8b2350cb22312df6c8658609b20f7bb8ec8158f23b1fb1bbc6c7c295adb1e60282ec76cd229b1d03ce9ec71473b2b1b9d5c52c6b9a240b1a2d656ec65c8043b18b46a62c5fd2bc1b1732dbc6c59bbf2db15a91d42c538520db141787cec4d2f972b127e6b66c46bc85db10de1066c402d00eb0f36b8a6c3982040b0d88a05ec32bc75eb0bd3fedac2bdd2afb0a19072ac24e4e79b0857e88ac1dd461cb0690ced6c16ac42eb04c3e2fac0f6d292b02f14b32c0817a86b01192b46c00ac4b6aff3ba4debf92b94cafd58d7a2bf195ff7afb70e176be9ebff9af983de92be22e030af791e9aebda5c71daf59b1c2abd277aefaf39f8e1abca80184af19f566abc276075aef9a8af6bba59d17aed914092bb22bc82aeb838b2aba9ec393ae9717dc2ba19b6f2ae75b2a9ab9939b16ae540a32ab90c7447ae321f83eb88446a1ae0ff39eab7fb1616aded877b2b770e672adcadc076b6e5bb5eada7f2296b659985fad84cabe6b5cc80dcad61669c2b53e781bad3dc6906b4af8146ad19eb62ab41f9f6dacf5d5d32b38ed584acd1869c2b2fd2669acacfe71eb26a94e1ac883e032b1d7239cac6345f8eb142d533ac3e16f72b0adac2dac18b19d2b017aafdabf316852af80d403abcd46452aee9298faba7416f2ae50ade1ab810890eadb76327ab5a9c342ad1d4b80ab33fcdeaac8268feab0d2b132abe6bda4aae62750eab4a4b67aabef2136aaad1431aa978bd3aaa0f19deaa6ff506ea9705e3eaa482e1fea8d0e316aa20378eaa830aa21a9f811c06a78fb50fa9cfbd1fea6ee0585a9a73a152a64b9d1fa97e8905ea5a87d6fa955aa55ea504a7ffa92c9e65ea4601e4ea9036594ea3bad00ba8d9f1d42a3147c54a8b03bd22a26d205ca88643f02a1c4bda3a85c0a8d2a11b55a1a83190062a070e9c7a806d4b6e9fc57b81a7dbd8f969f190c32a7b09d2529e6b9d36a7852190e9dbd2fe5a7596691a9d0dc58fa72d6c7a69c5d5f7da701339d29babfef5a6d4bc4a29af9a534a6a806d029a465373a67b137ce99920ae7a64de29ce98dcccbda620747aa98269a1fa5f2c9602976f7431a5c4e195a96b75c12a596bd62695fe52dda5685d0c6954459a7a539c0d8694897181a50ae90a693cd9b79a4dbd5e4e9310d897a4ac87a96925329dea47cfe98a91949050a44d3af2290d50ce9a41d3cf4a9014a0a2a3ed04dde8f534c6fa3bc92ea28e911140a38be75568dcdf003a35b025a68d09e9a2a329e43328c44ff03a2f88d18e8b7f3108a2c6fd43a8ab88091a29534eb289f0ee7aa2633445a89287b9ba230fb892885f28cca1fe8aeb28794f6dfa1cbe29fa86c9e6a3a19902da285fdf8e6a165ebcda85312e71a1329dac28463880ca0ff18a768395067ba0cb5cefe82c5aa81a0976ab6281f574dca0634229681246649a02ee378280527f819ffa4ed0e7f7fc13d9fc5846167eac2c329f908456a7dd7c1139f5b4edce7d02808f9f25e41fa7c2c6b559ef0444a67b5582109eba6f87e7a7c954f9e83ccc0e79a197429e4cf085678c5b3829e15dae4677e8ea499dde8bec6770b3bd09da703ab2762ca84d9d6f422e6754d2ff69d374782a746cd2fc9cff13b4a738b91929cc6a6d0a72a96be79c8e00e2271c662299c5521f4670e274849c1c0a1226ffda3229be2b945a6f17ee2a9ba92f98a6e3155c39b6f6d14a6d49da139b3571c2e6c617b3e9afb3dac26b7839659ac0d0d866a8e14a89a862b4f669a30d249a4b4d18668b722f89a10363ae67ca563e99d4e6bd266dca71099995ea5665ee1587995d9df9e64fea1b99921a4bfe640e4bbc98e572fca631d13a498a908b52622af983986c65ed26137fd69982f8aa9260441f6797f276ece5f4f5f8a97b52abb65e59bdde9777a617a5d633a6f9739e90465c6bd54696fbf383e5b738e6d96bdc59825a7a65ea967f5f42e59805bc39640c084e58856ffc9601e95f65789a29795c2d9d2e568cf398958391dfa558f62fd95441185a5490f0c7950458c4653919cf394c4679b65291677e94843e096519050629443dc0d2508e579b940341a564f8b7d2193c26ecfa4e87c0ea9381638964d8322ee93401fd0a4c7da32092fea3a1e4b77417692bceefaa4a6ffde1927b01d6a4967d8539238dc326485ed0bb91f67e09e4754e70a91b3e758a464a1b2c91711819a453e6d0d912e1047e4431dc9a90eacfdea432469bc90a756d7a4216145c9063a52d24106dc62901fbad8e3ff6c1b48fdb97d4a3ee5c4388f973c1923dd3e3d28f52a79fa3cc120658f0dda60e3bad79d48ec8d45523a98effe8e839573e398382c38e3e1db56386d32028df86d1163755fd998db2837ea363de5638d6c60f423524e93c8d260568a340b08fd8cdf70d2232f0447f8c98a327231d49b9a8c519c5d230b80e248c0a5c6962f9a9bf28bc2e34162e7c44d98b7b30d9e2d5d08ab8b334527a2c3ce73b8aeb201ee2b1be0598aa2c1b3e29f9f3d68a5a29da228d7217f8a115885227b3692289c84da8a268eca8c897f0936e2569458789358b22a2442d9dd88ebd35ea231b875988a1e1dce21f34dc18857b68f220ca2cdc880d5166a1fa0246f87c2b254e1e75343e8777d94a61d495c0d872cc63861c1c9b9e86e1790ee1aeef2b18695f1be219c06107864a3035e1890e65f85fe3465a1760827585b1fe3ca162f350685658da9e14fcfdcd8518e29be13c9dc8484cbfd00e1295d0e3847edcc721160daa4843181dca102af97c83e3ec2e60ef42d2083961ba9e0dbc75448348103ba0c83d19b82f9c9d0a0b4a41d882ab4854e0a0fc5aa825c8bb4a08d45cc1820d93db6079806cc81be60b4e065ac377816ef22be051c926f811f482b603dd735e80cf629da029d65ec807f416d2015c69c3802ee483a001a7e897fde4bca5fed7a3e37f8d772adfd93d9767f3c668e1fc4f1ee57eeb19dc9fb0973d37e9990fedf9c2d7df7e47cbdc9f87b4aa97df5ca5ddf732cbd07da38c69df5e95af07d5111e79f49ef7a47cfe5abd9f353a1877cab66d29f20758317c58360c1f0ba1b3a7c04c8509ef6bea3a7bb11d851ee1cc4c37b5d358e9ecccaa6b7b091051deb7b9ac27ab4adb35ea29955a7a600d96de8d699c27a0b2fe05e782a78979b614731e62dbe3b7960bb321e4d7dd64790b24001e381048d78b54ebf5e2293340785f3b51de0d069037808e9991df76a55b77b259765de1be7cd775b8aca5dcc02fdc77047d759db637d0876ad31585da05ced27655a6529d8a724b875fddc431d7477e3675a5d3095d5e6dac8754d8a839d48539e774f502905d3229b0b749c3b0d1d1befdab744333d79d05a613c73e9ecccdcef4c531739065c91cd8e28fb73369ea91cc268c0c72dc97485cabdedd172824f825c9544db77227c7321c7e9ab2971ccfe321c67e05927171f45cdc5115c587116a98b9c3a3aee170bb1d979c234fc92705f505a1c0c544cd700341ab5bf5486f46fa6f1635bde2c2656f4a5f599bc6ff67d6eed8b651bafc22976e90755c5b987460d6e331d159b81160376dd582669b69a706a6d77a5245b52275fa6d198523db3a9703a6cbb22391b22f5e786c5c7c37db0b440036bfd92f35af3814276b9e663e5adbada2d6b3ef5eb1ac3c915e6adf41cb1aabd38ff6a7f49afda93cd0546a1f0d69da7bb569f69be8cc91a638cb1e695dc79d5a4b52d1068fcbdb59a3307baf689b6ee09a1aab6356839daebda023dbd767d801a4d9e9bebca6775e2d899d12e54167137e5359b88c76b66b0d3e0599fd9175664de34b19871428a65eaac5d996e3d9d365872ee1d9555567665236aa1193c5b79664bf5f63d9234fc54645b0cf2190a323cf63f6731318f102d236391918d98d7c1769632c682798be6e1b862c6f6a658a508b2362613cce188b912bb61fb3a6358720778f6194ef28d8586b8aa612e5ae1983ebd51660c77d4f1824fcbd860605632980b29bf35ff8e54c97f1444675f912a5c57d74c4305f292520d7bd41a485ec0d557d7a3245a65e583abf1788f453e5def5512d76eb18005d86240ed7545bcd95d1ca76dd739f32b25cb2dee9d71f778725c48ca3bd704e8cfb5bde691c56ea46f2d5b73bb4296cf91de45b08c06556b4c97f85a9d783a1699edc3f5a31e275967efe98859c5fecb9663fbea15959cceed648e5a5458ed4c91562dbbb6658807d63d6127e09858135f1655f72c8a857a5f15755dbc724f573833d555c04dc4456ca263cd5a4c0537565bc83955891ebd355ed1975956d68ec3557e199b55519eca9550ec852d535c0426549f25435519cd3d3542f3012d4fdc5a4753bee86654e1a9612534e4de154c5785c252dd602694a9327dd526c1ed7148cd7ae651fa8992d47067d5a51889ff85453e2db0511661a5143748a5b50a3ce34d41a991c95030e54253fdd42604fbda66693e0f9a834f4a113953c40988c4ed62550d3a703ad44e61e2421389e7fa94ded47a0136cb65564d7854fc934f6ea1d4d0309e7933210c3c4c8d65ef93149c9ea4c1768a192f7121574ba1118892d9710ab4b2a602dd2bbb96094ab35419129deaf8b4a3becd0528005b4749c429d7926209747494c0ab0d243f619148d38edc5225cb822485ab5d89207898ee47e17f2151e9301e34767ea3111cabf0e446edf67fd1ac363cf4673a383918d9587645f8f0b0116edcca4457ddd7691500be1945026946113122a8e4486938bd11220fb1440a5bb210f306b28438dc120d0d3d3a8c4310c33d50b487b6e4293616a109522b5342159b075075a47b541976f7250560ce064118de05d0365bba94099e619501690df6401a87018ff6ac23c3f9ac0100fd6ad5b93f1a90934fb6945a23e99f7d70f9660f1e3e18f522cf7612f453d9787bb4f55aa3233d15aee18f35267b53c9369d34f14879eb3c10b7ca8ef3cd6a53b8d97fd4ed2f7ab33b0a099d8eb2062d63a860bd9ce90f8bbe3a019ddbce6fcf20c397cbec98e4e8924d38f76dc44e2d268ff3871a9e90e0ba728b37eb724fcdea0ab493764c60c0dc850f7c36dda42c4da679b5436560bb9cd8484aec35cdfbb8cd6271a4a354573278d404055b34bc70fecd1df07f73432f4318cfb81dde33a8fbacccd8f42b8331e86578cb64721432939311cc937a763320820b4cc708ddff317c2e134c4d8112330efb9f8cc2a53bee3062c328cc070595f2fd5485f4be3964562f4748504bc0057932eb8c1a78b9c52db32e29b307cb787e12f2d9a1b0b0b5486c5c2d09f8414b306c9682c7949314b0c2f2582be80c570ae7ce1082b5640244ac348f292ac3e2ffca9e9f63e2a30f3440a79d0f9a299d6f3fca54dd45e290955350a2fc3d792874a3588a0a843a127df57d109e51df56274970b709bf908d926b2ec130999db82f261bc7de0973fe51a25840200494df871724eb98500927c955b24528890c901706cd23b8d07288daed205231e6d90c8b43ed4422835d70888d64e7221e79d8048665eb18214b2b15c83f2b85a20ae036d0817caaf2201023a687f03b7291f7188c587c87d0cf1ed22fae87a08eb341e32152447786f91e1d9135c707501ecc41cef8e1107279b7c01c4d1a5486fee4b071ba9d6b886d5f96d91b05bf35c6acd8ab81a60cf9306838155519bb03618659f2483191455f846302a524186cc27006062831617c4439d45dbea919171ad40a45b1700b816706df0c586b722e15c50b32055bbe4441518a54ec53083c2b146b355d050505d5713bcb3fd04d942949130d194c44ad37f5f125c5cd7c480e3c9111aa758a045443b2710f759974427552631042fe6603fa1561d0f8d587403cc816470ed65b33439e95e5c0e1df8e483704f4b10d642264c341a99a00ca8c6f24312a06790bebd3e282e32ec380b2d3443c2b34f1dc0a6cd0658282fb24609aa8d3b82522b96508e64b8d8220d806e081fe6da81eef6898075733c9c1bc7b3a9068bfde78189578df05be04384155793c004ecf3bec120c87bd04185e1dc0eb24d76033fa7ef80b45ecfd0261e282c07c28a4c017d6339c041e3dfb008de446000000000 >>> (34*i))%17179869184
def b3_12:Bin:=⟨7500,7800,6933557,5411000,0,1,nv3v⟩
theorem nt6m:b3_0.follow 12113000 b3_1=true :=Kq
theorem nt6n:b3_1.follow 12113000 b3_2=true :=Kq
theorem nt6r:b3_2.follow 12113000 b3_3=true :=Kq
theorem nt6s:b3_3.follow 12113000 b3_4=true :=Kq
theorem nt6t:b3_4.follow 12113000 b3_5=true :=Kq
theorem nt6u:b3_5.follow 12113000 b3_6=true :=Kq
theorem nt6v:b3_6.follow 12113000 b3_7=true :=Kq
theorem nt6w:b3_7.follow 12113000 b3_8=true :=Kq
theorem nt6x:b3_8.follow 12113000 b3_9=true :=Kq
theorem nt6y:b3_9.follow 12113000 b3_10=true :=Kq
theorem nt6o:b3_10.follow 12113000 b3_11=true :=Kq
theorem nt6p:b3_11.follow 12113000 b3_12=true :=Kq
theorem nt6q:b3_12.finish 12113000=true :=Kq
theorem first3:b3_0.first 12113000 6199157=true :=Kq
def lane3:List Bin:=[b3_1,b3_2,b3_3,b3_4,b3_5,b3_6,b3_7,b3_8,b3_9,b3_10,b3_11,b3_12]
theorem route3:Route 12113000 b3_0 lane3:=
 .step b3_0 b3_1 _ nt6m <|
 .step b3_1 b3_2 _ nt6n <|
 .step b3_2 b3_3 _ nt6r <|
 .step b3_3 b3_4 _ nt6s <|
 .step b3_4 b3_5 _ nt6t <|
 .step b3_5 b3_6 _ nt6u <|
 .step b3_6 b3_7 _ nt6v <|
 .step b3_7 b3_8 _ nt6w <|
 .step b3_8 b3_9 _ nt6x <|
 .step b3_9 b3_10 _ nt6y <|
 .step b3_10 b3_11 _ nt6o <|
 .step b3_11 b3_12 _ nt6p <|
 .last b3_12 nt6q
end Iris71.Certificate.Corridor
end
section
namespace Iris71.Certificate.Corridor
set_option maxHeartbeats 24000000
set_option maxRecDepth 32000
def nv3e(i:ℕ):ℕ:=500000000*min i 947+(0x2c99a269633e61ab0ab87a57cc65a2b9b54835a59e99abda545553baf56a4164314f0c35da5f9f6e5230faf68afb29f42221d69f594984ecbf9066f35c9d33f4541981e6efcb1d47c2513b4c924b6f709060c51c72f73ee31585f3148d0a888305d7c309e5620fc3d3903900277f991313eb225e1eca72b4f1d35c576a4123ba2c8905c8231d6df669576d58b3a357c8c45a2523bacc5656c63bd01b30a5126d7b4a9c6b8ad34059d60e7aba88a69531ef30a4742b04fa82db2688a53529d0bde8fa1d7645278d8213c1174ff0ae627a0ebd53a461f31bbf83dcd2c891e63bf02d2eee58b15fb8bf4a3e71904becd5622ed0bf8feed85473217ca335a3b5168bf2189b2713040dfd0a1a0a5a009cc9238347148c0d27dae0000000 >>> (29*(i-947)))%536870912
def b2_0:Bin:=⟨0,2500,5931584,5411000,947,6388805,nv3e⟩
def nv3f(i:ℕ):ℕ:=500000000*min i 888+(0x2a67e777a9466412a366da2a85f656e9f68e3ea74be17e9ad6192a618003e95cfda2a4c9eebe906959ea36589928aaf595a1ed806e84ab0c4a063d2867e637599eca0d8677de22b9d21713a711f9a29b6b056e6a2ba1c99a7a81e63056d297d8172a5bafbe695fcf72a542cfd39416d86a4c7f47e92263aa244a880e902b8fde3caa5828e273e9e34865388c19a3a22c3dd498a03134a23d21df87e3daca1b4457685bc41061295913838c876609c6c6f8154ea7a00d8e207f15a281f7ccbb97ccee3e9eea31e47a80dfb1e55cc7b782bc3bddbfa69c75cfbb2dd27cabc736cee95c8e42b571038445bf317d66e93a069b5652eb6c1d6545ab7fc4c69a0f359a181be4671e698d976b93b6495e5398d3db7b6207826582f897b5f7318857897ae25cd6a2656e1501d5a31c9016370fd25784a67558ac06854cf53d94dc68075211e95d42c0c9e4f4c7e4d379b3e84c7f292d2c5636949a9ffad20f207846cd16d1156f03f43e882e1099ff1040e56c78fd8353e3dda3730f1465213ac6ee54e4e917d37ab9cb0d86bcf534884ca0cbcea14315d0818bf11b4a2e29d8a8b2352ee2aeec774a53933e27abdd54981de65246122bc8ae3674210e9fd07d89d6c1db45c5c70115331a525fe86279fa516e8b1b054c3e86137758a446ef38b0ffe5b7c38fc0580c7dc09c2aea67f08f58e401cba7870565ca540e6c4e501ce7a940000000 >>> (30*(i-888)))%1073741824
def b2_1:Bin:=⟨2500,3700,6062641,5411000,888,6334984,nv3f⟩
def nv3h(i:ℕ):ℕ:=500000000*min i 834+(0x3f10e521fbef1573ee216f7fb14da93ea5cb42fa10e867e60c859f8eea343e1502a7f7b3d4a7dc39a03f6641ae7d6d4da3f501fa6bd12a77df38f522bcb410acf20d96bfc51dc6ef07df3d3bec4e9beee1608fb839fc3ed38acefb17ffe4eb848adbaa99857e9c59487a388d2ae7fc51279c4fe1fe629386794f0775e44cb51f8d6c27ae267275785c45ffe078e5f77dfa6b9de82400b760f78ddc837de76e049cdda7ce1fb65dad6bd86ea98b5d93121d6590d57552e29bd43c420f4cace8fd21878d344100dbcfeddf873b58499cdbca12f3286435cb84e633299a97bc946d4972095da5c702903b177896bc4b83b070e4350dc267f51704f685ac011dcdafb92abebdb60f46f218348bb54a7dee8878aeb8edc0dedee1158b681734ed525364b40fd716cb544aab1990312c16eac1af1d0d2ab774b06ac9c0a5ead66a9caa160ecea344e74a78b2dd6990fb4aa4fb7a0e8ec75aea266be8a84679309fcb4bb279ebd689d28e4d26f546dd9a7f9bba64a19f097cf81aa59d3ae09518a7564eeadc9925b1cf243e76a98f96f23638c99608ccc36662d919ae89faf84e223fb3b8723465a16d419484452e8a0b4f02c8160be75ffb0a5f7e760365f3f93727b850a39e7fecf17878b3b9dbc02bf7565ba71cf670bd724c2565c2f38a56f2bfb5db665c226c0542e1a9bdccd68d802499cfbc3665a43fa9901fbdb626a00e18329d2e5f294ba5761a1945be2256968f0a66589493815bad8f155409b054e50e7751e640ed40dac314e8589f9334b3484b1e7ac925a24e047b117cd17e020f443d65510a04be440c36780fc103673d432260ee0299139bc99c4dfdbf56362fd170d19c5a0329cccfcc343d532f038fe4b4d274b2b641d88a64845927be792497a554a2412a5d488e9ae22060a6a07a155de1ca87e6c6b286f518ea30045c22ed51525be184d04e28115b2b443dce5930d8a7a042e7f5b009b3acc41f17f1705d6c5d00f9825901f3c75c0000000 >>> (30*(i-834)))%1073741824
def b2_2:Bin:=⟨3700,4500,6161943,5411000,834,6257779,nv3h⟩
def nv3i(i:ℕ):ℕ:=500000000*min i 789+(0xa401d1c747b190568e9bc5e51b77796a332039345e1e48a8ab1038d13228c4a2196fdb4397b08a85eef17d094a2d9a0d497af40fba1de809430ecfe5309c9f6de4fd3e1f54e67abf0ad4f271ea59deb28673b0d222274820d2ce5c85179c50301137cbfd126de9fa44d86dc489a9fb46b3460f31a67003bd4ca73da198dbc4b930cfe2925fcc1a54bbe84fd970600992d1bde9a58536b04acd63b4951fb98929476a72509af9949d46c68932a081d25549f8a48a6cc948d41abc9125d9df214546ba407a536c7ccd8948f13fb011d1aea0a3818870c6bf01da8cf51d3f18d6e16e2f84017c5aae7348ac9dcf7147a5c3a26bf0f74490d0178892c4fd100668421dcbbdb4370fc52865051830b7bf76a14abe37424ba54b8402f27306dbe3f20b612a94120fef781ab0d410226f40601ed1643ff138a07f48fe60fd5ddc71f8510823ebc7d867cdd1a76f88142edee8e44cbd82f5677a67af66f391c021e4a5f77bc44c4ef77e90516ee8fe119da9934f3b020e1075615e2ee97c28add068fe1b9baf05372d0f89ce456c21dc613f9f386ee8eb7035dc06df1a3bf1bb8e624b71ca65b6d8e3b42d9c4ca29b0d72c135c436f46ada4e94d456dbada5ef31fb465b5aa681a4b22ced0d9599ad742d33013bfd654e633cc933266d8f90227b196e2176276c698c37e2119841a8af3026beea5f93a280bdb222d578772ce2eb0e8485ca52214b7cf80cd6ca6b09ad3572f959ab6e64b1d68c2d6095f46abaf7b485697b2ccab9f6441541bd382a1ebdae537345e4a550a9914772a14a888206750431e8a9eea83993a9aab7a6ebad034d074f8a986d175d2d943ae25496c7549bfea8491d8878d205f93c23a16721466cfff68b2cf49512fcf5ea1f3a4e0430e9f54846a7ce1056c9d320402d0e3fa4d7167d913ce4f7aec189e87068c3c2fb4c876a14f44e9c39761cc837cd38af45166f9accf4dbab4fc9b03c6d6352393d4687dcd2ccd661871939b947318cac18614a65bcbef41c2976a14622dea98305a00aae8b05582d9594dd0d2a3d61c252a0afa4a18a71b13ba17d8268511c24b2a858092930b291d9c90022c1b080439e3cd4836f6f60ff3f4751ef345ba3bfbe4cc741fbc18e089ddb1b19d89034438b5c64a40ca8c17c88d17356f982c753d7854fc7a68a2177a5134610e2249106f045291c80825adf80f4bc1fc1c96f2ac352a08406246e200b4687f614870a8824ff50f041dba770736676a0c61578414a90810211951f031b64800425e1b004273d500000000 >>> (31*(i-789)))%2147483648
def b2_3:Bin:=⟨4500,5000,6254028,5411000,789,6172226,nv3i⟩
def nv3j(i:ℕ):ℕ:=500000000*min i 743+(0x338526bbe6f6367dcdbbaab99b09c977352554be684dd60ccc697b39900974f30dc81665f5a856cb9d0cfd9698fb8b2be7163e5528118ca4e4dc593eb7eb3266dade649fb24ac8e1bb599104fdd32086f4663dfc14fc75bdb2f8deda3371a41bfd63145fcbc5bfc93f8aab2a3f13a8ab9e23ec8e9c40fd0b78741dc0f0cc3bf6e15fedfec24db7ed83b511cf05994f9e0788ed6c07aeac380077f02fe2e8035f894833be98945f7c3b5f4af68796fde929d08bca7afe3785294baeea8321dd94fca9baa91397744ebc26e6936db5c90c71bb89d78ed70313bf2de4bfec5b86502db685822b6bfb4e8ad5d446eda75e1cab461bec967ae0a82cd2e636d95fbdb2b232aea5634a68a6c45c387d8441ed5aff8c4915ed148bebb5f7a757233a63adb468535a437556b239b4d55fd40a5ab65f84355a1a6d2a8ec500d4d25da9a90dca8f50ec85d69f7896453a2b9d4a6ac2e534c24ad5295dfb70526e7a55a4416c73474aac3a8c22caad135c18ca1cdc85f425f06e68242d504ff8af5a9f5180b53d62384a7840c794eb761679ccccfbb3854b2fa6e1d8394d71f3619a3febdf3336e1fe63d9dba4c28698597aa72b12e06ad52596dfef4ad9775b9509a45b28bf42da4ed39aac984ba6a925d4ca52360ddaa440b706c82a4a948fa59ab31debdace391637cc6ca3e818ce2bb3f1860929a2df49f4c564abb98a14d8cf12bf590a22a74cc43f9a6b8873c1bdb0d087e12172ede4428943038458aafd073c4e060b8beaa4113933e816aab0b015b11b9ffbf01f3f98a9387e723f40fb650eddf3c8ae03e1895fb7b6f8950f55a881de7a972bbc91165a78594e8cef1f84f5db1622fbafd50cd752f0d4ee8c59835ce5778eb96421f771f9fd72e2561605c16db35b7c591966eba2e3adbd11c71b4590d73621a6ef6b6fadf2d536c79da719be9b47868d5681a8a10ce87320d99affafb2c9ddb364bacf2ec7c274898c1bf35b1160b8961508922c0e8a6657e5dd5baf5cf7ff5ddbc30cb9f9dd817075cd0ad9ea85d5a5c874eb2f62e496264018abdb219756d2dfaaabddabf1542898faa12684f533ed538a4b0686145c3b69284480db4fa070849d6e745d37357b426716f464bf7b97c9617df7d287e05b249937524844b7828eacb83d199d72522bbdc8044877178872d0c2d0a93dbc20d9621040bfedbe7f98e7c0fb615a71ef1cb043cee323a77f05690ec060511d051a223912445a70336334dc81f069b1351f5352c291c68621784ccd52fb191c74d6313be510607c7c54bcffd43172084e12d417c5c588299d0ad01edd151f8407293cf2c2507477409cdb8ac93197402252e4ba448521b388c8cb7d910e565f21158a00401b8b887c158050efe2c7d1cf2b08037d0cd586b75ee20ce8f78e18c5c1702f71e5185aae09d8aceb89a148ebecc26fed68c49bdda988af7079104daa301e77a4c838a5664868b1fe00c0284f015dc52502764b1a8461c75c07ad50160d2ce10c15fbc0282336752034e0c540469523c046a94080000000 >>> (31*(i-743)))%2147483648
def b2_4:Bin:=⟨5000,5400,6331338,5411000,743,6064057,nv3j⟩
def nv3k(i:ℕ):ℕ:=500000000*min i 698+(0x1f559dec3ea1561afd2aaa18fa1f679ff3c98ea7e698ba57cb20eaaf91ef181f1ade70fe23174ffc1faf12f7f01dfdef3d7d67dd2d7657b7b0a24f69ef971ec8c4277d7ae7717ac7bfb6f531d513e9a5589bd1c84657a080835f3acb36fe6900907cb88336793d6a83f2126519e351893bc4f7eab786906fef06504e3dfedcabbbe1ed46f78bbcc1eea637b9dc67e943b702d39f6a63e7fecd7512fd8c26b17afa8b7f75b91f23eaf96a05d4ff695fa81486674c4d9fee90d6ef3d120aaefa049a9af3c9d84de7142ab7cd27b6b7984b14372c8751ee50e4d4bc915e107901b587f1c10024e2fc711bc4ec554387bcbb5f0b3bfd4e0df1ef9c0ac1d3b7f31416efa0f2f8deb6d10fbc5626b7767ab9cee88d1f3dc83f541b7eb47ff6d9ac666d6b8fbdda46ef0bb36c434f6492e28ec495aa7d80018f3aed9c99f5b64686eb225d05d5afc5cdaa347d0f521095669f6bdafd35641afa57cf2b748988dae8c6a073d0f3d2cfa0b3b4433efd5f56792266ece88ba299bd9414b354004d66596e5fcc15341f96ee10672b61674651c94e5c99978f591f290332162600e3dbb4bbc715bd398ce728171743baa6296e6e6c48a322f87cc39070d0635f614e42e4c1f6d73582a0eb6f02a5881e000ce6dbf5926e77d6001b6f818ad9deadd39cbcb074fb78092aaaed6023bdd556836b9fcec71729cbb36e27c922dbf7a0eeb73eb62b6d1b041ad76e9875a949176b475f9136784523ecc36ce8d92c4c96b1a2da4b61d8ef0ec0d5c5ad7bee43faec57d4b5c1920a6b54c086d64c6993abde03f756452a16a99a1b854d4ecfaa8ec8ec5505d4b929dc07df53587e2ba5f13ccd4a61c2ae91bfa99d1d72c38a2ec2be74452ca768598136d051059b9fdd78bd3e309bae794a2bccec3e9209cbc75f737e0ec9e6c8f4dfcd2b46de9988a53f317434725fabb37cb8d8eb2964aabfb2af331aa529f90849eac708930296d3245dfd2e456b162c842f5ed8fb071b31db4ae82380e72bc69621138c5447d316f75bba2a89d1ac4e44dd388ee23b91026198e1cdd5bdc32d8136857e0f4d0940fb7e0f093794171bff0820413d7024813ce010d88d3fb10e707e803a0afb3b73a1f2ea715bdeb70db7af28a12f41b2b09e4a010b3c20eb13775b0b8cece748f9d62e8453a5180b573b9c59ae59fdb7dc795e7c387d3524700ebedede44ef99b8d654a36a40b856c59fd88d6d69175a9efe2d34c606c6689b8756cf54cc519ae2a85b2e3299a64d36194c7bfaa958baeb9a30fb768061019124c01735d17c54296af0eefc65d261a8cb85b76d96cd308f2d1d9785594101e6b08c75b95d2b67f2b276faa55524af0a8aa39bd4d5d54aa92c79f15159f910a0b4c9853d68dc0a72cb7ed4d580f5698ac2afd2d4e097a5282b01494c9070909063691d0ce75231ed46d45377ecc886177690ca57e62110b5414118dc76801f6af4fc17d661efdce693cf0ab3077ca4170eb63f5b9ce620ac38beec7a6f61fdb0da89e1d9ac9acab3483a17e66e6a1e4c9899ec98a872e2303ecb265e582fbcb8632fb168273a92bf06a1255b6a858a7169681457af3827987e9c4d020c4895a3d41922825a2233708dc443a5b9c840ae860ff3d6dc1ecc08ac3b5f95e4724bd220dbac2b61a577d9c3271ba2860668f40b7ce8e715d967082970c6f84e5b1c9893a49001151c406205cba683c2976106f2e2780cc093741735921429d196b04a6b4a90825d3f80dfb4b2817537888255becd038183f404ade25004af14b80000000 >>> (31*(i-698)))%2147483648
def b2_5:Bin:=⟨5400,5700,6410697,5411000,698,5937193,nv3k⟩
def nv3l(i:ℕ):ℕ:=500000000*min i 651+(0x95bf479895abc27f959418f595798805955ca763953dd31f951d4a1e94fb3a8c94d7c80294b30ef0948d26ad946622c6943e13e79415087793eb0d1193c02cd6939471b29367e48c933a8d6f930c73ac92dd9df092ae125d927dd69a924cefe0921b630b91e9349f91b668d5918303a2914f08bc911a7ba290e55f9e90afb7ce907987249042d06b900b964b8fd3db4b8f9ba1d28f62ec2c8f29bc898ef015038eb5f79b8e7b663e8e4062c58e04eef58dc90c838d8cbd138d5002398d12dd7c8cd550538c975c298c59025d8c1a44428bdb23208b9ba0348b5bbcb28b1b79c48adad88b8a99da208a587f938a16c9ec89d4ba2c8992514d894f9042890c77f788c909538885453688412c7a87fcbff487b800748772eec4872d8baa86e7d7e786a1d437865b81528614dfec85cdf0b48586b457853f2b7c84f756c884af36dc8466cc55841e17cd83d519dc838bd3158342440982f86d4682ae4f578263eac58219401681ce4fcd81831a6b8137a06e80ebe253809fe09380539ba6800714027fba4a1a7f6d3e5f7f1ff1417ed2632e7e8494917e3685d47de837607d99a99a7d4adce87cfbd1ac7cac88497c5d011e7c0d3c897bbd3ae87b6cfc967b1c81ee7acbcb487a7ad8fc7a29ab5f79d842c779869f887934c1f378e2aa5b7890590f783dce5e77eaf1307797bedb774437b376f05c09769c2c2f7647a87575f2d12a759da69c7548291874f258eb749c36607445c1c273eefb5a7397e37173407a5072e8c03d7290b57e72385a5971dfaf137186b3ef712d693170d3cf1b7079e5ef701fadee6fc527586f6a526d6f0f2f6b6eb3be916e58001d6dfbf44b6d9f9b586d42f57f6ce602fc6c88c4086c2b38de6bcd61b76b6f3ecc6b10d0556ab216896a5311a069f3c1cf6994274d6934424f68d4130a687399b36812d67d67b1c99c6750734366eed3a4668ceaf1662ab95c65c83f1565657c4d65027135649f1dfc643b82d163d79fe363737561630cfa3f62a631fa623f1cab61d7ba6861700b4761080f5f609fc6c6603731925fce4fd85f6521ad5efba7255e91e0565e27cd545dbd6e325d52c3045ce7cbdd5c7c88cf5c10f9ee5ba51f4d5b38f8fd5acc87105a5fc99759f2c0a459856c485917cc9458a9e198583bab6557cd2a09575e5d9656ef461a567fe3a55610364655a03e0b552ffb0354bf6d3d544e94c653dd71ac536c03fd52fa4bc6528849145215fbf451a364745130829f50bd56815049e0274fd61f9d4f6214ee4eedc0254e79214e4e0438744d8f05a24d1988e24ca3c23f4c2db1c34bb757784b40b3674ac9c59a4a528e1c49db0cf54963422e48eb2dd04872cfe447fa2873478137844707fd20468e794f4614ac19459a95864520359d44a58c65442a99e643af5e264333d92d42b80b01423bf3a941bf932b4142e98d40c5f6d54048bb093fcb362f3f4d684c3ecf51663e50f1823dd248a53d5356d43cd41c143c5498693bd4cbd83b54b6663ad458163a53b0ed39d2c0ee3951881e38d00680384e3c1737cc28e73749ccf436c7284036443ace35c104a1353d85bb34b9be203435add133b154d1332cb32232a7c8c6322295c0319d1a10311755b9309148bb300af3182f8454d22efd6dea2e763e602deec6352d67056b2cdefc022c56a9fa2bce0f542b452c102abc002e2a328bae29a8ce91291ec8d528947a7b2809e382277f03ea26f3dbb226686ad825dcb15c2550af3e24c4647c2437d11423aaf506231dd04f229062ef2202ace42174ae2b20e666c32057d6aa1fc8fdde1f39dc5c1eaa72221e1abf2e1d8ac37d1cfa7f0c1c69f1d91bd91be01b47fd1f1ab695921a24e5371992ec0a1900aa07186e1f2b17db4b7217482ed916b4c95c16211af7158d23a614f8e36414645a2d13cf87fe133a6cd112a508a2120f5b6d1179652c10e325db104c9d740fb5cbf30f1eb1530e874d8e0defa09f0d57aa800cbf6b2d0c26e29f0b8e10d00af4f5bb0a5b915a09c1e3a70927ec9b088dac3107f3226107584f2606bd32790621cc5405861caf04ea2384044de0cc03b1548003147e9902775f1001d9f5dd013c42f9009e465c00000000 >>> (32*(i-651)))%4294967296
def b2_6:Bin:=⟨5700,6000,6488031,5411000,651,5784613,nv3l⟩
def nv3m(i:ℕ):ℕ:=500000000*min i 575+(0xc233c703c22083c3c2092d17c1eefaf7c1d282a8c1b41ec1c1940d24c1727b3fc14f8c19c12b5badc10600f2c0df8f24c0b816abc08fa5b2c06648a2c03c0a6cc010f4d4bfe5109cbfb865afbf8afb3ebf5cd7dcbf2e0191befe7dedbece5213be9d82ccbe6c1489be3a0b71be076b69bdd43818bda074eebd6c2528bd374bd7bd01ebe1bccc0806bc95a2e2bc5ebef1bc275e92bbef8406bbb73175bb7e68efbb452c6ebb0b7dd7bad15efaba96d197ba5bd75bba2071e2b9e4a2bbb9a86b66b96bcd54b92ec9eab8f16282b8b39869b8756ce2b836e125b7f7f661b7b8adbbb779084fb7390732b6f8ab6fb6b7f60bb676e802b635824ab5f3c5d2b5b1b382b56f4c3eb52c90e1b4e98243b4a62135b4626e84b41e6af6b3da174eb395744ab35082a3b30b430fb2c5b63eb27fdcddb239b795b1f3470bb1ac8be1b16586b6b11e3824b0d6a0c3b08ec128b04699e4affe2b85afb57697af6c7ba4af233b31aed9b5c3ae8febdaae45ddf6adfb8c93adb0f82aad662134ad1b0827accfad76ac841193ac3834edabec17f2ab9fbb0eab531eabab064331aab92907aa6bd091aa1e3a32a9d0664ca982553fa934076aa8e57d29a896b6d8a847b4d1a7f8776da7a8ff03a7594be9a7095e74a6b936f7a668d5c5a6183b2fa5c76785a5765b15a525162ea4d3991ca481e42aa42ff7a3a3ddd3d0a38b78faa338e6fda2e60373a292cea8a23f48e7a1eb727ba1974baea142d4c8a0ee0e11a098f7d0a043924c9fedddc99f97da8d9f4188db9eeae8f69e93fb219e3cbf9d9de536ab9d8d608b9d353d7c9cdccdbd9c84118d9c2b09289bd1b4cc9b7814b49b1e291d9ac3f2409a6970589a0ea39f99b38c4e99582a9d98fc7ec498a088fa9844497797e7c070978aee1b972dd2ae96d06e5c9672c15a9614cbdc95b68e159558083794f93a75949a2500943ac80a93db23c3937b385c931b060492ba8ceb9259cd4091f8c73191977aec9135e8a090d410799071f2a5900f8f4f8face6a48f49f8d08ee6c5fe8e834e598e1f920c8dbb91408d574c208cf2c2d58c8df5888c28e4628bc38f8c8b5df72e8af81b6f8a901ecb8a27d96789bf4b56895674ac88ed557a8883edd4881a3dcb87b04571874604d886db7c118670ab2c8605923c859a314f852e887884c297c584565f4683e9df0c837d17248310079f82a2b08c823511f981c72bf48158fe8b80ea89cd807bcdc7800cca877f9d801a7f2dee8e7ebe15ef7e4df64a7ddd8fab7d6ce21f7cfbedb17c8ab26e7c1930617ba767967b3558197ac301f47a50653279dd81de796a580278f6e7a8788330dc780f33a6779af0117726662676b195ef763c7f7575c722c175517fdd74db96d0746567a473eef2617378370f730135b67289ee5e7212610f719a8dd1712274ab70aa15a4703170c36fb886106f3f55916ec5df4c6e4c23496dd2218e6d57da216cdd4d086c627a496be761ea6b6c03f06af060616a74774269f84898697bd46968ff1ab968821b8d6804d6ea67874cd467097d50668b6862660d0e0e658e6e58650f894464905ed56410ef0f639139f663113f8c6290ffd562107ad4618fb08c610ea100608d4c32600bb2255f89d2dc5f07ae585e85449c5e0295aa5d7fa1845cfc682b5c78e9a25bf525ea5b711d045aeccef25a683bb559e3634e595e45be58d8e30658533b2657cd4e2057471bf356c0a4a15639e82955b2e68c552b9fca54a413e3541c42d653942ca4530bd14c528330cd51fa4b275171205a50e7b064505dfb454fd400fc4f49c1884ebf3ce74e3473184da964194d1e0fea4c9276884c0697f24b7a74264aee0b214a615ce349d46968494730af48b9b2b5482bef78479de6f5470f992a4681061345f22dae45630ff944d3acef4444048e43b416d34323e3ba42936b404202ad614171aa1a40e06167404ed3443fbcffad3f2ae69f3e9888153e05e40b3d72fa7c3cdfcb653c4c56c03bb89c8a3b249cbd3a90575539fbcc4d3966fba038d1e549383c894237a6e78737110013367ad2df35e45fe6354da72334b6a891341f64283387d9e432f009bf3257f3b231bf97b73126f5c8308e0ddf2ff4dff52f5b6c042ec1b2052e27b1f12d8d6bc22cf2df712c580cf72bbcf44c2b21956a2a85f04a29ea04e4294dd33128b15b2928149cc5277797fd26da4cc9263cbb21259ee2fe2500c45824625f2623c3b3602324c0fe228587f821e60844214641db20a634b42005e0c61f6546081ec464721e233bfa1d81cc981ce016421c3e18ef1b9bd4961af9492c1a5676a919b35d03190ffc31186c542917c864e017242e4d167fb06615daeb201535de7114908a5013eaeeb113450b8a129ee0d111f86e7b1151b47d10aab2cd1003695f0f5bd8290eb3ff1f0e0bde360d6375630cbac49b0c11cbd20b688afc0abf020e0a1530fc096b17bb08c0b63e08160c7a076b1a6206bfdfeb06145d08056891ad04bc7dcd0410215c03637c4d02b68e9302095822015bd8ec00ae10e500000000 >>> (32*(i-575)))%4294967296
def b2_7:Bin:=⟨6000,6300,6582912,5411000,575,5485785,nv3m⟩
def nv3n(i:ℕ):ℕ:=500000000*min i 455+(0x22650507d131522cc897f0cf2c4b9102fe259054b312aa2fe68945472a449a5c986248dfd1512234e5c88ff3c39c47623f06236348db1189c46b88b07df9444dd57262219b71b10e195de885ac644442231a7e20b6953b102d1e7287ff23cc43f3b2c7e1f3d5b770f6df3cd879e50b643c2ae9b61db084d30ea53cc28738d654438f654861c11f20f0dd3db0f86cf1ee5c35a08eb61a631e170cfa821d86617f81c322c1f1618a53ca90c19c48e85f03e1ec2e9b1c6216d94d8f0b321cdf857b9574c2aef497e1500295b0a43f3338503b7a24272a28a6131a8a3f094fa15a8488d002c234d08fe11291243085575bb840b048a41f5910b20f2c4ffb0755b578838a76c4c1b4f44560d24c1f506509e1283074498c17308c960b12d96f054666ab828188e0c12fdbace08f6fc710437410281f95be040eb78c6e06d1877503235a40816ed3a640a5eadea04a2cec7020adb9c80e2045bc05f3bd0e026b1f9b00edeade8053007ec01774abe002ac0eaffccaace7fc1d91c3fce9dcb1fde1f446fea73b937f2e9df83f84beeb1fb90f66efd7dbafe7e995db73f39df3c5f937ffdefc5044cf7e0225fabeee05715f6d74540fb1ef2e77d69037c3ea137cc1f46ef7d4f9e9dd807cce02263e537c291f1ff45bef8b11b527c312d283e04d80adef885a68f774c1bb7b928f07bdb5509f5ed0a5ea4f634e4d97af231aebd64eac9dea8578fef4f197ad7a501e7bbd13ab28de7f9cdeaf3aaec3079ac5e4c3cc1961b9e5677830f260d1c87906cce13c6e8512de2cc834ef1122219785edaf1bc1a3f51de027f10cefbea7df77b485c93bc4c8f75dd79e1feee6673357707d55dbb6e25f39dac27550ed0993857658d14fbb165a0bdd801c8dceba8179475a780ecbabd68dd1d537f938ea420d8774f3eb353a6355dedd26521dce8d782f6743e16e43a0824659cf895d24e76884ef73860a6f39abd7a41cca4c46ce5f51fff72cbcc0e394e72aedc9b77016e47d603b720f61bc38eff87c1c6c177a0e30151457150d13db8906be79c3c2f1b2e180fe5770902022382fcfb25c0bbf422dffc72446fcd53c6b7ce26851bdac9402de73b77d6f087158376b72f05ba94e5b0dce6d81b6e417dd8b707b7701b774fcdcdb55dde06d787e1e36a2f669db44cec8ad9c0d23b6cad76d6b63d322fdb11cc728d827be4f6be06c8a35d66d015ade49e88d68aaaf46b11639bb56ea90b9aaa145d0d4e65d256a3de97ab50441199a74be30ed33a9a6769677f8a3498c7e71a3edf81cd18a9477688ef472342c3e591a0878c06cfd64ece67b449e8b3bea54699d18a56ace1dccae66d78188b34ffd7a599a14a86cc61112965f89cd3b2e047b219621812ecaa01f1e65179d34b26f84a0592994ee0c8daf941643483feb1fdb4ebd8f08b8bec711a217634f5270b18ad93158b6fc396c5441bfd626809b1b116f201987ce73dcc3726923617eaad6b0a1ffe4d8424cdbac19c8b93609336de302c035818072d50abfc285325fa5aeb72fb4fccfd7cb88d58bde457bb5eb613392f3cecb6178f5f9e4bc0204c65dc4652caec3d36c9752b1daaba1b8dc85cd0a5482e49b14c97157fb64b830f4165bdad430adce86a656d7c9584b64238df5ae2f27aad5253c216998ee38b44f5d3459e900aa2cd518e0165ad0774b258620658ecff342c56d638961b8e2ecb05d482857eeee7d2bd78bfbd5dbc8214ae5e104c56eecedc2b573a54159b7e62aac5abb0a55eca0982ad5e162555ab102eaa5348db54e863eb2a5381425519600eaa847ba1c53e218ff29d01a0714d78b8eca6380f0d52d9bff1294babbd54953388ca42447d651cf58d228c6366c145257ff4a20c648250c2e3a4283fba12d40ef8f149ff065054fb4605d27b836aa53cb165a49dd049334ea3cee5a72fac261386b03329bac10cd4d912f1926a61a719341c67109983bb764c7c80c7261b817392fc59068975748be4b65c3b4a58fe10cd2b667e329526b8194a4cf79825033916d26ff2f3092f208e449321c1da47589669228fa1fe90b93a65481530e523e6d1ca51e17d5008e7c4bcb46f635832357120b51997c6768c3b3c2d45d5297fa2c649eb5150f746489f60a8a44b20c58a23479285107edcae87acb5cd438cdd7fa1a19f7a10be5fd06855f3cca42659c5ca10dbc9290744d2f0830d9e3e413c484aa078d01e5029b5bc880b7d8d04010e09b9fe2d9c4cfde994bc7e5deb123ee364949f4bd9270f92f7acc7bffd37f3db3d3709eb3cde18f46d0ace799d907d3c822c609e1ab78b0efa241707737205d3b4e6e899d8095b50eacf1b3274cc81593a1899071ce567ebce5f3946a725db19838e0aae81c492db58e10fa9426feaaf2937a6a3331babe693cdc2355ba6d737806366a80e11b0d92024d72e95a46af80a14352c42e31a6e2f780d23164b06878632533ebe81f19cdbe664cd2bbe5c65f480f232a96f6e992c3e390c81d9dfc636c61213164d7a21889ae570c306febe60e00143301e1f7f17e60e218bde7dba05e4f5ed22ed545c097415cf4cb8c02f7a5bba77342d8a4916969b9a274b38ff4f4592147b72c3d282515f4c50a0ae57268a5683cd952aede187154cdce8ca915be9253e205f4299c73cc14a3e10a4a3cbb736513bede22848dd7893f9d0af09e790a6e4e91825526f31d05134eab124991db20a4be2c032259b30e112a26f6a493b9a7b2492fa4452441177011f51ce748e4ce4dc46782b4522e4cf0a9146b2b4088d762d043bc51cf218655fb90972ff4c83591aa840fc146c2025aa860fe693c987dd205583e376f8e1ec2cadf0f34dd4b478421b9a3b6e5f8e1d5db5310e820b8e472a9560838a0e0b31bf6679b8dce1da006d07acfe35ceef241a8ce02f8d1912884675d18b232f886f719211cf58c62e949061a99126301da42617b31be68baba0ddc5bed0e282d3e42931642daf18af3383c8562787602a5a5e0b14d057f90a39ae54c5058f43a2771f23e135b90d2097f020f44a814bf02484fac211e4834488c3324ec44a0858c21937317106b2d0d88063df003eb697e61e9d56a10eef8bdb874823c8438c3799a1ba2a0a70d719d4e0688e2a6032c7211018a34c580bf15efa05c8795202cc18480159f54c90a6ece668506e68e026b299ec1296b4f208e9e90b844429144209a57140f8967ae0762ac5383803f9801a78b1860c7767bb05d9159982bb28c50144d9e920960afbc044d222b01f4e34040e19134e06453a3202becf45812d6da6c07db049803250186012e1a198064c68ec0193670e00000000 >>> (33*(i-455)))%8589934592
def b2_8:Bin:=⟨6300,6600,6716506,5411000,455,4870154,nv3n⟩
def nv3o(i:ℕ):ℕ:=500000000*min i 164+(0x21c140bb48700501b61bea80b986f43ed4e1bb5411486e5ea7861b7871c486d5f134e1b35c50a86c4a363e1aee34a986b23340e1aa26687869ec3bd61a52d255868a6ed2219ffd345867548b3219a9b18b865f619f61950a8038648c6fde18f4e7bd86318414e18969a5c8619a28a21835e3be86012ab9617d2e32985e823f7e176db42b85ce94c1e17066f4385b482e2a169d2a648599f38ea1631f959857eeb7c215c4ee1885636ef4615561905854781e2e14e58926852b27e1e14734c4f850e6443a13ff6f4784f13a1ba1389fde984d3ac44e1313033b84b5bd696129a898a84977006212209a768478c66fe11a53f088459c2d7611287fc1843a674c210aa64a0841ab5c02102af53783fab009e0faa38ac83da57e720f2835c783b9aefe20ea4f2f68398b6e0a0e2076588377710c60d9ac5c18355deede0d13e6bf833401e020c8bde9f8311db2f20c02b27382ef6c17e0b78671582ccb5ca60aed012b82a9b96a20a60852a8286780e609d2f75a8262f2c3e09445bd9823f2a8d208b4b69b821b2061e08240b6e81f6d531607925dfe81d249e2a06ffb1d681ad7f53e066c0a5f8188765be05d76ae681632fca20541d699813dac66e04ab508e8117ecf460413dbc080f1f22e2037b7b1280cbbcc9e02e2314f80a54d7820248012f807ea4e3e01aced528057c3b2a0110f8468030aa85600742484800959f81ffd674757fe1d2a31ff37ea6f7fba15199fe9888b97f9221eb5fdf851897f69f9a41fd5747067f419ccb9fcb56b497f190be61fc12c05c7ef04774dfb6f483c7ec74ff55facb04db7e9e25e25fa25f0cd7e74bfd65f97fc36c7e4b0f515f8d86d217e2114cf9f82fefd97df6d0cb9f7864d787dcc43bc5f6db87d47da16e169f62fa0bc7d76504c9f58299f47d4aeace5f4d475377d1f3e091f42534367cf34a689f374d89c7cc710561f2c364097c9a90389f210d8157c6dca751f15d36507c40bf6e9f0a880437c136f86deff2b7717be5db1d1ef3bdd527bb8028e9ee83f35a7b89e6379edcafaf47b5b86725ed10f5887b2ce3975ec55e4737afdfdfd5eb99c90e7aced5fa1eadca4ac7a9f6be11ea1e789a7a6fc0055e95f461e7a3fd2b75e89f0e7a7a0fa4471e7ddd2ea79df3502de71b94a579ae85379e65854dc797d95311e59414bb794c65399e4ced569791af59a1e408980878e9469b1e3415db778b758831e279278f78852b985e1aff6a57852c01f1e0e5cc097820165b1e01aa8c777ed2e8eddf4e8de877ba08fbdde817c707786a5e29ddb3755e775305829dce479ae771f281a5dc148a5a76eb0de7ddb43a85676b6b7275da71d49276822414dd99f0ffd764d54eb5d8cb5b80761849e4dd7f6b80275e3033a9d721266675ad8124dd64aa78d7577c3dbdd5733c547541cb95dd499afb4750afc489d3bdf2ac74d3ed175d2e1363e749c9e171d2037ac074650f5d1d124c083742d40fd9d04507d773f5330bdcf64510973bce59b5ce829c65738458be5cd9fea32734b8c865ccbc3ab6731281049cbd78e3672d9364a5caf1e4f3729fac671ca0b3f2c7265e36a9c9239d1d722bdb635c83aff0171f194601c751651071b70e6e5c666cf81717c499bdc57b3e88714145f4dc48eb257710603865c3a12b1f70ca825bdc2b2a90d708ec2801c1c32c4d7052c3fe5c0d2b50a701686e11bfe1436c6fda0b31dbeeed7996f9d50f9dbdfb71b66f6058425bd0711e56f2321139bc11b8476ee5ab755bb1b64fb6ea7f76f5ba24181e6e6a05089b92bd1cc6e2bd4479b832921d6ded6532db738592a6daeb7cf9b63d27096d6fcc239b540fbcf6d30a2339b443d78d6cf13a03db345ba566cb19398db246a4386c71aef5db14695426c318c1e9b0458d806bf12b159af438cfd6bb08bdd9ae4093c26b6fae785ad3ca1d56b2e92e79ac37b73d6aed392cdab31d3ff6aaba1489aa2af81d6a69cb3c1a923239a6a27b706da81a567469e564a91a71090ab69a2d4221a605d23b69600570da4fa1b1f691cf893da3ed6b5268d9ad89da2dfc2cc689624505a1d1218468525ce51a0c18770680e574599fb0f48567ca136ed9e9f68b66785915d19d8ce3f36740d10c99c79662e66fbd27959b64ef5566b6959ed9a4f7f5566711a7819939161a662b610019821b38f65e5693159709579e659f3305d95f0022d6558be77594d5b32465120b7f993ba6a6964cb1a181929e27df6483ea38d9180eb69643c7bdb19062b4e863f4cef698f43843d63ace38358e2359466364b978d8d0233e1631c50ce98be013ea62d3a97b18abcf93c628ac37518998e3b062419eb2d8873d31f61f83b2a1874dc76061ae98d098626c0496164b79bd84febdae611a9780583d5bf6260d03873182abc53860859a6858180cf00603abd5418054dc8a5fefa12a17f27eda35fa445dd97dfa02195f58ab6197ccb19b75f0cd1a957b9b34495ec0b8a717a6a51975e74604cd793871695e27c88c5780593855ddaf157576d1b7b15d8dda9e9759cddb15d4084539746705495cf2ee66973302e395ca518c7971f858425c570367170bf83245c08ae3456f85ae9b5bba191e96e4ada655b6b441516d0f063e5b1c2f0696bd231df5accd9e156a945d025a7d449356955875d5a2d6f0a56815b0a759dd5933966d4d895598d02fc96592fedb593c6c51d6450232c58eb95201630c4539589a7d53561c764b2584924d756081814557f78b97d5f3a9aa057a5b17f95df2b06f57539679d5ca9c25d57013a7155b5fd01456ae9d4fd5a14d93b565bbeff558c8dd7a56089f699577bdc7655b53e77d562dd5d555619c13154dec938550db8239538eb64254b99291d523d9c9254652b45d50eb7bc95410822714f98538353bb971cd4e44235e53666a0dd4ceeeaf35310fae114b98a9dd52bb497c94a415fb5526555c6548e90c11520f1fa3d478fae8651b8a6fa1463546a85161ebae544d9d40c510aeda51437d564250b3acc25421fccda505c28e9d40c13762500461ff53f6195694fac57e5d3e00e6794f540a8013c9f2a1e4efb79b0d3b3c5fe04ea2a559939d887464e498d5c538739fd74df0319a5370da9174d9691f4535a6a2884d3cae4b1343e8bad4ce2867ed32d564064c881a6f5316b2b104c2d69fbd2fffe04a4bd27503d2e93832e4b773b6592d2613374b1bbcffd2bb78fdd4abff9b012a47f8974a63f154128d74cda4a07a3c8d27658c1949ab10ead25f2b5c7494e3896d247ec95448f11aa852309c62f4893b6fb12193abc548360d6a1201c798247d81dd051ea42ed14779e807d1d2acb18471b6bea51bb04dbe46bca95151a34b629465da015d18b803bb45fe50105173a35d5459eb918d15bb4bd7453edb071143b451e44deb5b2512ba2108447e48f191137deee441d949ad0fb47e2843bc988410e2ffe0d435b548290caa5df242f9c86b90b239d294297f4135099bbb044235d74e10812b6d241d371ef106888fdf4170c3c9504fd4577410dccaf90370d6e340aa8c73d01e3436b404702e7900548a523fe32fdbcfec4aadd3f7f13214fd33a44e3f1aac880fba175e23eb5fbdf0fa0e1ed63e5100f5cf8799e663debbb9a8f6e3f3ca3d862b9b4f54d1e393d2050c54f3b51ce73cba2ae58f21bef073c53b9c80f08193c73becfd388eee60a563b85f5024ed4951e03b1ea0f00ebab698d3ab700cb4ea0c50843a4f145dce86c05e939e6db700e6ca88df397e55ca8e527d88539158334ce383f3f738ac63754e1deda503842f652ce0388aa937d93b930de910417376f32fb0dce845ad3704dc4f0db3e4e7b369a37530d9931d90362f43ca0d7e6b1f535c401760d6390ab3355870194d48a26cf34ec8f748d2da054d34805f484d128a52d3413df540cf76056a33a70f568cdc225003339ef0e8cc0d02e632cc7e38cca569e10325ebc928c89ef56f31f0a9d74c6e607f2318245c28c52bd4833113900e4c3705a0a30a488748c1b3976d30352eadcbff58b8c2fc582720be3635462f5583788bc7593762ee531774bab3a4f22e748c240b8f068902e0393334b72bdd202d924658cb566016e2d20a5470b39ed4442caeafb00b1d654682c3c65450b00c809c2bc9c5b60ae41579f2b56d0b20ac74d82a2ae385e70aaa700f52a6fe5028a8d7d0b229fbedb08a707461029879f9c4a5355fba2912fa6fca3621c56289dfdd48a18d7a872828a97209fb778ea27b2fcefc9de0161a273cf7f349c0750ab26c69a2189a2d272f264fe31e09851983125d8d28b09674a2392561680a0949643ca24e9a33b892b67b63247183be090d5477c23f9092f88ef2a68b2380332c48d0e96fe2307014f88b29173f228d73334894225b42213886fc8759c0ba2199409c4856fe6ae211e9b4ec838495e320a3981bc8197cca92028369647fa989481fac764f87db9ca031f3056d7c7bc88d191eb3d7bdc79d5d0c11e36f88ec77e1932c1db9b8d6075ebd2841d3c181d473f48cef1cbe15ed471fbc08a1c3fb1cc470016b6c1bc0eb3f46e058ba61b41c1c9c6c081f411ac234ed06a09243f1a42442886808989b19c1eefa466067a4a194134de86402c73718c0154f061fd7d46183e8fc405ff69a5517bca3b3c5dee1c37173a5091c5be400b816b795d0c59d8459e163472e0457cae8a215b0e72e055bbe778152cf225c53ab3fc914a8933085198ef351423c9b544f84f354139e9518c4d6f49b31318f4bd04b57efd51292e8018493ee334120c6e43847242140118586dd84507a75c10fe3127442e972e310766c75c40c981230fee381b83ea7cf600f65936803c845ad30edc7da7c3a5f20a70e52f624038381dfc0dc8fc234360f4fe50d3e8ee9033e4b3690cb3adb4c31b845810c2857c3c2f8a03190b9c8c4ec2d59e90f0b104a8bc2b27f4330a8391ad028f4214709f660e0c26be6cfd0968b75202486d3f708da94270224d52c8084bf68282011e5f207bcdd8341dd489e8072d484381b953b09069d35d8c1953f5a5060ca55541710b5f9057b95c5414cb782d04ea0630c128438580457f59b0103af27d03c5630200defa28903324d5e80ba24455029eb3a400952d3a3020a94c0407014c1f0175ef9b804ada95e00e0c317c0257e6dd004b0e11400000000 >>> (34*(i-164)))%17179869184
def b2_9:Bin:=⟨6600,6900,6945090,5411000,164,2432840,nv3o⟩
def nv3g(i:ℕ):ℕ:=(0x2ccb42df7b3286665acc8b1ef7b31c7a26acc568551b30e52f1ecc1a772fb2fe8cc02cbd8a0bcb2ed76c9ecb91f83ab2db4296ecb47213bb2c8129a6caf891c3b2b400706caa6a3bab29f2003eca519e53b2898159ec9f9bb95b27331a8ac99f2be0b25c3c0e6c9421840b244aa0dac8e2a414b22c83e4ac880ee30b213d0cdac81d11beb1fa972dec7b726e7b1e0dcbbac74f434db1c6a6992c6e57a76b1abf96b2c679de16b190d96bac60c7e56b1754a77ec59d6a05b159501d2c52caec7b13ceda22c4ba5934b120260eac44674fcb102fc342c3d10cffb0e572b26c35a2b63b0c78bfdec2e1d9a7b0a94a62ec26820b3b08ab009ec1ed08e8b06bbefbac1709a2bb04c7922ac0f2dbf0b02ce04eec073d544b00cf637abff38cd6afecbc7d6bf7208ffafcc34acabeef4fc7afab603d2be6b66ebaf8a40966bde653e7af68d70eabd601bf4af4724ed2bcd8c414af252b6aebc50510daf02ebb32bbc6c776aee066e56bb3c2bb2aebd9e14ebab081fbae9a924aaba23ce5fae7744856b99614c5ae53b5b9ab90758edae2fe6d36b8779e76ae0bd8b5eb7e6e8ddade78c3cab7553b80adc3023b6b6c2999fad9e3b7e6b62f065dad7938cb2b59a84c5ad53fae16b50517c8ad2e827a2b46ec23ead08d0486b3d786e8ace2e4fa2b33f6874acbcc137ab2a66978ac9665a4ab20c8c7aac6fd2df6b171d3e9ac4909822b0d64226ac220a22eb039d97fabfad552aaf9c9c32abd36b9f2aefe8c6dababcd922ae5fac50ab83fbb1aadbffdebab5bf67fead1f8342ab33be7caac7e3e4cab0b54236abdc30f1aae2b7eceab395d0eaab9ea4f2aa95c475aa90ebbcea9f168edaa67bca6aa94c4168aa3e521eea8a6080daa14a015ea7feb193a9eaa6fe2a7563fbea9c067472a6acb448a995e15e6a60210e4a96b15af6a5565739a94004a32a4a988e9a914aea0aa3fba78aa8e9140cea34cb4aea8bd354aea29cb1dba89112bbaa1eba093a864acbe6a139824fa83803b0ea0865882a80b17ee69fd22495a7dde9d0e9f1ce7eea7b079b0a9e66a3eaa782c7e469daf59e2a754d4c1a9cf70b27a726a09ba9c3db904a6f82bc4a9b8364c0a6c9768d69ac80f99a69a814529a0bbacca66b4c39e994e678ca63bd7b869890170ba60c240be97d0ca72a5dc317e6971082e8a5ac0058e964f418ea57b90e32958d0781a54ae363e94c9d5d8a519f81fe9405ada6a4e8cf5be93408ffba4b7695b2927a7de2a485c65fa91b37861a453e6aaa90eb807aa421ca7c29022972ca3ef721368f58bd72a3bcddaea8e8df443a38a0d8ae8dc23c91a35701e4a8cf5974ca323baf728c280560a2f038fd28b5987b6a2bc7c3068a8a1f33a28884c9e89b9ccb9a2545301688e89126a21fe70e288166d56a1eb4126e87436221a1b66180e866f705ca18148516859a98d9a14bf5cca84c4dc69a1166a26283ee3bd7a0e0a59028316b7eda0aaa83d6823e5172a074725f28165092ba03e0425e808adfd8a0075dc1a7fafd6399fd07f6227ed3ed0b9f99693667df725089f621b6c27d197ee79f2a963127c3afb5d9ef2d9b267b5b9b1e9ebae61c67a7b5ed99e82bb9ae799a473d9e4a5a59278b854f69e11c282277d588ae9dd8f43fa76f1e30c9d9fefbba760d64b79d66b51f275280e519d2d4492a7441e07c9cf39e3ea735adbd89cb9c24a6727301019c7fb0dd2718a50949c456a1d670a0cb2a9c0aee31a6fb6715b9bd03d3f66ecb43bd9b95576be6ddf42e49b5a3cdbe6cf26f629b1eedb3e6c04c9c89ae36a17e6b1652a69aa7b22ba6a270a889a6bc611a6936f1f99a2fa5ece6846098499f351dfa675451b199b6ca0ba6661cb06997a0e926656e7608993d2aa92647ac373990028ede63864b7398c2eeaaa6290f16098857be62619ab5569847d0a7260a3976e9809ecf3a5fab97c097cbd0d1a5eb2b663978d7c4665db8f36c974eef5765cbe4eef97102a0925bc2c8fe96d12c6025ac661ab9691f660a59c919069652880e658caef1c9612e16c657cbe3fa95d3027e256cbf7ad9592eb46a55cb2a3f95529bc7a54c97bb895121403a53c6ec2194d153fc652c37b8094905bb3651bf29d9944f2b29650b9f731940dc25fa4fb3e38b93cc215664eaceee8938a480e24da519489348368624c9c62a99305ecbea4b92cb0a92c36ab664a8852669280b06c6497cf8b9923dbddf64870bdfc91fa930da4763a22991b72ff524655a53691739493a4546c71b912fc0e6e443707cc90ebb4eba4326673e90a7709ee4214e5639062f3fd24102822c901e3f02a3fef3d8b8fd951ab63edb176e8f942bf323dc60fc48f4ecdd523cb026798f09374c63b995b798ec36853a3a81aeae8e7d60e5a396920038e3720fca384faf608df0a892a37355cac8da9f7a12361a27ce8d630e21a34fe10a98d1bec0d233e117228cd4915c632c33b1c8c8cfe08231a47c798c453208a3084db188bfd2d55a2f6456d98bb4efe722e42ef9b8b6c79b462d20a53a8b23cab462bfd77928adae2de22ad9667e8a91c228229b471d98a486888e288e997a89fed5f662767dd3a89b50a66226403cee896b05cde2517b86d8920c822e23ee4f8b88d65159e22c4021a888ba167a2198cfed8840b8406206cb8d487f595d821f3fbc9f87aa3a22e1e11db1d875ea513e1ce3141b8712d69ea1bb3676686c6ceb621a82d4ca867a8d4d219515c10862e1255e181efd0285e15dc2a16ebb76885946f85215b78b088547478f2148277a984f9e5d1e134c7d0e84ac4a3de12159afb845e74c4a10ddd13384106555e0fa51f7683c21be220e6b85858373985960d31031f8324daab20bf5980282d5e2c6a0ab943ea8286b09ae097c069382374416a083ddfb781e79d28606fecf0f8197bbbe205bed45381479fc5e047def3a80f7492d2033c1f7b80a6b7e1601f964c98055ebcf600b5bed88004e4e3dff712d597fb3a30b1fe2baffe7f6226315fce546777f106e425fb9df0727ebe7b299fa55ad9c7e6c4cd25f90c7da27e19e3271f7c2602e7dc73e12df67754ea7d745d7fdf52b5b7f7d214157df3de73947ccde9849f2909cce7c7a55ef5f141d6d37c2686815eff221467bd27b22deea17bc97b7e33bcded4fe5fd7b29b0371ebfd5f827ad4f0791eaa9e7f67a7ff46ade9557ef77a2abbf31e800241f79d546f89e6a9d709797f9561de552974f7929a7151e3fa648878d37bf7de2a13e4b787d13efde147242d78266ee21dfec15c177cf8cb31de90129a77786d475dd331a48772110831dbd52c5b76c97649dda76486276719e7f5d9166de9761989061d7b59c7b75c135c11d653d3a37568a4929d4f112e9750fd55c5d38d59d374b6c8001d228a7e8745d7c5f1d0c2fcab7403f259dcf5c579f73aa29d11cdf4b845735022a49cc8c1e1b72f5dcb41cb2288a1729b57df5c9b7f75372409404dc84c69ac71e591035c6dfdf25718a4eb8dc5725735712ecd029c403d15270d30bbe9c2944cf170770ac95c123c984701ac9ff5bfb2467e6fbe493d1be3fc34d6f61885ddbccc3f5f6f04873cdbb57ba206ea745b4db9e232fa6e49c3a05b86ba9566dec00d95b6f41c9b6d8dfd391b57b8c2d6d2fb898db401f7716cd132d11b2875dc86c726bba1b10bbe916c13632b5af8f19296bb418fc1ae116ced6b548d031ac92b9376af4bf169ab12fd5f6a94af0c5a99238bb6a345cb9da8106a9f69d3c7f39a68d925d6972f08dda509af466911d65cda384c0a768b079331a1fec5cc684ed8e41a077be0167ecf541d9eefa88b678ace1dd9d6684b26728634959bdc51b966c5b49559a510ee16662c1d1598c4bb6965ff8acd19737568e659c0f57995a8df8b65384f3f19419559864d44a5199288b7ec6470005c590f705ba640b712b98f643e3363a69c8bd8dd060876341824858c3b6be262dc222bd8aa55f6d62767c005890e3a5062108f8f98775fbb061aa5ca2585dca2ae6143e300d84422e6c60dd2273182a69e0660761abf98109f096600ecbac97f6c25345fa734ff97dcd3af35f3f567d57c2d30e75ed72fea57a8c061e5e6ec109d78e9b9a55e06099e577464a845d9d0969d75a1b7c25d33c02d973fc00625cca2da9d725523645c60519e570ad1fc55bf62bca16f03f4805b8bbbeb16d59a08a5b2101be56bae22d75ab5fd0056a017a565a4aad6cd6853a5f559df12be566a4a49c59732caed64f475325906faf7563431698589a7d4f9619087ac582db36f15fdcc74957c09d0bd5e27d447575339db15c71ad7856e5899155aba51ac56778be1d5901bfaf5609407f55747f649559aa71ad558cf43b552bbf64953d0b84754bc890c552134127544d03c0150548d9253dd2f2cd4e949c39536d0afe94cd36bcb52fc96e054b10faf1528bd27c1494d4852521abd7a94788528c51a95782d45c2183b5137a03b943fa97f650c5974954231d04e50533c5054067bfd04fe08ef2d3e9c65034f6d8ed213ccfbe6a4efa3b8e13b01ca814e8694c51393287bf4e129a1453761f4974d9e4b17935900f744d29a769533bcd6bd4cb4aea2131e848d14c3f605913012640b4bc9bc2452e3b26c04b53c19852c628f3d4add704752a889bc94a66c7c2928ad4aa649efc799526d09a0d49786f59524f288334900be8ed231313434888b4c3d213239634810518091f4ff8b04797944bd1d6c4f41471e7caa11b873b2546a50a1e119a0ba62462b3c28917b8caf745b11248115cf6adb45368bf9513e497fc44bba8b7111f85040444067f91100a918343c4c935d0e1b599a4348cbe150c2aa65042cc6f6cd0a387566424fb347d0844c49441d296de9064f91864155199b50458d9e140d73ae5902609b3d4058fa2250066d32a3fda56b3cfe6b7f293f5b4ff98fc6e9cb43edbe5500fa7029363e5c1610cf87022113ddbe1928f66e84983d5b4728cf46b4e133cda4623cf2667bbd3c58ddd08f0600ac33bd70d790ee57f8473b54d4634ec4e41583ad231d20ea42e2fc3a4f25048e835da2739cbad35ce62723bd3947c99d0e416bc9438c3796d8e204a171383ebbd6cdff0cf0937b99003cdddb41ff3733f51acdbc3f6e436adea3e4d9aaea3836276e8b8d790186635a0811acd5737dc7351921004d355169f34914d49cd134df1d34090500ccf12d35b338047290cceeef5c32f712c00cac92f0b326d66be0c8a18e3e31e342150c67808af3158a3b0cc44c9a0130cd8a764c21f3dba3041f5440bfefef462fb5e2f14bdbea9f42f29524e0bb8b68f42e9c42228b95627592e0eb12f8b71ee0142d809e2d0b4e58df62cf207cb4b2aa2bac2c62ecb10b06cb3c12bd34b7c0ae2d20992b4322c08abeb6c6f2ab271084a9a791572a2134d34a761893b298f6c960a5194dd728fd16ba0a2ced8b9286a319cca082233e27d6bb8f09e33268f2742b2d4c9be1dba126ae15a3c998e3b302618e224897383dbf2583166f494dfdb9024ecb08d492850ca72455ae76c9027c8c223be0e1248dc807582325cd3488b65bf95228ce99e88900e85421f360fc48699781a215930e48842f651620be56d7481c2a5172022d03bc7f532d881f869a5fc7ce0f36a1ee9b275c7a6beb4d1e4c1592c77f409491dadc0ad4757940f51d0eb09a072fb85611c6ee20b0707ac90a1bce518c86df6fdd11b2cfb8246b7014f01a8adc24468e5feeb19e7ef7c06658ab8619443161063c809b3189f9d73c6134078317fa2f1a85e9c92101753e17b45c01956a16acaf76c5962fc81160493a2456c0b109155b88404541a9b5914b1873805170a24b14068a0d04ec2ab18135a89d504c10992612ad7f2ac495a4dda11ff62214469fa85711502a33c43e0853f109fce328411cbe5e0fee442d03e542a4a0f3b815803b869bf40e8779ef038b3e2200dd2210dc35dbc6be0d1b6884032fe0e210c63409c8301a76080ba997d842d30b4650aee5a9642a4075ce0a3172a3827495b830972c6a80244af8c208b2396382144cf4407efa8a3c1e364a4b072aebcec1b1eb7af0663d1c5c17fd3d78059a1daf414d0c9cf04cd81da01197f87703fd96f900e50e35d0329cba200af8c37c025140894078b0d41017266bc003fe7e4300893feec00000000 >>> (34*i))%17179869184
def b2_10:Bin:=⟨6900,7200,7766924,5411000,0,1,nv3g⟩
theorem nt6b:b2_0.follow 12559854 b2_1=true :=Kq
theorem nt6c:b2_1.follow 12559854 b2_2=true :=Kq
theorem nt6e:b2_2.follow 12559854 b2_3=true :=Kq
theorem nt6f:b2_3.follow 12559854 b2_4=true :=Kq
theorem nt6g:b2_4.follow 12559854 b2_5=true :=Kq
theorem nt6h:b2_5.follow 12559854 b2_6=true :=Kq
theorem nt6i:b2_6.follow 12559854 b2_7=true :=Kq
theorem nt6j:b2_7.follow 12559854 b2_8=true :=Kq
theorem nt6k:b2_8.follow 12559854 b2_9=true :=Kq
theorem nt6l:b2_9.follow 12559854 b2_10=true :=Kq
theorem nt6d:b2_10.finish 12559854=true :=Kq
theorem first2:b2_0.first 12559854 6413170=true :=Kq
def lane2:List Bin:=[b2_1,b2_2,b2_3,b2_4,b2_5,b2_6,b2_7,b2_8,b2_9,b2_10]
theorem route2:Route 12559854 b2_0 lane2:=
 .step b2_0 b2_1 _ nt6b <|
 .step b2_1 b2_2 _ nt6c <|
 .step b2_2 b2_3 _ nt6e <|
 .step b2_3 b2_4 _ nt6f <|
 .step b2_4 b2_5 _ nt6g <|
 .step b2_5 b2_6 _ nt6h <|
 .step b2_6 b2_7 _ nt6i <|
 .step b2_7 b2_8 _ nt6j <|
 .step b2_8 b2_9 _ nt6k <|
 .step b2_9 b2_10 _ nt6l <|
 .last b2_10 nt6d
end Iris71.Certificate.Corridor
end
section
namespace Iris71.Certificate.Corridor
set_option maxHeartbeats 24000000
set_option maxRecDepth 32000
def nv3E(i:ℕ):ℕ:=(0x3447e4234d11ab068b44531dcad10e24d7b441bb9e7d0ff3b57343dc6c8fd0ee996834396fc1ed0dc931c3434c6de7d0c95d02b42fd6f81d0b51babb42aa7e2ad09fea44b4253f94ed089ddf1341fa2c7dd07307b1b419d554bd05b758b7413da711d043334bf40db4d61d02a4b0ab40766dc2d010c5873400f28eecff6aa6d33fa59bb9cfdc0086b3f39dfc8cfc0cde373ecc0c10cfa517f5f3e5c354acf88e3acb3dea6e41cf6c3583b3d76c81bcf4f119533d015291cf317ba5f3c8a1c1bcf13772ff3c113218cef5076af3b96a0f0ced62f54b3b1a742eceb6f1b633a9cb697ce97512a33a1d723fce7750217399cb09ace56f0e63391a7a8dce3635a0b3896d878ce15205a73811d246cdf3b2ff7378b6f73cdd1ef6233703b716cdafd73cb367aafebcd8d6c33335f0605acd6aafd573564ce7acd47a3a0734d8001dcd2448ffb3449facfcd00a14e333bac3ddccdcadd7f332a605cccb86fdb73298d529cc93e8893320626efcc6f1905f31725a28cc4a026ab30dd7322cc24a5c5330477600cbff041972fb066bfcbd91e6232f184937cbb2f590b2e7f211bcb8c8a8d72de4f1fecb65de3932d49bf53cb3ef16d32cad8c6fcb17c4faf2c105c8ccaf059adb2b7232cacac8b049f2ad3122ccaa0c98db2a32fda1ca78a631b2991f7ffca5046e8b28f00406ca27ac603284d2463c9fed740727a95bacc9d5c82cf2704ac66c9ac7c36b265ee04bc982dec3725b7c172c958ecf2b250f5266c92ea7653246595a3c9040eb8323ba8d97c8d92384f230e3c9ec8ade660f2260a509c88257de721b1c91ac856788cb2101ab06c82a48f6b20504cf3c7fdc9a531f9db0ffc7d0fb1d71ee9d938c7a3dde1f1e34c7a2c776727231d7e7e37c748b94b71cc6fee6c71ab2e7f1c0e4b93c6ec5fbf71b546617c6bdc046f1a995043c68ed4f1f19dd0bdfc65f9e30b191f9aa8c6301c71b1860fe53c6005021317a1388ec5d039a9716e04afcc59fd9723161e373bc56f2fe1f155afedec53e3d5cb1496a373c50d0244b13d1267fc4db7efab130a8982c4a9b3ddb1242cdf4c477a14ab1179f545c445479cf10b000e0c412a72e70fe4f229c3dfc05730f18ca7ec3ac936e70e4b8b37c37920c8f0d7d35a6c34568bab0cadcb18c3116b9630bdd4cd3c2dd29ac70b0bbc19c2a8a34cf0a391a26c273d8c6709656832c23eca65f0890a76ec2097877307bad906c1d3e344b06e3fe24c19e0b183060c17eac167f039f05332779c13192f1304592debc0faf3843037e2c56c0c41237f02a223ccc08cef50301c5155bc0558b0ff00e7020dc01de5b970007eae8bfe5ff8daff27d0eebfadd8cc6fe46b51dbf7571b4afd64986fbf3cca84efc817bdcbf03e37a6fb9cc037beca6b4e2fab654f8be90ade12f9ced4e8be56ab4baf8e64063be1c63a46f7fc97c3bde1d7016f711db61bda70578af6260b92bd6bef1eef53928a7bd3094082f44b32efbcf4f447ef35c2ab8bcb90ff12f26c104cbc7ce7166f17ae3f3bc4079c8ef088a5f1bc03c819aef95568abbc6d2196eea0f5febb8997d76edab848abb4c1962eecb50269bb0e56caaebbd6fd5bad0501c6eac4cd04ba9205656e9cb1a2bba5376b2ee8d0577cba14a410ee7d48527b9d58d8b6e6d7a35bb996332dae5d9b243b9569501ee4dab208b916b312ae3daa2d3b8d68d69ae2d984c8b896240fae1d7580cb855770dae0d41cc0b814866badfcfd304b7d352316deca7af4b791da656ddc414acb7501f0f2dcbca047b70e20346dbb41ddcb6cbdddaedaaa8d81b68958082d99fef4ab6468ec0ad894434ab60382092d7878991b5c031e52d679c22eb57c9e586d56aed2eb538c765ad45b0a9bb4f4ad0fad34a1a80b4b04f58ad2381ce4b46bae422d12511ceb426c9cdad010f941b3e1a1fbecefbd340b39c36cd6cde59fcdb35688422ccce5ee6b3109659ecbb6108ab2ca6113eca9cb4b5b283e86eec9824b61b23d2c69ac866d488b1f62d01ac74a5020b1aeea352c62cbe20b1676400ec50e1e7cb11f9a622c3ee7126b0d78d556c2cdb612b08f3cd6ac1abed2cb046a8e1ac0891665affdd171ebf6531a9afb4b6822be403ee2af6b580d2bd1a3dfbaf21b60d2bbf32edcaed7d07bebacb116bae8da7532b9a1e58eae433a8bab877ab29adf88a1eab74c621eadad96042b6200a4ead625e34ab4f2a399ad16e2a7ab3c42dddaccb23546b294a8f6ac7f2031eb16414c0ac32d9372b0327116abe64e5a2aeffbdceab997f90eadcbfac1ab4c6cd0eac9727c4aaff160faab6144acaab17b422aa2a514baa639c5c6a8f24d73aa1579532a7b938f5a9c71219ea67f139da97866a46a543dd3ca92976e5ea407959ca8da42d12a2ca3c88a88aca586a18bd1c9a83b0d6e2a04c5527a7eb0c03e9f0bc669a79ac60b69dca2554a74a3b75e9c8771ada6f96c33e9b43ab35a6a85835e99fed1aea656ff6c698b8e4d8a60561c6e9771e471a5b37f34a9629d036a56157a5294e0a7e3a50eeb06a93966b31a4bc3947e924b19dba4694257290feb399a416062228fb13820a3c28495e8e62a725a36ebd9fe8d13005ca31ab12ca8bc24377a2c65f28a8a707028a271c77fe891d861da21cea1e287c98506a1c7c6ef286746c8fa1725ddd6851e3c63a11caed3a83c6f42ca0c6b9bc6826e9393a0707e81a81151a40a019fd0d27fba87d89fc3354827e5edc009f6c271b67d02165c9f14d27027ba4368d9ebd372de7a453c339e65553d278e526ee9e0d2c8527783f65a9db4bced27621aa159d5c065c274be41b99d0308b8a7359bcdf9ca9c3e8e71f41b209c5037d26708d5c119bf6645ae6f257f499b9c496766dbc845a9b41e6dca6c526ad79ae73c9ee6ae732509a8c4a922697ada559a31109a2680d627399d58e9a2669eca389979c4752652f112e991db20da63be36de98c15745a624c3ad09864b3ff260d91c8b9807c81b65f64db9397aa937b65def776c974d15ffe5c78ef9796ef4f8925b01439596913ff6e598872e59632e728a580e7d0395d444fda5693616c95755954e55171f9a9516240c25399b70594b6a501a521b27239456dc12e509b6f6c93f6c91d24f1a8f5193966bfca4d9886459335c48e24c1553b992d4d2ad64a90f71a92739635a490b6fd792120f0264784bd5a91b03cede45fcdf0d914e1fd264473d45890ebb789e42e99ca3908903ee2415e3752902604d763fd1a3c68fc2ba1e63e43e1628f5f239b63cb4ef858efb4125a3b24cd8c8e971294a39937ad38e3297bee3800f6b58dcdd07b2366d408a8d68bc9ea34d857a78d035bfee33423b618c9dae70e31aaeb0b8c37b3c8e301265f58bd16bdb22e78ab708b6ad67ae2cddbac78b03f37b62b4193468a9cc2aee29a434358a3543e7628059cdc89cd76f6a2665cc7f89655bad224c4c26288fcf1dc223227dc6889439532217efde9882b31e161fda420887c1db5661e34495f8758358061c8d132686ee402d61ae49e948683fb2aa193aeadd86196644e178ff73385ae8148a15e3c2c685434c01a14364cc684d7c63b21287945c846befbf610d798b283ffc85860f2658ef83934fd020d73d438832685ef20bc009af82b96a7da0a0af874824bfd43608549fa581de3e07e069cfe5d81702c90e04e413b48101c8a4e0329dec280931208e016e5e99802408819ffb1924b7fb4abd2dfdf378e67f44fbbfdfc3411777ed4f80b9fa735b067e64a0781f8b1549c7df3f4c69f6edfd3b7d82f4b79f52953e47d11a00b5f36357987c9ff6811f19c07507c2df7d71efd362067bbba3cb5ee0966b07b48fa1b5ec3e14427ad5fa835ea7169ab7a62a4bede8a365d979eef888de6d407b6797af59b9e5034e2979069bb09e33138167891ea805e15dc45e781ce1c25df88f1de77a7812e1ddb2bf727731c879ddbdb2bf176bbb75adda02362e76454d855d827dcfa75ce8aad9d64c1f2275576e85dd46efb6f74dff8c09d29070a97468290edd0b07d9173efff209cecf20e673777aa55ccec596572fe9b4b5cb0825c4728560c01c92284b7720bcab01c73b74ef7191d8c69c552f51771178aae9c36903d8709ce0115c17d9fd67021d8979bf90c7b16fa673e89bda27a056f2ab1ab1bbb2b56a6eae91845b9c178736e3213189b7cec1b06db5360b5b5da8fab6d37f9fe9b3e4e0eb6cba5e939b1edb3f26c3c6369daff5073d6bbe08209adfad9456b3f4c551abff287d6ac02fa39aa01f3546a40b1a71a803383369c0d1f99a602f58169409033da401299c68bfebecda1fdd2e0683ee4bb19ff8efa267bd7a3319df27e33673babe819bea7cdc66b9796c199e0e9e46636e24fd97d5c38965b3e622595c9080565308471193bab58b64acbcc8591aaca4a64288eb2d8f99446963a3f9b9d8d86220a631efd6518b7161486299993a1895b00376213ccbd98742fce7618d977258529555e6106f8d95830e079e607ff072180f111a15ff87db9d7ed271585f70a02c57cb224af5ee85743d7a90298c5e5fa2789786c7dcb5dd68140976471f405d4cf30fd74200bb85cc2f759171f740fa5c388d8c96fccbcc25badb51856da07cc55b226d68d6b727eaf5a96b5e7d6942c0255a0a8dfd567113ec1597df50ed64ddf81458f0ea7f962a8e9a858636db09607210fb57d57e0055e396b8357471acb55bfef6ac56b8436ad59c2afd65628f73615784945a5599358155544a1835508fd9ed5302d49454784edd550bf2ac353e7288914e79a13c535589eb94c32351e52c3724b549e8e37d5230e0ebd479da962519dd50d9455083c8510a4ded943016f9d50764ac6140b069c34fe1cacdd3e5d6f0e4f4ccd3813c087c444eb75134539b18e1d4e2155ef53758a1444d8ada91534fdb2524cf3de3f532a0bdd54c5c601a53041c0474bc45f3f12de0b6154b2bdac712b7d9b9b4a92d1c6929186d2149f9434dd26b126e2495f2e6952447c50448c49220521dc439d48296d75d1f6e9ead478dbf6751cfed22346f186ee51a8cd9d84654c2fe51818b19245b77286515a255014519946f51329bfbe447b279d110aeed4d43dc2aed90e31d91a433c9d3890bb27e77429c7d4fd0930d8a041fbc9ff106ace2b6415a820b9042697c140b8a4331019df2aa40162f2d0ff12ee423f7321aa0fc85853a3ecf7a524f9f5b2253e2b37c6cf7636f773d8658a0cf4ceb7853ce0db70cf23784803c3abebf4ef9dd0783b94010b4ed0195573aeca0cb4ea62cce43a449c6bce7c170be399bf24f8e51d7a5b38f2a0cf4e276e3083848a6384dfcda3e7379e00cdcdd21b5ec36f2aec70da7311db3646ae4ecd7c1b04a3599fd844d50d899834ec9a78cd25695f2343e83308cf9ccd4d338fb5a1ccce0276332e02fb38ca209bb2322fef3d4c75e2178317ef2068c498afb330cd35c60c1d03d1a301ab8210bf04c01d2f6776a98bc362edd2eb36ede8b9647f302dfe9e2acb68fa6942d4901e34b3b79a322c9297468b0dc4ed52bdb5b7b8adfdb8e82b234b900ab1bcc6d2a6a64778a8367cfb29b0a3098a54dbdb728f604004a261814d283a83f709f71b9e7277e1f67c9c7e592a26c0d2a9c9987502a260299ef4968c8f6125437142c938e06a7248354850908ba52723c23f69c8d85595123002d74c8a7b10d0223d19f6c876cb87b21790009c845a3c4620b3da8c4814387301feda41e47e2883311f26571ac7b0919261e5ded93477e530b81d946149874bcb0431cc9aba88718f7cbd1bfdc5bd06e5d798e1b30a82d46b2688751a624b2f067ea89571992a67c864a95a1518c1b14906162d65917ef623185e16d752171baf2d45ac5337616468d7a8576dbe2e156ff1898541047781497cee2450ac9b7913be180744d4281fc12e2be51c49d1bdd61205b1c7c465a0c301126e0e9842db23a51046387343f54b32f0f63a310c3bc660d60e7f08ffc382fc8090d984f9843490777f0caf58b3030e7ee820bc401e2c2d3599560ad6236a42978cc6609e58ed2425b0bd9608f20cedc21dc7ac107fb5af801dfadb9a07012637c1a0a6bcf060305078160946e505006ae5811f4d79f03f891f840dc9566c02ea4a53c0980933c01d374b64050df13c00aea009c00000000 >>> (34*i))%17179869184
def b4_0:Bin:=⟨0,6020,7291743,5260000,0,1,nv3E⟩
theorem nt8f:b4_0.finish 13706000=true:=by decide+kernel
theorem first4:b4_0.first 13706000 6199157=true:=by decide+kernel
def lane4:List Bin:=[]
theorem route4:Route 13706000 b4_0 lane4:=
 .last b4_0 nt8f
end Iris71.Certificate.Corridor
end
section
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
namespace Iris71.JointStep
structure Band where
 A:ℕ
 B:ℕ
 C:ℕ
 w:ℕ
 ρ:ℕ
 left0:Point
 right0:Point
 left1:Point
 right1:Point
namespace Band
def check4(f:ℕ→ℕ×ℕ):Bool:=
 let v₀:=(f 0).1-(f 0).2
 let v₁:=(f 1).1-(f 1).2
 let v₂:=(f 2).1-(f 2).2
 let v₃:=(f 3).1-(f 3).2
 let v₄:=(f 4).1-(f 4).2
 decide ((f 0).2≤(f 0).1∧(f 1).2≤(f 1).1∧(f 2).2≤(f 2).1∧(f 3).2≤(f 3).1∧(f 4).2≤(f 4).1 ∧
  13*v₀+36*v₂+3*v₄≤48*v₁+16*v₃ ∧
  64*v₁+64*v₃≤13*v₀+120*v₂+13*v₄ ∧
  3*v₀+36*v₂+13*v₄≤16*v₁+48*v₃)
def check4Z(f:ℕ→ℤ):Bool:=
 let v₀:=f 0
 let v₁:=f 1
 let v₂:=f 2
 let v₃:=f 3
 let v₄:=f 4
 decide (0≤v₀∧0≤v₄ ∧
  0≤ -13*v₀+48*v₁-36*v₂+16*v₃-3*v₄ ∧
  0≤13*v₀-64*v₁+120*v₂-64*v₃+13*v₄ ∧
  0≤ -3*v₀+16*v₁-36*v₂+48*v₃-13*v₄)
def Quartic(F:ℚ→ℚ):Prop:=
 ∃a b c d e:ℚ, ∀p,F p=a+b*p+c*p^2+d*p^3+e*p^4
private theorem check4Z_ok{F:ℚ→ℚ}{f:ℕ→ℤ}{p:ℚ}
  (hc:check4Z f=true)(hq:Quartic F)
  (h:∀i:ℕ,i≤4→F ((i:ℚ)/4)=(f i:ℚ))
  (hp:0≤p)(hp':p≤1):0≤F p:=by
 have eq:(3:ℚ)*F p =
   3*(1-p)^4*(f 0:ℚ)+(1-p)^3*p*(-13*(f 0:ℚ)+48*(f 1:ℚ)-36*(f 2:ℚ)+16*(f 3:ℚ)-3*(f 4:ℚ):ℚ)
   + (1-p)^2*p^2*(13*(f 0:ℚ)-64*(f 1:ℚ)+120*(f 2:ℚ)-64*(f 3:ℚ)+13*(f 4:ℚ):ℚ)
   + (1-p)*p^3*(-3*(f 0:ℚ)+16*(f 1:ℚ)-36*(f 2:ℚ)+48*(f 3:ℚ)-13*(f 4:ℚ):ℚ)+3*p^4*(f 4:ℚ):=by
  obtain⟨a,b,c,d,e,hq⟩:=hq
  rw[←h 0 (by decide),←h 1 (by decide),←h 2 (by decide),←h 3 (by decide),←h 4 (by decide)]
  simp only[hq]
  norm_num
  ring
 simp only[check4Z,decide_eq_true_eq] at hc
 obtain⟨a,b,c,d,e⟩:=hc
 have ha:=(Int.cast_le (R:=ℚ)).mpr a
 have hb:=(Int.cast_le (R:=ℚ)).mpr b
 have h1:=(Int.cast_le (R:=ℚ)).mpr c
 have h2:=(Int.cast_le (R:=ℚ)).mpr d
 have h3:=(Int.cast_le (R:=ℚ)).mpr e
 push_cast at ha hb h1 h2 h3
 have hp₀:=sub_nonneg.mpr hp'
 have he:0≤3*F p:=by
  rw[eq]
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg
   (mul_nonneg (by positivity) ha) (mul_nonneg (by positivity) h1))
    (mul_nonneg (by positivity) h2)) (mul_nonneg (by positivity) h3))
     (mul_nonneg (by positivity) hb)
 linarith only[he]
theorem check4_ok{F:ℚ→ℚ}{f:ℕ→ℕ×ℕ}{p:ℚ}
  (hc:check4 f=true)(hq:Quartic F)
  (h:∀i:ℕ,i≤4→F ((i:ℚ)/4)=((f i).1:ℚ)-(f i).2)
  (hp:0≤p)(hp':p≤1):0≤F p:=by
 refine check4Z_ok (f:=fun i=>((f i).1:ℤ)-(f i).2) ?_ hq ?_ hp hp'
 · simp only[check4,decide_eq_true_eq] at hc
   simp only[check4Z,decide_eq_true_eq]
   omega
 intro i hi
 push_cast
 exact h i hi
theorem Quartic.add{f g:ℚ→ℚ}(hf:Quartic f)(hg:Quartic g):
  Quartic (fun p=>f p+g p):=by
 obtain⟨a,b,c,d,e,hf⟩:=hf
 obtain⟨α,β,γ,δ,ε,hg⟩:=hg
 refine⟨a+α,b+β,c+γ,d+δ,e+ε,fun p=> ?_⟩
 dsimp only
 rw[hf,hg]
 ring
theorem quad4(x y z t v w g h:ℚ):
  Quartic (fun p=>mix p x y*mix p z t*mix p v w*mix p g h):=by
 let a:=x*z
 let b:=(y-x)*z+(t-z)*x
 let c:=(y-x)*(t-z)
 let d:=v*g
 let e:=(w-v)*g+(h-g)*v
 let f:=(w-v)*(h-g)
 refine⟨a*d,a*e+b*d,a*f+b*e+c*d,b*f+c*e,c*f,fun p=> ?_⟩
 dsimp[mix,a,b,c,d,e,f]
 ring
theorem quartic_eq{F G:ℚ→ℚ}(hq:Quartic F)(h:∀p,F p=G p):Quartic G:=
 (funext h) ▸ hq
def scale4(i x y:ℕ):=(4-i)*x+i*y
theorem scale4_eq{i:ℕ}(hi:i≤4)(x y:ℕ):
  (scale4 i x y:ℚ)=mix ((i:ℚ)/4) (4*x) (4*y):=by
 unfold scale4 mix
 push_cast [Nat.cast_sub hi]
 ring
def lowVal(s δ lo j U x y D:ℕ):ℕ×ℕ:=
 let S:=400000000
 let b:=680000
 let ω:=U+b
 let den:=200*S^2*(4*δ)
 let mass:=lo*U*min U (4*s)*min U (4*δ)
 (672*((x+y+D)*ω*den+S*ω*mass),
  (j*(S*ω+ω*x+ω*y+b*D)*den))
def highVal(s δ lo j U x y D:ℕ):ℕ×ℕ:=
 let S:=400000000
 let b:=680000
 let ω:=U+b
 let α:=4*s+b
 let β:=4*δ+b
 let den:=200*S^2*(4*δ)
 let mass:=lo*U*min U (4*s)*min U (4*δ)
 (672*((ω^3*x+α*ω^2*y+α*β*ω*D)*den+S*ω^3*mass),
  (j*(S*ω^3+α*ω^2*x+α*β*ω*y+α*β*b*D)*den))
def atTime(t₀ t₁ s δ lo j:ℕ)(P₀ P₁:Point)(i:ℕ):ℕ×ℕ:=
 let U:=scale4 i t₀ t₁
 let x:=scale4 i P₀.x P₁.x
 let y:=scale4 i P₀.y P₁.y
 let D:=scale4 i P₀.D P₁.D
 if t₁≤ s then lowVal s δ lo j U x y D else highVal s δ lo j U x y D
end Band
end Iris71.JointStep
end
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
namespace Iris71.JointStep.Band
def lowR(S b den lo j U X₀ Y₀ D E:ℚ):ℚ:=
 let ω:=U+b
 672*((X₀+Y₀+D)*ω*den+S*ω*(lo*U*U*E)) -
  j*(S*ω+ω*X₀+ω*Y₀+b*D)*den
def highR(S b α β den M j U X₀ Y₀ D:ℚ):ℚ:=
 let ω:=U+b
 672*((ω^3*X₀+α*ω^2*Y₀+α*β*ω*D)*den+S*ω^3*(M*U)) -
  j*(S*ω^3+α*ω^2*X₀+α*β*ω*Y₀+α*β*b*D)*den
private theorem q₂(x y z t:ℚ):
  Quartic (fun p=>mix p x y*mix p z t):=by
 simpa[mix] using quad4 x y z t 1 1 1 1
private theorem q₁(x y:ℚ):Quartic (fun p=>mix p x y):=by
 apply quartic_eq (q₂ x y 1 1)
 intro p
 unfold mix
 ring
theorem low4(S b den lo j U V x y g h D R E J:ℚ):
  Quartic (fun p=>lowR S b den lo j (mix p U V) (mix p x y) (mix p g h)
   (mix p D R) (mix p E J)):=by
 let cost (x g D:ℚ):=(672*(x+g+D)-j*(S+x+g))*den
 let M:=672*S*lo
 apply quartic_eq (((q₂ (U+b) (V+b) (cost x g D) (cost y h R)).add
  (quad4 (U+b) (V+b) U V U V (M*E) (M*J))).add
  (q₁ (-j*b*D*den) (-j*b*R*den)))
 intro p
 dsimp only[mix,lowR,cost,M]
 ring
theorem high4(S b α β den M j U V x y g h D R:ℚ):
  Quartic (fun p=>highR S b α β den M j (mix p U V) (mix p x y) (mix p g h)
   (mix p D R)):=by
 let c (U x:ℚ):=672*(x*den+S*M*U)-j*S*den
 let d (x g:ℚ):=(672*g-j*x)*α*den
 let e (g D:ℚ):=(672*D-j*g)*α*β*den
 let l:=U+b
 let r:=V+b
 apply quartic_eq ((((quad4 l r l r l r (c U x) (c V y)).add
  (quad4 l r l r (d x g) (d y h) 1 1)).add (q₂ l r (e g D) (e h R))).add
  (q₁ (-j*α*β*b*D*den) (-j*α*β*b*R*den)))
 intro p
 dsimp only[mix,highR,c,d,e,l,r]
 ring
theorem scale4_bound{i l m:ℕ}(hi:i≤4)(h:l≤ m):
  4*l≤ scale4 i l m∧scale4 i l m≤4*m:=by
 unfold scale4
 constructor
 · rw[show 4*l=(4-i)*l+i*l by rw[←Nat.add_mul,Nat.sub_add_cancel hi]]
   gcongr
 · rw[show 4*m=(4-i)*m+i*m by rw[←Nat.add_mul,Nat.sub_add_cancel hi]]
   gcongr
theorem min4{i l m t:ℕ}(hi:i≤4)(h:l≤ m)(ht:m≤t∨t≤l):
  min (scale4 i l m) (4*t)=scale4 i (min l t) (min m t):=by
 rcases ht with ht|ht
 · rw[min_eq_left ((scale4_bound hi h).2.trans (Nat.mul_le_mul_left 4 ht)),
    min_eq_left (h.trans ht),min_eq_left ht]
 rw[min_eq_right ((Nat.mul_le_mul_left 4 ht).trans (scale4_bound hi h).1),
  min_eq_right ht,min_eq_right (ht.trans h)]
 exact le_antisymm (scale4_bound hi (le_refl t)).1 (scale4_bound hi (le_refl t)).2
variable{s δ lo j t₀ t₁:ℕ}{P₀ P₁:Point}
def live(p:ℚ)(x y:ℕ):ℚ:=mix p (4*x) (4*y)
theorem live_eq{i:ℕ}(hi:i≤4)(x y:ℕ):
  live ((i:ℚ)/4) x y=(scale4 i x y:ℚ):=(scale4_eq hi x y).symm
theorem low_cert{p:ℚ}(h:t₀≤t₁)(hs:t₁≤ s)(hd:t₁≤δ∨δ≤t₀)
  (hc:check4 (atTime t₀ t₁ s δ lo j P₀ P₁)=true)(hp:0≤p)(hp':p≤1):
  0≤lowR 400000000 680000 (200*400000000^2*(4*δ)) lo j
   (live p t₀ t₁) (live p P₀.x P₁.x) (live p P₀.y P₁.y)
   (live p P₀.D P₁.D) (live p (min t₀ δ) (min t₁ δ)):=by
 refine check4_ok (F:=fun p=>lowR 400000000 680000 (200*400000000^2*(4*δ)) lo j
  (live p t₀ t₁) (live p P₀.x P₁.x) (live p P₀.y P₁.y)
  (live p P₀.D P₁.D) (live p (min t₀ δ) (min t₁ δ)))
  hc (low4 ..) ?_ hp hp'
 intro i hi
 simp only[atTime,if_pos hs,lowVal,lowR,live_eq hi,
  min_eq_left ((scale4_bound hi h).2.trans (Nat.mul_le_mul_left 4 hs)),min4 hi h hd]
 push_cast
<;>ring
theorem high_cert{p:ℚ}(h:t₀<t₁)(hs:s≤t₀)(hd:δ≤ s)
  (hc:check4 (atTime t₀ t₁ s δ lo j P₀ P₁)=true)(hp:0≤p)(hp':p≤1):
  0≤highR 400000000 680000 (4*s+680000) (4*δ+680000)
   (200*400000000^2*(4*δ)) (lo*(4*s)*(4*δ)) j
   (live p t₀ t₁) (live p P₀.x P₁.x) (live p P₀.y P₁.y) (live p P₀.D P₁.D):=by
 refine check4_ok (F:=fun p=>highR 400000000 680000 (4*s+680000) (4*δ+680000)
  (200*400000000^2*(4*δ)) (lo*(4*s)*(4*δ)) j
  (live p t₀ t₁) (live p P₀.x P₁.x) (live p P₀.y P₁.y) (live p P₀.D P₁.D))
  hc (high4 ..) ?_ hp hp'
 intro i hi
 have h₀:=(scale4_bound hi h.le).1
 simp only[atTime,if_neg (not_le_of_gt (hs.trans_lt h)),highVal,highR,live_eq hi,
  min_eq_right ((Nat.mul_le_mul_left 4 hs).trans h₀),
  min_eq_right ((Nat.mul_le_mul_left 4 (hd.trans hs)).trans h₀)]
 push_cast
<;>ring
end Iris71.JointStep.Band
end
section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
namespace Iris71.JointStep.Band
variable{s δ lo j t₀ t₁:ℕ}{P₀ P₁:Point}{p u:ℚ}
theorem live_scale(p:ℚ)(x y:ℕ):
  live p x y=400000000*mix p (unitR x) (unitR y):=by
 unfold live mix unitR
 ring
theorem rate_le{j k:ℕ}(h:j≤k):unitR j≤unitR k:=by
 unfold unitR
 gcongr
theorem low_gate
  (hs:t₁≤ s)(hd':t₁≤δ∨δ≤t₀)(hd:0<δ)
  (hu₀:unitR t₀<u)(hu₁:u≤unitR t₁)
  (hp:0≤p)(hp':p≤1)(he:mix p (unitR t₀) (unitR t₁)=u)
  (hc:check4 (atTime t₀ t₁ s δ lo j P₀ P₁)=true):
  gate u (unitR s) (unitR δ) (170000/100000000) ((lo:ℚ)/200) ((j:ℚ)/672)
   (mix p (unitR P₀.D) (unitR P₁.D)) (mix p (unitR P₀.x) (unitR P₁.x))
   (mix p (unitR P₀.y) (unitR P₁.y)):=by
 have h01:t₀<t₁:=lt_of_not_ge fun h=>(not_lt_of_ge (hu₁.trans (rate_le h))) hu₀
 have hu:0<u:=lt_of_le_of_lt (by unfold unitR;positivity) hu₀
 have hus:=hu₁.trans (rate_le hs)
 have h₄:mix p (unitR (min t₀ δ)) (unitR (min t₁ δ))=min u (unitR δ):=by
  rcases hd' with hd'|hd'
  · rw[min_eq_left (h01.le.trans hd'),min_eq_left hd',
     min_eq_left (hu₁.trans (rate_le hd')),he]
  rw[min_eq_right hd',min_eq_right (hd'.trans h01.le),
   min_eq_right ((rate_le hd').trans hu₀.le)]
  unfold mix
  ring
 have hq:=low_cert h01.le hs hd' hc hp hp'
 simp only[lowR,live_scale,h₄,he] at hq
 have hα:1≤(unitR s+170000/100000000)/(u+170000/100000000):=
  (le_div_iff₀ (by positivity)).2 (by linarith)
 unfold gate
 dsimp only
 rw[min_eq_left hα,if_pos hus,min_eq_left hus]
 unfold unitR at hq ⊢
 have hdq:(0:ℚ)<δ:=by positivity
 field_simp
 linarith only[hq]
theorem high_gate
  (hs:s≤t₀)(hds:δ≤ s)(hd:0<δ)
  (hu₀:unitR t₀<u)(hu₁:u≤unitR t₁)
  (hp:0≤p)(hp':p≤1)(he:mix p (unitR t₀) (unitR t₁)=u)
  (hc:check4 (atTime t₀ t₁ s δ lo j P₀ P₁)=true):
  gate u (unitR s) (unitR δ) (170000/100000000) ((lo:ℚ)/200) ((j:ℚ)/672)
   (mix p (unitR P₀.D) (unitR P₁.D)) (mix p (unitR P₀.x) (unitR P₁.x))
   (mix p (unitR P₀.y) (unitR P₁.y)):=by
 have h01:t₀<t₁:=lt_of_not_ge fun h=>(not_lt_of_ge (hu₁.trans (rate_le h))) hu₀
 have hu:0<u:=lt_of_le_of_lt (by unfold unitR;positivity) hu₀
 have hus:=(rate_le hs).trans_lt hu₀
 have hud:=(rate_le hds).trans hus.le
 have hq:=high_cert h01 hs hds hc hp hp'
 simp only[highR,live_scale,he] at hq
 have hα:(unitR s+170000/100000000)/(u+170000/100000000)≤1:=
  (div_le_iff₀ (by positivity)).2 (by linarith)
 unfold gate
 dsimp only
 rw[min_eq_right hα,if_neg (not_le_of_gt hus),min_eq_right hus.le,min_eq_right hud]
 unfold unitR at hq ⊢
 have hdq:(0:ℚ)<δ:=by positivity
 field_simp
 by_contra! hgt
 linarith only[hq,mul_lt_mul_of_pos_right hgt hdq]
end Iris71.JointStep.Band
end
section
set_option maxHeartbeats 1200000
namespace Iris71.JointStep
private theorem drift{r α β γ α₀ β₀ γ₀ X₀ Y₀ Z₀:ℚ}
  (hr:0≤r)(hx:0≤X₀)(hy:0≤Y₀)(hz:0≤Z₀)(hx':X₀≤r)
  (hy':Y₀≤X₀^2)(hz':X₀*Z₀≤Y₀^2)(hz'':Z₀≤Y₀)
  (ha:0≤α)(hb:0≤β)(hg:0≤γ)
  (ha':α≤α₀)(hb':β≤β₀)(hg':γ≤γ₀):
  r-(1-α*r)*X₀-α*(1-β*r)*Y₀-α*β*(1-γ*r)*Z₀ ≤
   r-(1-α₀*r)*X₀-α₀*(1-β₀*r)*Y₀-α₀*β₀*(1-γ₀*r)*Z₀:=by
 have hp:Y₀≤r*X₀:=by
  linarith only[hy',mul_le_mul_of_nonneg_right hx' hx]
 have hq:Z₀≤r*Y₀:=by
  by_cases h:X₀=0
  · linarith only[h ▸ hy',hz'',mul_nonneg hr hy]
  have hx0:0<X₀:=lt_of_le_of_ne hx (Ne.symm h)
  by_contra! hgt
  linarith only[hz',mul_le_mul_of_nonneg_right hp hy,mul_lt_mul_of_pos_left hgt hx0]
 have h2:=mul_le_mul ha' hb' hb (ha.trans ha')
 have h3:=mul_le_mul h2 hg' hg ((mul_nonneg ha hb).trans h2)
 linarith only[mul_le_mul_of_nonneg_right ha' (sub_nonneg.mpr hp),
  mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hq),
  mul_le_mul_of_nonneg_right h3 (mul_nonneg hr hz)]
variable{u u₀ s δ b Q Q₀ r v z v₀ z₀ a T Δ:ℚ}
private theorem weaken_step{X₀ Y₀ Z₀:ℚ}
  (hc:ClockStep u s δ b Q r X₀ Y₀ Z₀)
  (hu₀:0<u₀)(hu:u₀≤u)(hs:0<s)(hd:0<δ)(hds:δ≤ s)
  (hb:0≤b)(hq₀:0≤Q₀)(hq:Q₀≤Q)(hr:0≤r)(hx':X₀≤r):
  ClockStep u₀ s δ b Q₀ r X₀ Y₀ Z₀:=by
 obtain⟨hx,hy,hz,hz'',hy',hz',h⟩:=hc
 refine⟨hx,hy,hz,hz'',hy',hz',?_⟩
 have hu':=hu₀.trans_le hu
 have den:u₀+b≤u+b:=by linarith
 have ha:min 1 ((s+b)/(u+b))≤ min 1 ((s+b)/(u₀+b)):=by
  gcongr
 have hg:b/(u+b)≤b/(u₀+b):=by gcongr
 have hβ:(if u≤ s then (1:ℚ) else (δ+b)/(u+b)) ≤
   (if u₀≤ s then 1 else (δ+b)/(u₀+b)):=by
  split_ifs with h₁ h₂ h₃
  · exact le_rfl
  · linarith
  · apply(div_le_iff₀ (by positivity:0<u+b)).mpr
    linarith
  · gcongr
 have hc':=drift hr hx hy hz hx' hy' hz' hz'' (by positivity)
  (by split<;>positivity) (by positivity) ha hβ hg
 have hq':=hq₀.trans hq
 refine LE.le.trans ?_ (h.trans hc')
 gcongr
theorem weaken(hc:JointStep u s δ b Q r v z a T Δ)
  (hu₀:0<u₀)(hu:u₀≤u)(hs:0<s)(hd:0<δ)(hds:δ≤ s)
  (hb:0≤b)(hq₀:0≤Q₀)(hq:Q₀≤Q)(hr:0≤r)(hz:v₀-z₀≤v-z):
  JointStep u₀ s δ b Q₀ r v₀ z₀ a T Δ:=by
 rcases hc with h|⟨X₀,Y₀,Z₀,U,V,D,hp,hU,hUr,hV,hVu,hD,hDU,he,he',hZ,hΔ,hv⟩
 · exact Or.inl h
 have hX:X₀≤r:=by linarith only[hUr,he']
 refine Or.inr ⟨X₀,Y₀,Z₀,U,V,D,weaken_step hp hu₀ hu hs hd hds hb hq₀ hq hr hX,
  hU,hUr,hV,hVu,hD,hDU,he,he',hZ,hΔ,?_⟩
 refine LE.le.trans ?_ hv
 exact pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (by linarith only[hz])) _
theorem vanish(hc:JointStep u s δ b Q r v z a T Δ)
  (hu:0<u)(hs:0<s)(hd:0<δ)(hds:δ≤ s)
  (hb:0≤b)(hr:0≤r)(hR:r≤1)(hT:0<T)
  (h:r≤Q*u*min u s*min u δ/δ∨a*r≤v-z∧T≤a):
  Δ≤0:=by
 rcases hc with h|⟨X₀,Y₀,Z₀,U,V,D,hp,hU,_,hV,_,_,_,he,_,hZ,_,hv⟩
 · exact h
 rcases h with h|⟨h₁,h₂⟩
 · by_contra! hΔ
   have hg:gate u s δ b Q r 0 0 0:=by simpa[gate] using h
   have hX:=gate_le hp hu hs hd hds hb hr hR hg le_rfl
    (by norm_num) (by linarith only[hZ,hΔ])
   linarith only[hX,hU,he]
 have hL:T*U≤ max 0 (v-z-a*(r-U)):=
  le_max_of_le_right (by linarith only[h₁,mul_le_mul_of_nonneg_right h₂ hU.le])
 linarith only[pow_le_pow_left₀ (mul_pos hT hU).le hL 2,hv,mul_pos (pow_pos hT 2) hV]
end Iris71.JointStep
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
namespace Iris71.JointStep
structure LensData where
 s:ℕ
 δ:ℕ
 lo:ℕ
 z:ℕ
 a:ℕ
 T:ℕ
namespace LensData
variable{p:LensData}{u l m c:ℕ}{L:ℕ→ℚ}
def Good(p:LensData):Prop:=0<p.δ∧p.δ≤p.s∧0<p.T
def Steps(p:LensData)(u:ℕ)(L:ℕ→ℚ):=
 ∀i<(672:ℕ),JointStep (unitR u) (unitR p.s) (unitR p.δ) (170000/100000000)
  (p.lo/200) (1-(i:ℚ)/672) (unitR (u+215000)) (unitR p.z) (unitR p.a) (unitR p.T)
  (L i-L (i+1))
def Zero(p:LensData)(u m:ℕ):Prop:=
 m*(200*100000000^2*p.δ)≤672*(p.lo*u*min u p.s*min u p.δ) ∨
 (p.a*m+672*p.z≤672*(u+215000)∧p.T≤p.a)
instance:Decidable (p.Zero u m):=by unfold Zero;infer_instance
theorem drop(h:p.Good)(hu:0<u)(hm:m≤672)(hl:p.Steps u L)
  (hz:p.Zero u m):L (672-m)≤L 672:=by
 rcases h with ⟨hd,hs,ht⟩
 have hδ:(0:ℚ)<unitR p.δ:=by unfold unitR;positivity
 have hds:unitR p.δ≤unitR p.s:=by unfold unitR;gcongr
 induction m with
 | zero=>simp
 | succ k ih=>
  have hzero:p.Zero u k:=by
   rcases hz with h|⟨h,g⟩
   · exact Or.inl ((Nat.mul_le_mul_right _ (Nat.le_succ k)).trans h)
   · exact Or.inr ⟨(Nat.add_le_add_right (Nat.mul_le_mul_left p.a (Nat.le_succ k)) _).trans h,g⟩
  apply le_trans _ (ih (by omega) hzero)
  have hq:=hl (672-(k+1)) (by omega)
  rw[show 672-(k+1)+1=672-k by omega,
   show 1-((672-(k+1):ℕ):ℚ)/672=((k:ℚ)+1)/672 by
    rw[Nat.cast_sub hm];push_cast;ring] at hq
  have he:(k:ℚ)+1≤672:=by exact_mod_cast hm
  apply sub_nonpos.mp (hq.vanish (by unfold unitR;positivity) (hδ.trans_le hds)
   hδ hds (by norm_num) (by positivity) (by linarith) (by unfold unitR;positivity) _)
  rcases hz with h|⟨h,g⟩
  · left
    have hq':=(Nat.cast_le (α:=ℚ)).mpr h
    unfold unitR
    rw[min_div_div_right (by norm_num:(0:ℚ)≤100000000),
     min_div_div_right (by norm_num:(0:ℚ)≤100000000)]
    push_cast at hq'
    have hd':(0:ℚ)<p.δ:=by positivity
    field_simp
    linarith only[hq']
  · right
    have hq':=(Nat.cast_le (α:=ℚ)).mpr h
    push_cast at hq'
    unfold unitR
    push_cast
    exact⟨by linarith only[hq'],by gcongr⟩
def ringCost(f:Segment)(l m:ℕ):ℕ:=
 (m-l)*(f.left.D+f.right.D)
def charge(c:ℕ):ℚ:=4*(103/69200)*(c:ℚ)/(2*100000000)
def test(p:LensData)(u:ℕ):List (ℕ×Segment)→ℕ→ℕ→Bool
 | [],m,_=>decide (p.Zero u m)
 | (l,f) :: fs,m,c=>
  decide (l< m∧ringCost f l m≤c) &&
   f.good u p.s p.δ p.lo p.z p.a p.T l m &&
   test p u fs l (c-ringCost f l m)
theorem upper(h:p.Good)(hu:0<u)(hm:m≤672)(hl:p.Steps u L)
  {fs:List (ℕ×Segment)}(hc:p.test u fs m c=true):
  L (672-m)≤L 672+charge c:=by
 induction fs generalizing m c with
 | nil=>
  rw[test,decide_eq_true_eq] at hc
  exact(drop h hu hm hl hc).trans (le_add_of_nonneg_right (by unfold charge;positivity))
 | cons e fs ih=>
  obtain⟨l,f⟩:=e
  rw[test,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain⟨⟨⟨hlm,hc⟩,hg⟩,hr⟩:=hc
  have hb:=ih (hlm.le.trans hm) hr
  obtain⟨hd,hs,ht⟩:=h
  have hδ:(0:ℚ)<unitR p.δ:=by unfold unitR;positivity
  have hds:unitR p.δ≤unitR p.s:=by unfold unitR;gcongr
  have hp:=Segment.sound hu (hd.trans_le hs) hd ht hlm hg
  have hh:=hp.sum hl (by unfold unitR;positivity) (hδ.trans_le hds) hδ hds
   (by norm_num) (by unfold unitR;positivity) hlm hm rfl rfl
  unfold charge at hb ⊢
  rw[Nat.cast_sub hc] at hb
  unfold ringCost at hb
  rw[Nat.cast_mul,Nat.cast_sub hlm.le,Nat.cast_add] at hb
  unfold unitR at hh
  linarith only[hb,hh]
end LensData
end Iris71.JointStep
end
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
namespace Iris71.JointStep.Band
def shape(f:Band):Segment:=
 ⟨f.A,f.B,f.C,f.w,f.ρ,f.left0,f.right0⟩
def free(f:Band)(l m:ℕ):Prop:=
 100000000*(l+1)≤672*f.left0.x∧100000000*m≤672*f.right0.x ∧
  100000000*(l+1)≤672*f.left1.x∧100000000*m≤672*f.right1.x
def ordered(f:Band):Prop:=
 (f.left0.x≤f.right0.x∧f.left0.y≤f.right0.y∧f.left0.D≤f.right0.D) ∧
 (f.left1.x≤f.right1.x∧f.left1.y≤f.right1.y∧f.left1.D≤f.right1.D)
variable{f:Band}{u p:ℚ}{t₀ t₁ s δ lo z a T l m j k:ℕ}
instance:Decidable (free f l m):=by unfold free;infer_instance
instance:Decidable (ordered f):=by unfold ordered;infer_instance
def good(f:Band)(t₀ t₁ s δ lo z a T l m:ℕ):Bool:=
 decide (δ≤ s∧0<f.A∧0<f.B∧0<f.C∧f.ρ≤100000000) &&
  f.shape.scaleAt f.left0 t₀ z a T (l+1) && f.shape.scaleAt f.left1 t₁ z a T (l+1) &&
  f.shape.scaleAt f.right0 t₀ z a T m && f.shape.scaleAt f.right1 t₁ z a T m &&
  (decide (f.free l m) ||
   (decide (((t₁≤ s∧(t₁≤δ∨δ≤t₀))∨s≤t₀)∧f.ordered) &&
    check4 (atTime t₀ t₁ s δ lo (l+1) f.left0 f.left1) &&
    check4 (atTime t₀ t₁ s δ lo m f.right0 f.right1)))
def θ(u:ℚ)(t₀ t₁:ℕ):=(u-unitR t₀)/(unitR t₁-unitR t₀)
def blend(p:ℚ)(x y:ℕ):=mix p (unitR x) (unitR y)
private theorem temporal_plane{R S d e A B C ρ w r a z K t:ℚ}
  (hp:0≤p)(hp':p≤1)(he:mix p R S=u)
  {x y:ℚ}
  (h₀:plane r (a/t) ((R+215000/100000000-z)/t) x A B C ρ w K≤d)
  (h₁:plane r (a/t) ((S+215000/100000000-z)/t) y A B C ρ w K≤e):
  plane r (a/t) ((u+215000/100000000-z)/t) (mix p x y) A B C ρ w K≤ mix p d e:=by
 subst u
 have ht:=mix_le hp hp' h₀ h₁
 unfold mix plane at ht ⊢
 simp only[div_eq_mul_inv] at ht ⊢
 linarith only[ht]
private theorem unit_add(v:ℕ):unitR (v+215000)=unitR v+215000/100000000:=by
 unfold unitR
 push_cast
 ring
private theorem point_ok{P₀ P₁:Point}
  (h:0<f.A∧0<f.B∧0<f.C∧f.ρ≤100000000)
  (ht:0<T)(hp:0≤p)(hp':p≤1)(he:mix p (unitR t₀) (unitR t₁)=u)
  (hl:f.shape.scaleAt P₀ t₀ z a T j=true)(hr:f.shape.scaleAt P₁ t₁ z a T j=true)
  (hc:(j:ℚ)/672≤blend p P₀.x P₁.x∨gate u (unitR s) (unitR δ)
   (170000/100000000) ((lo:ℚ)/200) ((j:ℚ)/672) (blend p P₀.D P₁.D)
   (blend p P₀.x P₁.x) (blend p P₀.y P₁.y)):
  SupportAt u (unitR s) (unitR δ) (170000/100000000) ((lo:ℚ)/200)
   ((j:ℚ)/672) (u+215000/100000000) (unitR z) (unitR a) (unitR T)
   (blend p P₀.D P₁.D) (blend p P₀.x P₁.x) (blend p P₀.y P₁.y)
   f.A f.B f.C (unitR f.ρ) (unitR f.w) (mix p P₀.d P₁.d):=by
 simp only[Segment.scaleAt,Bool.and_eq_true,decide_eq_true_eq] at hl hr
 obtain⟨⟨⟨hy₀,hD₀⟩,h00⟩,h01⟩:=hl
 obtain⟨⟨⟨hy₁,hD₁⟩,h10⟩,h11⟩:=hr
 obtain⟨ha,hb,hc',hρ⟩:=h
 have nn (i:ℕ):0≤unitR i:=by unfold unitR;positivity
 have hρ':f.shape.ρ≤100000000:=hρ
 refine⟨mix_nonneg hp hp' (nn _) (nn _),mix_nonneg hp hp' (nn _) (nn _),
  mix_sq hp hp' (nn _) (nn _) (nn _) (nn _) ?_ ?_,hc,
  by positivity,by positivity,by positivity,nn _,?_,nn _,?_,?_,
  mix_price hp hp' (by positivity) (by positivity) ?_ ?_⟩
 · have hq:=(Nat.cast_le (α:=ℚ)).mpr hy₀
   push_cast at hq
   unfold unitR
   linarith only[hq]
 · have hq:=(Nat.cast_le (α:=ℚ)).mpr hy₁
   push_cast at hq
   unfold unitR
   linarith only[hq]
 · have hq:=(Nat.cast_le (α:=ℚ)).mpr hρ
   push_cast at hq
   unfold unitR
   linarith only[hq]
 · have hl:=Segment.plane_ok ht hρ' h00
   have hr:=Segment.plane_ok ht hρ' h10
   rw[unit_add,Nat.cast_zero,zero_div] at hl hr
   exact temporal_plane hp hp' he hl hr
 · have hl:=Segment.plane_ok ht hρ' h01
   have hr:=Segment.plane_ok ht hρ' h11
   rw[unit_add] at hl hr
   exact temporal_plane hp hp' he hl hr
 · change P₀.d^3*100000000≤108*f.A*f.B*f.C*P₀.D at hD₀
   have hq:=(Nat.cast_le (α:=ℚ)).mpr hD₀
   push_cast at hq
   unfold unitR
   linarith only[hq]
 · change P₁.d^3*100000000≤108*f.A*f.B*f.C*P₁.D at hD₁
   have hq:=(Nat.cast_le (α:=ℚ)).mpr hD₁
   push_cast at hq
   unfold unitR
   linarith only[hq]
theorem theta_data(hu₀:unitR t₀<u)(hu₁:u≤unitR t₁):
  0≤θ u t₀ t₁∧θ u t₀ t₁≤1∧mix (θ u t₀ t₁) (unitR t₀) (unitR t₁)=u:=by
 have h:=sub_pos.mpr (hu₀.trans_le hu₁)
 refine⟨div_nonneg (sub_nonneg.mpr hu₀.le) h.le,(div_le_iff₀ h).2 (by linarith),?_⟩
 unfold mix θ
 field_simp
 ring
theorem sound(hu₀:unitR t₀<u)(hu₁:u≤unitR t₁)
  (hs:0<s)(hd:0<δ)(ht:0<T)(hl:l< m)
  (hf:f.good t₀ t₁ s δ lo z a T l m=true):
  let p:=θ u t₀ t₁
  Span u (unitR s) (unitR δ) (170000/100000000) ((lo:ℚ)/200)
   (u+215000/100000000) (unitR z) (unitR a) (unitR T)
   (((l:ℚ)+1)/672) ((m:ℚ)/672)
   (blend p f.left0.D f.left1.D) (blend p f.right0.D f.right1.D)
   (blend p f.left0.x f.left1.x) (blend p f.right0.x f.right1.x)
   (blend p f.left0.y f.left1.y) (blend p f.right0.y f.right1.y)
   (mix p f.left0.d f.left1.d) (mix p f.right0.d f.right1.d)
   f.A f.B f.C (unitR f.ρ) (unitR f.w):=by
 simp only[good,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hf
 obtain⟨⟨⟨⟨⟨⟨hds,h⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,br⟩:=hf
 obtain⟨hp,hp',he⟩:=theta_data hu₀ hu₁
 let p:=θ u t₀ t₁
 have hg {P₀ P₁:Point} {j:ℕ} (hreg:(t₁≤ s∧(t₁≤δ∨δ≤t₀))∨s≤t₀)
   (hc:check4 (atTime t₀ t₁ s δ lo j P₀ P₁)=true):
   gate u (unitR s) (unitR δ) (170000/100000000) ((lo:ℚ)/200) ((j:ℚ)/672)
    (blend p P₀.D P₁.D) (blend p P₀.x P₁.x) (blend p P₀.y P₁.y):=by
  rcases hreg with ⟨ha,hb⟩|ha
  · exact low_gate ha hb hd hu₀ hu₁ hp hp' he hc
  exact high_gate ha hds hd hu₀ hu₁ hp hp' he hc
 have hf' {P₀ P₁:Point} {j:ℕ} (ha:100000000*j≤672*P₀.x)
   (hb:100000000*j≤672*P₁.x):(j:ℚ)/672≤blend p P₀.x P₁.x:=by
  have hw:=mix_le hp hp' (Segment.free_ok ha) (Segment.free_ok hb)
  unfold mix at hw
  unfold blend mix
  unfold p
  linarith only[hw]
 dsimp only
 rw[←Nat.cast_one (R:=ℚ),←Nat.cast_add]
 refine⟨point_ok h ht hp hp' he h₀ h₁ ?_,point_ok h ht hp hp' he h₂ h₃ ?_,
  ?_,mix_nonneg hp hp' (by positivity) (by positivity),
  mix_nonneg hp hp' (by positivity) (by positivity),?_⟩
 · rcases br with ⟨hL,_,hR,_⟩|⟨⟨⟨hreg,_⟩,hc⟩,_⟩
   · exact Or.inl (hf' hL hR)
   exact Or.inr (hg hreg hc)
 · rcases br with ⟨_,hL,_,hR⟩|⟨⟨⟨hreg,_⟩,_⟩,hc⟩
   · exact Or.inl (hf' hL hR)
   exact Or.inr (hg hreg hc)
 · gcongr
   omega
 rcases br with ⟨hL,hM,hR,hN⟩|⟨⟨⟨hreg,hw⟩,hc⟩,hc'⟩
 · exact Or.inl ⟨hf' hL hR,hf' hM hN⟩
 refine Or.inr ⟨hg hreg hc,hg hreg hc',?_⟩
 obtain⟨⟨hxl,hyl,hDl⟩,⟨hxr,hyr,hDr⟩⟩:=hw
 dsimp only
 have hu:0<u:=lt_of_le_of_lt (by unfold unitR;positivity) hu₀
 have hh:0≤(if u≤unitR s then (1:ℚ)
   else (unitR δ+170000/100000000)/(u+170000/100000000)):=by
  split
  · norm_num
  unfold unitR
  positivity
 exact add_le_add (add_le_add (mix_le hp hp' (rate_le hxl) (rate_le hxr))
  (mul_le_mul_of_nonneg_left (mix_le hp hp' (rate_le hyl) (rate_le hyr)) hh))
  (mul_le_mul_of_nonneg_left (mix_le hp hp' (rate_le hDl) (rate_le hDr))
   (mul_nonneg hh (by positivity)))
end Iris71.JointStep.Band
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
namespace Iris71.JointStep
open Finset
variable{m:ℚ}{tab:Layers m}{x y a b c d:ℚ}
def SumLimit(tab:Layers m)(x c:ℚ):Prop:=
 ∀w:ℚ,0≤w →
  ∑i∈range tab.n,min w (tab.R i)≤(w*x+c)*tab.scale
namespace SumLimit
private theorem min_shift(w r R:ℚ):
  min w R≤ min (min w r) R+(w-min w r)*(if r<R then 1 else 0):=by
 by_cases h:r<R
 · rw[if_pos h,min_eq_left ((min_le_right w r).trans h.le),mul_one]
   linarith only[min_le_left w R]
 rw[if_neg h,mul_zero,add_zero,min_assoc,min_eq_right (le_of_not_gt h)]
theorem step(h:SumLimit tab y c)(hxy:x≤y)(ha:0≤a)
  (hw:tab.Width a x):SumLimit tab x (c+(y-x)*a):=by
 intro w hw'
 have hs:=strip_upper tab.pos hw.1 hw.2
 have hd:=sub_nonneg.mpr (min_le_left w a)
 have hp:=h (min w a) (le_min hw' ha)
 calc
  _≤ ∑i∈range tab.n,(min (min w a) (tab.R i) +
    (w-min w a)*(if a<tab.R i then 1 else 0)):=
   sum_le_sum fun i _=>min_shift w a (tab.R i)
  _≤(min w a*y+c)*tab.scale+(w-min w a)*(x*tab.scale):=by
   rw[sum_add_distrib,←mul_sum]
   exact add_le_add hp (mul_le_mul_of_nonneg_left hs hd)
  _≤_:=by
   have hy:=mul_le_mul_of_nonneg_right (min_le_right w a)
    (mul_nonneg (sub_nonneg.mpr hxy) tab.pos.le)
   linarith only[hy]
theorem terminal(hw:tab.Width 0 x):SumLimit tab x 0:=by
 intro w h
 have hs:=strip_upper tab.pos hw.1 hw.2
 calc
  _≤ ∑i∈range tab.n,w*(if 0<tab.R i then 1 else 0):=by
   refine sum_le_sum ?_
   intro i hi
   split
   · rw[mul_one];exact min_le_left _ _
   rw[mul_zero]
   exact(min_le_right _ _).trans (le_of_not_gt (by assumption))
  _=w*∑i∈range tab.n,(if 0<tab.R i then 1 else 0):=(mul_sum ..).symm
  _≤w*(x*tab.scale):=mul_le_mul_of_nonneg_left hs h
  _=_:=by simp[mul_assoc]
theorem total(h:SumLimit tab x c):m≤x+c:=by
 have hg:m*tab.scale≤(1*x+c)*tab.scale:=by
  refine le_trans tab.total (le_trans ?_ (h 1 (by norm_num)))
  exact sum_le_sum fun i hi=>le_min (tab.upper i (mem_range.mp hi)) le_rfl
 simpa using le_of_mul_le_mul_right hg tab.pos
theorem mono(h:SumLimit tab x c)(hcd:c≤d):SumLimit tab x d:=by
 intro w hw
 exact(h w hw).trans (mul_le_mul_of_nonneg_right (by gcongr) tab.pos.le)
theorem line(h:SumLimit tab y c)(hxy:x≤y)
  (ha:0≤a)(hb:0≤b)
  (hw:∀t:ℚ,0≤t→t<1→tab.Width (mix t a b) (mix t x y)):
  SumLimit tab x (c+(y-x)*(1000001*a+999999*b)/2000000):=by
 let dx:=(y-x)/1000000
 let da:=(b-a)/1000000
 have hx:0≤dx:=by unfold dx;linarith only[hxy]
 have aux (k:ℕ) (hk:k≤1000000):
   SumLimit tab (y-k*dx) (c+dx*(k*b-k*(k+1)*da/2)):=by
  induction k with
  | zero=>simpa using h
  | succ k ih=>
   specialize ih (by omega)
   have hle:(k:ℚ)+1≤1000000:=by exact_mod_cast hk
   let t:ℚ:=1-((k:ℚ)+1)/1000000
   have h₀:0≤t:=by unfold t;linarith only[hle]
   have h₁:t<1:=by unfold t;linarith only[Nat.cast_nonneg (α:=ℚ) k]
   have hw':=hw t h₀ h₁
   rw[show mix t x y=y-((k:ℚ)+1)*dx by unfold mix t dx;ring] at hw'
   have hr:0≤ mix t a b:=
    add_nonneg (mul_nonneg (sub_nonneg.mpr h₁.le) ha) (mul_nonneg h₀ hb)
   have ht:=ih.step (by linarith only[hx]) hr hw'
   push_cast
   convert ht using 1
   unfold mix t da
   ring
 have hh:=aux 1000000 le_rfl
 push_cast at hh
 unfold da dx at hh
 convert hh using 1<;>ring
end SumLimit
end Iris71.JointStep
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
namespace Iris71.JointStep.LensData
variable{p:LensData}{t₀ t₁ m c d:ℕ}{u:ℚ}{L:ℕ→ℚ}
def Work(p:LensData)(u:ℚ)(L:ℕ→ℚ):=
 ∀i<(672:ℕ),JointStep u (unitR p.s) (unitR p.δ) (170000/100000000)
  (p.lo/200) (1-(i:ℚ)/672) (u+215000/100000000) (unitR p.z) (unitR p.a) (unitR p.T)
  (L i-L (i+1))
def fee(f:Band)(l m:ℕ):=
 (m-l)*(f.left0.D+f.right0.D)
def fee'(f:Band)(l m:ℕ):=
 (m-l)*(f.left1.D+f.right1.D)
def fits(p:LensData)(t₀ t₁:ℕ):List (ℕ×Band)→ℕ→ℕ→ℕ→Bool
 | [],m,_,_=>decide (m=0∨0<t₀∧p.Zero t₀ m)
 | (l,f) :: fs,m,c,d=>
  decide (l< m∧fee f l m≤c∧fee' f l m≤d) &&
   f.good t₀ t₁ p.s p.δ p.lo p.z p.a p.T l m &&
   fits p t₀ t₁ fs l (c-fee f l m) (d-fee' f l m)
def timeMix(u:ℚ)(t₀ t₁:ℕ):=
 (u-unitR t₀)/(unitR t₁-unitR t₀)
theorem time_pos(hu:unitR t₀<u)(hu':u≤unitR t₁):
  0≤timeMix u t₀ t₁∧timeMix u t₀ t₁≤1:=by
 have h:=sub_pos.mpr (hu.trans_le hu')
 unfold timeMix
 exact⟨div_nonneg (sub_nonneg.mpr hu.le) h.le,(div_le_one h).mpr (by linarith only[hu'])⟩
theorem Work.narrow(hl:p.Work u L)(h:p.Good)(ht:0<t₀)(hu:unitR t₀<u):
  p.Steps t₀ L:=by
 rcases h with ⟨hd,hs,ht'⟩
 have hδ:(0:ℚ)<unitR p.δ:=by unfold unitR;positivity
 have hds:unitR p.δ≤unitR p.s:=by unfold unitR;gcongr
 intro i hi
 have hi':(i:ℚ)<672:=by exact_mod_cast hi
 apply(hl i hi).weaken (by unfold unitR;positivity) hu.le (hδ.trans_le hds) hδ hds
  (by norm_num) (by positivity) le_rfl (by linarith only[hi'])
 unfold unitR at hu ⊢
 push_cast
 linarith only[hu]
theorem fits_sum(h:p.Good)(hu:unitR t₀<u)(hu':u≤unitR t₁)
  (hm:m≤672)(hl:p.Work u L)
  {fs:List (ℕ×Band)}(hc:p.fits t₀ t₁ fs m c d=true):
  L (672-m)≤L 672+mix (timeMix u t₀ t₁) (charge c) (charge d):=by
 induction fs generalizing m c d with
 | nil=>
  rw[fits,decide_eq_true_eq] at hc
  have hlo:L (672-m)≤L 672:=by
   rcases hc with rfl | ⟨ht,hz⟩
   · simp
   exact drop h ht hm (hl.narrow h ht hu) hz
  rcases time_pos hu hu' with ⟨ha,hb⟩
  exact hlo.trans (le_add_of_nonneg_right (add_nonneg
   (mul_nonneg (sub_nonneg.mpr hb) (by unfold charge;positivity))
   (mul_nonneg ha (by unfold charge;positivity))))
 | cons e fs ih=>
  obtain⟨l,f⟩:=e
  rw[fits,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain⟨⟨⟨hlm,hc,hc'⟩,hg⟩,hr⟩:=hc
  have hb:=ih (hlm.le.trans hm) hr
  obtain⟨hd,hs,ht⟩:=h
  have hδ:(0:ℚ)<unitR p.δ:=by unfold unitR;positivity
  have hds:unitR p.δ≤unitR p.s:=by unfold unitR;gcongr
  have hp:=Band.sound hu hu' (hd.trans_le hs) hd ht hlm hg
  have hpos:0<u:=lt_of_le_of_lt (by unfold unitR;positivity) hu
  have hh:=hp.sum hl hpos (hδ.trans_le hds) hδ hds (by norm_num)
   (by unfold unitR;positivity) hlm hm rfl rfl
  unfold charge at hb ⊢
  rw[Nat.cast_sub hc,Nat.cast_sub hc'] at hb
  unfold fee fee' at hb
  push_cast [Nat.cast_sub hlm.le] at hb
  unfold timeMix mix unitR at hb ⊢
  unfold Band.blend Band.θ mix unitR at hh
  linarith only[hb,hh]
end Iris71.JointStep.LensData
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000
namespace Iris71.JointStep.LensData
variable{p:LensData}{m:ℚ}{tab:Layers m}{u:ℚ}
 {t t₀ t₁ c d:ℕ}
def timeAt(t:ℕ):ℚ:=unitR t+215000/100000000
def Supply(p:LensData)(tab:Layers m):Prop:=
 ∀i<tab.n,0<tab.R i→ ∀u:ℚ,0<u →
  u+215000/100000000≤tab.level i →
   ∃L:ℕ→ℚ,L 0=tab.R i∧L 672=0∧p.Work u L
theorem supply{Q w:ℚ}(h:p.Good)
  (hQ:(p.lo:ℚ)/200≤Q)(hw:w≤unitR p.z)
  (hJ:∀i<tab.n,0<tab.R i→215000/100000000<tab.level i →
   JointSlices (tab.R i) (tab.level i-215000/100000000) (unitR p.s) (unitR p.δ)
    (170000/100000000) Q (tab.level i) w (unitR p.a) (unitR p.T)):
  p.Supply tab:=by
 intro i hi hR u hu hv
 obtain⟨L,h₀,h₁,hl⟩:=hJ i hi hR (by linarith only[hu,hv])
 refine⟨L,h₀,h₁,?_⟩
 intro j hj
 obtain⟨hd,hs,ht⟩:=h
 have hδ:(0:ℚ)<unitR p.δ:=by unfold unitR;positivity
 have hds:unitR p.δ≤unitR p.s:=by unfold unitR;gcongr
 have hj':(j:ℚ)<672:=by exact_mod_cast hj
 exact(hl j hj).weaken hu (by linarith only[hv]) (hδ.trans_le hds) hδ hds
  (by norm_num) (by positivity) hQ (by linarith only[hj']) (by linarith only[hv,hw])
theorem Supply.empty(hs:p.Supply tab)(h:p.Good)(ht:0<t)
  (hz:p.Zero t 672):tab.Width 0 (timeAt t):=by
 refine⟨by unfold timeAt unitR;positivity,?_⟩
 intro i hi hR
 by_contra! hh
 obtain⟨L,h₀,h₁,hl⟩:=hs i hi hR (unitR t) (by unfold unitR;positivity) hh.le
 have hst:p.Steps t L:=by
  unfold Steps
  rw[show unitR (t+215000)=unitR t+215000/100000000 by unfold unitR;push_cast;ring]
  exact hl
 have hb:=drop h ht le_rfl hst hz
 rw[Nat.sub_self,h₀,h₁] at hb
 exact(not_le_of_gt hR) hb
private theorem unit_mono(ht:t₀≤t₁):unitR t₀≤unitR t₁:=by
 unfold unitR
 gcongr
theorem Supply.width(hs:p.Supply tab)(h:p.Good)(ht:t₀<t₁)
  (hd:d≤c){fs:List (ℕ×Band)}(hc:p.fits t₀ t₁ fs 672 c d=true)
  (r:ℚ)(hr:0≤r)(hr':r<1):
  tab.Width (mix r (charge c) (charge d)) (mix r (timeAt t₀) (timeAt t₁)):=by
 have h₀:=sub_nonneg.mpr hr'.le
 refine⟨by unfold mix timeAt unitR;positivity,?_⟩
 intro i hi hR
 by_contra! hh
 have hpos:0<tab.R i:=lt_of_le_of_lt (by unfold mix charge;positivity) hR
 let u:=min (tab.level i-215000/100000000) (unitR t₁)
 have ht':unitR t₀<unitR t₁:=by unfold unitR;gcongr
 have hdif:=sub_pos.mpr ht'
 have hm:unitR t₀+r*(unitR t₁-unitR t₀)<u:=by
  apply lt_min
  · unfold mix timeAt at hh
    linarith only[hh]
  · linarith only[mul_lt_of_lt_one_left hdif hr']
 have hl:unitR t₀<u:=
  lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg hr hdif.le)) hm
 have hl':0<u:=lt_of_le_of_lt (by unfold unitR;positivity) hl
 have hu:u+215000/100000000≤tab.level i:=
  le_sub_iff_add_le.mp (min_le_left _ _)
 obtain⟨L,hL,hL',hwork⟩:=hs i hi hpos u hl' hu
 have hh':=fits_sum h hl (min_le_right _ _) le_rfl hwork hc
 rw[Nat.sub_self,hL,hL',zero_add] at hh'
 have hθ:r≤timeMix u t₀ t₁:=(le_div_iff₀ hdif).mpr (by linarith only[hm])
 have hcd:charge d≤charge c:=by unfold charge;gcongr
 unfold mix at hR hh'
 linarith only[hh',hR,mul_nonneg (sub_nonneg.mpr hθ) (sub_nonneg.mpr hcd)]
def den:ℕ:=2*69200*2000000*100000000
def area(t₀ t₁ c d:ℕ):ℕ:=
 412*(t₁-t₀)*(1000001*c+999999*d)
def integral(n:ℕ):ℚ:=(n:ℚ)/(100000000*den)
theorem Supply.advance(hs:p.Supply tab)(h:p.Good)(ht:t₀<t₁)
  (hd:d≤c){fs:List (ℕ×Band)}(hc:p.fits t₀ t₁ fs 672 c d=true)
  {n:ℕ}(hp:SumLimit tab (timeAt t₁) (integral n)):
  SumLimit tab (timeAt t₀) (integral (area t₀ t₁ c d+n)):=by
 have hτ:timeAt t₀≤timeAt t₁:=by unfold timeAt;exact add_le_add_left (unit_mono ht.le) _
 have hl:=hp.line hτ (by unfold charge;positivity) (by unfold charge;positivity)
  (hs.width h ht hd hc)
 convert hl using 1
 unfold integral area den timeAt unitR charge
 push_cast [Nat.cast_sub ht.le]
 ring
end Iris71.JointStep.LensData
end
section
set_option maxHeartbeats 1400000
namespace Iris71.JointStep
open Iris71.Certificate
def preGood(s δ lo t w r w4:ℕ):Bool:=
 let S:=100000000
 decide (0<lo∧r≤w∧w^3≤S*r^2∧w≤S∧r<S ∧
  w4≤S∧w4^4≤S^3*r∧clockPre S S δ 170000 lo 200 t w r ∧
  clockPost S s δ 170000 lo 200 s w4)
end Iris71.JointStep
end
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
namespace Iris71.JointStep.LensData
def digit(w j:ℕ):=(w >>> (32*j))%4294967296
def decodePoint(w j:ℕ):Point:=
 ⟨digit w j,digit w (j+1),digit w (j+2),digit w (j+3)⟩
def decodeBand(w:ℕ):ℕ×Band:=
 (digit w 0,⟨digit w 1,digit w 2,digit w 3,digit w 4,digit w 5,
  decodePoint w 6,decodePoint w 10,decodePoint w 14,decodePoint w 18⟩)
def decodeMany:ℕ→ℕ→ List (ℕ×Band)
 | 0,_=>[]
 | k+1,w=>decodeBand (w%2^704) :: decodeMany k (w >>> 704)
inductive Piece where
 | pre (w r w4:ℕ)
 | band (c d:ℕ) (data:List (ℕ×Band))
def piece(w:ℕ):Piece:=
 if digit w 1=0 then .pre (digit w 2) (digit w 3) (digit w 4)
 else .band ((w >>> 64)%2^64) ((w >>> 128)%2^64)
  (decodeMany (digit w 1-1) (w >>> 192))
def shortGap(p:LensData):=p.s*95/100
def Piece.test(p:LensData)(x y:ℕ):Piece→Bool
 | .pre w r w4=>decide (0<x∧x≤p.shortGap) && preGood p.shortGap p.δ p.lo x w r w4
 | .band c d data=>decide (d≤c) && p.fits x y data 672 c d
def Piece.cost(x y:ℕ):Piece→ℕ
 | .pre _ r _=>(y-x)*r*(2*69200*2000000)
 | .band c d _=>area x y c d
def run(p:LensData):List ℕ→ℕ→ℕ→ℕ→Bool
 | [],x,y,_=>decide (x=y)
 | w :: ws,x,y,n=>
  let z:=digit w 0
  let a:=(piece w).cost x z
  decide (x<z∧a≤n) && (piece w).test p x z && run p ws z y (n-a)
variable{p:LensData}{m:ℚ}{tab:Layers m}{x y c n:ℕ}
def PreSupply(p:LensData)(tab:Layers m):Prop:=
 ∀x w r w4:ℕ,0<x→x≤p.shortGap→preGood p.shortGap p.δ p.lo x w r w4=true →
  tab.Width (unitR r) (timeAt x)
open Iris71.Certificate
private theorem pre_floor{s g δ lo t w r w4:ℕ}{u Q R:ℚ}
  (ht:0<t)(hδ:0<δ)(hu:unitR t<u)(ht':t≤g)(hgs:g≤ s)(hδs:δ≤ s)
  (hq:(lo:ℚ)/200≤Q)(hr:0<R)
  (hb:∃P:Residual4 R,P.atClock u (unitR s) (unitR δ) (170000/100000000) Q)
  (hc:preGood g δ lo t w r w4=true):R≤unitR r:=by
 simp only[preGood,decide_eq_true_eq] at hc
 obtain⟨hlo,hrw,hw3,hw,hi,hw4,hw4',hpre,hpost⟩:=hc
 have hs:=hδ.trans_le hδs
 have hh:unitR δ≤unitR s:=by unfold unitR;gcongr
 have htg:=ht'.trans hgs
 have h₀:unitR t≤unitR s:=by unfold unitR;gcongr
 have htq:0<unitR t:=by unfold unitR;positivity
 by_contra! hbad
 apply(not_le_of_gt hu)
 have hd:0<unitR δ:=by unfold unitR;positivity
 apply clock_le (w:=unitR w4) (z:=unitR w) hb (htq.trans hu) (hd.trans_le hh) hd hh
  (by norm_num) (by positivity) hq (by unfold unitR;positivity) hbad
 refine⟨htq.le,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · have h:=(Nat.cast_le (α:=ℚ)).mpr hw4'
   push_cast at h
   unfold unitR
   linarith only[h]
 · have h:=(Nat.cast_le (α:=ℚ)).mpr hw3
   push_cast at h
   unfold unitR
   linarith only[h]
 · unfold unitR;positivity
 · have h:=(Nat.cast_le (α:=ℚ)).mpr hw4
   push_cast at h
   unfold unitR
   linarith only[h]
 · unfold unitR;gcongr
 · have h:=(Nat.cast_le (α:=ℚ)).mpr hw
   push_cast at h
   unfold unitR
   linarith only[h]
 · intro _
   have h:=clockPre.sound Dp Dp Dp hδ Dp hi hw hpre
   rw[Segment.rate_min]
   simpa only[rat,strip,unitR,Nat.cast_ofNat] using h
 · rw[max_eq_right h₀]
   have h:=clockPost.sound Dp Dp Dp hw4 hpost
   have hg:unitR g≤unitR s:=by unfold unitR;gcongr
   have hg₀:(0:ℚ)≤unitR g:=by unfold unitR;positivity
   have hs₀:=hg₀.trans hg
   have hw₀:(0:ℚ)≤unitR w4:=by unfold unitR;positivity
   have hw₁:unitR w4≤1:=by
    have hh:=(Nat.cast_le (α:=ℚ)).mpr hw4
    push_cast at hh
    unfold unitR
    linarith only[hh]
   have hx:Residual4.postUpper
     ((unitR g+170000/100000000)/(unitR g+170000/100000000))
     ((unitR δ+170000/100000000)/(unitR g+170000/100000000))
     (170000/100000000/(unitR g+170000/100000000)) (unitR w4) ≤
     (lo:ℚ)/200*unitR g*unitR g:=by
    simpa only[rat,unitR,Nat.cast_ofNat] using h
   rw[div_self (by positivity:unitR g+170000/100000000≠0)] at hx
   rw[div_self (by positivity:unitR s+170000/100000000≠0)]
   refine le_trans ?_ (hx.trans (show(lo:ℚ)/200*unitR g*unitR g ≤
    (lo:ℚ)/200*unitR s*unitR s by gcongr))
   exact postUpper_mono hw₀ hw₁ (by norm_num) (by positivity)
    (by gcongr) (by positivity) le_rfl (by gcongr)
theorem pre_supply_floor{Q:ℚ}{s:ℕ}(h:p.Good)(hs:p.shortGap≤ s)(hδs:p.δ≤ s)
  (hQ:(p.lo:ℚ)/200≤Q)
  (hbase:∀i<tab.n,0<tab.R i→215000/100000000<tab.level i →
   ∃P:Residual4 (tab.R i),P.atClock (tab.level i-215000/100000000) (unitR s)
    (unitR p.δ) (170000/100000000) Q):p.PreSupply tab:=by
 intro x w r w4 hx hxs hp
 refine⟨by unfold timeAt unitR;positivity,?_⟩
 intro i hi hr
 by_contra! he
 have hR:0<tab.R i:=lt_of_le_of_lt (by unfold unitR;positivity) hr
 have hu:unitR x<tab.level i-215000/100000000:=lt_sub_iff_add_lt.mpr he
 have h':215000/100000000<tab.level i:=by
  unfold unitR at hu
  linarith only[hu,Nat.cast_nonneg (α:=ℚ) x]
 exact(not_le_of_gt hr) (pre_floor hx h.1 hu hxs hs hδs hQ hR (hbase i hi hR h') hp)
theorem pre_supply{Q:ℚ}(h:p.Good)
  (hQ:(p.lo:ℚ)/200≤Q)
  (hbase:∀i<tab.n,0<tab.R i→215000/100000000<tab.level i →
   ∃P:Residual4 (tab.R i),P.atClock (tab.level i-215000/100000000) (unitR p.s)
    (unitR p.δ) (170000/100000000) Q):p.PreSupply tab:=by
 exact pre_supply_floor h (by unfold shortGap;omega) h.2.1 hQ hbase
theorem Piece.sound{f:Piece}(h:p.Good)(hs:p.Supply tab)(hb:p.PreSupply tab)
  (hxy:x<y)(hf:f.test p x y=true)
  (hy:SumLimit tab (timeAt y) (integral c)):
  SumLimit tab (timeAt x) (integral (f.cost x y+c)):=by
 cases f with
 | band u v fs=>
  rw[test,Bool.and_eq_true,decide_eq_true_eq] at hf
  exact hs.advance h hxy hf.1 hf.2 hy
 | pre w r w4=>
  rw[test,Bool.and_eq_true,decide_eq_true_eq] at hf
  have hτ:timeAt x≤timeAt y:=by unfold timeAt unitR;gcongr
  have hw:=hb x w r w4 hf.1.1 hf.1.2 hf.2
  have ht:=hy.step hτ (by unfold unitR;positivity) hw
  convert ht using 1
  rw[cost]
  unfold timeAt unitR integral den
  push_cast [Nat.cast_sub hxy.le]
  ring
def Block(p:LensData)(x y n:ℕ):Prop:=
 ∀{m:ℚ} {tab:Layers m} {c:ℕ},p.Good→p.Supply tab→p.PreSupply tab →
  SumLimit tab (timeAt y) (integral c)→ SumLimit tab (timeAt x) (integral (n+c))
theorem Block.chain{i a b:ℕ}(h:p.Block x i a)(h':p.Block i y b):
  p.Block x y (a+b):=by
 intro m tab c hp hs hb hpay
 rw[add_assoc]
 exact h hp hs hb (h' hp hs hb hpay)
theorem checked{ws:List ℕ}(h:p.run ws x y n=true):p.Block x y n:=by
 induction ws generalizing x n with
 | nil=>
  rw[run,decide_eq_true_eq] at h
  subst y
  intro m tab c hp hs hb hpay
  exact hpay.mono (by unfold integral;gcongr;omega)
 | cons w ws ih=>
  rw[run,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain⟨⟨⟨hx,hn⟩,hw⟩,hr⟩:=h
  intro m tab c hp hs hb hpay
  have hq:=Piece.sound hp hs hb hx hw (ih hr hp hs hb hpay)
  rwa[←add_assoc,Nat.add_sub_of_le hn] at hq
theorem Block.reject{M:ℕ}(tab:Layers (unitR M))(h:p.Block x y n)
  (hs:p.Supply tab)(hb:p.PreSupply tab)(hp:p.Good)(hy:0<y)
  (hz:p.Zero y 672)(hn:(215000+x)*den+n<M*den):False:=by
 have h0:SumLimit tab (timeAt y) (integral 0):=by
  simpa[integral] using SumLimit.terminal (hs.empty hp hy hz)
 have ht:=(h hp hs hb h0).total
 have he:=(Nat.cast_lt (α:=ℚ)).mpr hn
 unfold integral den timeAt unitR at ht
 unfold den at he
 push_cast at he ht
 linarith only[he,ht]
end Iris71.JointStep.LensData
end
section
set_option maxRecDepth 20000
set_option maxHeartbeats 7000000
namespace Iris71.JointStep.LensData
namespace Rebuild
def scale:ℕ:=100000000
structure Vector where
 f:ℕ
 c:ℕ
 w:ℕ
 ρ:ℕ
def divUp(a b:ℕ):=(a+b-1)/b
structure Trial where
 w:ℕ
 f:ℕ
 u:ℕ
def guess(p:LensData)(j H k:ℕ):Trial:=
 let w:=(scale-k)*p.T/p.a
 let f:=max 1 (scale-(w*w)/scale)
 let u:=min scale (max 1 ((p.a*j-H)*scale*scale/max 1 (j*(p.a*scale-w*p.T))))
 ⟨w,f,u⟩
def Trial.next(q:Trial):=q.f*q.f/(4*q.f+6*scale*scale/q.u)
def vector(p:LensData)(t₀ t₁ l m code:ℕ):Vector:=
 let j:=l+1+m
 let H:=(t₀+t₁+430000-2*p.z)*672
 let approx:=guess p j H
 if code=0 then
  let q:=approx (approx (approx (approx 0).next).next).next
  let w:=min q.w (H*scale/(p.T*j))
  let f:=max 1 (scale-w*w/scale)
  ⟨f,max 1 (f*scale/(f+3*scale*scale/q.u)),w,0⟩
 else
  let k:=(code*scale)/63
  let q:=approx k
  let e:=min (scale*scale/q.u) (q.f*(9*scale+q.f-4*k)/(6*k))
  let c:=max 1 (q.f*scale/(q.f+3*e))
  let ρ:=min scale ((q.f*scale*scale+(scale+c)*(scale*scale+q.w*q.w) -
   (scale+c)*(2*scale*q.w*p.a/p.T))/(9*c*scale))
  ⟨q.f,c,q.w,ρ⟩
structure Root where
 c:ℕ
 b:ℕ
 u:ℕ
 den:ℕ
 prod:ℕ
 x:ℕ
 y:ℕ
 q:ℕ
 z:ℕ
def form(p:LensData)(v:Vector)(t j:ℕ)(post:Bool:=false):Root:=
 let A:=v.f
 let C:=v.c
 let m:=scale+C
 let ax:=12*C*672*v.ρ*p.T
 let den:=672*scale*scale*p.T
 let k:=A*scale*scale*p.T+m*((scale*scale+v.w*v.w)*p.T)-
  (m*(2*v.w*scale*p.a)+9*C*v.ρ*scale*p.T)
 let b:=m*(2*v.w*scale*(p.a*j+672*p.z))+3*C*(scale-v.ρ)*j*scale*p.T+k*j+den-1
 let u:=m*2*v.w*scale*672*(t+215000)
 let ω:=t+170000
 let α:=min t p.s+170000
 let β:=(if post then p.δ else t)+170000
 let d:=200*scale*scale*p.δ
 let cash:=p.lo*t*min t p.s*min t p.δ
 ⟨ax,b,u,den,108*A*scale*C,ω*ω*(672*ω-j*α)*d,α*ω*(672*ω-j*β)*d,
  α*β*(672*ω-j*170000)*d,scale*ω^3*(j*d-672*cash)⟩
def Root.value(r:Root)(x:ℕ):=(r.c*x+r.b-r.u)/r.den
def Root.ok(r:Root)(x:ℕ):Bool:=
 let a:=r.value x
 let h:=divUp (a*a*a*scale) r.prod
 let z:=r.z-r.x*x-r.q*h
 Nat.ble (z*z) (h*x*r.y*r.y)
def Root.find(r:Root):ℕ→ℕ→ℕ→ℕ
 | 0,_,hi=>hi
 | n+1,lo,hi=>
  let j:=(lo+hi)/2
  if r.ok j then r.find n lo j else r.find n (j+1) hi
def Root.radical(n:ℕ):=
 let h:=1 <<< (n.log2/2)
 let q:=(h+min (2*h) (n/h))/2
 let x:=(q+n/q)/2
 let y:=(x+n/x)/2
 let z:=(y+n/y)/2
 min z (n/z)
def Root.vertex(r:Root)(x d:ℕ):Point:=
 let a:=r.value x
 let D:=max d (divUp (a*a*a*scale) r.prod)
 ⟨x,radical (x*D),D,a⟩
def make(p:LensData)(t₀ t₁ l m code step:ℕ):Band:=
 let v:=vector p t₀ t₁ l m code
 let free:=v.ρ == 0 || step == 127
 let add:=if step=0 then 0 else (4+(step-1)%4) <<< ((step-1)/4)
 let point:=fun (t j x₀ d:ℕ)=>
  let r:=form p v t j
  let z:=divUp (j*scale) 672
  if free then
   let h:=r.value z
   (⟨z,0,divUp (h*h*h*scale) r.prod,h⟩:Point)
  else r.vertex (max x₀ (r.find 17 0 z+add)) d
 let a:=point t₀ (l+1) 0 0
 let b:=point t₀ m a.x a.D
 let c:=point t₁ (l+1) 0 0
 let d:=point t₁ m c.x c.D
 ⟨v.f,scale,v.c,v.w,v.ρ,a,b,c,d⟩
end Rebuild
end Iris71.JointStep.LensData
end
section
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
namespace Iris71.JointStep.LensData.Rebuild
def judge(p:LensData)(t j H k:ℕ):Bool:=
 let w:=min ((scale-k)*p.T/p.a) (H*scale/(p.T*j))
 let f:=max 1 (scale-w*w/scale)
 let u:=min scale (max 1 ((p.a*j-H)*scale*scale/max 1 (j*(p.a*scale-w*p.T))))
 let inv:=scale*scale/u
 if k*(4*f+6*inv)<f*f then true else
 let e:=if u=scale then inv else min inv (f*(9*scale+f-4*k)/(6*k))
 let x:=(3*scale+e)*u*j/(8*672*scale)
 let D:=(u*j)^3*f*(f+3*e)/(32*672^3*scale^4)
 let ω:=t+170000
 let α:=min t p.s+170000
 let β:=(if t≤p.s then t else p.δ)+170000
 let den:=200*scale*scale*p.δ
 let cash:=p.lo*t*min t p.s*min t p.δ
 let a:=j*(scale*ω^3+α*ω^2*x+α*β*170000*D)*den
 let b:=1344*((ω^3*x+α*β*ω*D)*den+scale*ω^3*cash)
 let y:=α*ω*(1344*ω-j*β)*den
 Nat.ble ((a-b)*(a-b)) (x*D*y*y)
def findCode(test:ℕ→Bool):ℕ→ℕ→ℕ→ℕ
 | 0,_,hi=>hi
 | n+1,lo,hi=>
  let m:=(lo+hi)/2
  if test m then findCode test n (m+1) hi else findCode test n lo m
def autoCode(p:LensData)(t₀ t₁ l m:ℕ):ℕ:=
 let j:=l+1+m
 let H:=(t₀+t₁+430000-2*p.z)*672
 if p.a*j≤H then 63 else
 let key:=fun i=>(2*i+1)*scale/126
 let a:=findCode (fun i=>judge p ((t₀+t₁)/2) j H (key i)) 6 0 63
 let k:=key (a-1)
 let w:=min ((scale-k)*p.T/p.a) (H*scale/(p.T*j))
 let f:=max 1 (scale-w*w/scale)
 let u:=min scale (max 1 ((p.a*j-H)*scale*scale/max 1 (j*(p.a*scale-w*p.T))))
 if k*(4*f+6*(scale*scale/u))<f*f then 0 else a
abbrev Diff:=ℕ×ℕ
def increment(a b:Diff):ℕ:=
 if a.2≤a.1 then 0 else
  divUp ((a.2-a.1)*1024) (max 1 (b.1+a.2-(b.2+a.1)))
def blendCross(a b c d e:Diff):Diff:=
 (13*a.1+120*c.1+13*e.1+64*(b.2+d.2),13*a.2+120*c.2+13*e.2+64*(b.1+d.1))
def blendEdge(a b c d e:Diff):Diff:=
 (48*b.1+16*d.1+13*a.2+36*c.2+3*e.2,48*b.2+16*d.2+13*a.1+36*c.1+3*e.1)
def correction(u v:ℕ→Diff):=
 let a:=u 0;let b:=u 1;let c:=u 2;let d:=u 3;let e:=u 4
 let p:=v 0;let q:=v 1;let r:=v 2;let s:=v 3;let t:=v 4
 max (max (increment a p) (increment e t))
  (max (increment (blendCross a b c d e) (blendCross p q r s t))
   (max (increment (blendEdge a b c d e) (blendEdge p q r s t))
    (increment (blendEdge e d c b a) (blendEdge t s r q p))))
def adapt(test:ℕ→ℕ→Diff):ℕ→ℕ→Option ℕ
 | 0,_=>none
 | n+1,j=>
  if Band.check4 (test (j+8)) then some (j+8) else adapt test n (j+j/8+16)
def pair(p:LensData)(v:Vector)(t₀ t₁ j:ℕ)
  (ref:Point×Point):Option (Point×Point):=
 let a:=form p v t₀ j (p.s<t₁)
 let b:=form p v t₁ j (p.s<t₁)
 let z:=divUp (j*scale) 672
 let x:=a.find 17 0 z
 let y:=b.find 17 0 z
 let at0:=fun k=>a.vertex (max (x+k) ref.1.x) ref.1.D
 let at1:=fun k=>b.vertex (max (y+k) ref.2.x) ref.2.D
 let test:=fun k=>Band.atTime t₀ t₁ p.s p.δ p.lo j (at0 k) (at1 k)
 if Band.check4 (test 0) then some (at0 0,at1 0)
 else
  match adapt test 3 (correction (test 0) (test 1024)) with
  | some n=>some (at0 n,at1 n)
  | none=>none
def loose(p:LensData)(v:Vector)(t₀ t₁ l m:ℕ):Band:=
 let pt:=fun (t j:ℕ)=>
  let r:=form p v t j
  let x:=divUp (j*scale) 672
  let d:=r.value x
  (⟨x,0,divUp (d*d*d*scale) r.prod,d⟩:Point)
 ⟨v.f,scale,v.c,v.w,v.ρ,pt t₀ (l+1),pt t₀ m,pt t₁ (l+1),pt t₁ m⟩
def combined(f:Band):=
 f.left0.D+f.right0.D+f.left1.D+f.right1.D
def recover(p:LensData)(t₀ t₁ l m:ℕ):Band:=
 let v:=vector p t₀ t₁ l m (autoCode p t₀ t₁ l m)
 let old:=loose p v t₀ t₁ l m
 if v.ρ=0 then old else
 match pair p v t₀ t₁ (l+1) (⟨0,0,0,0⟩,⟨0,0,0,0⟩) with
 | none=>old
 | some aa=>
  match pair p v t₀ t₁ m aa with
  | none=>old
  | some bb=>
   let newBand:Band:=⟨v.f,scale,v.c,v.w,v.ρ,aa.1,bb.1,aa.2,bb.2⟩
   if aa.1.y>bb.1.y∨aa.2.y>bb.2.y then old else
   if (bb.1.x*672>scale*m∨bb.2.x*672>scale*m)∧combined old<combined newBand
   then old else newBand
def floorAt(p:LensData)(t:ℕ):ℕ:=
 min 672 (max (p.lo*t*min t p.s*min t p.δ*672/(200*scale*scale*p.δ))
  (672*(t+215000-p.z)/p.a))
def layers(p:LensData)(t₀ t₁ n f:ℕ):ℕ→ List (ℕ×Band)
 | 0=>[]
 | i+1=>
  let l:=f+(672-f)*i/n
  let m:=f+(672-f)*(i+1)/n
  if l=m then layers p t₀ t₁ n f i
  else (l,recover p t₀ t₁ l m) :: layers p t₀ t₁ n f i
def amounts:List (ℕ×Band)→ℕ→ℕ×ℕ
 | [],_=>(0,0)
 | (l,f)::fs,m=>
  let c:=amounts fs l
  (fee f l m+c.1,fee' f l m+c.2)
def restore(p:LensData)(t₀ t₁ n:ℕ):Piece:=
 let xs:=layers p t₀ t₁ n (floorAt p t₀) n
 let s:=amounts xs 672
 .band (max s.1 s.2) s.2 xs
def lower(p:LensData)(t:ℕ)(x:ℕ):=
 let w:=x*x/scale
 let r:=divUp (x^3) (scale*scale)
 Nat.ble (200*p.δ*scale*(t*(scale-w)+170000*(scale-r)))
  (p.lo*t*t*min t p.δ*(t+170000))
def initial(p:LensData)(t:ℕ):Piece:=
 let x:=findCode (fun j=> !(lower p t j)) 17 0 (scale-1)
 let r:=divUp (x^3) (scale*scale)
 .pre (x*x/scale) r (Root.radical (Root.radical (r*scale^3)))
structure Recipe where
 nr:ℕ
 nt:ℕ
 start:ℕ
 early:ℕ
 init:ℕ
def limit(p:LensData):ℕ:=
 min (p.z+p.a-215000) (divUp (200*scale*scale) (p.lo*p.s))
def edge(p:LensData)(r:Recipe)(k:ℕ):ℕ:=
 let a:=min p.δ (limit p)
 let b:=min p.s (limit p)
 if k≤r.nt then a*k/r.nt
 else if k≤r.nt+r.nt/2 then a+(b-a)*(k-r.nt)/(r.nt/2)
 else b+(limit p-b)*(k-r.nt-r.nt/2)/(3*r.nt)
def time (p : LensData) (r : Recipe) (i : ℕ) :=
  if i < r.early then r.init+(edge p r r.start-r.init)*i/r.early
  else edge p r (r.start+(i-r.early))
def count(p:LensData)(r:Recipe):=
 let n:=if limit p≤p.δ then r.nt else if limit p≤p.s then r.nt+r.nt/2
  else 4*r.nt+r.nt/2
 r.early+(n-r.start)
def pieceAt(p:LensData)(r:Recipe)(i:ℕ):=
 if i<r.early then initial p (time p r i)
 else restore p (time p r i) (time p r (i+1)) r.nr
def run(p:LensData)(r:Recipe):ℕ→ℕ→ℕ→Bool
 | _,0,_=>true
 | j,k+1,b=>
  let x:=time p r j
  let y:=time p r (j+1)
  let f:=pieceAt p r j
  let a:=f.cost x y
  decide (x<y∧a≤b) && f.test p x y && run p r (j+1) k (b-a)
theorem checked{p:LensData}{r:Recipe}{j k b:ℕ}
  (h:run p r j k b=true):p.Block (time p r j) (time p r (j+k)) b:=by
 induction k generalizing j b with
 | zero=>
  intro m tab c hp hs hb hpay
  exact hpay.mono (by unfold integral;gcongr;omega)
 | succ k ih=>
  simp only[run,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain⟨⟨⟨hx,hn⟩,hw⟩,hr⟩:=h
  intro m tab c hp hs hb hpay
  rw[show j+(k+1)=j+1+k by omega] at hpay
  have hq:=Piece.sound hp hs hb hx hw (ih hr hp hs hb hpay)
  rwa[←add_assoc,Nat.add_sub_of_le hn] at hq
def test(p:LensData)(r:Recipe)(M:ℕ):Bool:=
 let x:=time p r 0
 let y:=time p r (count p r)
 let n:=M*den-((215000+x)*den+1)
 decide (0<y∧p.Zero y 672∧(215000+x)*den+n<M*den) &&
  run p r 0 (count p r) n
theorem reject{p:LensData}{r:Recipe}{M:ℕ}
  (tab:Layers (unitR M))(hs:p.Supply tab)(hb:p.PreSupply tab)(hp:p.Good)
  (h:test p r M=true):False:=by
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨hy,hz,hn⟩,hr⟩:=h
 refine Block.reject tab ?_ hs hb hp hy hz hn
 rw[←Nat.zero_add (count p r)]
 exact checked hr
end Iris71.JointStep.LensData.Rebuild
end
end
