import ProximityPrize.SubmissionLower.EntryJointSurvey
import ProximityPrize.SubmissionLower.EntryJointPage3217
import ProximityPrize.SubmissionLower.EntryJointPage4034
import ProximityPrize.SubmissionLower.EntryJointPage4424
import ProximityPrize.SubmissionLower.EntryJointPage4801
import ProximityPrize.SubmissionLower.EntryJointPage4948
import ProximityPrize.SubmissionLower.EntryJointPage5181
import ProximityPrize.SubmissionLower.EntryJointPage5317
import ProximityPrize.SubmissionLower.EntryJointPage5448
import ProximityPrize.SubmissionLower.EntryJointPage5697
import ProximityPrize.SubmissionLower.EntryJointPage5950
import ProximityPrize.SubmissionLower.EntryJointPage6331
import ProximityPrize.SubmissionLower.EntryJointPage6564
import ProximityPrize.SubmissionLower.EntryJointPage7057
import ProximityPrize.SubmissionLower.EntryJointPage7986
import ProximityPrize.SubmissionLower.EntryJointPage11293
import ProximityPrize.SubmissionLower.MidQuota
import ProximityPrize.SubmissionLower.EntryNarrowTrail
import ProximityPrize.SubmissionLower.EntryNarrowFinish
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Contact.Entry
section
open Finset Census Aster71.Tests Aster71.Layers
variable{u t b r l h a c n n' m:ℕ}
set_option maxHeartbeats 3000000
namespace TiltPost
variable{d:TiltPost}

theorem rectangle(hc:d.rect u t n n' m l h a c)(hl:l≤b)(hh:b≤h)
  (ha:a≤r)(hr:r≤c):d.Price u t n n' m b r:=by
 obtain⟨hw,hw',hq,h₀,h₁,h₂,h₃⟩:=hc
 have hn:=hq.2.2.2.2.1
 have hn':=hq.2.2.2.2.2.1
 obtain⟨x,y,_,_,hx,hy,hs,he,_⟩:=coupled_bracket (s₁:=5920) (s₂:=5920) hl hh hw
 have low:d.Price u t n n' m b a:=
  (at_point hq h₀ le_rfl le_rfl (by omega) (by omega)).step
   (at_point hq h₁ (by omega) le_rfl hw (by omega))
   (by omega) (by omega) hn hn' hx hy hs he (blend_const hs _)
 have high:d.Price u t n n' m b c:=
  (at_point hq h₂ le_rfl (by omega) (by omega) hw').step
   (at_point hq h₃ (by omega) (by omega) hw hw')
   (by omega) hw' hn hn' hx hy hs he (blend_const hs _)
 obtain⟨x',y',_,_,hx',hy',hs',he',_⟩:=
  coupled_bracket (s₁:=5920) (s₂:=5920) ha hr hw'
 exact low.step high (by omega) (by omega) hn hn' hx' hy' hs' (blend_const hs' _) he'

end TiltPost

namespace Auto

def Due(b u r t x y m:ℕ):=
 ∃d:TiltPost,0<x∧0<y∧0<d.p ∧
  (m=0∨tiltCharge d.j d.γ d.p m d.κ d.κ')∧d.Price u t x y m b r

def Ordinary(b u r t xx y:ℕ):=
 ∃l n m z w,l≤b∧0<n∧0<m∧n≤xx∧m≤y ∧
  PortCost 1 b u 0 0 n z∧PortCost 0 r t l u m w∧z+w≤ midLongSum

def Zipped(b u r t x y:ℕ):=
 ∃l a n m z w,l≤b∧a≤r∧0<n∧0<m∧n≤x∧m≤y∧0<a+l ∧
  PortCost 2 b u a t n z∧PortCost 2 r t l u m w ∧
  (occupancy 144500 63000 (a+l) (t+u) 0 0 0 144500:ℚ)+z+w≤ midLongSum

structure Scene(u t:ℕ) where
 b:ℕ
 r:ℕ
 x:ℕ
 y:ℕ
 m:ℕ
 hu:3≤u
 ht:3≤t
 sum:b+r≤292
 minB:minDegree u≤b
 minR:(t+2)/3≤r
 maxR:r≤160
 many:2069*u*1000000000000≤x+m
 off:1350*t*1000000000000≤y
 cap:y+m≤ maxRate t*t*1000000000000
 floor:∀i j,y≤ i*t*1000000000000→y+m≤j*t*1000000000000 →
  (264939-(i*room u b+clusterDelta (room u b) t i))*1000000000000≤x+m ∧
  (264939-(i*(room u b-t)+j*t+clusterDelta (room u b) t i))*1000000000000≤x
 stopH:¬ Ordinary b u r t (x+m) y
 stopG:¬ Ordinary r t b u (y+m) x
 stopZ:¬ Zipped b u r t x y
 stopL:∀i j k,i≤x→j≤y→k≤ m→Due b u r t i j k→False
 stopR:∀i j k,i≤y→j≤x→k≤ m→Due r t b u i j k→False

namespace Cell

variable{w:Scene u t}{q:Cell}{k z x y:ℕ}

def Holds(q:Cell)(v:Scene u t):=
 q.b≤v.b∧v.b≤q.h∧q.r≤v.r∧v.r≤q.s ∧
 q.i*t*1000000000000≤v.y∧v.y≤q.j*t*1000000000000 ∧
 q.l*t*1000000000000≤v.y+v.m∧v.y+v.m≤q.o*t*1000000000000

theorem Holds.trim(h:q.Holds w):q.clip.Holds w:=by
 obtain⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩:=h
 have:=w.sum
 unfold Holds clip
 dsimp only
 refine⟨h₁,by omega,h₃,by omega,h₅,?_,?_,h₈⟩
 · rcases le_total q.j q.o with he|he
   · rwa[min_eq_left he]
   rw[min_eq_right he]
   exact(Nat.le_add_right ..).trans h₈
 · rcases le_total q.l q.i with he|he
   · rw[max_eq_right he]
     exact h₅.trans (Nat.le_add_right ..)
   rwa[max_eq_left he]

theorem Holds.move(h:q.Holds w)(k:ℕ):
  (q.low k).Holds w∨(q.high k).Holds w:=by
 suffices
  (if k=0 then { q with h:=(q.b+q.h)/2 }
   else if k=1 then { q with s:=(q.r+q.s)/2 }
   else if k=2 then { q with j:=(q.i+q.j)/2 }
   else { q with o:=(q.l+q.o)/2 }).Holds w ∨
  (if k=0 then { q with b:=(q.b+q.h)/2+1 }
   else if k=1 then { q with r:=(q.r+q.s)/2+1 }
   else if k=2 then { q with i:=(q.i+q.j)/2 }
   else { q with l:=(q.l+q.o)/2 }).Holds w from this.imp Holds.trim Holds.trim
 obtain⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩:=h
 by_cases h0:k=0
 · simp only[if_pos h0]
   rcases le_or_gt w.b ((q.b+q.h)/2) with hl|hr
   · exact Or.inl ⟨h₁,hl,h₃,h₄,h₅,h₆,h₇,h₈⟩
   exact Or.inr ⟨hr,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩
 simp only[if_neg h0]
 by_cases h1:k=1
 · simp only[if_pos h1]
   rcases le_or_gt w.r ((q.r+q.s)/2) with hl|hr
   · exact Or.inl ⟨h₁,h₂,h₃,hl,h₅,h₆,h₇,h₈⟩
   exact Or.inr ⟨h₁,h₂,hr,h₄,h₅,h₆,h₇,h₈⟩
 simp only[if_neg h1]
 by_cases h2:k=2
 · simp only[if_pos h2]
   rcases le_total w.y ((q.i+q.j)/2*t*1000000000000) with hl|hr
   · exact Or.inl ⟨h₁,h₂,h₃,h₄,h₅,hl,h₇,h₈⟩
   exact Or.inr ⟨h₁,h₂,h₃,h₄,hr,h₆,h₇,h₈⟩
 simp only[if_neg h2]
 rcases le_total (w.y+w.m) ((q.l+q.o)/2*t*1000000000000) with hl|hr
 · exact Or.inl ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,hl⟩
 exact Or.inr ⟨h₁,h₂,h₃,h₄,h₅,h₆,hr,h₈⟩

theorem begin_at(w:Scene u t):(start u t).Holds w:=by
 refine Holds.trim ?_
 have hx:=w.sum
 have hf:=w.off
 have hc:=w.cap
 exact⟨w.minB,(Nat.le_add_right ..).trans hx,w.minR,w.maxR,hf,
  (Nat.le_add_right ..).trans hc,hf.trans (Nat.le_add_right ..),hc⟩

private theorem reduce_share{a b c i j m:ℕ}
  (h₁:a≤ i+m)(h₂:b≤j)(h₃:j+m≤c):a-(c-b)≤ i:=by omega

private theorem reduce_off{a b j m:ℕ}
  (h₁:a≤j+m)(h₂:j≤b):a-b≤ m:=by omega

theorem Holds.rates(hq:q.Holds w):
  q.total u t≤w.x+w.m∧q.full t≤w.y+w.m ∧
  q.pure u t≤w.x∧q.off t≤w.y∧q.shared t≤w.m:=by
 obtain⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩:=hq
 have ha:=w.many
 obtain⟨hp,hv⟩:=w.floor _ _ h₆ h₈
 have hw:room u w.b≤room u q.b:=min_le_min le_rfl
  (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left h₁ _))
 have hc:clusterDelta (room u w.b) t q.j≤clusterDelta (room u q.b) t q.j:=
  Nat.mul_le_mul_left _ (min_le_min le_rfl (Nat.sub_le_sub_right hw _))
 have he:=Nat.mul_le_mul_left q.j hw
 have hg:=Nat.mul_le_mul_left q.j (Nat.sub_le_sub_right hw t)
 have hC:=Nat.mul_le_mul_right 1000000000000
  (Nat.sub_le_sub_left (Nat.add_le_add he hc) 264939)
 have hD:=Nat.mul_le_mul_right 1000000000000
  (Nat.sub_le_sub_left (Nat.add_le_add (Nat.add_le_add hg (le_refl (q.o*t))) hc) 264939)
 refine⟨?_,h₇, ?_,h₅, ?_⟩
 · simp only[total,max_mul_of_nonneg _ _ (Nat.zero_le 1000000000000)]
   exact max_le ha (hC.trans hp)
 · simp only[pure,max_mul_of_nonneg _ _ (Nat.zero_le 1000000000000)]
   refine max_le ?_ (hD.trans hv)
   simp only[Nat.sub_mul]
   exact reduce_share ha h₅ h₈
 · simp only[shared,Nat.sub_mul]
   exact reduce_off h₇ h₆

theorem at_corner{s:ℕ}(hg:corner l h u a s t x y m z)(hl:l≤b)
  (hh:b≤h)(ha:a≤r)(hc:r≤ s)(hr:b+r≤292):Due b u r t x y m:=by
 unfold corner at hg
 dsimp only at hg
 split at hg
 · have hq:=hg.2.1
   exact⟨_,hq.2.2.2.2.1,hq.2.2.2.2.2.1,hq.2.2.2.2.2.2.1,
    hq.2.2.2.2.2.2.2.2.2.1,TiltPost.certified hg hl hh ha hr⟩
 have hq:=hg.2.2.1
 exact⟨_,hq.2.2.2.2.1,hq.2.2.2.2.2.1,hq.2.2.2.2.2.2.1,
  hq.2.2.2.2.2.2.2.2.2.1,TiltPost.rectangle hg hl hh ha hc⟩

theorem impossible(h:q.Holds w)(hg:q.test u t k z):False:=by
 obtain⟨hH,hG,hx,hy,hm⟩:=h.rates
 obtain⟨hl,hh,ha,hc,_⟩:=h
 unfold test at hg
 split at hg
 · obtain⟨z₁,z₂,f,g,e⟩:=dual_price hg w.hu w.ht hl hh ha hc
   exact w.stopH ⟨_,_,_,_,_,hl,hg.1,hg.2.1,hH,hy,f,g,e⟩
 split at hg
 · obtain⟨z₁,z₂,f,g,e⟩:=dual_price hg w.ht w.hu ha hc hl hh
   exact w.stopG ⟨_,_,_,_,_,ha,hg.1,hg.2.1,hG,hx,f,g,e⟩
 split at hg
 · obtain⟨z₁,z₂,f,g,e⟩:=zip_price hg w.hu w.ht hl hh ha hc
   exact w.stopZ ⟨_,_,_,_,_,_,hl,ha,hg.1,hg.2.1,hx,hy,hg.2.2.2.2.1,f,g,e⟩
 split at hg
 · exact w.stopL _ _ _ hx hy hm (at_corner hg hl hh ha hc w.sum)
 exact w.stopR _ _ _ hy hx hm (at_corner hg ha hc hl hh ((Nat.add_comm ..).le.trans w.sum))

theorem run_empty(h:q.Holds w)(d:ℕ):run u t d q z=0:=by
 induction d generalizing q z with
 | zero=>rfl
 | succ d ih=>
  rw[run]
  dsimp only
  split
  · rcases h.move (z%8) with e|e
    · rw[ih e,if_pos rfl]
    rw[ih e]
    split<;>rfl
  · split
    · exact False.elim (impossible h (by assumption))
    rfl

theorem done.sound(h:done u t z)(w:Scene u t):False:=by
 unfold done at h
 rw[run_empty (begin_at w)] at h
 contradiction

end Cell
end Auto
end
section
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers Aster71.Tests
open JointSeed.Ordinary Auto
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {F H G:Form k}{c d:ℕ}{f:Family}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
set_option maxHeartbeats 3200000
theorem Leading.auto_deny(a:Leading ρ f E F H c)(b:Leading ρ f E F G d)
  (g:MidConcrete k f jets)(fit:Fits f 132125)(hc:1035≤c)(hd:1035≤d):
  ¬ Auto.Ordinary H.totalDegree (Raw.index H) G.totalDegree (Raw.index G)
   (hits f jets H).card (sites f jets H G).card:=by
 rintro ⟨l,n,m,z,w,hl,hn,hm,hx,hy,f₁,f₂,hp⟩
 refine a.dual_cut b g fit hc hd hl le_rfl hn hm hx hy
  (f₁.convert Dp le_rfl) (f₂.convert Dp le_rfl) ?_
 simp only[Nat.one_ne_zero,if_false,if_true,add_zero]
 linarith only[hp]

theorem Leading.zip_reject(a:Leading ρ f E F H c)(b:Leading ρ f E F G d)
  (g:MidConcrete k f jets)(fit:Fits f 132125)(hc:1035≤c)(hd:1035≤d)
  (hh:IsRelPrime (toE H) (toE G)):
  ¬ Auto.Zipped H.totalDegree (Raw.index H) G.totalDegree (Raw.index G)
   (sites f jets G H).card (sites f jets H G).card:=by
 rintro ⟨l,r,n,m,z,w,hl,hr,hn,hm,hx,hy,hpos,f₁,f₂,hp⟩
 exact a.zip_deny b g fit hc hd hn hm hx hy hr le_rfl hl le_rfl hh hpos f₁ f₂ (by rw[add_right_comm _ w z];exact hp)

private theorem full_count(H G:Form k):
  (sites f jets G H).card+(hits f jets H ∩ hits f jets G).card=(hits f jets H).card:=by
 have hx:sites f jets G H=hits f jets H \ hits f jets G:=by
  ext z
  simp only[site_mem,mem_sdiff,hits,locus,mem_filter,ne_eq]
  tauto
 rw[hx]
 exact Finset.card_sdiff_add_card_inter ..

private theorem floor_u{u:ℕ}(hi:40≤u):plainTop u=150:=by
 unfold plainTop
 rw[List.getElem?_eq_none (by simp;omega)]
 rfl

private theorem ridge_u{u:ℕ}(hi:66≤u)(hi':u≤92):131≤ridgeTop u:=by
 interval_cases u<;>decide

def Auto.closed:Prop:=
 ∀u t:ℕ,15≤u→u≤92→10≤t→t≤Auto.room u (minDegree u)→ Auto.Scene u t→False

theorem Leading.reject_closed(a:Leading ρ f E F H 2069)
  (g:MidConcrete k f jets)(fit:Fits f 132125)(s:RawSeed ρ f F)
  (hc:f.labels.card=264940000000000000)
  (h:151≤H.totalDegree∨66≤Raw.index H)
  (hall:∀G:Form k,Leading ρ f E F G 2069→151≤G.totalDegree∨66≤Raw.index G)
  (hchoose:151≤H.totalDegree∨ ∀G:Form k,Leading ρ f E F G 2069→G.totalDegree≤150)
  (hclose:Auto.closed):False:=by
 obtain⟨G,j,hj,ht,hr,d,e,hx⟩:=a.gather_large g fit s hc h hall hchoose
 have hu:15≤Raw.index H:=by
  by_contra! hlo
  have hb:151≤H.totalDegree:=h.resolve_right (by omega)
  by_cases hl:5≤Raw.index H
  · exact(Nat.not_le_of_lt hlo) (a.plain_floor g fit hl (by omega) hb).1
  have hd:=a.deep_early g fit Dp (by omega)
  omega
 have hhi:Raw.index H≤92:=by
  by_cases hq:65≤Raw.index H
  · exact(a.ridge_bound g fit hq).1
  omega
 have hlo:minDegree (Raw.index H)≤H.totalDegree:=by
  unfold minDegree
  split
  · have hb:151≤H.totalDegree:=h.resolve_right (by omega)
    by_cases hl:40≤Raw.index H
    · rw[floor_u hl];exact hb
    exact(a.plain_floor g fit (by omega) (by omega) hb).2
  exact(a.ridge_bound g fit (by omega)).2
 have hs:132≤H.totalDegree:=by
  rcases h with h|hi
  · omega
  exact Nat.succ_le_of_lt ((ridge_u hi hhi).trans_lt (a.ridge_bound g fit (by omega)).2)
 have hd:=(degree_factor s.ne e.joint).trans s.degree
 rw[totalDegree_mul_of_isDomain a.prime.ne_zero d.prime.ne_zero] at hd
 have hcop:IsRelPrime (toE H) (toE G):=e.coprime
 have hu':=d.incidence.index_le
 have he:=full_count (E:=E) (ρ:=ρ) (f:=f) H G
 have he':=full_count (E:=E) (ρ:=ρ) (f:=f) G H
 rw[inter_comm] at he'
 have hmax:(hits f jets G).card≤ maxRate (Raw.index G)*Raw.index G*1000000000000:=by
  unfold maxRate
  split
  · unfold clusterRoom at hr
    exact d.short_reach g fit (by omega) (by omega) (by omega)
  exact a.tilt_lambda g fit s h hall hchoose d e hj hr hx
 have hroom:Raw.index G≤Auto.room (Raw.index H) (minDegree (Raw.index H)):=by
  unfold clusterRoom at hr
  unfold Auto.room
  omega
 apply hclose _ _ hu hhi ht hroom
 refine⟨H.totalDegree,G.totalDegree,(sites f jets G H).card,(sites f jets H G).card,
  (hits f jets H ∩ hits f jets G).card,by omega,by omega,hd,hlo,by omega,by omega,
  ?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · rw[he];exact a.many.le
 · exact(show 1350*Raw.index G*1000000000000<(sites f jets H G).card from e.large).le
 · rw[he'];exact hmax
 · intro i j h₁ h₂
   rw[he'] at h₂
   rw[he]
   exact cluster_pair_sites hx hj hr (by omega) h₁ h₂
 · rw[he]
   exact a.auto_deny d g fit Dp Dp
 · rw[he']
   exact d.auto_deny a g fit Dp Dp
 · exact a.zip_reject d g fit Dp Dp hcop
 · rintro i j k hi hj hk ⟨q,h₁,h₂,h₃,h₄,h₅⟩
   exact a.tilt_entry d g fit Dp Dp hcop h₁ h₂ h₃ hi hj hk h₄ h₅
 rintro i j k hi hj hk ⟨q,h₁,h₂,h₃,h₄,h₅⟩
 rw[inter_comm] at hk
 exact d.tilt_entry a g fit Dp Dp hcop.symm h₁ h₂ h₃ hi hj hk h₄ h₅

end
end Aster71.Contact.Entry
end
set_option maxHeartbeats 3200000
noncomputable section
namespace Aster71.Contact.Entry
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers Aster71.Tests
open JointSeed.Ordinary Auto
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {F H G:Form k}{c d:ℕ}{f:Family}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
theorem Auto.close(h:Auto.Page 1930 11914):Auto.closed:=by
 intro u t hu hu' ht ht' w
 have ht₀:t≤128-u:=ht'.trans (min_le_left ..)
 obtain⟨z,hz⟩:=h u t (by omega) ht ht' (by omega) (by omega)
 exact Cell.done.sound hz w

theorem Leading.gather_of_paid(a:Leading ρ f E F H 2069)
  (g:MidConcrete k f jets)(fit:Fits f 132125)(s:RawSeed ρ f F)
  (hc:f.labels.card=264940000000000000)
  (h:151≤H.totalDegree∨66≤Raw.index H)
  (hall:∀G:Form k,Leading ρ f E F G 2069→151≤G.totalDegree∨66≤Raw.index G)
  (hchoose:151≤H.totalDegree∨ ∀G:Form k,Leading ρ f E F G 2069→G.totalDegree≤150)
  (hpaid:Auto.Page 1930 11914):False:=
 a.reject_closed g fit s hc h hall hchoose (Auto.close hpaid)

end Aster71.Contact.Entry
end
end
section
set_option autoImplicit false
namespace Aster71.Contact.Entry.Auto
section
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000
set_option Elab.async false
theorem paid5458:Page 5458 5514:=Sweep (ks:=[
0x199d03a1daecce67690ed766743b4130bb7a9b2903b2f1bb81351a307b22000eef87a3d10fb0fb4d552,
0x199d03a1daecce67690ed766743b4130bb7a9b2903b2f1bb81351a307b22000eef87a3d10fb0fb4d553,
0x199d03a1daecce67690ed766743b4130bb7a9b2903b2f1bb8134077b22000eef8790fb0fb4d554,
0x333a0743b5d99cced21daecce8768261736503b2f1bb8137b20400e070381c3db024d555,
0x333a0743b5d99d35d0e8261736503b2f1bb8137b20403e0f2d556]) (by decide+kernel)
end
section
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000
set_option Elab.async false
theorem paid5514:Page 5514 5553:=Sweep (ks:=[
0xa828e485a72a4300aeab1a66acb3ebc692558a,
0x15051cd0b4300c8300aeab1a66acb3ebc692558b,
0x2a0a39860c0320c02babc6a56a2558c,
0xa828e418310c02babc6a56a2558d,
0x146d505218320c02babc6a56a2558e,
0x146d505218320c02babc69f2b2558f,
0x146d505218320c02babc69f2b25590,
0x146d505218320c02babc69f2b25591,
0xaf6bee95054dd239a7690c190603aa53301592,
0x57b5f74a82a169b6b0c827690c190603aa53301593,
0x15fd7d52a0a39a7690c190603aa53301594,
0x15fd7d52a0a39a7690c190603aa53301595,
0x2bdafaa5414734ed285a180603aa53301596,
0x15ed7d52a0a39a7690c1906043a53301597,
0x2c0afaa5414734ed285a1806043a53301598,
0x2c0afaa54153b4ae4c1a1686043a53301599,
0xb02bea95054ed2b930618300c1310159a,
0x5815f5501595054ed2b930618300c1310159b,
0xb02beaa02b2a0a9ca53260d0b4300c9310159c,
0x5bb5f54732a2a9ca53260d0b4300c9310159d,
0x5bb5f5501595154e5375653260d0b4300c9310159e,
0x2dcafaa80aca8ea3eb6213260d0b4327f100cd310159f,
0xb72beaa02b2a2aa2a53260d0b432d9100cd31015a0,
0xb72beaa02b2a2aa2a53260d0b432d9100cd31015a1,
0x5b95f54a8e9beb4cd0b432d9100cd31015a2,
0x309adcadca428e9beb4cd0b432d9100cd31015a3,
0x2ddafaa80aca8aa8a94cd0f532d9104cdb1015a4,
0x2ddafaa80aca8e9beb4cd0f532d9104cdb1015a5,
0x2ddafaa80aca8aa8a94cd0f532d9104cdb1015a6,
0x16ed7d51cca8aa8a94cd0f5324cb6441b1015a7,
0x16ed7d51cca8aa8a94c98342d0cbb440334c5b1015a8,
0x16ed7d51cca8aa8a94c98342d0cbb440334c5b1015a9,
0x16ed7d51cca8aa8a94c98342d0cbb440334c5b1015aa,
0x2ddafaa3995155152d9306183215e2ed024c5b1015ab,
0xb96bea8e65735454b64c1a64c0688b8409b1015ac,
0xb96bea8e65735454b64c1a64c06f8b8409b1015ad,
0x172d7d5239f06b9aa2a80acb64c1a64c0898b8409b1015ae,
0x5cb5f54ae6a8a866430604bc6760487a5b10073e0d9301f2301000d5af,
0x2e3afaab9acae6a8a866430604bc6760487a5b10073e0d9301f2301000d5b0]) (by decide+kernel)
end
section
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000
set_option Elab.async false
theorem paid5553:Page 5553 5561:=Sweep (ks:=[
0x2e3b01b02a4ae6a8a866430605cc67e0487a5b10073e0d93027a301000d5b1,
0x171d8b55cd1cd95d50c53264c00620392afe8e6c735c55cd1cc8e61115b360c3129230100095b2,
0x2e3b16a38701c195d56cc314c993001880e4a3870639afaae68e647309da6fadb360c3132230100095b3,
0x171d80d8b51c38325755b30c53264c00620392aa68e1c8b1cd7d573473239851d0c5b36cd81091032230100095b4,
0xb8ec22c7291c38371d72523982baad98629932601b10c4071d72523870e458e6beabeabfa473239851d0c5b32cd8638814d103fe30100095b5,
0x308b1cae4a271c3826c8e1c189c4edba272936eb6eb7291cc8e1c1a0c0a18b66a3a18b6613264c03621880e3ae4abeadca591c390e1c831cd7d57d57f470e4c91c390e1c431c3830d9b3600316cd80c9114d023fe30100095b6,
0x61163944e3870e40704c85d89dc744e536eb6eb728e648e1c1a0c0a18b66a3a18b66132648220d8862038eb92afaafab728e1c87064b238721c390639afaafaafe8e1c9923870e0870e0c106387061b3601886290a18b66d98d711a7024b230100095b7,
0x11389c4e93a6c22c26bdd92276e3ae3b02a973b9dd264b9d7e9a41761771d1394dbadba271c390e0891c38341754316cd9b0018a6c984648220d8862038eb8eb92b92b8eb92b72b2d92beabeadbadbadbadbadba775f54bea99dc70e0870e04749b24afaafa9dc70e0870e04748afa8e1c89e4748b2bea3870e4070e40b6470e0380e1c09e89e932c70e1c10e1c3820c70e0d7d57d57d57f5715734b23870e09923870e0870e0c030418e1c180cd8366c006290a18b66d990b11a7024c631300095b8]) (by decide+kernel)
end
section
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000
set_option Elab.async false
theorem paid5561:Page 5561 5563:=Sweep (ks:=[
0x44e274f74fafda0bb74d74d3fa5d9dcee8eed12e75fa6905d85c2e2749b75cec7442edb75b752e7744afe2ed7b4701c53438706805c2e176c58049b160188629b3611920883621880e3ae3ae3b02a572ba64ee774573ba4c93ba5d9dcee8eed371d71d71d72571d71d71d2591c572ba0570388e3991d02384c93b9dd15c70e011dc706772399da3399d81c3819c34d31ab8eb8eb9291c8e88e992393d93d91d13d3248e4764746733b23a64723b23a4d0e1c3901c380e1c390418e1c1afaafa9dcae891c388e1c435f55f52391d19d926733a3399d33399da6870e038b5f52391d93399cce9b2391d11c8e9a1c380e2398e0c0710d0e1c18061475b30c5b34756c5830c4b3090ad9862d990b119f0256a31300095b9,
0x22713a7bb1d05d9fd2ecee7769cebf4d20bb0b89d45d2ebf682edb752e774bb462e974ba5fb4d05c2e9a0170b85c2ed82483360d9b0018a6cd84648220d886201dcae8eedc75c74ae572bb449dcae5769a4b9dcee8eed371d71d1c572b95da057049dcee6700ae6709b8eb8e8e2391c8e9823824711c8e88ec11c8ec34773b99d03b9dcce133b99c19d19cce8ceda68711c11c11d11c8e88ec8e470991c8e88ed11c8ec8e8ce676474c8e4764749a1c38701c08e1c3901c3870438ce39a0131c3835f55f53b92bda3825cb5f55f53b926733a3383399d3697d57d48e47448e099ccecce6769a1c380e238301c431c3835f52391d93399db2391c8e9a3399d21d0e999cce8ce674d31c38300d051d505218a7691c99cce9a6cd9b0018b6cd835055052d9862d994f12030256a31300095ba]) (by decide+kernel)
end
section
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000
set_option Elab.async false
theorem paid5563:Page 5563 5565:=Sweep (ks:=[
0x22713a7bb1d05d9dd2ecee7769cebf4d20bb13c5d2ebf682ed2e774976dba772973b9dda6a2e974ba5fb4d05da0170b85d26cd8062aaad9b66c00629b360d366c63241106c43100ee574776772bb2b95d1dda3b95d34973b9dda638ae5765723b408e4764744723a60ae670576573384c711c8e474c11c8ec0e2391d823868ee573384773ba6673399c33399db4d11c8ec8e88e474476474c8e47688e4746723a64723b4d39c2ec70e1c07028ce676674387064733b3399db498e1c3906c5ac6a4ee57b57b499c85451c380e052e599c8e8ce0ce676674cce6706733a6d11ccec8e4768ce6766733b4d2fd0e876a2ed0e876af57b68ce8766748743a698e1c18064723b2399db2391da3399d8e66723a3399d34c732391d99d8e0c0716398cd066807f81041474ce5475b3600316a3a4726733a69b366c0062db366c032399d8663fc43fc21200d994f12030261e35b00095bb,
0x44ef763a0bb4f9dceed39da4278bafd05da5d2ed7b5bd4ee770ca5ca8ba5d7ed34805d85c2e83060d9b0018aa2b66c025c866c0316901dc68c1b463b2208dc083100ee776572b95da3b95d34973b9dda6572b95da2391d11d83b95d11ccec32395d91d11c8ec0e2391d823868ee573384776673399c33399db4d11c8e88e476474c8e47688e4746723a64723b4d05d2e6743b4387068ce6746764733b48743b33a698e1c3826c5ae6a4ee57b583499c83b9dd19d0ec25cb60d3393399d33399db44733b2391da3399d99d34bf43a1da8bb43a1dabda4399d21d0e9a6070381d264723b2399db2391da3399d8e1c199cced31c3832391d99d99d0e674d8e0c18db087807f810415154751b4833933a1d99d33391d19cce9a0c18366c0062c0e19b1a7004c8e676198623fc43f41fa0282001994312670261e35b00095bc]) (by decide+kernel)
end
section
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000
set_option Elab.async false
theorem paid5565:Page 5565 5567:=Sweep (ks:=[
0x89dee176973b9dda73b482f175fa0bb4ba5d9dcee92ed45d7e9a402ec2f174ba5d0e12fda0bb5456c14148643843a1da697219b00c5a03b51a306d1836319a37020c4075d85d85d735825735735825259649dcee8ee6704723a23b488e4764744749a5cee8ee6707766733b33b488e6764744723b4985d2e6743b4387068ce6764733b48743b33a6981c70e1c026c1adea4ee4ce6706733a692e7733846733b4c8e6764746733a692eaf10768743b57b48733a43a1d34c0e074c8e4764733b64723b46733b43b3399da63870e2191c8eccecce8733a6c3060c87854c08206733b33a4399d33391d19cce9a0cd9b0018a1cce90e874c314c0e070c69c0932391d99c3361994311410a080a08019d1267026ae35b00095bd,
0x2277b85da5cee9ced45c2ed2e773ba4bb5175fa6805da0bc5d2e974bf682ed0e8769743866733a43b497219b043abda0c5a51a306d184608dc083100761d7617617617492773ba3b99c11c8ed22391d11d26973ba3b99c1dd99ccecced22399d91d11c8ed26174b99d0ed39d5e9a3399d91cced21d0ecce9a6070381d0eaf639a49b06b7a93b93399c19da3399d21d99cced33391d19cce9a5fc1da1d5ed21cce90e874d30381d32391d11cced91c8ed19cce90e874cce4746733a6981d0e8750757a60769a06733b33a4399d33399cce9a57a1d41d5e98628733a43a1d34394c0e0703a03024c8e4766733b61995311510a880cd8019d12b5026ae35b00095be]) (by decide+kernel)
end
end Aster71.Contact.Entry.Auto
end
section
set_option autoImplicit false
namespace Aster71.Contact.Entry.Auto
section
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000
set_option Elab.async false
theorem paid4446:Page 4446 4534:=Sweep (ks:=[
0xca281db163460def81303c666a07be04d15e,
0x4936195dd4a32a0bdac2a8aa8e151615625271a8850550529ea70a865490d980380a0d5857490d98801e20118a,
0x431fea5a9296ab1a7bac99596fd7f529fac5b418ea2518b,
0x864b528561914b557558d25655a1498ea2518c,
0x10c96a50ac866aea4badc15c148b682518d,
0x10c7fa96a4866aea4bada352b518ea2518e,
0x218ff52d490cd5d5c345b418ea2518f,
0x431fea5a9219abab4698eb25190,
0x10c1941486055d55f5a14c55925191,
0x2bdadda54153748be94c8308e900a201192,
0x15ed6e529ba190be94c8308e900a201193,
0x57f5b94a6e8be94c8308e902e201194,
0x2bfadca53745f4a64993002e201195,
0x2bdadca53745f4a64993002e201196,
0x2beadca53745f4a64993002e201197,
0x2c0adca53745f4a64993002e201198,
0x2c0adca53753b4a64993002e201199,
0x2c0adca53753b4a64993004a20119a,
0x2c0adca68aca72b62993004a20119b,
0x2c0adcadba4a72b62993004a20119c,
0x2c0adcafaa4a8ab62993005e20119d,
0x16057d50cca8a962993005e20119e,
0x2c0afaa68aca8ab62993005e20119f,
0x2c0afaa68aca8ab6299300762011a0,
0x2c0afaa68aca8ab6299300762011a1,
0x2c0afaa68aca8ab6299300762011a2,
0x5bb5f54d1594c98264993009a2011a3,
0x5bb5f54d1594c9826499300aa2011a4,
0x5bb5f54d1594c9826499300aa2011a5,
0x2faa9cadb34c9826499300ca2011a6,
0x2faa9cadb34c9826499300ca2011a7,
0x2faa9cadb34c9826499301062011a8,
0x2faa9cadb36c9826499301062011a9,
0x2dbafaa5b36c9826499301062011aa,
0x2dbafaa5b36c98264993016a2011ab,
0x2dbafaa5b36c9826499301722011ac,
0x2dbafaa5b36c9826499301e62011ad,
0x2dbafaa5b36c9826499301e62011ae,
0x2dbafaa5b32c9826499302722011af,
0xb8ebe6bea92baa98b088062033627a00d1b0,
0x2e3af9afaa4aea862993031620033631600d1b1,
0xb8ebeaa72866caea862993031620033631600d1b2,
0x171d7d50c18060caea86299303e62003363e600d1b3,
0x5c76035f543064c95d537d618a64c0f98800c18363e600d1b4,
0xc26b1ab929618326e3ae4a1990cc2eab6618a64c3e441298800c18364a600d1b5]) Kq
end
section
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000
set_option Elab.async false
theorem paid4534:Page 4534 4542:=Sweep (ks:=[
0xc22c72b92b72b0cd90cc30641806cd8264c4f44005f55fd0c19321830619860c03621204b20091b6,
0x61161163943064c90cc30641806cd8364c5244005f55fd0c19321830619860c03629a054a0091b7,
0xc22c22c729ba860c8060c90c18060c330c190601b360d9319110003060c8060c806618320c03629a05620091b8,
0x611611611637637637493a50c18064030641921830640306430601830cc30641800cd8364c6ac4000c18320183060806618320c32c40330cc0629a06020091b9,
0x611430dc3060806046e1830c183060030283060c1800c0a0cc30641800cd8368c6ac4000c1830640060c03060833019860c830cb100cc061fa234e06260091ba,
0x8dc6e030dc0dc21bb0c183060030283060c1900183008330c1906003360da300c633003060c183240060c0306418201830619860c32c4830cb100cc061fa234e06260091bb,
0x8dc6e86e2df2f56f0376183060c0060509c4e9a0c1830640060c83008330c19060c806603360da300c633003060c19060c90018320c03060471fa48060c1832403060183041860c1900c183041860c830619860c030cb120cc30fd100cc06282240606260091bc,
0x46e370186e06e033fd9eaaeca4276183060c006043060c1800c0a0c1830c18300183009060c1860c030608330c1900cc066c2346018c660326b9ab9ab9ab9ab9a96f56f56f56f544d64d0c1a1b25835134300c0308180608b6c92183060c19200306018302391d241860c1900c183041860c18304586618300c1800cc30cb00d9110d020cc062a2240606260091bd]) Kq
end
section
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000
set_option Elab.async false
theorem paid4542:Page 4542 4545:=Sweep (ks:=[
0x1138dd0dc6e1fecf567693aea9d4e8bddb9aa7cfe83029f4fa69cd4fe7f3fb41814f9fc304dcd52343060030218300c1a483060c1900c0b0c1830c18060c1066183201980c19b011a31ab0201cd5cd5cd5cd5cd5cd4b64860c19060c8311d200306418060c08e3640906183060c900c18060c830d91041860c1900c19061830618320c030600330c36443644434054408061fa233624ce06260091be,
0x310b23b0bb0bb0bacb227bfc9d263a7d060c180605262713a0c180609860c189c30608306418060c020cc066c0316ce34640e04039ab9ab9a92199359359359343306a2c90c19060c08e930c9ac9a18311d22430641811c8e88e930c3060c8060c007b0300c1802391d11c8e9a4c3060c8060c1820c3060d834330c4330c180621980cc6c838c438c045c045c05440806336233604ce06260091bf,
0x310b23b0bacbaec2ec2ec2e92e6ae6b04b04b04a492e6ae6ae6a274b9dcae9260d60d2889d3e772ba49835234300c08e4748a64b65860c19060c08e474474900c1830418300c08e4744749013afc30609060c1806048e4723a647493618300c03060c8060c18209c12c12c12b9a925bd5bd5bd43060c4749125860c8300c18060c01170ad80d6812618300c56c418d688260346018c671a308c01ad105813381898100c18060c0464ce262600d1c0]) Kq
end
section
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000
set_option Elab.async false
theorem paid4545:Page 4545 4549:=Sweep (ks:=[
0x621647617617609609609496590c193aebaebae860c993510c19326862391d2299218320c19060c88e474900c19060c88e47490618320c183044723a4980c19060c1822391d2418320c1811c8b892018306083060183004723a49813afd2e97491dcae1820c180604723a23b488e4723a647493618300c03060c183208060c03060188b88209c12c12c12b7ab7ac68c474996489c34608306018c68c015b0ad80d681261a300c56c518d68826234651846319c68c020b105815a81898100c18068c6b4404656a262600d1c1,
0x188591d85d7358252d98d193aebaebaebae975d8d19326a31a3264d8d1911d14d931a328d1a322391d20a34651a322391d24234651a346088e4749361cd5cd5cd63465188e47491263468c1468c08e47488e474930175fa5d23b95e3051a303382391da44723b23a49b0bc68c1468d1846048e6764723b51a3033a6938258258256f58ca4aa4a536489e3460a346118468c01650dc810581271a308c6e45190588262346118c671a30082c4ba056a063e042346118468c04656a263e00d1c2,
0xc8ec2ec2e96abaebaebaeba488d188e939ab9ac68d1911d22634651a346088e474930dcd5cd5cd5cd4931a3460983634644723a4531187591828d19468c08e474908d18468c08e474906e346118468d188f19a4234606723a8d1834138258257356f52cc68ca308d1846118d6881b90dc810d81271a308d181b910d81262346518468c026d15e818281b38108d18468c04660a26ce00d1c3,
0x6216474b9ab9ab9ab9ab9ab9ab9ab9ab9ab9ac660d4c1a9b2cb2c98c3bc8c1468d1811c8e9211a308d1811c8e920dc68c2308d1a311e3348468c0ce4751a30682704b04b04a4c68c2308d1846118d6881c110d813681271a308d1821b13681262346518468c026d15e815e818281b38108d18468c001dc660a26ce00d1c4]) Kq
end
section
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000
set_option Elab.async false
theorem paid4549:Page 4549 4558:=Sweep (ks:=[
0x310b23a5cd6095cd5cd5cd496634651a34604723a48468c234604723a48371a308c23468c478cd2118ce4751a30682704b04b04a4c68c2308d184611a3004723b596249c68c2346089c59604988d184611a300b2c596062e06a606ce0400f1a308cb2c000ed466a626ce00d1c5,
0x6475cd5cd6094964d7357358cc1ac1a532634611a3023a4e3468c08e474906e34604dc8c234623c66908c6723a8d18341382582531a308d18464362089c4f20596049c68d182791658126234611a300c5c62e072e06ce0400f1a308cb2c000ed4672e26ce00d1c6,
0x323ae6b04a59363326b2694234611a3023a4e3468c08e474906e34604dc8c234623c66908c6723a8d18341382582531a308d18464da204723b646249c68d182831918126234611a300c5c6be072e06ce0400f1a308cc8c000ed4672e26ce00d1c7,
0xc8eb9ac12b9ab9ab06c660d8c474474d165971a3030e4611a311d4668463391d46682704b04a583632eec652523b45171a3460b5464604980bc68c2304dac74607a206ce0400f1a308cc8c000ed467a226ce00d1c8,
0x6476095935cd58363306a2cb71a308d18468c47519a118ce47519a09c12c12b06c68c4749b31a3460b746d604988d18460e8c74607e206ce0400f1a308cdac000ed467e226ce00d1c9,
0xc8ec12b26b9ab9a92dc68c23468c47519a118ce47519a09c12b06b06c68c4749971a3460cac6e604988d18460ea47ae064e06de0400f1a308cdcc000ed4664e26de00d1ca,
0x6475cd6094b8d18468d188ea3342319c8ea3341382560d60d60d25c68d1837b1d4812623461183d71fa819381b781003c68c233a90003b6de04d1cb,
0x323b23a63461188e47519a8c6723a8cd04e095835835834971a3460dec7ba04988d18460f747ee064e06de0400e078d183dd026de04d1cc,
0x647609585e311c8ea33518ce47519a09c12b06b06971a3460ecc7ba04988d18460fdc5b2064e074a0400e078d183dd0274a04d1cd]) Kq
end
section
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000
set_option Elab.async false
theorem paid5183:Page 5183 5185:=Sweep (ks:=[
0x11bbdd8e82ed3e774bb4e75fa6909dcebf4176774bb6f53b93b9dd34e74bafda6900bb0b85d068c0310c1846018860c1b16f000c5068c031683460d468c8dc083101cd5cd609493391d3aebaebaebae924ee5723a44723a4c1dcee57488e4744764723b488e474834b9dd2ed1dcee6708ee774c8e4746766733b3386911c8ec8e8ce474c8e476937385da5d2ecce6768769ce8757b4d19cce8ce674cce47490e8766733b4d30381d0ed76076936f53b95d13b9dd9dcce67611dcb60d60d23926733a3399db692e976e768743b43abdb4d8359348e47448e099ccecce999ccecce90e874da0381c0e074932391c8e999c8e991c8e474d19cced0e874cce4746733a69860c10e874d757a680eda018300c4312391d0633a618941020c18062c333ee23ee1f7020302b5006b600943f,
0x113bdd8e82ed3e774bb4e75fa6909dcebf4176774bb3b9dd1dda73afd34805d85e2ebf4ba5fb4176aba18060da3009721a300c5a03b51a308c23101d76095cd5cd5cd5cd5cd5cd5cd5cd5cd4eedea98353659659652e774bb4773b99c23bb2399d99cceda44723a3391d32391da4dbd5834ee57449dd0e12ecce6766743b67729b06b2691c8e891c13399d19cce9b44723b3391d32391c8e9a41ce176973b99c273afd346733b33a33a43a1d99cced34e743abda03b4399d21db5d5e9a3399da1d0e999cce674d20c0e0743b5da03860c021d0e9aeaf4d003b4d575494860c186618aae99cce98661899b020c18341624ba26702b5006b6009440]) Kq
end
section
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000
set_option Elab.async false
theorem paid5185:Page 5185 5188:=Sweep (ks:=[
0x89dee1769f3ba5da73b484ee75fa0bb4bb7a9dca73afd34805d85e2ebf5fb4176abb182ee94b98d18460d28d1846118803b0ebb0bae6ae6ae6a4b2974ba3b95d1dd91ccecce676d22391d19c8e991c8ed26deadeadea7723a23a649dd0e12ecce6768768ce6746733a68ce474474980ba5cee67097ed76d19cce8cecce90e876674d39d0eaf680ed0e674876d757a68ce6768743a6673399d34830381d0ed7680f1a3008743a6babd3400ed355d3394399d38d1832399dc665444678cca888a888a888a888a880cd8019b028d1834ba24ba2ab030f006ce009441,
0x89dee176974ba73b4f70bb4b9dceed39da017682f175fafda0bb60d8d1804b98d18460d28d1846200ec3aec2ec2e92974ba3b9dd99cced22391d19d91c8ed26deadeadeadea493ba5d99d0ed19ccecce919c8e88e930174b99d0ed2fdaeda3399d99d21d0ecce9a73a1d5ed01da1d0edaeaf4d19cced0e874cce6733a69060703a1daed01e346010e874d757a6801da66733a4399d32399da8c6743b518b8d18355625562ab030f006ce009442,
0x22785d8f521773a617bfa4b9dceed39da017682f175fa0bb60d8c12e634611835190b890b8001da10bb0ba52e974773bb2399da44723a23b23a4c2e973399da73b46733b23a33a1d99d34dcd5bd5bd494ba5d19d0ed19cce8ced19c8e88e9373abd01da1d0edaeaf4d19cced0e874cce6733a69300703a1daed01d0e874d757a6801da66733a4399d32399da8c6743b518b8d18357a257a3050357006ce009443]) Kq
end
section
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000
set_option Elab.async false
theorem paid5034:Page 5034 5049:=Sweep (ks:=[
0xb76bea8e65455454a6699305522013aa,
0xb76bea8e65455454a6699305522013ab,
0xb76bea8e65455454a6699305522013ac,
0xb76bea951551529932601548801cd82655200d3ad,
0x16dd7d52a2a18a64c20c41548801cd82655200d3ae,
0x16dd7d52b9a18a64c2e441548801cd82655200d3af,
0xb8ebeaad2b2b9a18a64c2e4415c8801cd82657200d3b0,
0xb8ebe6bea92b9a18a64c3cc415c8801cd82657200d3b1,
0x2e3afaabfa383061832baa18a64c66441808801c183660200d3b2,
0x2e3afaabfa390601832d9b04c98cc8800dcaa1aa2a399639a86a8a8664330d9b109106020093b3,
0xb8ec06beaafe8e639860c95d56cd32600310dcaa1aa1aa2a4732c7350d0c1910cc366c4ac40316020093b4,
0xc22c7291c38060dc75c943321985d56cd32639a200310beadca470e418320c7350d50d51521990cc366c5bc40316020093b5,
0x308b1cae4a74a271c1820183642e38304dc75c75c948664330d9b360132639a201880c6ae4abfaa9abfaa2acb6470e1c8060c831c1835f50c1910cc3060c100cc366c5bc40316020093b6,
0x6116116395c75c9489c70601826c90b8e0c1371d71d7250cc8601990cc366cd804c98e688062031ab92afaafaafe8e0c1900c192c8e0c1900c190638306bea1832219860c18201984456cd836cc316020093b7,
0x18458458e584584d71d80d80d2596489c4e2709ef5f6c74fa8bb4bea9f3ba5d20c0afd2e9a4c2e170ba4dc75d35c75c948664330c08661754316cdb4639a201880c6ae3ae4adcabeabeabea4b648e0c1832018320c18324100c19060a1a18322831c18320183060831c1835f50c43354d0c1910cd2868621980cc3625626c72440316020093b8]) Kq
end
section
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000
set_option Elab.async false
theorem paid5049:Page 5049 5050:=Sweep (ks:=[
0xc228dc6f8f4cf63b1c2abb4889dba6a7d3e9eed8ef7613e9f49f69f3fa63b0889ecf2749b8eb8eb8eb8eb8e9fcee5749925c753e7f438ee7740ee11657e974e76974ba5fb4d05c2e9a1389c30601820c138e860c88661830083060c302b6018b66da31cd100c4063571d71d72571d71d6dd6dd3b95d7d525f54772b95d24352bb1aa01826bea996596dd6dd6dd3b95cae91ce95c8e47480608ee572ba473a570c1820182673a4723a01811d22572b95d239d2b860c100c115cae5748e743060c800c132791d11d11d264715cae806038ae18304030438306418320c192003064193c8e88e89e90e0c19060c83200306409e4744744749b238306418320c19200306409e4744744f487060c83064183240060c813c8e88e89e931c18320c1900183204f23a23a27a4383064183200306409e4744744f49b6c93b9dcee925c306773ba3bb3b860c023b860d0e0c183200306018043830600306008e472386870601811c8e88ed32391c8e191d24c7060c030608060c1820c7060d8d4310cc30640330c190604723a0cd2a68621980cd060c1434330c433403060c36212229a1a7006260093b9]) Kq
end
section
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000
set_option Elab.async false
theorem paid9252:Page 9252 9875:=Sweep (ks:=[
0x9e5c15c42424,
0xbe5c19c42425,
0xbe5c19c42426,
0x2f972e10a202427,
0x2f972e10a202428,
0x2f972e10a202429,
0x2f80e2ec4242a,
0x2f80e2ec4242b,
0x2380e3d44242c,
0x2380e3d44242d,
0x2380e4fc4242e,
0x2380e4fc4242f,
0x2380e4fc42430,
0x2380e64c42431,
0x81c70e064c0a432,
0x81c70e07d40a433,
0x2071c28c08040a434,
0x2071c33c096c0a435,
0x2071c33c09a40a436,
0x2071c4440adc0a437,
0x2071c4440adc0a438,
0x47456b66b96d2648a,
0x23a2b6f296d2648b,
0x239fb6f396d2648c,
0x11d7a6b4ee0648d,
0x8e7c596d2648e,
0x8e7c596d2648f,
0x8e7c596d26490,
0x8e7c596526491,
0x11d2aa6492,
0x11d2aa6493,
0x11d2aa6494,
0x11d2aa6495,
0x11d2aa6496,
0x11d2aa6497,
0x11d2aa6498,
0x2b972e02499,
0x2b972e0249a,
0x2b972e0249b,
0x8e5c649c,
0x8e5c649d,
0x8e5c649e,
0xae7c649f,
0xae7c64a0,
0xae7c64a1,
0xae7c64a2,
0xae3c64a3,
0xae7c64a4,
0xae7c64a5,
0xae7c64a6,
0xae7c64a7,
0xae7c64a8,
0xbe5c214424a9,
0x8e5c22c424aa,
0x8e5c2ec424ab,
0x8e5c2ec424ac,
0x8e5c3d4424ad,
0x8e5c3ec424ae,
0x2380e3ec424af,
0x2380e4fc424b0,
0x2380e52c424b1,
0x2380e64c424b2,
0x2071c28c064c0a4b3,
0x2071c28c08040a4b4,
0x2071c33c08140a4b5,
0x2071c37409a40a4b6,
0x2071c44409940a4b7,
0x300b2fa650a,
0x300b30a650b,
0x300b30a650c,
0x11d30a650d,
0x11d30a650e,
0x11d30a650f,
0x11d30a6510,
0x18059857fd66511,
0x19bd5c2512,
0x19bd5c2513,
0x19bd5c2514,
0x19bd5c2515,
0x19bd5c2516,
0x19b55c2517,
0x19b55c2518,
0x19b55c2519,
0x19b55c251a,
0x19b55c251b,
0xbe5c251c,
0xbe5c251d,
0xbe5c251e,
0x19b55c251f,
0x19b55c2520,
0x19b55c2521,
0x19b55c2522,
0x19b55c2523,
0x19b55c2524,
0x19b55c2525,
0x8e5c2526,
0x8e5c2527,
0x8e5c2528,
0x8e7c2529,
0x8e7c252a,
0x8e7c252b,
0x8e7c252c,
0x8e7c252d,
0x8e7c252e,
0x8e7c252f,
0x8e7c2530,
0x8e7c2531,
0x8e7c2532,
0x8e7c2533,
0x8e7c2534,
0x23873e02535,
0x23873e02536,
0x1bd34a658a,
0x300b35a658b,
0x300b35a658c,
0x300b35a658d,
0x300b35a658e,
0x300b30a658f,
0x300b30a6590,
0x300b30a6591,
0x19bd5c2592,
0x19bd5c2593,
0x19bd5c2594,
0x19bd5c2595,
0x19b55c2596,
0x19b55c2597,
0x19b55c2598,
0x19b55c2599,
0x19b55c259a,
0x19b55c259b,
0xbe5c259c,
0xbe5c259d,
0x8e5c259e,
0x19b55c259f,
0x19b55c25a0,
0x19b55c25a1,
0x2ba5a2,
0x2ba5a3,
0x2ba5a4,
0x2ba5a5,
0x2ba5a6,
0x2fa5a7,
0x2fa5a8,
0x2fa5a9,
0x2fa5aa,
0x2fa5ab,
0x8e3c25ac,
0x8e7c25ad,
0x8e7c25ae,
0x8e7c25af,
0x8e7c25b0,
0x8e7c25b1,
0x8e7c25b2,
0x8e7c25b3,
0x8e7c25b4,
0x8e1c25b5,
0x1bd34a660a,
0x1bd35a660b,
0x307b35a660c,
0x307b35a660d,
0x307b35a660e,
0x307b35a660f,
0x307b35a6610,
0x307b35a6611,
0x19bd5c2612,
0x19bd5c2613,
0x19bd5c2614,
0x19b55c2615,
0x19b55c2616,
0x19b55c2617,
0x19b55c2618,
0x19b55c2619,
0x2ba61a,
0x2ba61b,
0x2ba61c,
0x2ba61d,
0x2ba61e,
0x2ba61f,
0x2ba620,
0x2ba621,
0x2ba622,
0x2ba623,
0x2ba624,
0x2fa625,
0x2fa626,
0x2fa627,
0x2fa628,
0x2fa629,
0x2fa62a,
0x2fa62b,
0x2fa62c,
0x2fa62d,
0x2fa62e,
0x2fa62f,
0x2fa630,
0x2fa631,
0x8e1c2632,
0x8e1c2633,
0x8e1c2634,
0x1bd35a668a,
0x1bd35a668b,
0x307b35a668c,
0x307b35a668d,
0x307b35a668e,
0x307b35a668f,
0x307b35a6690,
0x307b35a6691,
0x6656692]) Kq
end
end Aster71.Contact.Entry.Auto
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Contact.Entry
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers Aster71.Tests
open JointSeed.Ordinary Auto
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {F H G:Form k}{c d:ℕ}{f:Family}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
theorem Auto.all_paid:Auto.Page 1930 11914:=
 (Page.join (Page.join (Page.join (Page.join (Page.join (Page.join (Page.join paid1930
 (Page.join paid2481
 paid2744))
 (Page.join paid2955
 (Page.join paid3089
 paid3217)))
 (Page.join (Page.join paid3339
 (Page.join paid3409
 paid3514))
 (Page.join paid3602
 (Page.join paid3659
 paid3757))))
 (Page.join (Page.join (Page.join paid3792
 (Page.join paid3886
 paid3915))
 (Page.join paid3998
 (Page.join paid4034
 paid4061)))
 (Page.join (Page.join paid4151
 (Page.join paid4164
 paid4186))
 (Page.join paid4234
 (Page.join paid4279
 paid4289)))))
 (Page.join (Page.join (Page.join (Page.join paid4299
 (Page.join paid4373
 paid4411))
 (Page.join paid4417
 (Page.join paid4424
 paid4446)))
 (Page.join (Page.join paid4534
 (Page.join paid4542
 paid4545))
 (Page.join paid4549
 (Page.join paid4558
 paid4632))))
 (Page.join (Page.join (Page.join paid4665
 (Page.join paid4669
 paid4672))
 (Page.join paid4674
 (Page.join paid4677
 paid4683)))
 (Page.join (Page.join paid4700
 (Page.join paid4789
 paid4794))
 (Page.join (Page.join paid4795
 paid4796)
 (Page.join paid4797
 paid4798))))))
 (Page.join (Page.join (Page.join (Page.join (Page.join paid4799
 (Page.join paid4801
 paid4804))
 (Page.join paid4809
 (Page.join paid4820
 paid4907)))
 (Page.join (Page.join paid4921
 (Page.join paid4922
 paid4923))
 (Page.join paid4924
 (Page.join paid4925
 paid4926))))
 (Page.join (Page.join (Page.join paid4927
 (Page.join paid4929
 paid4932))
 (Page.join paid4937
 (Page.join paid4948
 paid5034)))
 (Page.join (Page.join paid5049
 (Page.join paid5050
 paid5051))
 (Page.join (Page.join paid5052
 paid5053)
 (Page.join paid5054
 paid5056)))))
 (Page.join (Page.join (Page.join (Page.join paid5059
 (Page.join paid5064
 paid5074))
 (Page.join paid5157
 (Page.join paid5176
 paid5178)))
 (Page.join (Page.join paid5179
 (Page.join paid5180
 paid5181))
 (Page.join paid5183
 (Page.join paid5185
 paid5188))))
 (Page.join (Page.join (Page.join paid5194
 (Page.join paid5206
 paid5296))
 (Page.join paid5305
 (Page.join paid5306
 paid5307)))
 (Page.join (Page.join paid5308
 (Page.join paid5309
 paid5311))
 (Page.join (Page.join paid5313
 paid5317)
 (Page.join paid5324
 paid5396)))))))
 (Page.join (Page.join (Page.join (Page.join (Page.join (Page.join paid5429
 (Page.join paid5433
 paid5434))
 (Page.join paid5435
 (Page.join paid5436
 paid5438)))
 (Page.join (Page.join paid5440
 (Page.join paid5443
 paid5448))
 (Page.join paid5458
 (Page.join paid5514
 paid5553))))
 (Page.join (Page.join (Page.join paid5561
 (Page.join paid5563
 paid5565))
 (Page.join paid5567
 (Page.join paid5570
 paid5575)))
 (Page.join (Page.join paid5584
 (Page.join paid5672
 paid5688))
 (Page.join paid5690
 (Page.join paid5692
 paid5694)))))
 (Page.join (Page.join (Page.join (Page.join paid5697
 (Page.join paid5702
 paid5711))
 (Page.join paid5800
 (Page.join paid5816
 paid5819)))
 (Page.join (Page.join paid5821
 (Page.join paid5824
 paid5829))
 (Page.join paid5838
 (Page.join paid5928
 paid5944))))
 (Page.join (Page.join (Page.join paid5947
 (Page.join paid5950
 paid5954))
 (Page.join paid5960
 (Page.join paid6036
 paid6068)))
 (Page.join (Page.join paid6074
 (Page.join paid6077
 paid6081))
 (Page.join (Page.join paid6087
 paid6163)
 (Page.join paid6195
 paid6202))))))
 (Page.join (Page.join (Page.join (Page.join (Page.join paid6205
 (Page.join paid6210
 paid6218))
 (Page.join paid6304
 (Page.join paid6327
 paid6331)))
 (Page.join (Page.join paid6336
 (Page.join paid6343
 paid6426))
 (Page.join paid6454
 (Page.join paid6459
 paid6464))))
 (Page.join (Page.join (Page.join paid6472
 (Page.join paid6564
 paid6584))
 (Page.join paid6590
 (Page.join paid6599
 paid6695)))
 (Page.join (Page.join paid6713
 (Page.join paid6720
 paid6799))
 (Page.join (Page.join paid6836
 paid6845)
 (Page.join paid6922
 paid6962)))))
 (Page.join (Page.join (Page.join (Page.join paid6974
 (Page.join paid7057
 paid7095))
 (Page.join paid7107
 (Page.join paid7210
 paid7229)))
 (Page.join (Page.join paid7320
 (Page.join paid7354
 paid7444))
 (Page.join paid7483
 (Page.join paid7562
 paid7608))))
 (Page.join (Page.join (Page.join paid7708
 (Page.join paid7745
 paid7865))
 (Page.join paid7986
 (Page.join paid8109
 paid8236)))
 (Page.join (Page.join paid8370
 (Page.join paid8505
 paid8728))
 (Page.join (Page.join paid8889
 paid9252)
 (Page.join paid9875
 paid11293))))))))


end Aster71.Contact.Entry
end
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 50000

noncomputable section
namespace Aster71.Contact.Entry
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers Aster71.Tests Aster71.Swell
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {F H G J D:Form k}{b u n m c p q r t A U l d:ℕ}{f:Family}{T:Finset K}
 {D₀:Polynomial k}{S₀:Aster71.Banner.Axis k}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
open JointSeed.Ordinary
theorem Leading.find_small(a:Leading ρ f E F H 2069)
  (g:MidConcrete k f jets)(fit:Fits f 132125)(s:RawSeed ρ f F)
  (hc:f.labels.card=264940000000000000)
  (P:ℕ→ℕ→ Prop)(paid:Auto.Page 1930 11914):
  ∃J W:Form k,Leading ρ f E J W 2069∧W.totalDegree≤150∧Raw.index W≤65∧(W∣F∨P W.totalDegree (Raw.index W)) ∧
   ∀G L:Form k,Leading ρ f E G L 2069→ L.totalDegree≤150→Raw.index L≤65→ P L.totalDegree (Raw.index L) →
    (hits f jets L).card≤(hits f jets W).card:=by
 have hs:∃W:Form k,Leading ρ f E F W 2069∧W.totalDegree≤150∧Raw.index W≤65:=by
  by_contra bad
  have hall:∀G:Form k,Leading ρ f E F G 2069→151≤G.totalDegree∨66≤Raw.index G:=by
   intro G hG
   by_contra! h
   exact bad ⟨G,hG,by omega,by omega⟩
  by_cases big:∃G:Form k,Leading ρ f E F G 2069∧151≤G.totalDegree
  · obtain⟨G,hG,hb⟩:=big
    exact hG.gather_of_paid g fit s hc (hall G hG) hall (.inl hb) paid
  · exact a.gather_of_paid g fit s hc (hall H a) hall (.inr fun G hG=>
     Nat.le_of_not_gt fun hb=>big ⟨G,hG,hb⟩) paid
 obtain⟨W,hW,hw,hu⟩:=hs
 let V:=f.labels.powerset.filter fun t=>
  ∃J L:Form k,Leading ρ f E J L 2069∧L.totalDegree≤150∧Raw.index L≤65∧(L∣F∨P L.totalDegree (Raw.index L)) ∧
   hits f jets L=t
 have keep:∀J L:Form k,Leading ρ f E J L 2069→ L.totalDegree≤150 →
   Raw.index L≤65→(L∣F∨P L.totalDegree (Raw.index L))→hits f jets L∈V:=by
  intro J L a₁ h₁ h₂ hp
  exact mem_filter.mpr ⟨mem_powerset.mpr (fun _ hz=>(mem_filter.mp hz).1),J,L,a₁,h₁,h₂,hp,rfl⟩
 obtain⟨t,ht,hmax⟩:=Finset.exists_max_image V Finset.card ⟨_,keep F W hW hw hu (.inl hW.divides)⟩
 obtain⟨J,L,hL,hb,hv,hp,rfl⟩:=(mem_filter.mp ht).2
 exact⟨J,L,hL,hb,hv,hp,fun G K₀ ag hg ug eg=>hmax _ (keep G K₀ ag hg ug (.inr eg))⟩

end Aster71.Contact.Entry
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open ProximityPrize.Benchmark Aster71 Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Aster71.Census Aster71.Raw Aster71.Tests Aster71.Contact Aster71.Layers
open Aster71.Contact.Entry Banner Aster71.Bevel MvPolynomial
open scoped Classical
local notation "baseK" => AlgebraicClosure K
local notation "extK" => FractionRing (Polynomial baseK)
local notation "embedK" => algebraMap K baseK
variable {f : Family} {D : Polynomial baseK} {S : Axis baseK}
theorem MidLayer.resolved (h : MidLayer f D S) (paths : Entry.Trail.Complete)
    (limit : MidLayer.PrincipalLimit f D S) : False := by
  let _ : CharP baseK 2130706433 := charP_of_injective_ringHom (algebraMap K baseK).injective 2130706433
  let _ : CharP extK 2130706433 :=
    charP_of_injective_ringHom (lifted extK (F:=baseK)).injective 2130706433
  let _ : Infinite extK := Infinite.of_injective (algebraMap (Polynomial baseK) extK)
    (IsFractionRing.injective ..)
  obtain ⟨F,H,seed,lead⟩ := h.opening
  obtain ⟨J,W,a,hb,hu,branch,largest⟩ :=
    lead.find_small h.table.some h.fits seed h.count Entry.Eligible Entry.Auto.all_paid
  exact a.small_resolved_of h.table.some h.fits h.track h.lower h.upper (h.stock limit)
    h.count seed hb hu branch largest paths

end Aster71.Swell
end
end
