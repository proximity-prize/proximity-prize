import ProximityPrize.SubmissionLower.EntryJointSurvey
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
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
