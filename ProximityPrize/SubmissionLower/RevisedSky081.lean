import ProximityPrize.SubmissionLower.RevisedSky072
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2700000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 100000
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
/- QuartzMissReach -/
noncomputable section
namespace a6I
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open Finset MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical
namespace a6H
section
open Module
namespace a6F
open Congruence ajz.r7o Germ avX
section
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{f:a5j}{P Q:Panel}{q:I→ℕ}{z:K}
 {b v m u k l S h E μ ν:ℕ}
theorem aL8(hh:Input r g t B V F a w)(ho:Output B V F g f w t)
  (hΓ:Γ⊆t)(hg:a6B (frame r B V F w) (raw f) Γ)
  (hi:Irreducible P)(hu:a7P P=4)(hv:degreeOf 1 P=1)
  (hprofile:Exact (frame r B V F w) P q)(hz:a6K (raw f) Γ P)
  (he:degreeOf 3 P+4≤E)(hb:Bounds (aXv q b v m u l) P k S h)
  (hd:h≤depth q m u l k a μ ν)
  (hl:∀z∈Γ,lost₄ (frame r B V F w) (raw f z) (label z) q≤μ)
  (hm:∀z∈Γ,aJx P (frame r B V F w) q (raw f z) (label z)≤ν)
  (hc:fits P (aXv q b v m u l) q S h a k (fee q b v S l E)):
  let n:=b+3*v
  let c:=S+v*E+n
  10000*Γ.card≤10000*n+10000*c+89000*(n-1)*c:=by
 obtain⟨Q,hQ,hnd,hq,hr,ht⟩:=nun (r7F hh ho) hi hu hv he hprofile hb hc
 have hne:Q≠0:=fun hz=>hnd (hz ▸ dvd_zero _)
 obtain⟨h₀,h₁,hz',hx⟩:=aFA hQ hne
 have he':=(ntr P h₁).trans
  (Nat.add_le_add hz'.le (Nat.mul_le_mul_left _ (show degreeOf 3 P≤E by omega)))
 have hn:2≤b+3*v:=by have:4≤b:=hb.regular.1;omega
 refine hg.values (Subset.refl _) (ntq hi hv h₁ hnd) (ntp hv.le _ _)
  (cancel_degree₄ hu.le h₀ h₁) he' hn hb.size ?_
 intro z hz₀
 exact nts h₁ (hz z hz₀)
  (fixed hh ho hg.injective (hΓ hz₀) hi hu hv hprofile (hz z hz₀) h₀ hq hr ht
   (hl z hz₀) (hm z hz₀) (hx.trans_le hd))
end
section
open ajz
/- QuartzMissLayer -/
section
theorem pf6(b w h:ℕ):
  kcB b w*h≤aAM b w h+d₀*weights b w:=by
 rw[aAM,kcB,weights,mul_sum,sum_mul,←sum_add_distrib]
 refine sum_le_sum fun i _=> ?_
 rw[←Nat.mul_assoc d₀,Nat.mul_comm (d₀*i),←Nat.left_distrib]
 exact Nat.mul_le_mul_left _ (by omega)
theorem r8c{i h H:ℕ}(w:ℕ)(hh:d₀*i+H≤h):
  (min i w+1)*(h-H-d₀*i)+d₀*(i*(min i w+1))+(min i w+1)*H =
   (min i w+1)*h:=by
 rw[←Nat.mul_assoc d₀,Nat.mul_comm (d₀*i),←Nat.left_distrib,←Nat.left_distrib]
 congr 1
 omega
theorem r8d(b w h H:ℕ):
  (min b w+1)*(h-H-d₀*b)+d₀*(b*(min b w+1))+(min b w+1)*H ≤
   (min b w+1)*h+(w+1)*(d₀*b+H-h):=by
 rw[←Nat.mul_assoc d₀,Nat.mul_comm (d₀*b),←Nat.left_distrib,←Nat.left_distrib]
 have he:h-H-d₀*b+d₀*b+H=h+(d₀*b+H-h):=by omega
 rw[he,mul_add]
 exact Nat.add_le_add_left
  (Nat.mul_le_mul_right _ (Nat.add_le_add_right (min_le_right b w) _)) _
theorem r8j{b w h H:ℕ}(hh:d₀*b+H≤h+d₀):
  aAM b w (h-H)+d₀*weights b w+kcB b w*H ≤
   kcB b w*h+(w+1)*(d₀*b+H-h):=by
 rw[aAM,kcB,weights,mul_sum,sum_mul,sum_mul,
  ←sum_add_distrib,←sum_add_distrib,sum_range_succ,sum_range_succ]
 conv_rhs=>rw[add_assoc]
 refine Nat.add_le_add (le_of_eq (sum_congr rfl fun i hi=>r8c w ?_))
  (r8d ..)
 have hi':=Nat.mul_le_mul_left d₀ (mem_range.mp hi)
 rw[Nat.mul_succ] at hi'
 omega
/-- A second terminal column can be short when the requested height is small.
Its exact deficit is the excess of the first deficit over one degree step. -/
theorem r8i{b w h H:ℕ}(hh:d₀*b+H≤h+d₀+d₀):
  aAM b w (h-H)+d₀*weights b w+kcB b w*H ≤
   kcB b w*h+(w+1)*((d₀*b+H-h)+(d₀*b+H-h-d₀)):=by
 cases b with
 | zero=>
  have ht:=r8d 0 w h H
  have ha:=Nat.zero_le ((w+1)*(d₀*0+H-h-d₀))
  simp only[aAM,kcB,weights,sum_range_succ,sum_range_zero,zero_add]
  linarith only[ht,ha]
 | succ b=>
  have hc:d₀*b+H≤h+d₀:=by
   rw[Nat.mul_succ] at hh
   omega
  have hl:=r8j (w:=w) hc
  have ht:=r8d (b+1) w h H
  have hs:d₀*(b+1)+H-h-d₀=d₀*b+H-h:=by
   rw[Nat.mul_succ]
   omega
  rw[hs]
  simp only[aAM,kcB,weights,sum_range_succ] at hl ⊢
  linarith only[hl,ht]
theorem r8k{b w h x H:ℕ}(hb:4≤b)(hw:1≤w)
  (hh:d₀*b+x≤h+d₀+d₀)(hx:4*d₀+x≤H):
  aAM (b-4) (w-1) (h-H)+d₀*weights (b-4) (w-1) +
   kcB (b-4) (w-1)*(4*d₀+x) ≤
    kcB (b-4) (w-1)*h+w*((d₀*b+x-h)+(d₀*b+x-h-d₀)):=by
 have he:d₀*(b-4)+(4*d₀+x)=d₀*b+x:=by
  rw[←add_assoc,Nat.mul_comm 4,←Nat.mul_add,Nat.sub_add_cancel hb]
 have hl:=r8i (w:=w-1) (show d₀*(b-4)+(4*d₀+x)≤h+d₀+d₀ by rwa[he])
 rw[Nat.sub_add_cancel hw,he] at hl
 exact(Nat.add_le_add_right (Nat.add_le_add_right
  (a7V (Nat.sub_le_sub_left hx _)) _) _).trans hl
end
/- QuartzMissStage -/
section
structure aCN extends Plate where
 l:ℕ
 k:ℕ
 ν:ℕ
 f₄:ℕ
 p₄:ℕ
 am5:ℕ
 upper:ℕ
 lower:ℕ
 auT:ℕ
namespace aCN
variable(d:aCN)
def scheme(q:I→ℕ):=a6F.aXv q d.B d.w d.m d.u d.l
def altitude(q:I→ℕ)(a:ℕ):=a6F.depth q d.m d.u d.l d.k a d.μ d.ν
/-- The moving case bounds the number of fourth contacts by the
height excess, at most 131073 plus the number of fifth contacts. -/
def sdg:=min agI (131073+d.hi)
def omitted:=(d.sdg+d.ν)/(d.ν+1)
def scV(j n:ℕ):=d.total j+n*d.f₄
def sdF(j n:ℕ):=d.small j+n*d.p₄
structure cfr:Prop where
 base:d.toPlate.cfr
 short:d.l≤4
 low:4≤d.k
 high:d.k≤128
 width:d.w≤64
 am5:d.am5≤100000
 upper:d.upper≤1000000
 depth:d.m*target+(d.u+d.l)*agI+d.k*21100≤80000000
 rate:(10000+89000*(d.jet-1))*(d.s+d.w)+10000*(d.dropped+d.omitted)≤10000*391970
structure Match:Prop where
 base:d.toPlate.Match
 full:area d.B d.w (d.m+d.l)=d.f+d.f₄
 small:area (d.B-4) (d.w-1) (d.m+d.l-4)+d.v+d.y=d.F+d.p₄
 rank:area d.B d.w d.l=d.am5
 upper:(d.w+1)*tri d.k=d.upper
 lower:d.w*tri (d.k-4)=d.lower
 auT:Fibre.aln d.B d.w d.l=d.auT
def ajS(r a m b j n x h:ℕ):Prop:=
 d.s*(d.scV j n+d₀*d.H+a*d.upper)+(d.s+d.B)*(n*d.am5) +
  r*(d.c*h+d.w*((d₀*d.B+x-h)+(d₀*d.B+x-h-d₀))+m*d.v+b*d.y)+1000000 ≤
 d.s*(d.C*h)+r*(d.sdF j n+d₀*d.t+d.c*(4*d₀+x)+a*d.lower)+n*d.auT
def rYO(a m b j n x h:ℕ):Prop:=
 d₀*d.B+x≤h+d₀+d₀∧d.ajS d.s a m b j n x h∧d.ajS (d.s-1) a m b j n x h
theorem sdh(hm:d.Match)(i:ℕ):
  area d.B d.w (asW i d.m d.u d.l) =
   d.f+(if 5≤ i then d.e else 0)+if i=4 then d.f₄ else 0:=by
 by_cases hi:i=4
 · simpa[hi,asW,alt] using hm.full
 · simpa[hi,asW,alt] using d.toPlate.r8e hm.base i
theorem r8L(hm:d.Match){i:ℕ}(hi:i≤5):
  d.F+(if 5≤ i then d.p else 0)+(if i=4 then d.p₄ else 0) ≤
  area (d.B-4) (d.w-1) (asW i d.m d.u d.l-i) +
   (if 3≤ i then d.v else 0)+(if 4≤ i then d.y else 0):=by
 by_cases he:i=4
 · simpa[he,asW,alt] using hm.small.ge
 · simpa[he,asW,alt] using d.toPlate.r8L hm.base hi
theorem r8l(hs:d.cfr)(hm:d.Match){i:ℕ}(hi:i≤5):
  area d.B d.w (asW i d.m d.u d.l) +
  area (d.B-4) (d.w-1) (asW i d.m d.u d.l-i)≤10000000:=by
 by_cases he:i=4
 · have hu:=hs.base.2.2.2.2.1
   have hl:=hs.short
   have hh:asW i d.m d.u d.l=d.m+d.l:=by simp[asW,he,alt]
   rw[hh]
   refine(Nat.add_le_add (a5l.nrV (Nat.add_le_add_left (show d.l≤d.u by omega) d.m))
    (a5l.nrV (show d.m+d.l-i≤d.m+d.u-5 by omega))).trans ?_
   exact d.toPlate.r8l hs.base hm.base (i:=5) le_rfl
 · simpa[he,asW,alt] using d.toPlate.r8l hs.base hm.base hi
end aCN
end
namespace aCN
variable(d:aCN)
/- QuartzMissFee -/
section
theorem full(hm:d.Match)(q:I→ℕ):
  (d.scheme q).a7H=d.scV (cnt q 5) (quartic q):=by
 simp only[Scheme.a7H,scheme,a6F.aXv,d.sdh hm,sum_add_distrib,
  ←sum_filter,sum_const,smul_eq_mul,card_univ,IRSProfile.card_index]
 rfl
theorem r8N{ι:Type} [Fintype ι](hi:Fintype.card ι=262144)
  (hs:d.cfr)(hm:d.Match){q:ι→ℕ}(hq:∀i,q i≤5):
  (∑i,area d.B d.w (asW (q i) d.m d.u d.l)) +
  (∑i,area (d.B-4) (d.w-1) (asW (q i) d.m d.u d.l-q i)) ≤
   262144*10000000:=by
 rw[←hi]
 exact Plate.r8M _ _ (fun i=>d.r8l hs hm (hq i))
theorem kBH(hs:d.cfr)(hm:d.Match){q:I→ℕ}(hq:∀i,q i≤5):
  (d.scheme q).a7H+(d.scheme q).a8R q≤262144*10000000:=by
 simp only[Scheme.a7H,Scheme.a8R,scheme,a6F.aXv]
 exact d.r8N (by rw[IRSProfile.card_index]) hs hm hq
theorem sdG{ι:Type} [Fintype ι](hi:Fintype.card ι=agI)(hm:d.Match)
  {q:ι→ℕ}(hq:∀i,q i≤5):
  agI*d.F+(univ.filter fun i=>5≤q i).card*d.p +
   (univ.filter fun i=>q i=4).card*d.p₄ ≤
   (∑i,area (d.B-4) (d.w-1) (asW (q i) d.m d.u d.l-q i)) +
   (univ.filter fun i=>3≤q i).card*d.v +
   (univ.filter fun i=>4≤q i).card*d.y:=by
 have hh:=sum_le_sum (s:=univ) fun i _=>d.r8L hm (hq i)
 simp only[sum_add_distrib,←sum_filter,sum_const,smul_eq_mul,card_univ] at hh
 rw[hi] at hh
 exact hh
theorem small(hm:d.Match){q:I→ℕ}(hq:∀i,q i≤5):
  d.sdF (cnt q 5) (quartic q)≤(d.scheme q).a8R q+cnt q 3*d.v+cnt q 4*d.y:=by
 simp only[sdF,Plate.small,cnt,quartic,Scheme.a8R,scheme,a6F.aXv]
 exact d.sdG (by rw[IRSProfile.card_index]) hm hq
theorem interior(hs:d.cfr)(hm:d.Match)
  {q:I→ℕ}(hq:∀i,q i≤5){a H x h r:ℕ}
  (hd:d₀*d.B+x≤h+d₀+d₀)(hh:4*d₀+x≤H)
  (hb:d.ajS r a (cnt q 3) (cnt q 4) (cnt q 5) (quartic q) x h):
  d.s*((d.scheme q).a7H+a*d.upper)+(d.s+d.B)*(quartic q*d.am5) +
   r*aAM (d.B-4) (d.w-1) (h-H)+1000000 ≤
  d.s*aAM d.B d.w h+r*((d.scheme q).a8R q+a*d.lower)+quartic q*d.auT:=by
 have hc:=r8k hs.base.1 hs.base.2.2.1 hd hh
 rw[hm.base.2.2.1,hm.base.2.2.2.1] at hc
 have hl:=pf6 d.B d.w h
 rw[hm.base.1,hm.base.2.1] at hl
 have hm':=d.small hm hq
 rw[d.full hm]
 unfold ajS at hb
 linarith only[hb,Nat.mul_le_mul_left r hc,Nat.mul_le_mul_left r hm',
  Nat.mul_le_mul_left d.s hl]
end
/- QuartzMissCheck -/
section
theorem sde{q:I→ℕ}(hs:d.cfr)(hm:d.Match)
  (hq:∀i,q i≤5){a E:ℕ}(ha:a≤21100)(hE:2130706434≤E):
  d.B*((d.scheme q).a7H+(d.scheme q).a8R q+a*d.upper+quartic q*d.am5)
   + (d.w+1)*d.k*(d.k*100000000)<1000000*E:=by
 have hn:quartic q≤262144:=by
  have hh:=r7u q
  have hl:=nr5 q 4
  unfold agI at *
  omega
 have hx:=Nat.mul_le_mul hs.base.2.1 (Nat.add_le_add
  (Nat.add_le_add (d.kBH hs hm hq) (Nat.mul_le_mul ha hs.upper))
  (Nat.mul_le_mul hn hs.am5))
 have hy:=Nat.mul_le_mul (Nat.mul_le_mul (Nat.add_le_add_right hs.width 1) hs.high)
  (Nat.mul_le_mul_right 100000000 hs.high)
 exact(Nat.add_le_add hx hy).trans_lt (by omega)
theorem combine{s E e L M F G b α β c τ γ:ℕ}(hs:1≤ s)
  (he:e≤E)(ht:b*(F+G+α+c)+τ<1000000*E)
  (hc:γ≤b*c)
  (h₀:s*(F+α)+(s+b)*c+s*M+1000000≤ s*L+s*(G+β)+γ)
  (h₁:s*(F+α)+(s+b)*c+(s-1)*M+1000000≤ s*L+(s-1)*(G+β)+γ):
  (s*E-e)*M+(s*E+b)*F+((s*E+b)*α+τ)+((s*E+b+b*E)*c-E*γ) <
    s*E*L+(s*E-e-b)*G+(s*E-e)*β:=by
 have h₂:e≤ s*E:=he.trans (Nat.le_mul_of_pos_left E hs)
 have h₃:(s*E-e)*G≤(s*E-e-b)*G+b*G:=by
  rw[Nat.sub_mul (s*E-e) b G]
  omega
 have h₅:=Nat.mul_le_mul_left (E-e) h₀
 have h₆:=Nat.mul_le_mul_left e h₁
 have hγ:E*γ≤(s*E+b+b*E)*c:=by
  refine(Nat.mul_le_mul_left E hc).trans ?_
  rw[←mul_assoc,mul_comm E b]
  exact Nat.mul_le_mul_right c (Nat.le_add_left ..)
 zify [hs,h₂,he,hγ] at h₅ h₆ h₃ ht ⊢
 linarith only[h₃,ht,h₅,h₆]
theorem ae4(hm:d.Match)(S a:ℕ):
  Congruence.fee d.k d.w S a=S*(a*d.upper)+(d.w+1)*d.k*(d.k*100000000):=by
 rw[Congruence.fee,←hm.upper]
 ring
theorem kbn(hm:d.Match)(S a:ℕ):
  Congruence.fui d.k d.w S a=S*(a*d.lower):=by
 rw[Congruence.fui,←hm.lower]
 ring
theorem budget(hs:d.cfr)(hm:d.Match){q:I→ℕ}
  (hq:∀i,q i≤5){a E h:ℕ}{P:Panel}
  (ha:a≤21100)(hE:2130706434≤E)(he:degreeOf 3 P≤E)
  (hH:4*d₀≤ht P)
  (hc:d.rYO a (cnt q 3) (cnt q 4) (cnt q 5) (quartic q) (ht P-4*d₀) h):
  fits P (d.scheme q) q (d.s*E) h a d.k (a6F.fee q d.B d.w (d.s*E) d.l E):=by
 have hh:4*d₀+(ht P-4*d₀)≤ht P:=by omega
 change (d.s*E-degreeOf 3 P)*aAM (d.B-4) (d.w-1) (h-ht P) +
  (d.s*E+d.B)*(d.scheme q).a7H+Congruence.fee d.k d.w (d.s*E+d.B) a +
  a6F.fee q d.B d.w (d.s*E) d.l E <
  d.s*E*aAM d.B d.w h+(d.s*E-degreeOf 3 P-d.B)*(d.scheme q).a8R q +
  Congruence.fui d.k d.w (d.s*E-degreeOf 3 P) a
 rw[d.ae4 hm,d.kbn hm,a6F.fee,Fibre.charge,hm.rank,hm.auT]
 have hg:=Fibre.card d.B d.w 0 1 d.l
 rw[hm.rank,hm.auT,one_mul,zero_add,mul_one] at hg
 have ad3:quartic q*d.auT≤d.B*(quartic q*d.am5):=by
  rw[mul_left_comm d.B]
  exact Nat.mul_le_mul_left _ (by omega)
 exact combine hs.base.2.2.2.1 he (d.sde hs hm hq ha hE) ad3
  (d.interior hs hm hq hc.1 hh hc.2.1) (d.interior hs hm hq hc.1 hh hc.2.2)
end
/- QuartzMissPrice -/
section
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{f:a5j}{P Q:Panel}{q:I→ℕ}{z:K}
 {b v m u k l S h E μ ν:ℕ}
theorem gap:d.sdg≤(d.ν+1)*d.omitted:=by
 have hh:=Nat.div_add_mod (d.sdg+d.ν) (d.ν+1)
 have ht:(d.sdg+d.ν)%(d.ν+1)<d.ν+1:=Nat.mod_lt _ (Nat.succ_pos d.ν)
 unfold omitted
 omega
theorem discard{A:I→Frame}{g:K→ Polynomial L}(hh:Exact A P q)
  (hi:Irreducible P)(hu:a7P P≤4)(hv:degreeOf 1 P=1)
  (he:degreeOf 3 P+4≤E)(hf:a6K g Γ P)(hn:cnt q 4≤d.sdg):
  (bad d.ν P A q g Γ).card≤d.omitted*E:=by
 apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos d.ν)
 rw[←Nat.mul_assoc]
 exact(nk7 hi hu hv he hh hf d.ν).trans
  (Nat.mul_le_mul_right _ (hn.trans d.gap))
theorem ank{A:I→Frame}{g:K→ Polynomial L}(hh:Exact A P q)
  (hi:Irreducible P)(hu:a7P P≤4)(hv:degreeOf 1 P=1)
  (he:degreeOf 3 P+4≤E)(hf:a6K g Γ P)(hk:cnt q 5≤d.hi)(hn:cnt q 4≤d.sdg):
  ∃Δ⊆Γ,Γ.card-Δ.card≤(d.dropped+d.omitted)*E ∧
   (∀z∈Δ,lost₄ A (g z) (label z) q≤d.μ) ∧
   (∀z∈Δ,aJx P A q (g z) (label z)≤d.ν):=by
 let Λ:=Γ.filter fun z=> ¬d.μ<lost₄ A (g z) (label z) q
 let Δ:=Λ.filter fun z=> ¬d.ν<aJx P A q (g z) (label z)
 have hΛ:Λ⊆Γ:=filter_subset ..
 have hΔ:Δ⊆Λ:=filter_subset ..
 have h₁:(bad₄ d.μ A q g Γ).card+Λ.card=Γ.card:=
  card_filter_add_card_filter_not _
 have h₂:(bad d.ν P A q g Λ).card+Δ.card=Λ.card:=
  card_filter_add_card_filter_not _
 refine⟨Δ,hΔ.trans hΛ,?_,fun _ hz=>le_of_not_gt (mem_filter.mp (hΔ hz)).2,
  fun _ hz=>le_of_not_gt (mem_filter.mp hz).2⟩
 have ht:=d.toPlate.discard hh hi hu hv he hf hk
 have hs:=d.discard hh hi hu hv he (Γ:=Λ) (g:=g) (fun z hz=>hf z (hΛ hz)) hn
 rw[add_mul]
 omega
theorem aay(hs:d.cfr)(ha:a≤21100)(hE:2130706434≤E)
  (hx:ht P≤900000)(q:I→ℕ):
  Bounds (d.scheme q) P d.k (d.s*E) (d.altitude q a):=by
 have hg:d.k≤d.s*E:=hs.high.trans ((show 128≤E by omega).trans
  (Nat.le_mul_of_pos_left _ hs.base.2.2.2.1))
 refine⟨⟨hs.base.1,hs.base.2.2.1⟩,hs.base.2.2.2.2.2.1,hs.low,hs.high.trans
  Dp,hg.trans (Nat.le_add_right ..),hx,?_⟩
 have hn:quartic q≤agI:=by have:=r7u q;have:=nr5 q 4;omega
 have he:=hs.depth
 rw[add_mul,←add_assoc] at he
 exact(Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left
  (Nat.mul_le_mul_left d.u ((Nat.sub_le ..).trans (nr5 q 5))) _)
  (Nat.mul_le_mul_left d.l ((Nat.sub_le ..).trans hn))) (Nat.mul_le_mul_left d.k ha)).trans he
theorem agx(hs:d.cfr)(hm:d.Match)
  (hh:Input r g t B V F a w)(ho:Output B V F g f w t)
  (hΓ:Γ⊆t)(hg:a6B (frame r B V F w) (raw f) Γ)
  (hi:Irreducible P)(hu:a7P P=4)(hv:degreeOf 1 P=1)
  (hprofile:Exact (frame r B V F w) P q)(hz:a6K (raw f) Γ P)
  (he:degreeOf 3 P+4≤E)(hE:2130706434≤E)
  (hq:∀i,q i≤5)(hk:cnt q 5≤d.hi)(hx:ht P≤900000)
  (hfour:cnt q 4≤d.sdg)
  (hc:d.rYO a (cnt q 3) (cnt q 4) (cnt q 5) (quartic q)
   (ht P-4*d₀) (d.altitude q a)):Γ.card≤391972*E:=by
 obtain⟨Δ,hΔ,ad3,hl,hr⟩:=d.ank hprofile hi hu.le hv he hz hk hfour
 have ha:a≤21100:=by have:=hh.lower;have:=hh.cap;omega
 have hd:=d.budget hs hm hq ha hE (show degreeOf 3 P≤E by omega) (rWp hu) hc
 have ht:=aL8 hh ho (hΔ.trans hΓ) (hg.mono hΔ) hi hu hv hprofile
  (fun z hz'=>hz z (hΔ hz')) he (d.aay hs ha hE hx q) le_rfl hl hr hd
 exact(show Γ.card≤Γ.card-Δ.card+Δ.card by omega).trans
  (Plate.rate hE hs.base.2.2.2.2.2.1 hs.rate ad3 ht)
end
/- QuartzMissMotion -/
section
def aeH(a m n j x:ℕ):Prop:=
 m≤agI∧n≤x∧x≤131073+j∧x≤n+5588+2*a ∧
  m+j+n≤d₀+5588+2*a+2*x
def Valid:Prop:=
 ∀(a m n j t x h:ℕ),
  d.lo≤j→j≤d.hi→a≤21100→aeH a m n j x→t+j=n →
  d.m*target+d.u*j+d.l*t+d.k*a≤h+d.u*d.μ+d.l*d.ν →
  d.rYO a m n j t x h
theorem sdm(q:I→ℕ)(a:ℕ):
  d.m*target+d.u*cnt q 5+d.l*quartic q+d.k*a≤d.altitude q a+d.u*d.μ+d.l*d.ν:=by
 rw[altitude,a6F.depth,Nat.mul_sub,Nat.mul_sub]
 omega
theorem agt{a m n j x b:ℕ}(hm:m≤agI)(hn:n≤x)
  (ho:d₀+3*x< m+j+n+n)
  (hb:b≤a+5588)(hr:m+j+n≤d₀+b+a+2*x):
  aeH a m n j x:=by
 unfold aeH
 unfold agI d₀ at *
 omega
theorem cap{m n j H:ℕ}(hm:m≤agI)(hn:n≤agI)(hj:j≤agI)
  (ho:d₀+3*(H-4*d₀)< m+j+n+n):H≤900000:=by
 unfold agI d₀ at *
 omega
end
/- QuartzMissOne -/
section
end
/- QuartzMissBridge -/
section
def sdn:aCN:=⟨⟨83,23,60,210,266,0,175,700,1740,81640,1587,70909,31684,356476,28474,1081,1058,323311⟩,2,26,50,2399,2139,49,8424,5819,576⟩
theorem sdp:sdn.cfr:=by
 exact⟨by unfold Plate.cfr;decide+kernel,by decide,by decide,by decide,by decide,
  by decide,by decide,by decide,by decide⟩
theorem sdo:sdn.Match:=by
 exact⟨by unfold Plate.Match;decide+kernel,by decide+kernel,by decide+kernel,
  by decide+kernel,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem sdq:sdn.Valid:=by
 simp only[Valid,aeH,rYO,ajS,scV,sdF,Plate.total,Plate.small,agI,
  d₀,target,sdn]
 intro a m n j t x h hlo hhi ha hv ht hh
 omega
end
/- QuartzMissTwo -/
section
def sdz:aCN:=⟨⟨69,18,49,170,336,0,700,5000,1159,44916,1035,37794,17005,191900,14898,693,675,170166⟩,2,26,60,1577,1368,39,6669,4554,361⟩
theorem sdB:sdz.cfr:=by
 exact⟨by unfold Plate.cfr;decide+kernel,by decide,by decide,by decide,by decide,
  by decide,by decide,by decide,by decide⟩
theorem sdA:sdz.Match:=by
 exact⟨by unfold Plate.Match;decide+kernel,by decide+kernel,by decide+kernel,
  by decide+kernel,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem sdC:sdz.Valid:=by
 simp only[Valid,aeH,rYO,ajS,scV,sdF,Plate.total,Plate.small,agI,
  d₀,target,sdz]
 intro a m n j t x h hlo hhi ha hv ht hh
 omega
end
/- QuartzMissThree -/
section
def sdv:aCN:=⟨⟨57,17,35,239,389,80,5000,262144,891,28938,782,23647,7770,207426,6545,425,408,180999⟩,2,26,180,1008,833,37,6318,4301,324⟩
theorem sdx:sdv.cfr:=by
 exact⟨by unfold Plate.cfr;decide+kernel,by decide,by decide,by decide,by decide,
  by decide,by decide,by decide,by decide⟩
theorem sdw:sdv.Match:=by
 exact⟨by unfold Plate.Match;decide+kernel,by decide+kernel,by decide+kernel,
  by decide+kernel,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem sdy:sdv.Valid:=by
 simp only[Valid,aeH,rYO,ajS,scV,sdF,Plate.total,Plate.small,agI,
  d₀,target,sdv]
 intro a m n j t x h hlo hhi ha hv ht hh
 omega
end
/- QuartzMissMoving -/
section
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{f:a5j}{P Q:Panel}{q:I→ℕ}{z:K}
 {b v m u k l S h E μ ν:ℕ}
theorem sdE(j:ℕ)(hj:j≤agI)(hs:¬ j≤175):
  ∃d:aCN,d.cfr∧d.Match∧d.Valid∧d.lo≤j∧j≤d.hi:=by
 by_cases h₀:j≤700
 · exact⟨sdn,sdp,sdo,sdq,
    (lt_of_not_ge hs).le,h₀⟩
 by_cases h₂:j≤5000
 · exact⟨sdz,sdB,sdA,sdC,
    (lt_of_not_ge h₀).le,h₂⟩
 exact⟨sdv,sdx,sdw,sdy,
  (lt_of_not_ge h₂).le,hj⟩
theorem agu(hj0:¬ cnt q 5≤175)(hh:Input r g t B V F a w)(ho:Output B V F g f w t)
  (hΓ:Γ⊆t)(hg:a6B (frame r B V F w) (raw f) Γ)
  (hi:Irreducible P)(hu:a7P P=4)(hv:degreeOf 1 P=1)
  (hprofile:Exact (frame r B V F w) P q)(hz:a6K (raw f) Γ P)
  (he:degreeOf 3 P+4≤E)(hE:2130706434≤E)(hq:∀i,q i≤5)
  (hord:d₀+3*(ht P-4*d₀)<cnt q 3+cnt q 5+cnt q 4+cnt q 4)
  (hn:cnt q 4≤ht P-4*d₀)
  (hr:cnt q 3+cnt q 5+cnt q 4≤d₀+B.natDegree+a+2*(ht P-4*d₀)):
  Γ.card≤391972*E:=by
 obtain⟨e,hs,hm,hv',hl,hj⟩:=sdE (cnt q 5) (nr5 q 5) hj0
 have ha:a≤21100:=by have:=hh.lower;have:=hh.cap;omega
 have hc:=agt (nr5 q 3) hn hord (show B.natDegree≤a+5588 by have:=hh.upper;omega) hr
 have hx:=cap (nr5 q 3) (nr5 q 4) (nr5 q 5) hord
 have hn':cnt q 4≤e.sdg:=by
  exact le_min (nr5 q 4) ((hc.2.1.trans hc.2.2.1).trans (Nat.add_le_add_left hj _))
 exact e.agx hs hm hh ho hΓ hg hi hu hv hprofile hz he hE hq hj hx hn'
  (hv' _ _ _ _ _ _ _ hl hj ha hc (r7u q) (e.sdm q a))
end
end aCN
end
end a6F
end
namespace ajz
open avX
namespace rZc
section
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{P:Panel}{q:I→ℕ}{z y:K}{E:ℕ}
/- QuartzShared -/
section
abbrev Poly:=Polynomial L
structure Standard(P:Panel) where
 Q:Poly
 N:L→ Poly
 nonzero:Q≠0
 ayR:Q.natDegree≤2*(ht P-4*d₀)
 primitive:∀d:Poly,d∣Q→d∣N 0→d∣N 1→IsUnit d
 affine:∀z,N z=N 0+Polynomial.C z*(N 1-N 0)
 identity:∀z,Q*sample 0 z (tip P)=N z*sample 0 z (crown P)
theorem standard(C:saz P):Nonempty (Standard P):=by
 let G:=GCDMonoid.gcd C.D (GCDMonoid.gcd (-C.N 0) (-C.N 1))
 have h₀:G∣C.D:=gcd_dvd_left _ _
 have h₁:G∣ -C.N 0:=(gcd_dvd_right ..).trans (gcd_dvd_left ..)
 have h₂:G∣ -C.N 1:=(gcd_dvd_right ..).trans (gcd_dvd_right ..)
 obtain⟨Q,hq⟩:=h₀
 obtain⟨U,hu⟩:=h₁
 obtain⟨V,hv⟩:=h₂
 have hG:=left_ne_zero_of_mul (hq.symm.trans_ne C.nonzero)
 have hn:=right_ne_zero_of_mul (hq.symm.trans_ne C.nonzero)
 let N:=fun z:L=>U+Polynomial.C z*(V-U)
 have hU:N 0=U:=by simp[N]
 have hV:N 1=V:=by simp[N]
 have he (z:L): -C.N z=G*N z:=by
  rw[C.affine z]
  unfold N
  linear_combination (1-Polynomial.C z)*hu+Polynomial.C z*hv
 refine⟨⟨Q,N,hn,(Polynomial.natDegree_le_of_dvd
  (show Q∣C.D by rw[hq];exact dvd_mul_left ..) C.nonzero).trans C.saG,
  ?_,fun z=>by rw[hU,hV],?_⟩⟩
 · intro d hd h₁ h₂
   rw[hU] at h₁
   rw[hV] at h₂
   have h:G*d∣G:=dvd_gcd (by rw[hq];exact mul_dvd_mul_left _ hd)
    (dvd_gcd (by rw[hu];exact mul_dvd_mul_left _ h₁)
     (by rw[hv];exact mul_dvd_mul_left _ h₂))
   exact isUnit_of_dvd_one ((mul_dvd_mul_iff_left hG).mp (by rw[mul_one];exact h))
 · intro z
   apply mul_left_cancel₀ hG
   rw[←mul_assoc,←mul_assoc,←he,←hq,neg_mul]
   exact eq_neg_of_add_eq_zero_left (C.identity z)
namespace Standard
variable(D:Standard P)
theorem pair(hne:z≠y){d:Poly}(hd:d∣D.Q)
  (hz:d∣D.N (label z))(hy:d∣D.N (label y)):IsUnit d:=by
 rw[D.affine] at hz hy
 have hu:IsUnit (Polynomial.C (label z-label y)):=
  (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (label.injective.ne hne))).map Polynomial.C
 have hl:d∣D.N 1-D.N 0:=by
  apply hu.dvd_mul_left.mp
  rw[map_sub,sub_mul]
  simpa only[add_sub_add_left_eq_sub] using dvd_sub hz hy
 have h₀:=(dvd_add_left (dvd_mul_of_dvd_right hl _)).mp hz
 exact D.primitive _ hd h₀ ((dvd_sub_left h₀).mp hl)
end Standard
end
/- QuartzSharedRegular -/
section
namespace Standard
variable(D:Standard P)
def regular(z:K):=IsRelPrime D.Q (D.N (label z))∧sample 0 (label z) (crown P)≠0
theorem thin(Γ:Finset K):
  (Γ.filter fun z=> ¬IsRelPrime D.Q (D.N (label z))).card≤D.Q.natDegree:=by
 let Δ:=Γ.filter fun z=> ¬IsRelPrime D.Q (D.N (label z))
 let J:=fun i:Δ=>GCDMonoid.gcd D.Q (D.N (label i.val))
 have hp:Pairwise fun i j:Δ=>IsCoprime (J i) (J j):=by
  intro i j hi
  apply IsRelPrime.isCoprime
  intro d hd he
  exact D.pair (fun h=>hi (Subtype.ext h)) (hd.trans (gcd_dvd_left ..))
   (hd.trans (gcd_dvd_right ..)) (he.trans (gcd_dvd_right ..))
 have hd:(∏i,J i)∣D.Q:=
  Fintype.prod_dvd_of_coprime hp (fun i=>gcd_dvd_left ..)
 have hdeg:=Polynomial.natDegree_le_of_dvd hd D.nonzero
 have hn (i:Δ):J i≠0:=ne_zero_of_dvd_ne_zero D.nonzero (gcd_dvd_left ..)
 rw[Polynomial.natDegree_prod _ _ (fun i _=>hn i)] at hdeg
 have h₁ (i:Δ):1≤(J i).natDegree:=by
  by_contra! hz
  have h:IsUnit (J i):=by
   have he:=Polynomial.eq_C_of_natDegree_eq_zero (show(J i).natDegree=0 by omega)
   have hn':=hn i
   rw[he] at hn' ⊢
   exact(isUnit_iff_ne_zero.mpr (Polynomial.C_ne_zero.mp hn')).map Polynomial.C
  exact(mem_filter.mp i.property).2 (gcd_isUnit_iff_isRelPrime.mp h)
 have h₂:=(sum_le_sum (s:=univ) (fun i _=>h₁ i)).trans hdeg
 simpa[Δ] using h₂
theorem sdi(h:D.regular z):
  ∃W:Root P (label z),W.Q=D.Q∧W.N=D.N (label z):=by
 have hd:D.Q∣sample 0 (label z) (crown P):=by
  apply h.1.dvd_of_dvd_mul_left
  rw[←D.identity]
  exact dvd_mul_right ..
 obtain⟨R,hR⟩:=hd
 have hr:=right_ne_zero_of_mul (hR.symm.trans_ne h.2)
 have hl:R*D.Q=sample 0 (label z) (crown P):=by rw[hR,mul_comm]
 have hn:R*D.N (label z)=sample 0 (label z) (tip P):=by
  apply mul_left_cancel₀ D.nonzero
  rw[D.identity,hR]
  ring
 have hq:R.natDegree+D.Q.natDegree≤ht P-4*d₀:=by
  rw[←Polynomial.natDegree_mul hr D.nonzero,hl]
  exact(dU9 (f:=0) (by simp) _ _).trans (rWf P)
 have hu:R.natDegree+(D.N (label z)).natDegree≤d₀+(ht P-4*d₀):=by
  by_cases he:D.N (label z)=0
  · rw[he,Polynomial.natDegree_zero]
    omega
  rw[←Polynomial.natDegree_mul hr he,hn]
  exact(dU9 (f:=0) (by simp) _ _).trans
   ((nrM P).trans (by unfold d₀;omega))
 exact⟨⟨D.Q,D.N (label z),R,D.nonzero,hr,h.1,hl,hn,hq,hu⟩,rfl,rfl⟩
end Standard
end
/- QuartzSharedLink -/
section
structure gc6(P:Panel) (z y:K) where
 W:Root P (label z)
 Y₀:Root P (label y)
 auP:Y₀.Q=W.Q
 b:Poly
 f:Poly
 g:Poly
 d:Poly
 bn:b≠0
 gluing:b*(f*W.N-g*Y₀.N)=W.Q*d
namespace gc6
variable{U:Root P (label z)}{T:Root P (label y)}
def join(h:Input r g t B V F a w)(hs:T.Q=U.Q)
  (hw:wedge B V F w P z y=0):gc6 P z y where
 W:=U
 Y₀:=T
 auP:=hs
 b:=avX.lift B
 f:=avX.lift (F y)
 g:=avX.lift (F z)
 d:=avX.lift (F z)*gT2 B V w y-avX.lift (F y)*gT2 B V w z
 bn:=(map_ne_zero_iff _ lift_inj).mpr h.nonzero
 gluing:=by
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero U.saZ T.saZ) U.saW)
  unfold wedge sbG sbC at hw
  rw[←U.low,←T.low,←U.aGe,←T.aGe,hs] at hw
  linear_combination hw
variable(J:gc6 P z y)
def aaE(u v:Poly):=J.d+J.b*(J.f*u-J.g*v)
def up(u:Poly):=J.f*J.W.aQI u
def down(v:Poly):=J.g*J.Y₀.aQI v
theorem agree(u v:Poly):J.b*(J.up u-J.down v)=J.W.Q*J.aaE u v:=by
 unfold aaE up down Root.aQI
 rw[J.auP]
 linear_combination J.gluing
def aN9(A:Frame)(z:K):Poly:=Polynomial.C (A.c (label z))
def At(A:Frame):Prop:=
 Polynomial.X-Polynomial.C A.α∣J.aaE (aN9 A z) (aN9 A y)
theorem scW(h:Input r g t B V F a w)(hs:T.Q=U.Q)
  (hw:wedge B V F w P z y=0)(i:I):
  (join h hs hw).At (frame r B V F w i):=by
 unfold At aaE aN9
 dsimp only[join]
 have hh:=dvd_sub (dvd_mul_of_dvd_right (rqA h y i) (avX.lift (F z)))
  (dvd_mul_of_dvd_right (rqA h z i) (avX.lift (F y)))
 convert hh using 1
 ring
theorem scX(h:Input r g t B V F a w)(hs:T.Q=U.Q)
  (hw:wedge B V F w P z y=0)(i:I):
  IsCoprime (Polynomial.X-Polynomial.C (frame r B V F w i).α) (join h hs hw).b:=
 (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
  fun hd=>nvU h.agI i (Polynomial.dvd_iff_isRoot.mp hd)
structure Size(a b:ℕ):Prop where
 base:J.b.natDegree=b
 up:J.f.natDegree≤a
 down:J.g.natDegree≤a
 bnG:J.d.natDegree≤b+a
theorem sdj(h:Input r g t B V F a w)(hs:T.Q=U.Q)
  (hw:wedge B V F w P z y=0)(hz:z∈t)(hy:y∈t):
  (join h hs hw).Size a B.natDegree:=by
 have hd (z:K):(gT2 B V w z).natDegree≤B.natDegree:=by
  refine(Polynomial.natDegree_C_mul_le ..).trans ?_
  rw[nvV]
  exact(Polynomial.natDegree_mod_lt V (Nat.ne_of_gt h.width)).le
 have hf (z:K) (ht:z∈t):(avX.lift (F z)).natDegree≤a:=by
  rw[nvV,h.height z ht]
 refine⟨nvV _,hf y hy,hf z hz,?_⟩
 rw[add_comm]
 exact(Polynomial.natDegree_sub_le ..).trans (max_le
  (Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hf z hz) (hd y)))
  (Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hf y hy) (hd z))))
end gc6
end
end
namespace gc6
variable{P:Panel}{z y:K}(J:gc6 P z y){a b:ℕ}
/- QuartzSharedForm -/
section
def aax(u v:Poly):=
 (J.W.R*J.up u)*(J.Y₀.R*J.up u)+(J.W.R*J.up u)*(J.Y₀.R*J.down v) +
  (J.W.R*J.down v)*(J.Y₀.R*J.down v)
def form(u v:Poly):=
 6*J.b*(J.f^3*(J.Y₀.R*J.Y₀.Q)*sample u (label z) (slope P) -
  J.g^3*(J.W.R*J.W.Q)*sample v (label y) (slope P)) -
 6*J.b*(J.f^2*(J.Y₀.R*J.up u)*sample u (label z) (mixed P) -
  J.g^2*(J.W.R*J.down v)*sample v (label y) (mixed P)) +
 2*J.aaE u v*J.aax u v
def phase:=J.b*(J.f^3*J.Y₀.R*J.W.I₀-J.g^3*J.W.R*J.Y₀.I₀)
theorem compare(hu:a7P P≤4)(hv:degreeOf 1 P≤1)(u v:Poly):
  J.W.Q*J.form u v=J.phase:=by
 unfold form phase aax
 rw[J.W.identity hu hv u,J.Y₀.identity hu hv v,J.auP]
 have he:=J.agree u v
 have h:=congrArg (fun t=>2*J.W.R*J.Y₀.R*(J.up u^2+J.up u*J.down v+J.down v^2)*t) he
 dsimp only[up,down] at h ⊢
 linear_combination -h
theorem offset (hu : a7P P ≤ 4) (hv : degreeOf 1 P ≤ 1) (u v : Poly) :
    J.form 0 0 = J.form u v := by
  apply mul_left_cancel₀ J.W.saW
  rw [J.compare hu hv,J.compare hu hv]
theorem sdD(hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (h:J.form 0 0=0):
  J.f^3*J.Y₀.R*J.W.I₀=J.g^3*J.W.R*J.Y₀.I₀:=by
 apply sub_eq_zero.mp
 apply(mul_eq_zero.mp (show J.phase=0 by rw[←J.compare hu hv 0 0,h,mul_zero])).resolve_left J.bn
end
/- QuartzSharedTerms -/
section
theorem sdJ:J.up 0=J.f*J.W.N:=by rw[up,Root.aQI,mul_zero,add_zero]
theorem down_zero:J.down 0=J.g*J.Y₀.N:=by rw[down,Root.aQI,mul_zero,add_zero]
theorem sdd:J.aaE 0 0=J.d:=by rw[aaE,mul_zero,mul_zero,sub_zero,mul_zero,add_zero]
variable{J}
theorem deg_mul{A B:Poly}{n m:ℕ}(ha:A.natDegree≤n)
  (hb:B.natDegree≤ m):(A*B).natDegree≤n+m:=
 Polynomial.natDegree_mul_le.trans (Nat.add_le_add ha hb)
theorem sda{A B:Poly}{n:ℕ}(ha:A.natDegree≤n)
  (hb:B.natDegree≤n):(A-B).natDegree≤n:=
 (Polynomial.natDegree_sub_le ..).trans (max_le ha hb)
theorem sdc{A B:Poly}{n:ℕ}(ha:A.natDegree≤n)
  (hb:B.natDegree≤n):(A+B).natDegree≤n:=
 Polynomial.natDegree_add_le_of_degree_le ha hb
theorem deg_pow{A:Poly}{n:ℕ}(ha:A.natDegree≤n)
  (m:ℕ):(A^m).natDegree≤ m*n:=by
 rw[Polynomial.natDegree_pow]
 exact Nat.mul_le_mul_left _ ha
theorem sdb{M N R:Poly}(h:J.Size a b)
  (hm:(R*J.W.Q).natDegree≤ht P-4*d₀)
  (hn:(R*N).natDegree≤a+(d₀+(ht P-4*d₀)))
  (he:J.b*(M-N)=J.W.Q*J.d∨J.b*(N-M)=J.W.Q*J.d):
  (R*M).natDegree≤a+(d₀+(ht P-4*d₀)):=by
 by_cases h₀:R*M=0
 · rw[h₀,Polynomial.natDegree_zero]
   exact Nat.zero_le _
 have hh:(J.b*(R*M)).natDegree≤b+(a+(d₀+(ht P-4*d₀))):=by
  have hd:=(deg_mul hm h.bnG).trans
   (show ht P-4*d₀+(b+a)≤b+(a+(d₀+(ht P-4*d₀))) by omega)
  have hs:=deg_mul h.base.le hn
  rcases he with he|he
  · rw[show J.b*(R*M)=J.b*(R*N)+(R*J.W.Q)*J.d by linear_combination R*he]
    exact sdc hs hd
  · rw[show J.b*(R*M)=J.b*(R*N)-(R*J.W.Q)*J.d by linear_combination -R*he]
    exact sda hs hd
 rw[Polynomial.natDegree_mul J.bn h₀,h.base] at hh
 omega
theorem aFk(h:J.Size a b):
  let n:=a+(d₀+(ht P-4*d₀))
  (J.W.R*J.up 0).natDegree≤n∧(J.Y₀.R*J.down 0).natDegree≤n ∧
   (J.Y₀.R*J.up 0).natDegree≤n∧(J.W.R*J.down 0).natDegree≤n:=by
 have h₁:(J.W.R*J.up 0).natDegree≤a+(d₀+(ht P-4*d₀)):=by
  rw[J.sdJ,mul_left_comm]
  exact deg_mul h.up (Polynomial.natDegree_mul_le.trans J.W.saH)
 have h₂:(J.Y₀.R*J.down 0).natDegree≤a+(d₀+(ht P-4*d₀)):=by
  rw[J.down_zero,mul_left_comm]
  exact deg_mul h.down (Polynomial.natDegree_mul_le.trans J.Y₀.saH)
 have he:=J.agree 0 0
 rw[J.sdd] at he
 have had:(J.Y₀.R*J.W.Q).natDegree≤ht P-4*d₀:=by
  rw[←J.auP]
  exact Polynomial.natDegree_mul_le.trans J.Y₀.ayR
 exact⟨h₁,h₂,sdb h had h₂ (Or.inl he),
  sdb h (Polynomial.natDegree_mul_le.trans J.W.ayR) h₁ (Or.inr he)⟩
end
/- QuartzSharedHeight -/
section
variable{J}
theorem scZ(h:4*d₀≤ht P)(z:L):
  (sample 0 z (slope P)).natDegree≤3*d₀+(ht P-4*d₀):=
 (dU9 (f:=0) (by simp) _ _).trans
  ((nqR 1 (Or.inr rfl) P).trans (by omega))
theorem scY(h:4*d₀≤ht P)(z:L):
  (sample 0 z (mixed P)).natDegree≤2*d₀+(ht P-4*d₀):=
 (dU9 (f:=0) (by simp) _ _).trans ((nq6 P).trans (by omega))
theorem sdf(h:J.Size a b)(hh:4*d₀≤ht P):
  (J.form 0 0).natDegree≤3*d₀+2*(ht P-4*d₀)+3*a+b:=by
 have h₆:((6:Poly)*J.b).natDegree≤b:=
  (deg_mul (show(6:Poly).natDegree≤0 by simp) h.base.le).trans (by omega)
 have h₂:((2:Poly)*J.aaE 0 0).natDegree≤b+a:=by
  rw[J.sdd]
  exact(deg_mul (show(2:Poly).natDegree≤0 by simp) h.bnG).trans (by omega)
 obtain⟨h₁,h₃,h₄,h₅⟩:=aFk h
 unfold form aax
 apply sdc
 · apply sda
   · exact(deg_mul h₆ (sda
      (deg_mul (deg_mul (deg_pow h.up 3) (Polynomial.natDegree_mul_le.trans J.Y₀.ayR))
       (scZ hh (label z)))
      (deg_mul (deg_mul (deg_pow h.down 3) (Polynomial.natDegree_mul_le.trans J.W.ayR))
       (scZ hh (label y))))).trans (by omega)
   · exact(deg_mul h₆ (sda
      (deg_mul (deg_mul (deg_pow h.up 2) h₄) (scY hh (label z)))
      (deg_mul (deg_mul (deg_pow h.down 2) h₅) (scY hh (label y))))).trans (by omega)
 · exact(deg_mul h₂ (sdc (sdc (deg_mul h₁ h₄)
    (deg_mul h₁ h₃)) (deg_mul h₅ h₃))).trans (by omega)
end
/- QuartzSharedLocal -/
section
variable{J}{A:Frame}{n s r m:ℕ}
abbrev sdk(A:Frame):=Polynomial.X-Polynomial.C A.α
theorem product{d Q R:Poly}(hq:d^n∣Q)(hr:d^r∣R):d^(n+r)∣Q*R:=by
 rw[pow_add]
 exact mul_dvd_mul hq hr
theorem sdI{d R u v:Poly}(hb:IsCoprime d J.b)
  (hu:d^s∣R*J.up u∨d^s∣R*J.down v)
  (hr:d^r∣R)(hd:d∣J.aaE u v)(hs:s≤r+1):
  d^s∣R*J.up u∧d^s∣R*J.down v:=by
 have hh:d^s∣R*J.up u-R*J.down v:=by
  apply hb.pow_left.dvd_of_dvd_mul_left
  rw[←mul_sub,mul_left_comm,J.agree,←mul_assoc]
  exact(pow_dvd_pow _ hs).trans (product (dvd_mul_of_dvd_left hr _)
   (show d^1∣ _ by rwa[pow_one]))
 rcases hu with hu|hu
 · exact⟨hu,(dvd_sub_right hu).mp hh⟩
 · exact⟨(dvd_sub_left hu).mp hh,hu⟩
theorem sdl(hat:J.At A)(hb:IsCoprime (sdk A) J.b)
  (hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (ht:a9b^s∣A.shift (tip P))
  (hr:sdk A^r∣J.W.R)(hr':sdk A^r∣J.Y₀.R)(hs:s≤r+1):
  let u:=aN9 A z
  let v:=aN9 A y
  sdk A^s∣J.W.R*J.up u∧sdk A^s∣J.Y₀.R*J.down v ∧
   sdk A^s∣J.Y₀.R*J.up u∧sdk A^s∣J.W.R*J.down v:=by
 have h₁:sdk A^s∣J.W.R*J.up (aN9 A z):=by
  rw[up,mul_left_comm]
  exact dvd_mul_of_dvd_right (J.W.cross A hu hv ht) _
 have h₂:sdk A^s∣J.Y₀.R*J.down (aN9 A y):=by
  rw[down,mul_left_comm]
  exact dvd_mul_of_dvd_right (J.Y₀.cross A hu hv ht) _
 exact⟨h₁,h₂,(sdI hb (Or.inr h₂) hr' hat hs).1,
  (sdI hb (Or.inl h₁) hr hat hs).2⟩
theorem bmq(hat:J.At A)(hb:IsCoprime (sdk A) J.b)
  (hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (hq:a9b^(n+1+1)∣A.shift P)(ht:a9b^s∣A.shift (tip P))
  (hr:sdk A^r∣J.W.R)(hr':sdk A^r∣J.Y₀.R)(hs:s≤r+1)
  (hm:m≤r+(n+1))(hm':m≤ s+n)(hm'':m≤1+(s+s)):
  sdk A^m∣J.form 0 0:=by
 obtain⟨h₁,h₂,h₃,h₄⟩:=sdl hat hb hu hv ht hr hr' hs
 have h₅ (z:K):sdk A^(n+1)∣sample (aN9 A z) (label z) (slope P):=
  A.a7c Polynomial.eval_C (Root.sa2 A hq)
 have h₆ (z:K):sdk A^n∣sample (aN9 A z) (label z) (mixed P):=
  A.a7c Polynomial.eval_C (Root.mgo A hv hq)
 rw[J.offset hu hv (aN9 A z) (aN9 A y),form,aax]
 apply dvd_add
 · apply dvd_sub
   · refine(pow_dvd_pow _ hm).trans (dvd_mul_of_dvd_right (dvd_sub ?_ ?_) _)
     · exact product (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hr' _) _) (h₅ z)
     · exact product (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hr _) _) (h₅ y)
   · refine(pow_dvd_pow _ hm').trans (dvd_mul_of_dvd_right (dvd_sub ?_ ?_) _)
     · exact product (dvd_mul_of_dvd_right h₃ _) (h₆ z)
     · exact product (dvd_mul_of_dvd_right h₄ _) (h₆ y)
 · exact(pow_dvd_pow _ hm'').trans (product
    (by rw[pow_one];exact dvd_mul_of_dvd_right hat _)
    (dvd_add (dvd_add (product h₁ h₃) (product h₁ h₂)) (product h₄ h₂)))
end
/- QuartzSharedIndex -/
section
variable{J}
theorem index{A:I→Frame}{q:I→ℕ}(hh:Exact A P q)
  (ha:Function.Injective fun i=>(A i).α)(hu:a7P P=4)(hv:degreeOf 1 P≤1)
  (h:J.Size a b)(hat:∀i,J.At (A i))(hb:∀i,IsCoprime (sdk (A i)) J.b)
  (hn:J.form 0 0≠0):
  2*cnt q 3+cnt q 4+2*cnt q 5≤3*d₀+2*(ht P-4*d₀)+3*a+b:=by
 unfold cnt
 rw[←Root.sa9]
 refine(rWk ha hn _ ?_).trans (sdf h (rWp hu))
 intro i
 have h₀ (h₄:4≤q i):=(pow_dvd_pow _ h₄).trans (hh.acv i)
 have h₁ (h₄:4≤q i):sdk (A i)^1∣J.W.R:=by
  rw[pow_one];exact J.W.trace₄ (A i) hu.le hv (h₀ h₄)
 have h₂ (h₄:4≤q i):sdk (A i)^1∣J.Y₀.R:=by
  rw[pow_one];exact J.Y₀.trace₄ (A i) hu.le hv (h₀ h₄)
 by_cases h₅:5≤q i
 · have he:Root.units (q i)=5:=by unfold Root.units;split_ifs<;>omega
   have ht:=(pow_dvd_pow _ h₅).trans (hh.acv i)
   rw[he]
   exact bmq (n:=3) (hat i) (hb i) hu.le hv ht ((A i).tip_dvd₅ hv ht)
    (h₁ (by omega)) (h₂ (by omega)) Dp Dp Dp Dp
 by_cases h₄:4≤q i
 · have he:Root.units (q i)=3:=by unfold Root.units;split_ifs<;>omega
   rw[he]
   exact bmq (n:=2) (hat i) (hb i) hu.le hv (h₀ h₄)
    ((A i).tip_dvd₃ hv ((pow_dvd_pow _ (by decide:3≤4)).trans (h₀ h₄)))
    (h₁ h₄) (h₂ h₄) Dp Dp Dp Dp
 by_cases h₃:3≤q i
 · have he:Root.units (q i)=2:=by unfold Root.units;split_ifs<;>omega
   have ht:=(pow_dvd_pow _ h₃).trans (hh.acv i)
   rw[he]
   exact bmq (n:=1) (r:=0) (hat i) (hb i) hu.le hv ht
    ((A i).tip_dvd₃ hv ht) (by rw[pow_zero];exact one_dvd _)
    (by rw[pow_zero];exact one_dvd _) Dp Dp Dp Dp
 · have he:Root.units (q i)=0:=by unfold Root.units;split_ifs<;>omega
   rw[he,pow_zero]
   exact one_dvd _
end
end gc6
end rZc
end ajz
/- QuartzSharedPlan -/
section
open Module
namespace a6F
open Congruence ajz.r7o Germ avX
open ajz
namespace aCN
variable(d:aCN)
def sdr:aCN:=⟨⟨100,24,73,86,230,80,0,262144,2225,123950,2052,109720,50525,179300,46072,1428,1404,163048⟩,2,30,175,3125,2832,51,11625,8424,625⟩
theorem sdt:sdr.cfr:=by
 exact⟨by unfold Plate.cfr;decide+kernel,by decide,by decide,by decide,by decide,
  by decide,by decide,by decide,by decide⟩
theorem sds:sdr.Match:=by
 exact⟨by unfold Plate.Match;decide+kernel,by decide+kernel,by decide+kernel,
  by decide+kernel,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem sdu{a b m n j t x h:ℕ}(ha:a≤21100)
  (hb:a+891≤b)(hb':b≤a+5588)
  (hm:m≤agI)(hn:n≤agI)(hj:j≤n)(ht:t+j=n)(hx:n+b≤x)
  (ho:d₀+3*x< m+j+n+n)(hi:2*m+n+2*j≤3*d₀+2*x+3*a+b)
  (hh:sdr.m*target+sdr.u*j+sdr.l*t+sdr.k*a ≤
   h+sdr.u*sdr.μ+sdr.l*sdr.ν):
  sdr.rYO a m n j t x h:=by
 simp only[rYO,ajS,scV,sdF,Plate.total,Plate.small,agI,
  d₀,target,sdr] at *
 have h₁:131071*100+x≤h+131071+131071:=by linarith
 by_cases hc:131071*100+x≤h
 · rw[Nat.sub_eq_zero_of_le hc,Nat.zero_sub]
   exact⟨h₁,by linarith,by linarith⟩
 have hd:(131071*100+x-h)+h=131071*100+x:=Nat.sub_add_cancel (le_of_not_ge hc)
 by_cases he:131071*100+x-h≤131071
 · rw[Nat.sub_eq_zero_of_le he]
   exact⟨h₁,by linarith,by linarith⟩
 have hf:(131071*100+x-h-131071)+131071=131071*100+x-h:=
  Nat.sub_add_cancel (le_of_not_ge he)
 exact⟨h₁,by linarith,by linarith⟩
end aCN
end a6F
end
/- QuartzSharedPrice -/
section
namespace ajz
open avX
namespace rZc
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{P:Panel}{q:I→ℕ}{z y:K}{E:ℕ}
variable{f:a5j}
open a6F.aCN
theorem agx(h:Input r g t B V F a w)(ho:Output B V F g f w t)
  (hΓ:Γ⊆t)(hg:a6B (frame r B V F w) (raw f) Γ)
  (hi:Irreducible P)(hu:a7P P=4)(hv:degreeOf 1 P=1)
  (hh:Exact (frame r B V F w) P q)(hp:a6K (raw f) Γ P)
  (he:degreeOf 3 P+4≤E)(hE:2130706434≤E)(hq:∀i,q i≤5)
  (ht:d₀+3*(ht P-4*d₀)<cnt q 3+cnt q 5+cnt q 4+cnt q 4)
  (hn:cnt q 4+B.natDegree≤a6H.ht P-4*d₀)
  (hr:2*cnt q 3+cnt q 4+2*cnt q 5≤3*d₀+2*(a6H.ht P-4*d₀)+3*a+B.natDegree):
  Γ.card≤391972*E:=by
 have ha:a≤21100:=by have:=h.lower;have:=h.cap;omega
 have hm:=a6F.aCN.cap (nr5 q 3) (nr5 q 4) (nr5 q 5) ht
 have hj:cnt q 5≤cnt q 4:=by have:=a6F.r7u q;omega
 exact sdr.agx sdt sds h ho hΓ hg hi hu hv hh hp he hE
  hq (nr5 q 5) hm (nr5 q 4) (sdu ha (show a+891≤B.natDegree by have:=h.lower;omega) (by have:=h.upper;omega) (nr5 q 3) (nr5 q 4) hj
   (a6F.r7u q) hn ht hr (sdr.sdm q a))
theorem compatible(h:Input r g t B V F a w)
  (hh:Exact (frame r B V F w) P q)(hg:a6B (frame r B V F w) (raw f) Γ)
  (hu:a7P P=4)(hv:degreeOf 1 P≤1)
  (hc:¬2*cnt q 3+cnt q 4+2*cnt q 5≤3*d₀+2*(ht P-4*d₀)+3*a+B.natDegree)
  (hw:wedge B V F w P z y=0)(hz:z∈t)(hy:y∈t)
  (U:Root P (label z))(T:Root P (label y))(hs:T.Q=U.Q):
  (gc6.join h hs hw).form 0 0=0:=by
 by_contra hn
 exact hc (gc6.index hh hg.injective hu hv (gc6.sdj h hs hw hz hy)
  (gc6.scW h hs hw) (gc6.scX h hs hw) hn)
end rZc
end ajz
end
end a6H
end a6I
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
/- QuartzSharedChoose -/
noncomputable section
namespace a6I
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open Finset MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical
namespace a6H
namespace ajz
open avX
namespace rZc
section
open sba
variable{A:I→Frame}{P:Panel}{q:I→ℕ}
 {f:K→ Polynomial L}{Γ:Finset K}{E:ℕ}
theorem sd6(hg:a6B A f Γ)(hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (hb:degreeOf 0 (slope P)=3)(he:degreeOf 3 P≤E)
  (hE:2130706434≤E):
  ∃Δ⊆Γ,Γ.card≤Δ.card+100*E ∧
   ∀z∈Δ,sample 0 (label z) (crown P)≠0∧sample (f z) (label z) (tip P)≠0:=by
 let Q:=crown P*tip P
 let Δ:=Γ.filter fun z=> ¬ sample (f z) (label z) Q=0
 let Ω:=Γ.filter fun z=>sample (f z) (label z) Q=0
 have hs:Ω⊆Γ:=filter_subset ..
 have hsize:Ω.card+Δ.card=Γ.card:=card_filter_add_card_filter_not _
 have ht:tip P≠0:=fun hz=>rWg hb (by rw[crown,hz,map_zero])
 have h₀:degreeOf 0 Q≤2:=by
  refine(degreeOf_mul_le ..).trans ?_
  have hh:=(nqx _).trans (rWe hu).le
  have h₁:=sbR hu hb
  omega
 have h₁:degreeOf 1 Q=0:=by
  apply Nat.eq_zero_of_le_zero
  refine(degreeOf_mul_le ..).trans ?_
  have hh:=(a7h _).trans (rWe hu).le
  rw[rWs hv]
  omega
 have h₂:degreeOf 3 Q≤2*E:=by
  have hh:=saE P
  have hn:degreeOf 3 (tip P)≤E:=(degreeOf_pderiv_le ..).trans
   ((degreeOf_pderiv_le ..).trans ((nud P).trans he))
  exact(degreeOf_mul_le ..).trans (by omega)
 have hc:=hg.values hs (mul_ne_zero (rWg hb) ht) h₁ h₀ h₂
  Dp Dp (fun _ h=>(mem_filter.mp h).2)
 refine⟨Δ,filter_subset ..,by omega,?_⟩
 intro z hz
 have ha:=(mem_filter.mp hz).2
 change sample (f z) (label z) (crown P*tip P)≠0 at ha
 rw[map_mul,nsT (rWe hu) (f z) 0] at ha
 exact⟨left_ne_zero_of_mul ha,right_ne_zero_of_mul ha⟩
theorem keep(D:Standard P)(hg:a6B A f Γ)
  (hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (hb:degreeOf 0 (slope P)=3)(he:degreeOf 3 P≤E)
  (hE:2130706434≤E)(hx:ht P-4*d₀≤305835):
  ∃Δ⊆Γ,Γ.card≤Δ.card+500*E ∧
   ∀z∈Δ,D.regular z∧sample (f z) (label z) (tip P)≠0:=by
 obtain⟨Λ,hΛ,hs,hg'⟩:=sd6 hg hu hv hb he hE
 let Δ:=Λ.filter fun z=>IsRelPrime D.Q (D.N (label z))
 have ht:Δ.card+(Λ.filter fun z=> ¬IsRelPrime D.Q (D.N (label z))).card=Λ.card:=
  card_filter_add_card_filter_not _
 have he':=(D.thin Λ).trans D.ayR
 refine⟨Δ,Subset.trans (filter_subset ..) hΛ,by omega,?_⟩
 intro z hz
 obtain⟨hz,hd⟩:=mem_filter.mp hz
 exact⟨⟨hd,(hg' z hz).1⟩,(hg' z hz).2⟩
theorem aTj(D:Standard P)(hg:a6B A f Γ)(hh:Exact A P q)(hi:Irreducible P)
  (hu:a7P P=4)(hv:degreeOf 1 P=1)(hb:degreeOf 0 (slope P)=3)
  (he:degreeOf 3 P+4≤E)(hE:2130706434≤E)(hf:a6K f Γ P)
  (ht:d₀+3*(a6H.ht P-4*d₀)<cnt q 3+cnt q 5+cnt q 4+cnt q 4)
  (hc:204717*1476+2052*min (a6H.ht P-4*d₀) 268700 <
   cnt q 3*1476+cnt q 4*1452+cnt q 5*1428)
  (hx:cnt q 4≤a6H.ht P-4*d₀)(hm:sb1 A f Γ q E):
  ∃(z:K) (_:z∈Γ) (W:Root P (label z)),
   W.Q=D.Q∧W.N=D.N (label z)∧W.I₀≠0∧W.flow≠0∧sample (f z) (label z) (tip P)≠0:=by
 have hlim:a6H.ht P-4*d₀≤305835:=by
  have ht₁:=nr5 q 3
  have ht₂:=nr5 q 4
  have ht₃:=nr5 q 5
  unfold agI d₀ at *
  omega
 obtain⟨Δ,hΔ,hsize,abw⟩:=keep D hg hu.le hv.le hb
  (by omega:degreeOf 3 P≤E) hE hlim
 obtain⟨i,h₄,hm⟩:=hm Δ hΔ hsize
 have hd:=(pow_dvd_pow _ h₄).trans (hh.acv i)
 have hr:=r7o.ready hi hu.le hv hd
 obtain⟨z,hz,hmiss,hline⟩:=sci P hu.le he (fun z hz=>hf z (hΔ hz)) i hr hm
 obtain⟨hcrown,htip⟩:=abw z hz
 obtain⟨W,hQ,hN⟩:=D.sdi hcrown
 have hflow:W.flow≠0:=fun h0=>htip (W.auP hu.le hv.le hlim hd hr h0
  (hg.degree z (hΔ hz)) (hf z (hΔ hz)) hmiss hline)
 refine⟨z,hΔ hz,W,hQ,hN,?_,hflow,htip⟩
 intro h0
 have hn:sample 0 (label z) (erase P (ntX P))≠0:=by
  intro hn
  exact hflow (by rw[Root.flow,h0,hn,zero_mul,mul_zero,mul_zero,sub_zero])
 have hk:cnt q 5≤cnt q 4:=
  card_le_card fun i hil=>mem_filter.mpr ⟨mem_univ _,
   (show 4≤5 by decide).trans (mem_filter.mp hil).2⟩
 exact hc.not_ge (sbf hk hx ht (W.sbh hh hg.injective hu hv.le h0 hn))
end
/- QuartzSharedFinish -/
section
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{P:Panel}{q:I→ℕ}{z y:K}{E:ℕ}
def sdK(h:Input r g t B V F a w)(P:Panel):Prop:=
 ∀{z y:K} (hz:z∈t) (hy:y∈t) (hw:wedge B V F w P z y=0)
  (U:Root P (label z))(T:Root P (label y))(hs:T.Q=U.Q),
   (gc6.join h hs hw).form 0 0=0
end
namespace gc6
variable{P:Panel}{z y:K}(J:gc6 P z y){a b:ℕ}
/- QuartzSharedTangent -/
section
def tangent(u v:Poly):=
 J.b*(J.f^2*J.Y₀.R*(2*sample u (label z) (mixed P)) -
  J.g^2*J.W.R*(2*sample v (label y) (mixed P))) -
 J.aaE u v*((J.W.R*J.up u)*J.Y₀.R+(J.Y₀.R*J.down v)*J.W.R)
def central(W:Root P (label z)):=
 2*W.Q*sample 0 (label z) (mixed P)-W.R*W.N^2
theorem sdL(W:Root P (label z))(hu:a7P P≤4)
  (hv:degreeOf 1 P≤1)(u:Poly):
  central W=2*W.Q*sample u (label z) (mixed P)-W.R*(W.aQI u)^2:=by
 unfold central Root.aQI
 linear_combination -W.Q*(W.aDD hu hv u)
def other:=J.b*(J.f^2*J.Y₀.R*(central J.W)-J.g^2*J.W.R*(central J.Y₀))
theorem sd5(hu:a7P P≤4)(hv:degreeOf 1 P≤1)(u v:Poly):
  J.W.Q*J.tangent u v=J.other:=by
 unfold other tangent
 rw[sdL J.W hu hv u,sdL J.Y₀ hu hv v,J.auP]
 have he:=J.agree u v
 have h:=congrArg (fun t=>J.W.R*J.Y₀.R*(J.up u+J.down v)*t) he
 dsimp only[up,down] at h ⊢
 linear_combination h
theorem sed(hu:a7P P≤4)(hv:degreeOf 1 P≤1)(u v:Poly):
  J.tangent 0 0=J.tangent u v:=by
 apply mul_left_cancel₀ J.W.saW
 rw[J.sd5 hu hv,J.sd5 hu hv]
def initial(u v:Poly):=
 6*J.b*(J.f^3*J.Y₀.R*sample u (label z) (slope P) -
  J.g^3*J.W.R*sample v (label y) (slope P)) -
 6*J.aaE u v*J.g^2*J.W.R*sample v (label y) (mixed P)
theorem mZQ(u v:Poly):
  J.b*(J.form u v+3*J.up u*J.tangent u v) =
   J.W.Q*(J.b*J.initial u v -
    J.aaE u v^2*(J.W.R*J.Y₀.R)*(J.up u+2*J.down v)):=by
 unfold form tangent aax initial
 rw[J.auP]
 linear_combination (-6*J.b*J.g^2*J.W.R*sample v (label y) (mixed P) -
  J.aaE u v*(J.W.R*J.Y₀.R)*(J.up u+2*J.down v))*(J.agree u v)
end
/- QuartzSharedDen -/
section
structure Balance where
 Z₀:Poly
 T:Poly
 divisor:J.b*Z₀=J.W.R*J.Y₀.R
 first:J.W.Q*T=3*J.f*J.tangent 0 0
 second:∀u v,J.W.aQI u*T =
  J.initial u v-J.aaE u v^2*Z₀*(J.up u+2*J.down v)
theorem balance(hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (h:J.form 0 0=0)(hd:J.b∣J.W.R*J.Y₀.R):
  Nonempty J.Balance:=by
 obtain⟨Z₀,hz⟩:=hd
 have hc (u v:Poly):J.W.aQI u*(3*J.f*J.tangent 0 0) =
   J.W.Q*(J.initial u v-J.aaE u v^2*Z₀*(J.up u+2*J.down v)):=by
  apply mul_left_cancel₀ J.bn
  have hv':=J.mZQ u v
  rw[←J.offset hu hv,←J.sed hu hv,h,hz] at hv'
  unfold up at *
  linear_combination hv'
 have hd:J.W.Q∣3*J.f*J.tangent 0 0:=by
  have he:=hc 0 0
  rw[Root.aQI,mul_zero,add_zero] at he
  exact(isRelPrime_iff_isCoprime.mp J.W.primitive).dvd_of_dvd_mul_left
   (he.symm ▸ dvd_mul_right _ _)
 obtain⟨T,ht⟩:=hd
 refine⟨⟨Z₀,T,hz.symm,ht.symm,?_⟩⟩
 intro u v
 apply mul_left_cancel₀ J.W.saW
 rw[mul_left_comm,←ht,hc]
theorem sal:(3:Poly)≠0:=by
 have hs:(3:L)≠0:=by
  change ((3:ℕ):L)≠0
  rw[Ne,CharP.cast_eq_zero_iff L K1.p]
  decide
 rw[←show Polynomial.C (3:L)=3 from map_ofNat _ _]
 exact Polynomial.C_ne_zero.mpr hs
theorem Balance.nonzero{J:gc6 P z y}(K₀:J.Balance)
  (hf:J.f≠0)(ht:J.tangent 0 0≠0):K₀.T≠0:=by
 have hh:=mul_ne_zero (mul_ne_zero sal hf) ht
 rw[←K₀.first] at hh
 exact right_ne_zero_of_mul hh
end
section
variable{J}(C₀:J.Balance){u:ℕ}
/- QuartzSharedRadius -/
section
def radius(W:Root P (label z)):=max W.Q.natDegree (W.N.natDegree-d₀)
theorem sd9(W:Root P (label z)):
  W.R.natDegree+radius W≤ht P-4*d₀:=by
 have h₁:=W.ayR
 have h₂:=W.saH
 unfold radius
 omega
theorem sd8(W:Root P (label z)):
  W.N.natDegree≤d₀+radius W∧W.Q.natDegree≤radius W:=by
 unfold radius
 omega
theorem sea(h:J.Size a b)(hf:J.f≠0)(he:J.f.natDegree=a):
  J.Y₀.R.natDegree+radius J.W≤ht P-4*d₀:=by
 have h₁:=J.Y₀.ayR
 rw[J.auP] at h₁
 unfold radius
 by_cases hn:J.W.N=0
 · rw[hn,Polynomial.natDegree_zero]
   omega
 have h₂:=(aFk h).2.2.1
 rw[J.sdJ,Polynomial.natDegree_mul J.Y₀.saZ (mul_ne_zero hf hn),
  Polynomial.natDegree_mul hf hn,he] at h₂
 omega
theorem sef(h:J.Size a b)(hh:4*d₀≤ht P)
  (hs:J.Y₀.R.natDegree+u≤ht P-4*d₀)
  (hr:J.W.R.natDegree+u≤ht P-4*d₀):
  (J.tangent 0 0).natDegree≤2*d₀+2*(ht P-4*d₀)+2*a+b-u:=by
 have h₂:(2:Poly).natDegree≤0:=by simp
 have hu:J.W.R.natDegree≤ht P-4*d₀-u:=by omega
 have hv:J.Y₀.R.natDegree≤ht P-4*d₀-u:=by omega
 obtain⟨h₁,h₃,_,_⟩:=aFk h
 unfold tangent
 rw[J.sdd]
 apply sda
 · exact(deg_mul h.base.le (sda
    (deg_mul (deg_mul (deg_pow h.up 2) hv) (deg_mul h₂ (scY hh (label z))))
    (deg_mul (deg_mul (deg_pow h.down 2) hu) (deg_mul h₂ (scY hh (label y)))))).trans
     (by omega)
 · exact(deg_mul h.bnG (sdc (deg_mul h₁ hv) (deg_mul h₃ hu))).trans (by omega)
theorem sdW(h:J.Size a b)(hh:4*d₀≤ht P)
  (hs:J.Y₀.R.natDegree+u≤ht P-4*d₀)
  (hr:J.W.R.natDegree+u≤ht P-4*d₀):
  (J.initial 0 0).natDegree≤3*d₀+2*(ht P-4*d₀)+3*a+b-u:=by
 have h₆:(6:Poly).natDegree≤0:=by simp
 have hu:J.W.R.natDegree≤ht P-4*d₀-u:=by omega
 have hv:J.Y₀.R.natDegree≤ht P-4*d₀-u:=by omega
 unfold initial
 rw[J.sdd]
 apply sda
 · exact(deg_mul (deg_mul h₆ h.base.le) (sda
    (deg_mul (deg_mul (deg_pow h.up 3) hv) (scZ hh (label z)))
    (deg_mul (deg_mul (deg_pow h.down 3) hu) (scZ hh (label y))))).trans
     (by omega)
 · exact(deg_mul (deg_mul (deg_mul (deg_mul h₆ h.bnG) (deg_pow h.down 2)) hu)
    (scY hh (label y))).trans (by omega)
end
/- QuartzSharedBound -/
section
theorem Balance.alt(h:J.Size a b)(hh:4*d₀≤ht P)
  (hs:J.Y₀.R.natDegree+u≤ht P-4*d₀)
  (hr:J.W.R.natDegree+u≤ht P-4*d₀):
  (J.W.N*C₀.T).natDegree≤3*d₀+2*(ht P-4*d₀)+3*a+b-u:=by
 have h₂:(2:Poly).natDegree≤0:=by simp
 have hu:J.W.R.natDegree≤ht P-4*d₀-u:=by omega
 have hv:J.Y₀.R.natDegree≤ht P-4*d₀-u:=by omega
 obtain⟨h₁,h₃,_,_⟩:=aFk h
 have he:=C₀.second 0 0
 rw[Root.aQI,mul_zero,add_zero,J.sdd,mul_assoc] at he
 rw[he]
 apply sda (sdW h hh hs hr)
 by_cases hz:C₀.Z₀*(J.up 0+2*J.down 0)=0
 · rw[hz,mul_zero,Polynomial.natDegree_zero]
   omega
 have hd:(J.b*(C₀.Z₀*(J.up 0+2*J.down 0))).natDegree ≤
   (a+(d₀+(ht P-4*d₀)))+(ht P-4*d₀-u):=by
  rw[←mul_assoc,C₀.divisor,
   show(J.W.R*J.Y₀.R)*(J.up 0+2*J.down 0) =
    (J.W.R*J.up 0)*J.Y₀.R+2*((J.Y₀.R*J.down 0)*J.W.R) by ring]
  exact sdc (deg_mul h₁ hv) ((deg_mul h₂ (deg_mul h₃ hu)).trans (by omega))
 rw[Polynomial.natDegree_mul J.bn hz,h.base] at hd
 exact(deg_mul (deg_pow h.bnG 2) (le_refl _)).trans (by unfold d₀ at *;omega)
theorem Balance.bound(h:J.Size a b)(hh:4*d₀≤ht P)
  (hf:J.f≠0)(he:J.f.natDegree=a)(hT:C₀.T≠0):
  C₀.T.natDegree+2*radius J.W≤2*d₀+2*(ht P-4*d₀)+3*a+b:=by
 have hs:=sea h hf he
 have hr:=sd9 J.W
 have h₃:(3:Poly).natDegree≤0:=by simp
 have h₁:=deg_mul (deg_mul h₃ h.up) (sef h hh hs hr)
 rw[←C₀.first,Polynomial.natDegree_mul J.W.saW hT] at h₁
 have h₂:=C₀.alt h hh hs hr
 unfold radius at *
 by_cases hn:J.W.N=0
 · rw[hn,Polynomial.natDegree_zero] at *
   omega
 rw[Polynomial.natDegree_mul hn hT] at h₂
 omega
end
end
section
variable(W:Root P (label z))
/- QuartzSharedBias -/
section
def asp(Q:Panel):Poly:=
 ∑d∈Q.support,Polynomial.C (Q.coeff d)*(-W.N)^(d 0)*Polynomial.X^(d 2)*
  Polynomial.C (label z)^(d 3)*W.Q^(4-d 0)
theorem lzf{Q:Panel}
  (h₀:degreeOf 0 Q≤4)(h₁:degreeOf 1 Q=0):
  sample 0 (label z) (erase P Q)=W.R^4*asp W Q:=by
 unfold erase Map2.lift asp
 rw[map_sum,mul_sum]
 refine sum_congr rfl fun d hd=> ?_
 have hx:=degreeOf_le_iff.mp h₀ _ hd
 have hz:=Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp h₁.le _ hd)
 have hh:sample 0 (label z) (lL3 P)=W.R*(-W.N):=by
  rw[lL3,map_sub,map_mul,sample,nss,zero_mul,zero_sub,mul_neg,W.low]
  rfl
 rw[saN P _ hz,map_mul,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,hh,←W.aGe,
  mul_pow,mul_pow,show W.R^4=W.R^(d 0)*W.R^(4-d 0) by rw[←pow_add,Nat.add_sub_of_le hx]]
 simp only[sample,nsr,a7O,nsu]
 ring
theorem dUe{Q:Panel}
  (h₀:degreeOf 0 Q≤4)(h₁:degreeOf 1 Q=0):
  (asp W Q).natDegree≤ht Q+4*radius W:=by
 unfold asp
 refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd=> ?_
 have hx:=degreeOf_le_iff.mp h₀ _ hd
 have hz:=Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp h₁.le _ hd)
 have he:=nqQ hd
 rw[grade,hz,add_zero] at he
 have hN:=(sd8 W).1
 have hQ:=(sd8 W).2
 have hn:(-W.N).natDegree≤d₀+radius W:=by rwa[Polynomial.natDegree_neg]
 have h:=deg_mul (deg_mul (deg_mul
  ((Polynomial.natDegree_C_mul_le (Q.coeff d) _).trans (deg_pow hn (d 0)))
  (Polynomial.natDegree_X_pow (R:=L) (d 2)).le)
  (deg_pow (Polynomial.natDegree_C (label z)).le (d 3))) (deg_pow hQ (4-d 0))
 refine h.trans ?_
 rw[Nat.mul_add,Nat.mul_zero,add_zero,Nat.mul_comm (d 0) d₀]
 have hi:d 0*radius W+(4-d 0)*radius W=4*radius W:=by
  rw[←Nat.add_mul,Nat.add_sub_of_le hx]
 omega
def force:=W.I₀*W.acz-6*asp W (ntX P)
theorem nTf(hu:a7P P≤4)(hv:degreeOf 1 P≤1):
  W.flow=W.R^4*force W:=by
 rw[Root.flow,lzf W ((ntj Dp P).trans ((nqx _).trans hu))
  (bnK hv),force]
 ring
end
/- QuartzSharedForce -/
section
theorem sdT(hu:a7P P=4)(hv:degreeOf 1 P≤1):
  (force W).natDegree≤4*d₀+(ht P-4*d₀)+4*radius W:=by
 have h₆:(6:Poly).natDegree≤0:=by simp
 have h₂:(2:Poly).natDegree≤0:=by simp
 have hN:=(sd8 W).1
 have hQ:=(sd8 W).2
 have hR:=sd9 W
 have hh:=rWp hu
 have hI:W.I₀.natDegree≤3*d₀+(ht P-4*d₀)+2*radius W:=by
  unfold Root.I₀
  apply sdc
  · exact sda
     ((deg_mul (deg_mul h₆ (deg_pow hQ 2)) (scZ hh (label z))).trans (by omega))
     ((deg_mul (deg_mul (deg_mul h₆ hQ) hN) (scY hh (label z))).trans (by omega))
  · exact(deg_mul (deg_mul h₂ (le_refl _)) (deg_pow hN 3)).trans (by omega)
 have hV:W.acz.natDegree≤d₀+2*radius W:=by
  unfold Root.acz
  apply sda
  · exact(deg_mul hN ((Polynomial.natDegree_derivative_le W.Q).trans
     ((Nat.sub_le ..).trans hQ))).trans (by omega)
  · exact(deg_mul hQ ((Polynomial.natDegree_derivative_le W.N).trans
     ((Nat.sub_le ..).trans hN))).trans (by omega)
 have hb:=dUe W ((ntj Dp P).trans ((nqx _).trans hu.le)) (bnK hv)
 have hx:=saU P (by omega)
 exact sda ((deg_mul hI hV).trans (by omega)) ((deg_mul h₆ hb).trans (by omega))
theorem sdV{f:Poly}(hf:f≠0)(s:L):
  (f^4).rootMultiplicity s=4*f.rootMultiplicity s:=by
 rw[show f^4=(f*f)*(f*f) by ring]
 have hh:=mul_ne_zero hf hf
 rw[Polynomial.rootMultiplicity_mul (mul_ne_zero hh hh),
  Polynomial.rootMultiplicity_mul hh]
 omega
theorem sdU(hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  {A:Frame}{n:ℕ}(hg:W.amg A)(ht:a9b^n∣A.shift P):
  (Polynomial.X-Polynomial.C A.α)^n∣force W:=by
 by_cases hn:force W=0
 · rw[hn];exact dvd_zero _
 have hd:=W.sbr A hu hv hg ht (Polynomial.pow_rootMultiplicity_dvd W.R A.α)
 have hs:=mul_ne_zero (pow_ne_zero 4 W.saZ) hn
 rw[nTf W hu hv,←Polynomial.le_rootMultiplicity_iff hs,
  Polynomial.rootMultiplicity_mul hs,sdV W.saZ] at hd
 rw[←Polynomial.le_rootMultiplicity_iff hn]
 omega
end
end
section
variable{J}(C₀:J.Balance){u:ℕ}
section
variable{A:Frame}{n s r m:ℕ}
/- QuartzSharedOrder -/
section
theorem Balance.good(hat:J.At A)(hb:IsCoprime (sdk A) J.b)
  (hu:a7P P≤4)(hv:degreeOf 1 P≤1)(hg:J.W.amg A)
  (hq:a9b^(n+1+1)∣A.shift P)(ht:a9b^s∣A.shift (tip P))
  (hr:sdk A^r∣J.W.R)(hr':sdk A^r∣J.Y₀.R)(hs:s≤r+1)
  (hm:m≤r+n)(hm':m≤1+(s+r)):
  sdk A^m∣C₀.T:=by
 obtain⟨h₁,h₂,_,_⟩:=sdl hat hb hu hv ht hr hr' hs
 have h₆ (z:K):sdk A^n∣sample (aN9 A z) (label z) (mixed P):=
  A.a7c Polynomial.eval_C (Root.mgo A hv hq)
 have hc:IsCoprime (sdk A) J.W.Q:=
  (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
   (fun hd=>J.W.saP A hg (Polynomial.dvd_iff_isRoot.mp hd))
 apply hc.pow_left.dvd_of_dvd_mul_left
 rw[C₀.first,J.sed hu hv (aN9 A z) (aN9 A y),tangent]
 apply dvd_mul_of_dvd_right
 apply dvd_sub
 · refine(pow_dvd_pow _ hm).trans (dvd_mul_of_dvd_right (dvd_sub ?_ ?_) _)
   · exact product (dvd_mul_of_dvd_right hr' _) (dvd_mul_of_dvd_right (h₆ z) _)
   · exact product (dvd_mul_of_dvd_right hr _) (dvd_mul_of_dvd_right (h₆ y) _)
 · exact(pow_dvd_pow _ hm').trans (product (by rw[pow_one];exact hat)
    (dvd_add (product h₁ hr') (product h₂ hr)))
theorem back(hat:J.At A)(hb:IsCoprime (sdk A) J.b)
  (hf:IsCoprime (sdk A) J.f)(hg:¬J.W.amg A):¬J.Y₀.amg A:=by
 intro hy
 have hs:sdk A∣J.down (aN9 A y):=
  dvd_mul_of_dvd_right (Polynomial.dvd_iff_isRoot.mpr hy) _
 have ht:sdk A∣J.up (aN9 A z)-J.down (aN9 A y):=by
  apply hb.dvd_of_dvd_mul_left
  rw[J.agree]
  exact dvd_mul_of_dvd_right hat _
 exact hg (Polynomial.dvd_iff_isRoot.mp (hf.dvd_of_dvd_mul_left ((dvd_sub_left hs).mp ht)))
theorem Balance.bad(hat:J.At A)(hb:IsCoprime (sdk A) J.b)
  (hv:degreeOf 1 P≤1)(hg:¬J.W.amg A)
  (hq:a9b^(n+1+1)∣A.shift P)
  (hr:sdk A^r∣J.W.R)(hr':sdk A^r∣J.Y₀.R)
  (hm:m≤r+(n+1))(hm':m≤2+(r+r)):
  sdk A^m∣C₀.T:=by
 have h₅ (z:K):sdk A^(n+1)∣sample (aN9 A z) (label z) (slope P):=
  A.a7c Polynomial.eval_C (Root.sa2 A hq)
 have h₆ (z:K):sdk A^n∣sample (aN9 A z) (label z) (mixed P):=
  A.a7c Polynomial.eval_C (Root.mgo A hv hq)
 have hc:IsCoprime (sdk A) (J.W.aQI (aN9 A z)):=
  (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
   (fun hd=>hg (Polynomial.dvd_iff_isRoot.mp hd))
 have hZ:sdk A^(r+r)∣C₀.Z₀:=by
  apply hb.pow_left.dvd_of_dvd_mul_left
  rw[C₀.divisor]
  exact product hr hr'
 apply hc.pow_left.dvd_of_dvd_mul_left
 rw[C₀.second _ (aN9 A y),initial]
 apply dvd_sub
 · refine(pow_dvd_pow _ hm).trans (dvd_sub ?_ ?_)
   · exact dvd_mul_of_dvd_right (dvd_sub
      (product (dvd_mul_of_dvd_right hr' _) (h₅ z))
      (product (dvd_mul_of_dvd_right hr _) (h₅ y))) _
   · rw[show r+(n+1)=1+r+n by omega]
     have hd:sdk A^1∣6*J.aaE (aN9 A z) (aN9 A y)*J.g^2:=by
      rw[pow_one]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hat _) _
     exact product (product hd hr) (h₆ y)
 · exact(pow_dvd_pow _ hm').trans
    (dvd_mul_of_dvd_left (product (pow_dvd_pow_of_dvd hat 2) hZ) _)
end
/- QuartzSharedJoint -/
section
def Balance.joint:=C₀.T^2*force J.W
theorem Balance.kuJ(hat:J.At A)(hb:IsCoprime (sdk A) J.b)
  (hf:IsCoprime (sdk A) J.f)
  (hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (hq:a9b^(n+1+1)∣A.shift P)(ht:a9b^s∣A.shift (tip P))
  (hr:sdk A^r∣J.W.R)(hr':sdk A^r∣J.Y₀.R)
  (hs:s≤r+1)(hn:n≤1+s)
  (hm:m≤(r+n)*2+(n+1+1))(hm':m≤(s+(n+1))*2):
  sdk A^m∣C₀.joint:=by
 by_cases hg:J.W.amg A
 · have hd:=C₀.good hat hb hu hv hg hq ht hr hr' hs le_rfl (by omega:r+n≤1+(s+r))
   exact(pow_dvd_pow _ hm).trans (product
    (by rw[pow_mul];exact pow_dvd_pow_of_dvd hd _) (sdU J.W hu hv hg hq))
 · have hy:=back hat hb hf hg
   have hd:=C₀.bad hat hb hv hg hq (J.W.qs0 A hu hv ht hg) (J.Y₀.qs0 A hu hv ht hy)
    le_rfl (by omega:s+(n+1)≤2+(s+s))
   refine(pow_dvd_pow _ hm').trans (dvd_mul_of_dvd_left ?_ _)
   rw[pow_mul]
   exact pow_dvd_pow_of_dvd hd _
def mass(n:ℕ):=(if 2≤n then 2 else 0)+(if 3≤n then 3 else 0)+
  (if 4≤n then 3 else 0)+(if 5≤n then 4 else 0)
theorem fxU{ι:Type} [Fintype ι](q:ι→ℕ):
  ∑i,mass (q i)=2*(univ.filter fun i=>2≤q i).card +
   3*(univ.filter fun i=>3≤q i).card+3*(univ.filter fun i=>4≤q i).card +
   4*(univ.filter fun i=>5≤q i).card:=by
 simp only[mass,sum_add_distrib,←sum_filter,sum_const,smul_eq_mul,
  mul_comm 2,mul_comm 3,mul_comm 4]
theorem Balance.rUV(hat:J.At A)(hb:IsCoprime (sdk A) J.b)
  (hf:IsCoprime (sdk A) J.f)(hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (hq:a9b^n∣A.shift P):sdk A^mass n∣C₀.joint:=by
 have h₀ (h₄:4≤n):=(pow_dvd_pow _ h₄).trans hq
 have h₁ (h₄:4≤n):sdk A^1∣J.W.R:=by
  rw[pow_one];exact J.W.trace₄ A hu hv (h₀ h₄)
 have h₂ (h₄:4≤n):sdk A^1∣J.Y₀.R:=by
  rw[pow_one];exact J.Y₀.trace₄ A hu hv (h₀ h₄)
 by_cases h₅:5≤n
 · have he:mass n=12:=by unfold mass;split_ifs<;>omega
   have ht:=(pow_dvd_pow _ h₅).trans hq
   rw[he]
   exact C₀.kuJ (n:=3) hat hb hf hu hv ht (A.tip_dvd₅ hv ht)
    (h₁ (by omega)) (h₂ (by omega)) Dp Dp Dp Dp
 by_cases h₄:4≤n
 · have he:mass n=8:=by unfold mass;split_ifs<;>omega
   rw[he]
   exact C₀.kuJ (n:=2) hat hb hf hu hv (h₀ h₄)
    (A.tip_dvd₃ hv ((pow_dvd_pow _ (by decide:3≤4)).trans (h₀ h₄)))
    (h₁ h₄) (h₂ h₄) Dp Dp Dp Dp
 have h₃ (d:Poly):sdk A^0∣d:=by rw[pow_zero];exact one_dvd _
 by_cases h₃':3≤n
 · have he:mass n=5:=by unfold mass;split_ifs<;>omega
   have ht:=(pow_dvd_pow _ h₃').trans hq
   rw[he]
   exact C₀.kuJ (n:=1) hat hb hf hu hv ht
    (A.tip_dvd₃ hv ht) (h₃ _) (h₃ _) Dp Dp Dp Dp
 by_cases h₂':2≤n
 · have he:mass n=2:=by unfold mass;split_ifs<;>omega
   rw[he]
   exact C₀.kuJ (n:=0) (s:=0) hat hb hf hu hv ((pow_dvd_pow _ h₂').trans hq)
    (by rw[pow_zero];exact one_dvd _) (h₃ _) (h₃ _)
    Dp Dp Dp Dp
 · have he:mass n=0:=by unfold mass;split_ifs<;>omega
   rw[he]
   exact h₃ _
end
end
/- QuartzSharedLimit -/
section
include C₀ in
theorem Balance.limit{A:I→Frame}{q:I→ℕ}(hh:Exact A P q)
  (ha:Function.Injective fun i=>(A i).α)(hu:a7P P=4)(hv:degreeOf 1 P≤1)
  (h:J.Size a b)(hat:∀i,J.At (A i))(hb:∀i,IsCoprime (sdk (A i)) J.b)
  (hf:∀i,IsCoprime (sdk (A i)) J.f)(hfn:J.f≠0)(he:J.f.natDegree=a)
  (hn:J.tangent 0 0≠0)(hw:J.W.flow≠0):
  2*cnt q 2+3*cnt q 3+3*cnt q 4+4*cnt q 5≤8*d₀+5*(ht P-4*d₀)+6*a+2*b:=by
 have hT:=C₀.nonzero hfn hn
 rw[nTf J.W hu.le hv] at hw
 have hJ:C₀.joint≠0:=mul_ne_zero (pow_ne_zero _ hT) (right_ne_zero_of_mul hw)
 unfold cnt
 rw[←fxU]
 refine(rWk ha hJ _ (fun i=>
  C₀.rUV (hat i) (hb i) (hf i) hu.le hv (hh.acv i))).trans ?_
 have ht':=C₀.bound h (rWp hu) hfn he hT
 exact(deg_mul (deg_pow (le_refl _) 2) (sdT J.W hu hv)).trans (by omega)
end
end
end gc6
end rZc
end ajz
section
open Module
namespace a6F
open Congruence ajz.r7o Germ avX
open ajz
namespace aCN
variable(d:aCN)
/- QuartzSharedExtra -/
section
def Extra:Prop:=d.F+d.v≤area (d.B-4) (d.w-1) (d.m-1)
def offset (q : I → ℕ) := cnt q 3-(agI-cnt q 2)
theorem sdM(hm:d.Match)(he:d.Extra){i:ℕ}(hi:i≤5):
  d.F+(if 5≤ i then d.p else 0)+(if i=4 then d.p₄ else 0)+d.v ≤
  area (d.B-4) (d.w-1) (asW i d.m d.u d.l-i) +
   (if 3≤ i then d.v else 0)+(if 4≤ i then d.y else 0) +
   (if 2≤ i then d.v else 0):=by
 by_cases h:2≤ i
 · rw[if_pos h];exact Nat.add_le_add_right (d.r8L hm hi) _
 have hx:d.F+d.v≤area (d.B-4) (d.w-1) (d.m-i):=
  he.trans (a5l.nrV (by omega))
 have hn:asW i d.m d.u d.l=d.m:=by simp[asW,alt,show i≠4 by omega,show ¬ 5≤ i by omega]
 rw[hn]
 split_ifs<;>omega
theorem sdO{ι:Type} [Fintype ι](hi:Fintype.card ι=agI)(hm:d.Match)(he:d.Extra)
  {q:ι→ℕ}(hq:∀i,q i≤5):
  agI*d.F+(univ.filter fun i=>5≤q i).card*d.p +
   (univ.filter fun i=>q i=4).card*d.p₄+agI*d.v ≤
   (∑i,area (d.B-4) (d.w-1) (asW (q i) d.m d.u d.l-q i)) +
   (univ.filter fun i=>3≤q i).card*d.v +
   (univ.filter fun i=>4≤q i).card*d.y+(univ.filter fun i=>2≤q i).card*d.v:=by
 have hh:=sum_le_sum (s:=univ) fun i _=>d.sdM hm he (hq i)
 simp only[sum_add_distrib,←sum_filter,sum_const,smul_eq_mul,card_univ] at hh
 rw[hi] at hh
 exact hh
theorem sdR(hm:d.Match)(he:d.Extra){q:I→ℕ}(hq:∀i,q i≤5):
  d.sdF (cnt q 5) (quartic q)≤(d.scheme q).a8R q+offset q*d.v+cnt q 4*d.y:=by
 have hx:d.sdF (cnt q 5) (quartic q)+agI*d.v ≤
   (d.scheme q).a8R q+cnt q 3*d.v+cnt q 4*d.y+cnt q 2*d.v:=by
  simp only[sdF,Plate.small,cnt,quartic,Scheme.a8R,scheme,a6F.aXv]
  exact d.sdO (by rw[IRSProfile.card_index]) hm he hq
 have h₀:cnt q 3+cnt q 2≤offset q+agI:=by have:=nr5 q 2;unfold offset;omega
 have h₁:=Nat.mul_le_mul_right d.v h₀
 rw[add_mul,add_mul] at h₁
 omega
theorem sdP(hs:d.cfr)(hm:d.Match)(he:d.Extra)
  {q:I→ℕ}(hq:∀i,q i≤5){a H x h r:ℕ}
  (hd:d₀*d.B+x≤h+d₀+d₀)(hh:4*d₀+x≤H)
  (hb:d.ajS r a (offset q) (cnt q 4) (cnt q 5) (quartic q) x h):
  d.s*((d.scheme q).a7H+a*d.upper)+(d.s+d.B)*(quartic q*d.am5) +
   r*aAM (d.B-4) (d.w-1) (h-H)+1000000 ≤
  d.s*aAM d.B d.w h+r*((d.scheme q).a8R q+a*d.lower)+quartic q*d.auT:=by
 have hc:=r8k hs.base.1 hs.base.2.2.1 hd hh
 rw[hm.base.2.2.1,hm.base.2.2.2.1] at hc
 have hl:=pf6 d.B d.w h
 rw[hm.base.1,hm.base.2.1] at hl
 have hm':=d.sdR hm he hq
 rw[d.full hm]
 unfold ajS at hb
 linarith only[hb,Nat.mul_le_mul_left r hc,Nat.mul_le_mul_left r hm',
  Nat.mul_le_mul_left d.s hl]
end
/- QuartzSharedCoupon -/
section
theorem sdN(hs:d.cfr)(hm:d.Match)(hex:d.Extra){q:I→ℕ}
  (hq:∀i,q i≤5){a E h:ℕ}{P:Panel}
  (ha:a≤21100)(hE:2130706434≤E)(he:degreeOf 3 P≤E)
  (hH:4*d₀≤ht P)
  (hc:d.rYO a (offset q) (cnt q 4) (cnt q 5) (quartic q) (ht P-4*d₀) h):
  fits P (d.scheme q) q (d.s*E) h a d.k (a6F.fee q d.B d.w (d.s*E) d.l E):=by
 have hh:4*d₀+(ht P-4*d₀)≤ht P:=by omega
 change (d.s*E-degreeOf 3 P)*aAM (d.B-4) (d.w-1) (h-ht P) +
  (d.s*E+d.B)*(d.scheme q).a7H+Congruence.fee d.k d.w (d.s*E+d.B) a +
  a6F.fee q d.B d.w (d.s*E) d.l E <
  d.s*E*aAM d.B d.w h+(d.s*E-degreeOf 3 P-d.B)*(d.scheme q).a8R q +
  Congruence.fui d.k d.w (d.s*E-degreeOf 3 P) a
 rw[d.ae4 hm,d.kbn hm,a6F.fee,Fibre.charge,hm.rank,hm.auT]
 have hg:=Fibre.card d.B d.w 0 1 d.l
 rw[hm.rank,hm.auT,one_mul,zero_add,mul_one] at hg
 have ad3:quartic q*d.auT≤d.B*(quartic q*d.am5):=by
  rw[mul_left_comm d.B]
  exact Nat.mul_le_mul_left _ (by omega)
 exact combine hs.base.2.2.2.1 he (d.sde hs hm hq ha hE) ad3
  (d.sdP hs hm hex hq hc.1 hh hc.2.1) (d.sdP hs hm hex hq hc.1 hh hc.2.2)
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{f:a5j}{P Q:Panel}{q:I→ℕ}{z:K}
 {b v m u k l S h E μ ν:ℕ}
theorem sdQ(hs:d.cfr)(hm:d.Match)(hex:d.Extra)
  (hh:Input r g t B V F a w)(ho:Output B V F g f w t)
  (hΓ:Γ⊆t)(hg:a6B (frame r B V F w) (raw f) Γ)
  (hi:Irreducible P)(hu:a7P P=4)(hv:degreeOf 1 P=1)
  (hprofile:Exact (frame r B V F w) P q)(hz:a6K (raw f) Γ P)
  (he:degreeOf 3 P+4≤E)(hE:2130706434≤E)
  (hq:∀i,q i≤5)(hk:cnt q 5≤d.hi)(hx:ht P≤900000)
  (hfour:cnt q 4≤d.sdg)
  (hc:d.rYO a (offset q) (cnt q 4) (cnt q 5) (quartic q)
   (ht P-4*d₀) (d.altitude q a)):Γ.card≤391972*E:=by
 obtain⟨Δ,hΔ,ad3,hl,hr⟩:=d.ank hprofile hi hu.le hv he hz hk hfour
 have ha:a≤21100:=by have:=hh.lower;have:=hh.cap;omega
 have hd:=d.sdN hs hm hex hq ha hE (show degreeOf 3 P≤E by omega) (rWp hu) hc
 have ht:=aL8 hh ho (hΔ.trans hΓ) (hg.mono hΔ) hi hu hv hprofile
  (fun z hz'=>hz z (hΔ hz')) he (d.aay hs ha hE hx q) le_rfl hl hr hd
 exact(show Γ.card≤Γ.card-Δ.card+Δ.card by omega).trans
  (Plate.rate hE hs.base.2.2.2.2.2.1 hs.rate ad3 ht)
end
/- QuartzSharedSchedule -/
section
def sdY:aCN:=⟨⟨85,23,62,76,255,25,0,262144,1788,85696,1633,74612,34084,126964,30705,1127,1104,114103⟩,2,50,150,2495,2231,49,30600,24863,576⟩
theorem sd1:sdY.cfr:=by
 exact⟨by unfold Plate.cfr;decide+kernel,by decide,by decide,by decide,by decide,
  by decide,by decide,by decide,by decide⟩
theorem sd0:sdY.Match:=by
 exact⟨by unfold Plate.Match;decide+kernel,by decide+kernel,by decide+kernel,
  by decide+kernel,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem sdZ:sdY.Extra:=by unfold Extra;decide+kernel
theorem sdX{x m v n j a b:ℕ}(hb:a+891≤b)
  (hm:m≤agI)(hn:n≤agI)(hj:j≤n)(hx:n+b≤x)
  (hi:2*v+3*m+3*n+4*j≤8*d₀+5*x+6*a+2*b):
  2*agI+3*(m-(agI-v))+3*n+4*j≤8*d₀+5*x+6*a+2*b:=by
 unfold agI d₀ at *
 omega
theorem sd3{a b m n j t x h:ℕ}(ha:a≤21100)
  (hb:a+891≤b)(hb':b≤a+5588)
  (hm:m≤agI)(hn:n≤agI)(hj:j≤n)(ht:t+j=n)(hx:n+b≤x)
  (ho:d₀+3*x<agI+j+n+n)
  (hi:2*agI+3*m+3*n+4*j≤8*d₀+5*x+6*a+2*b)
  (hh:sdY.m*target+sdY.u*j+sdY.l*t+sdY.k*a ≤
   h+sdY.u*sdY.μ+sdY.l*sdY.ν):
  sdY.rYO a m n j t x h:=by
 simp only[rYO,ajS,scV,sdF,Plate.total,Plate.small,agI,
  d₀,target,sdY] at *
 have h₁:131071*85+x≤h+131071+131071:=by linarith
 by_cases hc:131071*85+x≤h
 · rw[Nat.sub_eq_zero_of_le hc,Nat.zero_sub]
   exact⟨h₁,by linarith,by linarith⟩
 have hd:(131071*85+x-h)+h=131071*85+x:=Nat.sub_add_cancel (le_of_not_ge hc)
 by_cases he:131071*85+x-h≤131071
 · rw[Nat.sub_eq_zero_of_le he]
   exact⟨h₁,by linarith,by linarith⟩
 have hf:(131071*85+x-h-131071)+131071=131071*85+x-h:=
  Nat.sub_add_cancel (le_of_not_ge he)
 exact⟨h₁,by linarith,by linarith⟩
end
end aCN
end a6F
end
namespace ajz
open avX
namespace rZc
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{P:Panel}{q:I→ℕ}{z y:K}{E:ℕ}
/- QuartzSharedRank -/
section
variable{f:a5j}
open a6F.aCN
theorem amU(h:Input r g t B V F a w)(ho:Output B V F g f w t)
  (hΓ:Γ⊆t)(hg:a6B (frame r B V F w) (raw f) Γ)
  (hi:Irreducible P)(hu:a7P P=4)(hv:degreeOf 1 P=1)
  (hh:Exact (frame r B V F w) P q)(hp:a6K (raw f) Γ P)
  (he:degreeOf 3 P+4≤E)(hE:2130706434≤E)(hq:∀i,q i≤5)
  (ht:d₀+3*(ht P-4*d₀)<cnt q 3+cnt q 5+cnt q 4+cnt q 4)
  (hn:cnt q 4+B.natDegree≤a6H.ht P-4*d₀)
  (hr:2*cnt q 2+3*cnt q 3+3*cnt q 4+4*cnt q 5 ≤
   8*d₀+5*(a6H.ht P-4*d₀)+6*a+2*B.natDegree):
  Γ.card≤391972*E:=by
 have ha:a≤21100:=by have:=h.lower;have:=h.cap;omega
 have hm:=a6F.aCN.cap (nr5 q 3) (nr5 q 4) (nr5 q 5) ht
 have hj:cnt q 5≤cnt q 4:=by have:=a6F.r7u q;omega
 have hs:=sdX (show a+891≤B.natDegree by have:=h.lower;omega) (nr5 q 3) (nr5 q 4) hj hn hr
 have hm':offset q≤agI:=(Nat.sub_le ..).trans (nr5 q 3)
 have ht':=lt_of_lt_of_le ht (Nat.add_le_add_right (Nat.add_le_add_right
  (Nat.add_le_add_right (nr5 q 3) (cnt q 5)) (cnt q 4)) (cnt q 4))
 exact sdY.sdQ sd1 sd0 sdZ h ho hΓ hg hi hu hv hh hp he hE
  hq (nr5 q 5) hm (nr5 q 4) (sd3 ha (show a+891≤B.natDegree by have:=h.lower;omega) (by have:=h.upper;omega) hm' (nr5 q 4) hj
   (a6F.r7u q) hn ht' hs (sdY.sdm q a))
theorem seh(h:Input r g t B V F a w)
  (hh:Exact (frame r B V F w) P q)(hg:a6B (frame r B V F w) (raw f) Γ)
  (hu:a7P P=4)(hv:degreeOf 1 P≤1)
  (hc:¬2*cnt q 2+3*cnt q 3+3*cnt q 4+4*cnt q 5 ≤
   8*d₀+5*(ht P-4*d₀)+6*a+2*B.natDegree)
  (hw:wedge B V F w P z y=0)(hz:z∈t)(hy:y∈t)
  (U:Root P (label z))(T:Root P (label y))(hs:T.Q=U.Q)
  (hf:U.flow≠0)(hm:sdK h P)(hd:avX.lift B∣U.R*T.R):
  (gc6.join h hs hw).tangent 0 0=0:=by
 obtain⟨C₀⟩:=(gc6.join h hs hw).balance hu.le hv (hm hz hy hw U T hs) hd
 have hf':avX.lift (F y)≠0:=by
  intro hs
  have he:=nvU (h.safe y hy) 0
  rw[hs,Polynomial.eval_zero] at he
  exact he rfl
 have he:(avX.lift (F y)).natDegree=a:=by rw[nvV,h.height y hy]
 by_contra hn
 refine hc (C₀.limit hh hg.injective hu hv (gc6.sdj h hs hw hz hy)
  (gc6.scW h hs hw) (gc6.scX h hs hw) ?_ hf' he hn hf)
 intro i
 exact(Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
  (fun hd=>nvU (h.safe y hy) i (Polynomial.dvd_iff_isRoot.mp hd))
end
/- QuartzSharedAvoid -/
section
theorem sd4{Q R:Poly}(hh:∀x:L,Q.eval x=0→R.eval x≠0):
  IsCoprime Q R:=by
 rw[←isRelPrime_iff_isCoprime]
 intro d hd hd'
 rw[Polynomial.isUnit_iff_degree_eq_zero]
 by_contra he
 obtain⟨x,hx⟩:=IsAlgClosed.exists_root d he
 have h:Polynomial.X-Polynomial.C x∣d:=Polynomial.dvd_iff_isRoot.mpr hx
 exact hh x (Polynomial.dvd_iff_isRoot.mp (h.trans hd))
  (Polynomial.dvd_iff_isRoot.mp (h.trans hd'))
theorem ac4{Q R:Poly}(hc:IsCoprime Q R){x:L}(hx:Q.eval x=0):
  R.eval x≠0:=by
 intro h
 exact Polynomial.not_isUnit_X_sub_C _
  (hc.isRelPrime (Polynomial.dvd_iff_isRoot.mpr hx) (Polynomial.dvd_iff_isRoot.mpr h))
theorem few{Q:Poly}{R:K→ Poly}(Γ:Finset K)(hn:Q≠0)
  (hc:IsCoprime Q (R z))
  (hd:∀x:L, ∃f:Poly,f.natDegree≤2∧ ∀y,f.eval (label y)=(R y).eval x):
  (Γ.filter fun y=> ¬IsCoprime Q (R y)).card≤2*Q.natDegree:=by
 let S:=Q.roots.toFinset
 let T:=fun x:L=>Γ.filter fun y=>(R y).eval x=0
 have he:(Γ.filter fun y=> ¬IsCoprime Q (R y))⊆S.biUnion T:=by
  intro y hy
  obtain⟨hy,hb⟩:=mem_filter.mp hy
  by_contra h
  apply hb
  apply sd4
  intro x hx ht
  exact h (mem_biUnion.mpr ⟨x,Multiset.mem_toFinset.mpr
   ((Polynomial.mem_roots hn).mpr hx),mem_filter.mpr ⟨hy,ht⟩⟩)
 have hl (x:L) (hx:x∈S):(T x).card≤2:=by
  obtain⟨f,hf,hh⟩:=hd x
  have hn':f≠0:=by
   intro h
   apply ac4 hc ((Polynomial.mem_roots hn).mp (Multiset.mem_toFinset.mp hx))
   rw[←hh,h,Polynomial.eval_zero]
  refine(Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hn'
   label.injective.injOn ?_).trans hf
  intro y hy
  rw[hh];exact(mem_filter.mp hy).2
 have hS:S.card≤Q.natDegree:=
  (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
 exact((card_le_card he).trans card_biUnion_le).trans
  ((sum_le_sum hl).trans (by rw[sum_const,smul_eq_mul,mul_comm];exact Nat.mul_le_mul_left _ hS))
def line(f:K→ Poly)(x:L):Poly:=
 Polynomial.C ((f 0).eval x)+Polynomial.X*Polynomial.C ((f 1-f 0).eval x)
theorem sci(f:K→ Poly)(hf:∀y,f y=f 0+Polynomial.C (label y)*(f 1-f 0))
  (x:L)(y:K):(line f x).eval (label y)=(f y).eval x:=by
 conv_rhs=>rw[hf y]
 rw[line,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X,
  Polynomial.eval_C,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C]
theorem aIn(f:K→ Poly)(x:L):(line f x).natDegree≤1:=by
 exact gc6.sdc (by simp) ((Polynomial.natDegree_mul_le).trans (by simp))
end
/- QuartzSharedTriangle -/
section
def trinomial(u v:Poly):=u^2+u*v+v^2
def triangle(D:Standard P)(F:a5j)(z y:K):=
 trinomial (avX.lift (F y)*D.N (label z)) (avX.lift (F z)*D.N (label y))
theorem nbT(D:Standard P)(h:Input r g t B V F a w)(z:K)(x:L):
  ∃f:Poly,f.natDegree≤2∧ ∀y,f.eval (label y)=(triangle D F z y).eval x:=by
 let U:=fun y=>avX.lift (F y)*D.N (label z)
 let W:=fun y=>avX.lift (F z)*D.N (label y)
 have hu (y:K):U y=U 0+Polynomial.C (label y)*(U 1-U 0):=by
  unfold U
  conv_lhs=>rw[h.affine y,map_add,map_mul,nvT,map_sub]
  change (avX.lift (F 0)+Polynomial.C (label y)*_)*_=_
  ring
 have hw (y:K):W y=W 0+Polynomial.C (label y)*(W 1-W 0):=by
  unfold W
  conv_lhs=>rw[D.affine]
  rw[show label (0:K)=0 from map_zero _,show label (1:K)=1 from map_one _]
  ring
 refine⟨trinomial (line U x) (line W x),?_,?_⟩
 · exact gc6.sdc (gc6.sdc (gc6.deg_pow (aIn U x) 2)
    (gc6.deg_mul (aIn U x) (aIn W x))) (gc6.deg_pow (aIn W x) 2)
 · intro y
   change _=(trinomial (U y) (W y)).eval x
   simp only[trinomial,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    sci _ hu,sci _ hw]
theorem sei(D:Standard P)(h:Input r g t B V F a w)
  (hz:z∈t)(hQ:avX.lift B∣D.Q)(hc:IsRelPrime D.Q (D.N (label z)))
  (Γ:Finset K):
  (Γ.filter fun y=> ¬IsCoprime (avX.lift B) (triangle D F z y)).card ≤
  2*B.natDegree:=by
 have hd:IsCoprime (avX.lift B) (D.N (label z)):=
  (isRelPrime_iff_isCoprime.mp hc).of_isCoprime_of_dvd_left hQ
 have hh:=((h.clean z hz).map avX.lift).mul_right hd
 have h₃:IsUnit (3:Poly):=by
  have hs:(3:L)≠0:=by
   change ((3:ℕ):L)≠0
   rw[Ne,CharP.cast_eq_zero_iff L K1.p];decide
  rw[←show Polynomial.C (3:L)=3 from map_ofNat _ _]
  exact(isUnit_iff_ne_zero.mpr hs).map Polynomial.C
 rw[←nvV B]
 refine few (z:=z) Γ ((map_ne_zero_iff _ lift_inj).mpr h.nonzero) ?_
  (nbT D h z)
 rw[triangle,show ∀u,trinomial u u=3*u^2 by intro u;unfold trinomial;ring]
 exact((isCoprime_zero_left.mpr h₃).of_isCoprime_of_dvd_left (dvd_zero _)).mul_right hh.pow_right
end
/- QuartzSharedFactor -/
section
namespace gc6
variable{U:Root P (label z)}{T:Root P (label y)}
theorem sd7(h:Input r g t B V F a w)(hs:T.Q=U.Q)
  (hw:wedge B V F w P z y=0)(hne:z≠y):
  IsCoprime (join h hs hw).b (join h hs hw).d:=by
 dsimp only[join]
 convert (sbl h hne).neg_right using 1
 ring
theorem seb(h:Input r g t B V F a w)(hs:T.Q=U.Q)
  (hw:wedge B V F w P z y=0)(hne:z≠y):
  avX.lift B∣U.Q:=by
 have hc:=sd7 h hs hw hne
 apply hc.dvd_of_dvd_mul_right
 change (join h hs hw).b∣(join h hs hw).W.Q*(join h hs hw).d
 rw[←gluing]
 exact dvd_mul_right _ _
theorem factors{J:gc6 P z y}(hd:IsCoprime J.b J.d)
  (ht:IsCoprime J.b (trinomial (J.up 0) (J.down 0)))(hf:J.form 0 0=0):
  J.b∣J.W.R*J.Y₀.R:=by
 have h₂:IsUnit (2:Poly):=by
  have hs:(2:L)≠0:=by
   change ((2:ℕ):L)≠0
   rw[Ne,CharP.cast_eq_zero_iff L K1.p];decide
  rw[←show Polynomial.C (2:L)=2 from map_ofNat _ _]
  exact(isUnit_iff_ne_zero.mpr hs).map Polynomial.C
 have hb:J.b∣6*J.b:=dvd_mul_left _ _
 have hh:J.b∣2*J.aaE 0 0*J.aax 0 0:=by
  have hl:J.b∣J.form 0 0:=by rw[hf];exact dvd_zero _
  unfold form at hl
  exact(dvd_add_right (dvd_sub (dvd_mul_of_dvd_left hb _) (dvd_mul_of_dvd_left hb _))).mp hl
 rw[J.sdd] at hh
 have hu:IsCoprime J.b 2:=(isCoprime_zero_left.mpr h₂).of_isCoprime_of_dvd_left (dvd_zero _)
 have hp:=(hu.mul_right hd).dvd_of_dvd_mul_left hh
 apply ht.dvd_of_dvd_mul_right
 rw[show J.W.R*J.Y₀.R*trinomial (J.up 0) (J.down 0)=J.aax 0 0 by
  unfold trinomial aax;ring]
 exact hp
theorem sdS(D:Standard P)(h:Input r g t B V F a w)(hs:T.Q=U.Q)
  (hw:wedge B V F w P z y=0)(hne:z≠y)(hz:z∈t)(hy:y∈t)
  (hu:U.N=D.N (label z))(ht:T.N=D.N (label y))
  (hc:IsCoprime (avX.lift B) (triangle D F z y))(hm:sdK h P):
  avX.lift B∣U.R*T.R:=by
 refine factors (sd7 h hs hw hne) ?_ (hm hz hy hw U T hs)
 rw[sdJ,down_zero]
 dsimp only[join]
 rw[hu,ht]
 exact hc
end gc6
end
/- QuartzSharedSet -/
section
variable{f:a5j}
def aHA(h:Input r g t B V F a w)(D:Standard P)(U:Root P (label z))
  (y:K):Prop:=
 y∈t∧z≠y∧ ∃(T:Root P (label y)) (_:T.N=D.N (label y)) (hs:T.Q=U.Q)
  (hw:wedge B V F w P z y=0),
  (gc6.join h hs hw).form 0 0=0∧(gc6.join h hs hw).tangent 0 0=0
theorem many(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (hg:a6B (frame r B V F w) (raw f) Γ)
  (hu:a7P P=4)(hv:degreeOf 1 P=1)(hb:degreeOf 0 (slope P)=3)
  (he:degreeOf 3 P+4≤E)(hE:2130706434≤E)
  (hh:Exact (frame r B V F w) P q)(hx:ht P-4*d₀≤305835)
  (hc:¬2*cnt q 2+3*cnt q 3+3*cnt q 4+4*cnt q 5 ≤
   8*d₀+5*(ht P-4*d₀)+6*a+2*B.natDegree)
  (hw:∀z∈t, ∀y∈t,wedge B V F w P z y=0)(hm:sdK h P)
  (D:Standard P)(hz:z∈Γ)(U:Root P (label z))
  (hQ:U.Q=D.Q)(hN:U.N=D.N (label z))(hf:U.flow≠0)
  (hl:391972*E<Γ.card):
  avX.lift B∣D.Q∧ ∃Δ⊆Γ,Γ.card≤Δ.card+501*E∧ ∀y∈Δ,aHA h D U y:=by
 obtain⟨Λ,hΛ,hL,hg'⟩:=keep D hg hu.le hv.le hb (by omega:degreeOf 3 P≤E) hE hx
 have hD:avX.lift B∣D.Q:=by
  obtain⟨y,hy⟩:=card_pos.mp (show 0<(Λ.erase z).card by
   by_cases ht:z∈Λ
   · rw[card_erase_of_mem ht];omega
   rw[erase_eq_of_notMem ht];omega)
  obtain⟨hne,hy⟩:=mem_erase.mp hy
  obtain⟨T,ht,_⟩:=D.sdi (hg' y hy).1
  rw[←hQ]
  exact gc6.seb h (U:=U) (T:=T) (ht.trans hQ.symm)
   (hw z (hΓ hz) y (hΓ (hΛ hy))) hne.symm
 have hu':=U.primitive
 rw[hQ,hN] at hu'
 let S:=Λ.filter fun y=>IsCoprime (avX.lift B) (triangle D F z y)
 have hS:S.card+(Λ.filter fun y=> ¬IsCoprime (avX.lift B) (triangle D F z y)).card =
   Λ.card:=card_filter_add_card_filter_not _
 have hl':=sei D h (hΓ hz) hD hu' Λ
 have hx':S.card≤(S.erase z).card+1:=by
  by_cases h:z∈S
  · rw[card_erase_of_mem h];omega
  rw[erase_eq_of_notMem h];omega
 refine⟨hD,S.erase z,Subset.trans (erase_subset ..) (Subset.trans (filter_subset ..) hΛ),
  by have:=h.cap;omega,?_⟩
 intro y hy
 obtain⟨hne,hy⟩:=mem_erase.mp hy
 obtain⟨hy,ht⟩:=mem_filter.mp hy
 obtain⟨T,hq,hn⟩:=D.sdi (hg' y hy).1
 have hs:=hq.trans hQ.symm
 have hw':=hw z (hΓ hz) y (hΓ (hΛ hy))
 have hd:=gc6.sdS D h hs hw' hne.symm (hΓ hz) (hΓ (hΛ hy)) hN hn ht hm
 exact⟨hΓ (hΛ hy),hne.symm,T,hn,hs,hw',hm (hΓ hz) (hΓ (hΛ hy)) hw' U T hs,
  seh h hh hg hu hv.le hc hw' (hΓ hz) (hΓ (hΛ hy)) U T hs hf hm hd⟩
end
end rZc
end ajz
end a6H
end a6I
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
/- QuartzSharedFixed -/
noncomputable section
namespace a6I
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
section
open Finset MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical
namespace a6H
namespace ajz
open avX
namespace rZc
section
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{P:Panel}{q:I→ℕ}{z y:K}{E:ℕ}
structure Fixed(h:Input r g t B V F a w) (E:ℕ) where
 f:a5j
 Γ:Finset K
 P:Panel
 q:I→ℕ
 out:Output B V F g f w t
 sub:Γ⊆t
 aSW:a6B (frame r B V F w) (raw f) Γ
 solves:a6K (raw f) Γ P
 irr:Irreducible P
 jet:a7P P=4
 nua:degreeOf 1 P=1
 cubic:degreeOf 0 (slope P)=3
 seed:degreeOf 3 P+4≤E
 max:∀i,q i≤5
 aNT:Exact (frame r B V F w) P q
 ordered:d₀+3*(ht P-4*d₀)<cnt q 3+cnt q 5+cnt q 4+cnt q 4
 high:5903<cnt q 4
 nAu:cnt q 4+B.natDegree≤ht P-4*d₀
 range:204717*1476+2052*min (ht P-4*d₀) 268700 <
  cnt q 3*1476+cnt q 4*1452+cnt q 5*1428
 moment:2*cnt q 3+cnt q 4+3*cnt q 5≤3*d₀+3*(ht P-4*d₀)
 flow:3*cnt q 3+cnt q 4+4*cnt q 5≤4*d₀+5*(ht P-4*d₀)
 height:32000<ht P-4*d₀
 cost:3*d₀+2*(ht P-4*d₀)+3*a+B.natDegree<2*cnt q 3+cnt q 4+2*cnt q 5
 joint:8*d₀+5*(ht P-4*d₀)+6*a+2*B.natDegree <
  2*cnt q 2+3*cnt q 3+3*cnt q 4+4*cnt q 5
 seE:∀z∈t, ∀y∈t,wedge B V F w P z y=0
 kBC:sdK h P
 sew:sba.sb1 (frame r B V F w) (raw f) Γ q E
 D:Standard P
 z:K
 aTj:z∈Γ
 U:Root P (label z)
 seL:U.Q=D.Q
 seK:U.N=D.N (label z)
 nonzero:U.I₀≠0
 force:U.flow≠0
 nul:sample (raw f z) (label z) (tip P)≠0
 denominator:avX.lift B∣D.Q
 Δ:Finset K
 subset:Δ⊆Γ
 reduction:Γ.card≤Δ.card+501*E
 pairs:∀y∈Δ,aHA h D U y
 lower:2130706434≤E
 size:391972*E<Γ.card
end
/- QuartzFixedCubic -/
section
namespace Four
variable{d:Poly}{f g:K→ Poly}{S:Finset K}{A B C D:Poly}
def L₂(A B f g:Poly):=A*f+B*g
def L₃(A B C f g:Poly):=A*f^2+B*f*g+C*g^2
def L₄(A B C D f g:Poly):=A*f^3+B*f^2*g+C*f*g^2+D*g^3
structure Spread(d:Poly) (f g:K→ Poly) (S:Finset K):Prop where
 unit:∀i∈S,IsCoprime d (f i)
 prime:∀i∈S, ∀j∈S,j≠i→IsCoprime d (f i*g j-f j*g i)
theorem Spread.mono(hs:Spread d f g S)(i:K):Spread d f g (S.erase i):=
 ⟨fun j h=>hs.unit j (mem_of_mem_erase h),fun j h k e=>
  hs.prime j (mem_of_mem_erase h) k (mem_of_mem_erase e)⟩
theorem two(hs:Spread d f g S)(hl:2≤S.card)
  (hh:∀i∈S,d∣L₂ A B (f i) (g i)):d∣A∧d∣B:=by
 obtain⟨i,hi⟩:=card_pos.mp (show 0<S.card by omega)
 obtain⟨j,hj⟩:=card_pos.mp (show 0<(S.erase i).card by rw[card_erase_of_mem hi];omega)
 obtain⟨hne,hj⟩:=mem_erase.mp hj
 constructor
 · apply(hs.prime i hi j hj hne).dvd_of_dvd_mul_left
   convert dvd_sub (dvd_mul_of_dvd_left (hh i hi) (g j))
    (dvd_mul_of_dvd_left (hh j hj) (g i)) using 1
   unfold L₂;ring
 · apply(hs.prime i hi j hj hne).dvd_of_dvd_mul_left
   convert dvd_sub (dvd_mul_of_dvd_left (hh j hj) (f i))
    (dvd_mul_of_dvd_left (hh i hi) (f j)) using 1
   unfold L₂;ring
theorem three(hs:Spread d f g S)(hl:3≤S.card)
  (hh:∀i∈S,d∣L₃ A B C (f i) (g i)):d∣B∧d∣C:=by
 obtain⟨i,hi⟩:=card_pos.mp (show 0<S.card by omega)
 have h (j) (hj:j∈S.erase i):
   d∣L₂ (B*f i+C*g i) (C*f i) (f j) (g j):=by
  obtain⟨hne,hj⟩:=mem_erase.mp hj
  apply(hs.prime i hi j hj hne).dvd_of_dvd_mul_left
  convert dvd_sub (dvd_mul_of_dvd_left (hh j hj) (f i^2))
   (dvd_mul_of_dvd_left (hh i hi) (f j^2)) using 1
  unfold L₂ L₃;ring
 obtain⟨h₁,h₂⟩:=two (hs.mono i) (by rw[card_erase_of_mem hi];omega) h
 have hc:=(hs.unit i hi).dvd_of_dvd_mul_right h₂
 exact⟨(hs.unit i hi).dvd_of_dvd_mul_right ((dvd_add_left (dvd_mul_of_dvd_left hc _)).mp h₁),hc⟩
theorem four(hs:Spread d f g S)(hl:4≤S.card)
  (hh:∀i∈S,d∣L₄ A B C D (f i) (g i)):d∣C:=by
 obtain⟨i,hi⟩:=card_pos.mp (show 0<S.card by omega)
 have h (j) (hj:j∈S.erase i):
   d∣L₃ (B*f i^2+C*f i*g i+D*g i^2) (C*f i^2+D*f i*g i) (D*f i^2)
    (f j) (g j):=by
  obtain⟨hne,hj⟩:=mem_erase.mp hj
  apply(hs.prime i hi j hj hne).dvd_of_dvd_mul_left
  convert dvd_sub (dvd_mul_of_dvd_left (hh j hj) (f i^3))
   (dvd_mul_of_dvd_left (hh i hi) (f j^3)) using 1
  unfold L₃ L₄;ring
 obtain⟨h₁,h₂⟩:=three (hs.mono i) (by rw[card_erase_of_mem hi];omega) h
 have hd:=(hs.unit i hi).pow_right.dvd_of_dvd_mul_right h₂
 apply(hs.unit i hi).pow_right.dvd_of_dvd_mul_right
 exact(dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _)).mp h₁
end Four
end
/- QuartzFixedIdentity -/
section
namespace gc6
variable{P:Panel}{z y:K}(J:gc6 P z y){a b:ℕ}
def control(b k:Poly)(U:Root P (label z))(f d:Poly):=
 Four.L₄ (6*b^2*sample 0 (label z) (slope P)) (-6*b*sample 0 (label z) (mixed P))
  (3*U.R*U.N) (-U.R*k) f d
theorem cubic{k:Poly}(hk:J.W.Q=J.b*k)(hf:J.form 0 0=0)
  (ht:J.tangent 0 0=0):
  J.Y₀.R*control J.b k J.W J.f J.d =
   J.b^2*J.W.R*(6*J.g^3*sample 0 (label y) (slope P)):=by
 have he:=J.mZQ 0 0
 rw[hf,ht,mul_zero,add_zero,mul_zero,eq_comm,mul_eq_zero] at he
 replace he:=he.resolve_left J.W.saW
 have ha:J.up 0-J.down 0=k*J.d:=by
  apply mul_left_cancel₀ J.bn
  rw[J.agree,hk,J.sdd,mul_assoc]
 unfold tangent at ht
 unfold initial at he
 have hd:J.down 0=J.up 0-k*J.d:=by linear_combination -ha
 rw[hd,J.sdJ,J.sdd] at ht he
 unfold control Four.L₄
 linear_combination he-3*J.d*ht
end gc6
end
section
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{P:Panel}{q:I→ℕ}{z y:K}{E:ℕ}
namespace Fixed
variable{h:Input r g t B V F a w}(C₀:Fixed h E)
/- QuartzFixedSpread -/
section
def aaE(y:K):Poly:=
 avX.lift (F C₀.z)*gT2 B V w y-avX.lift (F y)*gT2 B V w C₀.z
def factor(y:K):Poly:=sample 0 (label y) (crown C₀.P)/C₀.D.Q
theorem factor_eq(T:Root C₀.P (label y))(ht:T.Q=C₀.U.Q):C₀.factor y=T.R:=by
 rw[factor,←T.aGe,ht,C₀.seL]
 exact mul_div_cancel_right₀ _ C₀.D.nonzero
theorem lMU(hy:y∈C₀.Δ):C₀.factor y≠0:=by
 obtain⟨_,_,T,_,ht,_⟩:=C₀.pairs y hy
 rw[C₀.factor_eq T ht]
 exact T.saZ
theorem aNp{d:Poly}(hd:d∣avX.lift B){S:Finset K}(hs:S⊆C₀.Δ)(n:ℕ):
  Four.Spread (d^n) (fun y=>avX.lift (F y)) C₀.aaE S:=by
 have hc (y:K) (hy:y∈t):IsCoprime d (avX.lift (F y)):=
  ((h.clean y hy).map avX.lift).of_isCoprime_of_dvd_left hd
 refine⟨fun y hy=>(hc y (C₀.pairs y (hs hy)).1).pow_left,?_⟩
 intro i hi j hj hne
 have ha:=(sbl h hne).of_isCoprime_of_dvd_left hd
 have hh:=((hc C₀.z (C₀.sub C₀.aTj)).mul_right ha).pow_left (m:=n)
 convert hh using 1
 unfold aaE
 ring
theorem ses{k:Poly}(hk:C₀.U.Q=avX.lift B*k)(hy:y∈C₀.Δ):
  avX.lift B^2*C₀.U.R ∣
   C₀.factor y*gc6.control (avX.lift B) k C₀.U (avX.lift (F y)) (C₀.aaE y):=by
 obtain⟨_,_,T,_,hs,hw,hf,ht⟩:=C₀.pairs y hy
 rw[C₀.factor_eq T hs]
 exact⟨_,(gc6.join h hs hw).cubic hk hf ht⟩
end
/- QuartzFixedOrder -/
section
theorem msx{b r f l:Poly}{x:L}
  (he:f≠0)(hf:f.rootMultiplicity x<b.rootMultiplicity x)(hd:b*r∣f*l):
  (Polynomial.X-Polynomial.C x)^(r.rootMultiplicity x+1)∣l:=by
 by_cases hn:l=0
 · rw[hn];exact dvd_zero _
 have hh:=Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd (mul_ne_zero he hn) hd x
 rw[Polynomial.rootMultiplicity_mul (ne_zero_of_dvd_ne_zero (mul_ne_zero he hn) hd),
   Polynomial.rootMultiplicity_mul (mul_ne_zero he hn)] at hh
 rw[←Polynomial.le_rootMultiplicity_iff hn]
 omega
theorem sem{d:Poly}(hd:d∣avX.lift B):
  IsCoprime d (3*C₀.U.N):=by
 have hc:d∣C₀.U.Q:=hd.trans (C₀.seL.symm ▸ C₀.denominator)
 have hn:=C₀.U.primitive.isCoprime.of_isCoprime_of_dvd_left hc
 have h₃:IsUnit (3:Poly):=by
  have hs:(3:L)≠0:=by
   change ((3:ℕ):L)≠0
   rw[Ne,CharP.cast_eq_zero_iff L K1.p];decide
  rw[←show Polynomial.C (3:L)=3 from map_ofNat _ _]
  exact(isUnit_iff_ne_zero.mpr hs).map Polynomial.C
 exact((isCoprime_zero_left.mpr h₃).of_isCoprime_of_dvd_left (dvd_zero _)).mul_right hn
theorem sez{x:L}(hx:x∈(avX.lift B).roots.toFinset):
  (C₀.Δ.filter fun y=>(C₀.factor y).rootMultiplicity x <
   (avX.lift B^2).rootMultiplicity x).card≤3:=by
 let d:=Polynomial.X-Polynomial.C x
 have hb:avX.lift B≠0:=(map_ne_zero_iff _ lift_inj).mpr h.nonzero
 have hd:d∣avX.lift B:=
  Polynomial.dvd_iff_isRoot.mpr ((Polynomial.mem_roots hb).mp (Multiset.mem_toFinset.mp hx))
 let S:=C₀.Δ.filter fun y=>(C₀.factor y).rootMultiplicity x <
   (avX.lift B^2).rootMultiplicity x
 obtain⟨k,hk⟩:avX.lift B∣C₀.U.Q:=by rw[C₀.seL];exact C₀.denominator
 have hl (y:K) (hy:y∈S):
   d^(C₀.U.R.rootMultiplicity x+1)∣gc6.control (avX.lift B) k C₀.U
    (avX.lift (F y)) (C₀.aaE y):=by
  obtain⟨hy,hf⟩:=mem_filter.mp hy
  exact msx (C₀.lMU hy) hf (C₀.ses hk hy)
 by_contra hm
 have he:4≤S.card:=Nat.succ_le_of_lt (lt_of_not_ge hm)
 have hc:=Four.four (C₀.aNp hd (S:=S) (filter_subset ..) _) he hl
 apply Polynomial.pow_rootMultiplicity_not_dvd C₀.U.saZ x
 apply(C₀.sem hd).pow_left.dvd_of_dvd_mul_right
 convert hc using 1
 ring
end
/- QuartzFixedSquare -/
section
def Ω:=C₀.Δ.filter fun y=>avX.lift B^2∣C₀.factor y
theorem seD:C₀.Δ.card≤C₀.Ω.card+3*B.natDegree:=by
 let S:=(avX.lift B).roots.toFinset
 let T (x:L):=C₀.Δ.filter fun y=>(C₀.factor y).rootMultiplicity x <
   (avX.lift B^2).rootMultiplicity x
 have hb:avX.lift B≠0:=(map_ne_zero_iff _ lift_inj).mpr h.nonzero
 have he:C₀.Δ⊆C₀.Ω ∪ S.biUnion T:=by
  intro y hy
  rw[mem_union]
  by_cases hs:y∈S.biUnion T
  · exact Or.inr hs
  refine Or.inl (mem_filter.mpr ⟨hy,?_⟩)
  rw[IsAlgClosed.dvd_iff_roots_le_roots (pow_ne_zero _ hb) (C₀.lMU hy),
   Multiset.le_iff_count]
  intro x
  rw[Polynomial.count_roots,Polynomial.count_roots]
  by_cases hx:x∈S
  · exact le_of_not_gt (fun hh=>hs
     (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hy,hh⟩⟩))
  · have hh:¬ (avX.lift B^2).IsRoot x:=by
     intro he
     apply hx
     refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hb).mpr ?_)
     rw[Polynomial.IsRoot.def,Polynomial.eval_pow] at he
     exact sq_eq_zero_iff.mp he
    rw[Polynomial.rootMultiplicity_eq_zero hh]
    exact Nat.zero_le _
 have hS:S.card≤B.natDegree:=
  (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (nvV B).le)
 refine(card_le_card he).trans ((card_union_le ..).trans (Nat.add_le_add_left ?_ _))
 exact card_biUnion_le.trans ((sum_le_sum (fun x hx=>C₀.sez hx)).trans
  (by rw[sum_const,smul_eq_mul,mul_comm];exact Nat.mul_le_mul_left _ hS))
theorem aKV(hy:y∈C₀.Ω):
  ∃(T:Root C₀.P (label y)),T.Q=C₀.U.Q∧T.N=C₀.D.N (label y)∧avX.lift B^2∣T.R:=by
 obtain⟨hy,hb⟩:=mem_filter.mp hy
 obtain⟨_,_,T,hN,hQ,_⟩:=C₀.pairs y hy
 rw[C₀.factor_eq T hQ] at hb
 exact⟨T,hQ,hN,hb⟩
theorem alC:C₀.Γ.card≤C₀.Ω.card+502*E:=by
 have h₁:=C₀.seD
 have h₂:=C₀.reduction
 have h₃:=C₀.lower
 have h₄:=h.cap
 omega
end
end Fixed
end
/- QuartzFixedAll -/
section
namespace Four
variable{d:Poly}{f g:K→ Poly}{S:Finset K}{A B C D:Poly}
theorem dYc(hs:Spread d f g S)(hl:3≤S.card)
  (hh:∀i∈S,d∣L₃ A B C (f i) (g i)):d∣A∧d∣B∧d∣C:=by
 obtain⟨i,hi⟩:=card_pos.mp (show 0<S.card by omega)
 have h (j) (hj:j∈S.erase i):
   d∣L₂ (B*f i+C*g i) (C*f i) (f j) (g j):=by
  obtain⟨hne,hj⟩:=mem_erase.mp hj
  apply(hs.prime i hi j hj hne).dvd_of_dvd_mul_left
  convert dvd_sub (dvd_mul_of_dvd_left (hh j hj) (f i^2))
   (dvd_mul_of_dvd_left (hh i hi) (f j^2)) using 1
  unfold L₂ L₃;ring
 obtain⟨h₁,h₂⟩:=two (hs.mono i) (by rw[card_erase_of_mem hi];omega) h
 have hc:=(hs.unit i hi).dvd_of_dvd_mul_right h₂
 have hb:=(hs.unit i hi).dvd_of_dvd_mul_right ((dvd_add_left (dvd_mul_of_dvd_left hc _)).mp h₁)
 refine⟨?_,hb,hc⟩
 exact(hs.unit i hi).pow_right.dvd_of_dvd_mul_right ((dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hb _) _)).mp
  ((dvd_add_left (dvd_mul_of_dvd_left hc _)).mp (hh i hi)))
theorem complete(hs:Spread d f g S)(hl:4≤S.card)
  (hh:∀i∈S,d∣L₄ A B C D (f i) (g i)):d∣A∧d∣B∧d∣C∧d∣D:=by
 obtain⟨i,hi⟩:=card_pos.mp (show 0<S.card by omega)
 have h (j) (hj:j∈S.erase i):
   d∣L₃ (B*f i^2+C*f i*g i+D*g i^2) (C*f i^2+D*f i*g i) (D*f i^2)
    (f j) (g j):=by
  obtain⟨hne,hj⟩:=mem_erase.mp hj
  apply(hs.prime i hi j hj hne).dvd_of_dvd_mul_left
  convert dvd_sub (dvd_mul_of_dvd_left (hh j hj) (f i^3))
   (dvd_mul_of_dvd_left (hh i hi) (f j^3)) using 1
  unfold L₃ L₄;ring
 obtain⟨h₀,h₁,h₂⟩:=dYc (hs.mono i) (by rw[card_erase_of_mem hi];omega) h
 have hd:=(hs.unit i hi).pow_right.dvd_of_dvd_mul_right h₂
 have hc:=(hs.unit i hi).pow_right.dvd_of_dvd_mul_right
  ((dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _)).mp h₁)
 have hb:=(hs.unit i hi).pow_right.dvd_of_dvd_mul_right
  ((dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hc _) _)).mp
   ((dvd_add_left (dvd_mul_of_dvd_left hd _)).mp h₀))
 refine⟨?_,hb,hc,hd⟩
 exact(hs.unit i hi).pow_right.dvd_of_dvd_mul_right
  ((dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hb _) _)).mp
   ((dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hc _) _)).mp
    ((dvd_add_left (dvd_mul_of_dvd_left hd _)).mp (hh i hi))))
end Four
end
section
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{P:Panel}{q:I→ℕ}{z y:K}{E:ℕ}
namespace Fixed
variable{h:Input r g t B V F a w}(C₀:Fixed h E)
/- QuartzFixedPhase -/
section
def phase(y:K):Poly:=
 6*C₀.D.Q^2*sample 0 (label y) (slope C₀.P)-6*C₀.D.Q*C₀.D.N (label y) *
  sample 0 (label y) (mixed C₀.P)+2*C₀.factor y*C₀.D.N (label y)^3
theorem seH(T:Root C₀.P (label y))(ht:T.Q=C₀.U.Q)
  (hn:T.N=C₀.D.N (label y)):C₀.phase y=T.I₀:=by
 rw[phase,Root.I₀,C₀.factor_eq T ht,hn,ht,C₀.seL]
theorem scale(hy:y∈C₀.Δ):
  avX.lift (F y)^3*C₀.factor y*C₀.U.I₀ =
   avX.lift (F C₀.z)^3*C₀.U.R*C₀.phase y:=by
 obtain⟨_,_,T,hN,hs,hw,hf,_⟩:=C₀.pairs y hy
 rw[C₀.factor_eq T hs,C₀.seH T hs hN]
 exact(gc6.join h hs hw).sdD C₀.jet.le C₀.nua.le hf
theorem seJ(hy:y∈C₀.Δ):C₀.phase y≠0:=by
 have he:avX.lift (F y)≠0:=by
  intro he
  have hh:=nvU (h.safe y (C₀.pairs y hy).1) 0
  rw[he,Polynomial.eval_zero] at hh
  exact hh rfl
 have hs:=mul_ne_zero (mul_ne_zero (pow_ne_zero 3 he) (C₀.lMU hy)) C₀.nonzero
 rw[C₀.scale hy] at hs
 exact right_ne_zero_of_mul hs
theorem seG{k:Poly}(hk:C₀.U.Q=avX.lift B*k)(hy:y∈C₀.Δ):
  avX.lift B^2*C₀.U.I₀ ∣
   C₀.phase y*gc6.control (avX.lift B) k C₀.U (avX.lift (F y)) (C₀.aaE y):=by
 refine⟨6*avX.lift (F y)^3*sample 0 (label y) (slope C₀.P),?_⟩
 apply mul_left_cancel₀ (C₀.lMU hy)
 have hs:=C₀.scale hy
 obtain⟨_,_,T,hN,ht,hw,hf,ht'⟩:=C₀.pairs y hy
 have he:=(gc6.join h ht hw).cubic (k:=k) hk hf ht'
 change T.R*gc6.control (avX.lift B) k C₀.U (avX.lift (F y)) (C₀.aaE y) =
  avX.lift B^2*C₀.U.R*(6*avX.lift (F C₀.z)^3*sample 0 (label y) (slope C₀.P)) at he
 rw[←C₀.factor_eq T ht] at he
 linear_combination C₀.phase y*he-6*avX.lift B^2*sample 0 (label y) (slope C₀.P)*hs
end
/- QuartzFixedPhases -/
section
theorem seI{x:L}(hx:x∈(avX.lift B).roots.toFinset):
  (C₀.Δ.filter fun y=>(C₀.phase y).rootMultiplicity x <
   (avX.lift B^2).rootMultiplicity x).card≤3:=by
 let d:=Polynomial.X-Polynomial.C x
 have hb:avX.lift B≠0:=(map_ne_zero_iff _ lift_inj).mpr h.nonzero
 have hd:d∣avX.lift B:=
  Polynomial.dvd_iff_isRoot.mpr ((Polynomial.mem_roots hb).mp (Multiset.mem_toFinset.mp hx))
 let S:=C₀.Δ.filter fun y=>(C₀.phase y).rootMultiplicity x <
   (avX.lift B^2).rootMultiplicity x
 obtain⟨k,hk⟩:avX.lift B∣C₀.U.Q:=by rw[C₀.seL];exact C₀.denominator
 have hl (y:K) (hy:y∈S):
   d^(C₀.U.I₀.rootMultiplicity x+1)∣gc6.control (avX.lift B) k C₀.U
    (avX.lift (F y)) (C₀.aaE y):=by
  obtain⟨hy,hf⟩:=mem_filter.mp hy
  exact msx (C₀.seJ hy) hf (C₀.seG hk hy)
 by_contra hm
 have he:4≤S.card:=Nat.succ_le_of_lt (lt_of_not_ge hm)
 obtain⟨h₀,h₁,h₂,_⟩:=Four.complete (C₀.aNp hd (S:=S) (filter_subset ..) _) he hl
 have hr:d^(C₀.U.I₀.rootMultiplicity x+1)∣C₀.U.R:=by
  apply(C₀.sem hd).pow_left.dvd_of_dvd_mul_right
  convert h₂ using 1
  ring
 apply Polynomial.pow_rootMultiplicity_not_dvd C₀.nonzero x
 convert dvd_add (dvd_add (dvd_mul_of_dvd_left h₀ (k^2))
   (dvd_mul_of_dvd_left h₁ (k*C₀.U.N))) (dvd_mul_of_dvd_left hr (2*C₀.U.N^3)) using 1
 rw[Root.I₀,hk]
 ring
def Φ:=C₀.Δ.filter fun y=>avX.lift B^2∣C₀.phase y
theorem seC:C₀.Δ.card≤C₀.Φ.card+3*B.natDegree:=by
 let S:=(avX.lift B).roots.toFinset
 let T (x:L):=C₀.Δ.filter fun y=>(C₀.phase y).rootMultiplicity x <
   (avX.lift B^2).rootMultiplicity x
 have hb:avX.lift B≠0:=(map_ne_zero_iff _ lift_inj).mpr h.nonzero
 have he:C₀.Δ⊆C₀.Φ ∪ S.biUnion T:=by
  intro y hy
  rw[mem_union]
  by_cases hs:y∈S.biUnion T
  · exact Or.inr hs
  refine Or.inl (mem_filter.mpr ⟨hy,?_⟩)
  rw[IsAlgClosed.dvd_iff_roots_le_roots (pow_ne_zero _ hb) (C₀.seJ hy),
   Multiset.le_iff_count]
  intro x
  rw[Polynomial.count_roots,Polynomial.count_roots]
  by_cases hx:x∈S
  · exact le_of_not_gt (fun hh=>hs
     (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hy,hh⟩⟩))
  · have hh:¬ (avX.lift B^2).IsRoot x:=by
     intro he
     apply hx
     refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hb).mpr ?_)
     rw[Polynomial.IsRoot.def,Polynomial.eval_pow] at he
     exact sq_eq_zero_iff.mp he
    rw[Polynomial.rootMultiplicity_eq_zero hh]
    exact Nat.zero_le _
 have hS:S.card≤B.natDegree:=
  (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (nvV B).le)
 refine(card_le_card he).trans ((card_union_le ..).trans (Nat.add_le_add_left ?_ _))
 exact card_biUnion_le.trans ((sum_le_sum (fun x hx=>C₀.seI hx)).trans
  (by rw[sum_const,smul_eq_mul,mul_comm];exact Nat.mul_le_mul_left _ hS))
end
/- QuartzFixedDebit -/
section
theorem aDc{R:Poly}{n:ℕ}(hn:R≠0)(hd:avX.lift B^n∣R)
  (m:I→ℕ)(hm:∀i,gc6.sdk (frame r B V F w i)^m i∣R)
  (hs:Function.Injective fun i=>(frame r B V F w i).α)
  (hc:(i:I)→(avX.lift B).eval (frame r B V F w i).α≠0):
  (∑i,m i)+n*B.natDegree≤R.natDegree:=by
 obtain⟨S,he⟩:=hd
 have hS:=right_ne_zero_of_mul (he.symm.trans_ne hn)
 have ho:=left_ne_zero_of_mul (he.symm.trans_ne hn)
 have hm' (i:I):gc6.sdk (frame r B V F w i)^m i∣S:=by
  have h₁:IsCoprime (gc6.sdk (frame r B V F w i)) (avX.lift B):=
   (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
    (fun hd=>hc i (Polynomial.dvd_iff_isRoot.mp hd))
  exact h₁.pow.dvd_of_dvd_mul_left (he ▸ hm i)
 have ht:=rWk hs hS m hm'
 rw[he,Polynomial.natDegree_mul ho hS,Polynomial.natDegree_pow,nvV]
 omega
theorem seM:
  ∃y∈C₀.Δ, ∃(T:Root C₀.P (label y)),T.Q=C₀.U.Q∧avX.lift B^2∣T.R ∧
   avX.lift B^2∣T.I₀∧T.I₀≠0:=by
 have hu:C₀.Ω ∪ C₀.Φ⊆C₀.Δ:=union_subset (filter_subset ..) (filter_subset ..)
 have hi:0<(C₀.Ω ∩ C₀.Φ).card:=by
  have h₀:=card_le_card hu
  have h₁:=card_union_add_card_inter C₀.Ω C₀.Φ
  have h₂:=C₀.seD
  have h₃:=C₀.seC
  have h₄:=C₀.reduction
  have h₅:=C₀.lower
  have h₆:=C₀.size
  have h₇:=h.cap
  omega
 obtain⟨y,hy⟩:=card_pos.mp hi
 obtain⟨hy₁,hy₂⟩:=mem_inter.mp hy
 obtain⟨T,hT,hN,hd⟩:=C₀.aKV hy₁
 obtain⟨hy,hp⟩:=mem_filter.mp hy₂
 have hn:=C₀.seJ hy
 rw[C₀.seH T hT hN] at hp hn
 exact⟨y,hy,T,hT,hd,hp,hn⟩
theorem sex:cnt C₀.q 4+2*B.natDegree+gc6.radius C₀.U≤ht C₀.P-4*d₀:=by
 obtain⟨y,hy,T,hT,hd,_,_⟩:=C₀.seM
 have hs: ∑i,(if 4≤C₀.q i then 1 else 0)=cnt C₀.q 4:=by
  simp only[cnt,Finset.card_filter]
 have hc (i:I):gc6.sdk (frame r B V F w i)^(if 4≤C₀.q i then 1 else 0)∣T.R:=by
  split
  · rename_i hi
    rw[pow_one]
    exact T.trace₄ _ C₀.jet.le C₀.nua.le ((pow_dvd_pow _ hi).trans (C₀.aNT.acv i))
  · rw[pow_zero]
    exact one_dvd _
 have h₀:=aDc T.saZ hd _ hc C₀.aSW.injective (nvU h.agI)
 rw[hs] at h₀
 have hz:=C₀.sub C₀.aTj
 have hy':=(C₀.pairs y hy).1
 have h₁:=gc6.sdj h hT (C₀.seE C₀.z hz y hy') hz hy'
 have hf:avX.lift (F y)≠0:=by
  intro he
  have hh:=nvU (h.safe y hy') 0
  rw[he,Polynomial.eval_zero] at hh
  exact hh rfl
 have he:(avX.lift (F y)).natDegree=a:=by rw[nvV,h.height _ hy']
 exact(Nat.add_le_add_right h₀ _).trans (gc6.sea h₁ hf he)
theorem seQ:cnt C₀.q 4+3*B.natDegree≤ht C₀.P-4*d₀:=by
 have h₀:=Polynomial.natDegree_le_of_dvd C₀.denominator C₀.D.nonzero
 rw[nvV,←C₀.seL] at h₀
 have h₁:=(gc6.sd8 C₀.U).2
 have h₂:=C₀.sex
 omega
end
/- QuartzFixedMoment -/
section
open Root
theorem seB{A:I→Frame}{q:I→ℕ}(W:Root P (label z))
  (hh:Exact A P q)(hu:a7P P=4)(hv:degreeOf 1 P≤1):
  ∀i,gc6.sdk (A i)^Root.sbO (q i)∣W.test:=by
 intro i
 by_cases h₅:5≤q i
 · have he:sbO (q i)=6:=by unfold sbO;split_ifs<;>omega
   rw[he]
   exact W.sbQ (A i) hu.le hv ((pow_dvd_pow _ h₅).trans (hh.acv i))
 by_cases h₄:4≤q i
 · have he:sbO (q i)=3:=by unfold sbO;split_ifs<;>omega
   rw[he]
   exact W.test₄ (A i) hu.le hv ((pow_dvd_pow _ h₄).trans (hh.acv i))
 by_cases h₃:3≤q i
 · have he:sbO (q i)=2:=by unfold sbO;split_ifs;omega
   rw[he]
   exact W.test₃ (A i) hu.le hv ((pow_dvd_pow _ h₃).trans (hh.acv i))
 · have he:sbO (q i)=0:=by unfold sbO;split_ifs;omega
   rw[he,pow_zero]
   exact one_dvd _
theorem seF:
  2*cnt C₀.q 3+cnt C₀.q 4+3*cnt C₀.q 5+6*B.natDegree ≤
  3*d₀+3*(ht C₀.P-4*d₀):=by
 obtain⟨y,hy,T,hT,hd,hp,hn⟩:=C₀.seM
 have hh:avX.lift B^6∣T.test:=by
  rw[show 6=2*2+2 by decide,pow_add,pow_mul]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd hd _) hp
 unfold cnt
 rw[←Root.star_sum]
 exact(aDc (T.sa8 hn) hh _ (seB T C₀.aNT C₀.jet C₀.nua.le)
  C₀.aSW.injective (nvU h.agI)).trans (T.saI (rWp C₀.jet))
theorem seA{A:Frame}{n:ℕ}(W:Root P (label z))(T:Root P (label y))
  (hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (hh:a9b^n∣A.shift P)(hg:¬ W.amg A→ ¬ T.amg A):
  gc6.sdk A^charge n∣T.R^4*gc6.force W:=by
 have hd (h₀:4≤n):=(pow_dvd_pow _ h₀).trans hh
 have hr (h₀:4≤n):gc6.sdk A∣T.R:=T.trace₄ A hu hv (hd h₀)
 by_cases h₅:5≤n
 · have he:charge n=8:=by unfold charge;split_ifs<;>omega
   rw[he]
   by_cases h₀:W.amg A
   · rw[show 8=4+4 by decide,pow_add]
     exact mul_dvd_mul (pow_dvd_pow_of_dvd (hr (by omega)) _)
      (gc6.sdU W hu hv h₀ (hd (by omega)))
   have ht:=T.qs0 A hu hv (A.tip_dvd₅ hv ((pow_dvd_pow _ h₅).trans hh)) (hg h₀)
   rw[show 8=2*4 by decide,pow_mul]
   exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd ht _) _
 by_cases h₄:4≤n
 · have he:charge n=4:=by unfold charge;split_ifs<;>omega
   rw[he]
   exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (hr h₄) _) _
 by_cases h₃:3≤n
 · have he:charge n=3:=by unfold charge;split_ifs;omega
   rw[he]
   have ht:=(pow_dvd_pow _ h₃).trans hh
   by_cases h₀:W.amg A
   · exact dvd_mul_of_dvd_right (gc6.sdU W hu hv h₀ ht) _
   have hx:=T.qs0 A hu hv (A.tip_dvd₃ hv ht) (hg h₀)
   rw[pow_one] at hx
   exact(pow_dvd_pow _ (by decide:3≤4)).trans
    (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hx _) _)
 · have he:charge n=0:=by unfold charge;split_ifs;omega
   rw[he,pow_zero]
   exact one_dvd _
theorem sev:
  3*cnt C₀.q 3+cnt C₀.q 4+4*cnt C₀.q 5+8*B.natDegree ≤
  4*d₀+5*(ht C₀.P-4*d₀):=by
 obtain⟨y,hy,T,hT,hd,_,_⟩:=C₀.seM
 have hz:=C₀.sub C₀.aTj
 have hy':=(C₀.pairs y hy).1
 have hw:=C₀.seE C₀.z hz y hy'
 have h₁:=gc6.sdj h hT hw hz hy'
 have hf:avX.lift (F y)≠0:=by
  intro he
  have hh:=nvU (h.safe y hy') 0
  rw[he,Polynomial.eval_zero] at hh
  exact hh rfl
 have he:(avX.lift (F y)).natDegree=a:=by rw[nvV,h.height _ hy']
 have ht:T.R.natDegree+gc6.radius C₀.U≤ht C₀.P-4*d₀:=
  gc6.sea h₁ hf he
 have hq:=C₀.force
 rw[gc6.nTf C₀.U C₀.jet.le C₀.nua.le] at hq
 have hn:=mul_ne_zero (pow_ne_zero 4 T.saZ) (right_ne_zero_of_mul hq)
 have hh:avX.lift B^8∣T.R^4*gc6.force C₀.U:=by
  rw[show 8=2*4 by decide,pow_mul]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hd _) _
 unfold cnt
 rw[←Root.bgU]
 refine(aDc hn hh _ ?_ C₀.aSW.injective (nvU h.agI)).trans ?_
 · intro i
   refine seA C₀.U T C₀.jet.le C₀.nua.le (C₀.aNT.acv i) ?_
   have hl:IsCoprime (gc6.sdk (frame r B V F w i)) (avX.lift (F y)):=
    (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
     (fun hd=>nvU (h.safe y hy') i (Polynomial.dvd_iff_isRoot.mp hd))
   have hb:=gc6.back (gc6.scW h hT hw i) (gc6.scX h hT hw i) hl
   exact hb
 · exact(gc6.deg_mul (gc6.deg_pow (le_refl _) 4)
    (gc6.sdT C₀.U C₀.jet C₀.nua.le)).trans (by omega)
end
end Fixed
end
end rZc
end ajz
namespace Projection
open Module a6F
variable{P Q R:Panel}{d:Exp}{m n l r k:ℕ}
/- QuartzProjectGap -/
section
abbrev aj0(l r:ℕ):=Fin 5×Fin 2×Fin l×Fin r
def exp(k:ℕ)(i:aj0 l r):Exp:=
 vector i.1.val i.2.1.val i.2.2.1.val (k+i.2.2.2.val)
def block(P:Panel)(l r k:ℕ):Polynomial.degreeLT L k →ₗ[L] (aj0 l r→ L) where
 toFun a i:=(zp a.val*P).coeff (exp k i)
 map_add' a b:=by
  funext i
  simp only[Submodule.coe_add,map_add,add_mul,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,Pi.add_apply]
 map_smul' c a:=by
  funext i
  simp only[Submodule.coe_smul_of_tower,RingHom.id_apply,Pi.smul_apply]
  rw[←Polynomial.C_mul',map_mul,r7T,mul_assoc,C_mul',coeff_smul]
theorem gap(P:Panel)(hk:5*(2*(l*r))<k):
  ∃A:Polynomial L,A≠0∧A.natDegree<k ∧
   ∀i:aj0 l r,(zp A*P).coeff (exp k i)=0:=by
 have hd:finrank L (aj0 l r→ L)<finrank L (Polynomial.degreeLT L k):=by
  rw[(Polynomial.degreeLTEquiv L k).finrank_eq,finrank_pi,finrank_pi]
  simpa only[aj0,Fintype.card_prod,Fintype.card_fin] using hk
 obtain⟨a,ha,hna⟩:=Submodule.exists_mem_ne_zero_of_ne_bot
  (LinearMap.ker_ne_bot_of_finrank_lt (f:=block P l r k) hd)
 have hn:a.val≠0:=fun hh=>hna (Subtype.ext hh)
 exact⟨a.val,hn,(Polynomial.natDegree_lt_iff_degree_lt hn).mpr
  (Polynomial.mem_degreeLT.mp a.property),fun i=>congrFun (LinearMap.mem_ker.mp ha) i⟩
theorem seT{A:Polynomial L}(ha:A≠0):zp A≠0:=by
 intro he
 apply ha
 apply Polynomial.funext
 intro z
 have hx:=r7E 0 0 z A
 rw[he,map_zero] at hx
 rw[Polynomial.eval_zero]
 exact Polynomial.C_eq_zero.mp hx.symm
theorem seS(A:Polynomial L):
  a7P (zp A)=0∧degreeOf 1 (zp A)=0∧ht (zp A)=0:=by
 refine⟨r7W _,Nat.eq_zero_of_le_zero ((a7h _).trans (r7W A).le),?_⟩
 exact r7X _ Dp _
theorem blank(hu:a7P P≤4)(hv:degreeOf 1 P≤1)(hl:ht P<l)
  {A:Polynomial L}(hc:∀i:aj0 l r,(zp A*P).coeff (exp k i)=0)
  (hd:d∈(zp A*P).support):d 3<k∨k+r≤d 3:=by
 by_contra! he
 obtain⟨h₀,h₁,h₂⟩:=seS A
 have h₃:=(le_degreeOf_of_mem_support 0 hd).trans ((nqx _).trans
  (show a7P (zp A*P)≤4 from (weightedTotalDegree_mul_le ..).trans
   (show a7P (zp A)+a7P P≤4 by omega)))
 have h₄:=(le_degreeOf_of_mem_support 1 hd).trans ((degreeOf_mul_le ..).trans
  (show degreeOf 1 (zp A)+degreeOf 1 P≤1 by omega))
 have h₅:=(nqQ hd).trans_lt ((weightedTotalDegree_mul_le ..).trans_lt
  (show ht (zp A)+ht P<l by omega))
 unfold grade at h₅
 let i:aj0 l r:=
  (⟨d 0,by omega⟩,⟨d 1,by omega⟩,⟨d 2,by omega⟩,⟨d 3-k,by omega⟩)
 have ei:exp k i=d:=by
  dsimp only[exp,i]
  rw[Nat.add_sub_of_le he.1,←r7m d]
 exact(mem_support_iff.mp hd) (ei ▸ hc i)
end
/- QuartzProjectCut -/
section
def part(P:Panel)(s:Exp→ Prop):Panel:=
 ∑d∈P.support.filter s,monomial d (P.coeff d)
theorem seO{s:Exp→ Prop}(hd:d∈(part P s).support):d∈P.support∧s d:=by
 obtain⟨e,he,hm⟩:=mem_biUnion.mp (support_sum hd)
 rw[support_monomial] at hm
 split at hm
 · exact(notMem_empty _ hm).elim
 · rw[mem_singleton.mp hm]
   exact mem_filter.mp he
theorem parts(P:Panel)(s:Exp→ Prop):
  P=part P s+part P (fun d=> ¬ s d):=by
 rw[part,part,sum_filter_add_sum_filter_not]
 exact P.as_sum
theorem seR:nrS^n∣P↔ ∀d∈P.support,n≤d 3:=by
 constructor
 · rintro ⟨Q,rfl⟩ d hd
   obtain⟨a,ha,b,_,rfl⟩:=Finset.mem_add.mp (support_mul _ _ hd)
   rw[nrS,X_pow_eq_monomial,support_monomial,ite_eq_right one_ne_zero,mem_singleton] at ha
   rw[ha,Finsupp.add_apply,Finsupp.single_eq_same]
   exact Nat.le_add_right ..
 · intro h
   rw[P.as_sum]
   refine Finset.dvd_sum fun d hd=> ?_
   rw[nq7]
   exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (pow_dvd_pow _ (h d hd)) _) _
theorem seU(hk:0<k):
  degreeOf 3 (part P (fun d=>d 3<k))<k:=by
 have h:degreeOf 3 (part P (fun d=>d 3<k))≤k-1:=by
  apply degreeOf_le_iff.mpr
  intro d hd
  have hd':d 3<k:=(seO hd).2
  omega
 omega
theorem seP(hs:Q.support⊆P.support):
  ht Q≤ht P∧a7P Q≤a7P P∧degreeOf 1 Q≤degreeOf 1 P ∧
  degreeOf 3 Q≤degreeOf 3 P:=by
 exact⟨lcN.mpr fun _ hd=>nqQ (hs hd),nqS.mpr fun _ hd=>a7Q (hs hd),
  degreeOf_le_iff.mpr fun _ hd=>le_degreeOf_of_mem_support _ (hs hd),
  degreeOf_le_iff.mpr fun _ hd=>le_degreeOf_of_mem_support _ (hs hd)⟩
theorem cut(hk:0<k)(hb:∀d∈P.support,d 3<k∨k+r≤d 3):
  ∃R Q,P=R+nrS^(k+r)*Q∧degreeOf 3 R<k ∧
  R.support⊆P.support∧(nrS^(k+r)*Q).support⊆P.support:=by
 let s:=fun d:Exp=>d 3<k
 have hh:nrS^(k+r)∣part P (fun d=> ¬ s d):=by
  refine seR.mpr fun d hd=> ?_
  exact(hb d (seO hd).1).resolve_left (seO hd).2
 obtain⟨Q,hQ⟩:=hh
 refine⟨part P s,Q,?_,seU hk,fun _ hd=>(seO hd).1,?_⟩
 · rw[←hQ]
   exact parts _ _
 rw[←hQ]
 exact fun _ hd=>(seO hd).1
end
/- QuartzProjectContact -/
section
theorem seN(P:Panel):degreeOf 3 (scale P)≤degreeOf 3 P:=by
 rw[←weightedTotalDegree_piSingle]
 unfold scale
 apply nrQ
 intro d hd
 let w:Fin 4→ℕ:=Pi.single 3 1
 have hs:weightedTotalDegree w (a9b*nrN)≤0:=by
  refine(weightedTotalDegree_mul_le ..).trans ?_
  rw[nrR,nrR]
  decide
 have hv:weightedTotalDegree w (nrN+a9b*nrO)≤0:=by
  refine(nrP ..).trans (max_le ?_ ((weightedTotalDegree_mul_le ..).trans ?_))
  · rw[nrR];decide
  · rw[nrR,nrR];decide
 change d 0*weightedTotalDegree w (a9b*nrN)+d 1*weightedTotalDegree w (nrN+a9b*nrO) +
  d 2*weightedTotalDegree w a9b+d 3*weightedTotalDegree w nrS≤degreeOf 3 P
 rw[Nat.eq_zero_of_le_zero hs,Nat.eq_zero_of_le_zero hv,nrR,nrR]
 simpa[w] using (le_degreeOf_of_mem_support 3 hd)
theorem seu(hn:a9b^n∣P+nrS^k*Q)(he:degreeOf 3 P<k):
  a9b^n∣Q:=by
 have hh:a9b^n∣nrS^k*Q:=by
  refine a7r.mpr fun d hd=> ?_
  have hm:d∉P.support:=fun hh=>he.not_ge
   ((seR.mp (dvd_mul_right ..) _ hd).trans (le_degreeOf_of_mem_support 3 hh))
  apply a7r.mp hn
  rw[add_comm]
  exact support_sdiff_support_subset_support_add _ _ (mem_sdiff.mpr ⟨hd,hm⟩)
 have hz:¬ a9b^(0+1)∣nrS^k:=by
  rw[pow_one]
  intro hd
  have h:=dXP 2 hd (pow_ne_zero k (X_ne_zero _))
  rw[a9b,nrS,degreeOf_X_self,degreeOf_pow_eq _ _ _ (X_ne_zero _)] at h
  simp[degreeOf_X] at h
 exact nqF (n:=0) (m:=n) (by rw[pow_zero];exact one_dvd _) hz hh
theorem sey{b:Polynomial L}(h:zp b*P=R+nrS^(k+4)*Q)
  (he:degreeOf 3 R<k)(hj:a7P R≤4)(A:Frame)
  (hd:a9b^n∣A.shift P):a9b^n∣A.shift Q:=by
 have hh:=congrArg A.shift h
 rw[map_mul,map_add,map_mul,map_pow,A.nrG] at hh
 have hl:=dvd_mul_of_dvd_right hd (A.shift (zp b))
 rw[hh] at hl
 refine seu hl ?_
 rw[A.a8O]
 exact(seN _).trans_lt ((A.a8j _).trans_lt (by omega))
end
/- QuartzProjectLaw -/
section
structure sej(P:Panel) where
 Q:Panel
 independent:¬ P∣Q
 jet:a7P Q≤4
 slope:degreeOf 1 Q≤1
 seed:degreeOf 3 Q<degreeOf 3 P
 height:ht Q≤ht P
 adO:∀(A:Frame) (n:ℕ),a9b^n∣A.shift P→a9b^n∣A.shift Q
theorem sek(hn:P≠0)(hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (hh:ht P<900001)(he:40000004≤degreeOf 3 P):
  Nonempty (sej P):=by
 obtain⟨b,hb,hl,hg⟩:=gap P (l:=900001) (r:=4) (k:=40000000) Dp
 have h₀:zp b*P≠0:=mul_ne_zero (seT hb) hn
 have hd:∀d∈(zp b*P).support,d 3<40000000∨40000000+4≤d 3:=fun _=>blank hu hv hh hg
 obtain⟨R,Q,hq,hR,h₁,h₂⟩:=cut (by decide:0<40000000) hd
 obtain⟨hr,hr',hrv,hrs⟩:=seP h₁
 obtain⟨htt,hj,hv',hs⟩:=seP h₂
 obtain⟨h₃,h₄,h₅⟩:=seS b
 have hj':a7P (zp b*P)=a7P P:=by
  rw[a7P,weightedTotalDegree_mul _ _ _ (seT hb) hn,show weightedTotalDegree _ (zp b)=0 from h₃,zero_add]
  rfl
 have ht':ht (zp b*P)=ht P:=by
  rw[ht,weightedTotalDegree_mul _ _ _ (seT hb) hn,show weightedTotalDegree _ (zp b)=0 from h₅,zero_add]
  rfl
 have hQ:Q≠0:=by
  intro hz
  rw[hz,mul_zero,add_zero] at hq
  rw[←hq,degreeOf_mul_eq (seT hb) hn] at hR
  omega
 have hd':degreeOf 3 Q<degreeOf 3 P:=by
  rw[degreeOf_mul_eq (pow_ne_zero _ (X_ne_zero _)) hQ,degreeOf_mul_eq (seT hb) hn,
   degreeOf_pow_eq _ _ _ (X_ne_zero _),degreeOf_X_self] at hs
  have hs':=r7V b
  omega
 have hpn:nrS^(40000000+4)*Q≠0:=mul_ne_zero (pow_ne_zero _ (X_ne_zero _)) hQ
 refine⟨⟨Q,fun hd=>hd'.not_ge (dXP 3 hd hQ),?_,?_,hd',?_,?_⟩⟩
 · have hs:a7P Q≤a7P (nrS^(40000000+4)*Q):=by
    rw[a7P,a7P,weightedTotalDegree_mul _ _ _ (pow_ne_zero _ (X_ne_zero _)) hQ]
    exact Nat.le_add_left _ _
   exact hs.trans (hj.trans (hj'.le.trans hu))
 · exact(dXP 1 (dvd_mul_left ..) hpn).trans
    (hv'.trans ((degreeOf_mul_le ..).trans (by omega)))
 · have hs:ht Q≤ht (nrS^(40000000+4)*Q):=by
    rw[ht,ht,weightedTotalDegree_mul _ _ _ (pow_ne_zero _ (X_ne_zero _)) hQ]
    exact Nat.le_add_left _ _
   exact hs.trans (htt.trans ht'.le)
 · exact fun A _=>sey hq hR (hr'.trans (hj'.le.trans hu)) A
end
end Projection
end a6H
end
/- QuartzIntersect -/
section
open MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical Polynomial
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{H J:Law}{i:Fin 4}{d:nqc}{x y u v s q D E:ℕ}
theorem Input.pair(h:Input r g t B V F a w)(hΓ:Γ⊆t)(hir:Irreducible H)
  (hv:degreeOf 1 H=1)(hw:degreeOf 1 J≤1)(hnd:¬ H∣J)
  (hx:jetDegree H≤x)(hy:jetDegree J≤y)
  (hp:1≤x)(hq:1≤y)(hD:x+y-1≤D)(hlo:2≤D)(hhi:D≤448)
  (hm:degreeOf 2 H+degreeOf 2 J<p)(he:a8L H+a8L J≤E)
  (hH:a6y g Γ H)(hJ:a6y g Γ J):
  10000*Γ.card≤10000*D+10000*E+89000*(D-1)*E:=
 h.h5F hΓ (nqL hir hv hnd) ((nqJ hx hy hp hq).trans hD)
  (nqM hv.le hw) ((nqI H J 2).trans_lt hm)
  ((nqK H J).trans he) hlo hhi (nqH hH hJ)
theorem Input.sen(h:Input r g t B V F a w)(hΓ:Γ⊆t)(hir:Irreducible H)
  (hv:degreeOf 1 H=1)(hp:0<degreeOf i H)(hq:degreeOf i H<p)
  (hx:jetDegree H≤x)(hlo:2≤x)(hhi:x≤224)
  (hm:2*degreeOf 2 H<p)(he:a8L H≤E)
  (hH:a6y g Γ H)(hJ:a6y g Γ (pderiv i H)):
  10000*Γ.card≤10000*(2*x-1)+10000*(2*E)+89000*(2*x-2)*(2*E):=by
 rw[show 2*x-2=(2*x-1)-1 by omega]
 refine h.pair hΓ hir hv ((degreeOf_pderiv_le ..).trans hv.le) (nri hp hq)
  hx ((nqU ..).trans hx) (by omega) (by omega) (by omega)
  (by omega) (by omega) ?_ ?_ hH hJ
 · have:=degreeOf_pderiv_le i 2 H
   omega
 · have h':a8L (pderiv i H)≤a8L H:=
    Nat.add_le_add (degreeOf_pderiv_le ..) (Nat.mul_le_mul_left _ (degreeOf_pderiv_le ..))
   omega
theorem Input.ser(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (hir:Irreducible H)(hv:degreeOf 1 H=1)
  (hp:0<degreeOf i H)(hq:degreeOf i H<p)
  (hx:jetDegree H≤6)(hm:degreeOf 2 H≤30000)(he:degreeOf 3 H≤30)
  (hH:a6y g Γ H)(hJ:a6y g Γ (pderiv i H)):
  Γ.card≤12*10^12:=by
 have h':=h.sen hΓ hir hv hp hq hx Dp Dp
  (by unfold a6J.a6M.p;omega) (E:=30000+p*30)
  (Nat.add_le_add hm (Nat.mul_le_mul_left _ he)) hH hJ
 unfold a6J.a6M.p at h'
 omega
theorem Input.seo(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (hv:degreeOf 1 H=1)(hx:jetDegree H≤x)(hlo:2≤D)
  (hhi:D≤448)(hx':x≤D+1)(hm:degreeOf 2 H<p)(he:a8L H≤E)
  (hJ:a6y g Γ (pderiv 1 H)):
  10000*Γ.card≤10000*D+10000*E+89000*(D-1)*E:=by
 refine h.h5F hΓ (nrh (i:=1) (by omega) (by rw[hv];decide))
  ((nrI H).trans (by omega)) (nrJ hv.le)
  ((degreeOf_pderiv_le ..).trans_lt hm) ?_ hlo hhi hJ
 exact(Nat.add_le_add (degreeOf_pderiv_le ..)
  (Nat.mul_le_mul_left _ (degreeOf_pderiv_le ..))).trans he
end
/- QuartzProjectShort -/
section
open Finset MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical
namespace a6H
namespace ajz
open avX
namespace rZc
variable{H:Law}{f:a5j}
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{P:Panel}{q:I→ℕ}{z y:K}{E:ℕ}
theorem lAN(h:Input r g t B V F a w)(ho:Output B V F g f w t)
  (hΓ:Γ⊆t)(hh:Irreducible H)(hv:degreeOf 1 H=1)
  (hw:0<degreeOf 3 H)(hu:jetDegree H≤4)
  (ha:degreeOf 2 H≤450000)(hs:a8L H≤E)
  (he:2130706434≤E)(hc:a6y g Γ H)
  (hn:P≠0)(hv':degreeOf 1 P≤1)
  (hj:a7P P≤4)(hm:degreeOf 3 P<1000000000)
  (hf:a6K (raw f) Γ P):Γ.card≤110*E:=by
 have ht:=a6Q h ho
 have hb:=ht.toBase
 have hl:=hb.a6R
 let J:=(dQK B V F w).map2.lift (a7P P+degreeOf 1 P) P
 have hd:degreeOf 3 J≤1000000004:=
  (hb.nvj ht.a7i ht.a7j ht.a7k _ P).trans (by omega)
 have hvJ:=(place_deg₁ J).trans ((hl.slope _ P).trans hv')
 have huJ:=(nvZ J).trans ((hl.jet _ P).trans hj)
 have hsJ:=(dYw J).trans hd
 have hnd:¬ H∣place J:=by
  intro hd
  obtain⟨Q,hQ⟩:=hd
  have hn':place J≠0:=nv0 (hb.a7Y hn le_rfl)
  have hs':degreeOf 3 H≤degreeOf 3 (place J):=by
   rw[hQ] at hn' ⊢
   rw[degreeOf_mul_eq hh.ne_zero (right_ne_zero_of_mul hn')]
   exact Nat.le_add_right ..
  rw[place_deg₃] at hs'
  omega
 have hd':degreeOf 2 H+degreeOf 2 (place J)<p:=by
  unfold a8L at hsJ
  unfold a6J.a6M.p
  omega
 have hc':=h.pair hΓ hh hv hvJ hnd hu huJ (D:=7) (E:=2*E)
  Dp Dp Dp Dp Dp hd'
  (by omega) hc (nvX (ht.back hΓ hf))
 omega
def fzA(h:Input r g t B V F a w)(E:ℕ):Prop:=
 ∀C:Fixed h E,1000000000≤degreeOf 3 C.P→False
theorem Fixed.long{h:Input r g t B V F a w}(C:Fixed h E)
  (hs:1000000000≤degreeOf 3 C.P):Nonempty (Projection.sej C.P):=by
 refine Projection.sek C.irr.ne_zero C.jet.le C.nua.le ?_ (by omega)
 have ht:=C.ordered
 have ht₁:=nr5 C.q 3
 have ht₂:=nr5 C.q 4
 have ht₃:=nr5 C.q 5
 unfold agI d₀ at *
 omega
end rZc
end ajz
end a6H
end
end a6I
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
/- QuartzProjectLoan -/
noncomputable section
namespace a6I
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open Finset MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical
namespace a6H
section
namespace Projection
open Module a6F
variable{P Q R:Panel}{d:Exp}{m n l r k:ℕ}
variable{A:I→Frame}{f:K→ Polynomial L}{Γ:Finset K}{E:ℕ}
def anJ(A:I→Frame)(P:Panel)(u:Polynomial L)(z:L)(m:I→ℕ):Prop:=
 ∀i, ∃D:Frame,D.α=(A i).α∧D.hit u z∧a9b^(m i)∣D.shift P
def seX(A:I→Frame)(P:Panel)(u:Polynomial L)(z:L):Prop:=
 ∀(m:I→ℕ),anJ A P u z m→ ∑i,m i≤ht P
theorem sej.se4(J:sej P)(hg:a6B A f Γ){z:K}(hz:z∈Γ)
  (hn:sample (f z) (label z) J.Q≠0):seX A P (f z) (label z):=by
 intro m hm
 refine(a7o hg.injective (hg.degree z hz) hn m ?_).trans J.height
 intro i
 obtain⟨D,hd,hu,hh⟩:=hm i
 rw[←hd]
 exact D.a7c hu (J.adO D _ hh)
theorem sej.charge(J:sej P)(hg:a6B A f Γ)(hi:Irreducible P)
  (hu:a7P P=4)(hv:degreeOf 1 P=1)(hp:a6K f Γ P)
  (he:degreeOf 3 P≤E)(hE:2130706434≤E):
  ∃Δ⊆Γ,Γ.card≤Δ.card+109*E∧ ∀z∈Δ,seX A P (f z) (label z):=by
 let Ω:=Γ.filter fun z=>sample (f z) (label z) J.Q=0
 let Δ:=Γ.filter fun z=> ¬sample (f z) (label z) J.Q=0
 have hΩ:Ω⊆Γ:=filter_subset ..
 have hΔ:Δ⊆Γ:=filter_subset ..
 have hs:Ω.card+Δ.card=Γ.card:=card_filter_add_card_filter_not _
 refine⟨Δ,hΔ,?_,fun z hz=>J.se4 hg (hΔ hz) (mem_filter.mp hz).2⟩
 have hd:=(ntr P J.slope).trans
  (Nat.add_le_add (J.seed.le.trans he) (Nat.mul_le_mul_left _ he))
 have hc:=hg.values hΩ (ntq hi hv J.slope J.independent)
  (ntp hv.le _ _) (cancel_degree₄ hu.le J.jet J.slope) hd
  (by decide) (by decide) (fun z hz=>
    nts J.slope (hp z (hΩ hz)) (mem_filter.mp hz).2)
 omega
theorem anJ.zero(A:Frame)(P:Panel)(u:Polynomial L)(z:L):
  ∃D:Frame,D.α=A.α∧D.hit u z∧a9b^0∣D.shift P:=by
 exact⟨⟨A.α,u.eval A.α,0⟩,rfl,by simp[Frame.hit,Frame.c],by rw[pow_zero];exact one_dvd _⟩
end Projection
end
namespace seV
open ajz ajz.r7o Germ
variable{P Q:Panel}{A D:Frame}{z:L}{n:ℕ}
/- QuartzAlternateOrder -/
section
structure Branch(P:Panel) (A D:Frame):Prop where
 ready:dcu (A.move P)
 auP:D.α=A.α
 root:∀z:L,(top (A.move P)).eval z*(D.c z-A.c z)=(line (A.move P)).eval z
 active:line (A.move P)≠0
theorem Branch.hit(b:Branch P A D){u:Polynomial L}
  (hs:sample u z P=0)(hm:¬ A.hit u z)(hn:(line (A.move P)).eval z≠0):
  D.hit u z:=by
 have ht:=r7N b.ready hs hm
 have he:=left_ne_zero_of_mul (ht.trans_ne hn)
 rw[Frame.hit,b.auP]
 exact sub_left_inj.mp (mul_left_cancel₀ he (ht.trans (b.root z).symm))
theorem Branch.aNd(b:Branch P A D)(h:a9b^(n+1+1)∣D.shift P)
  (hn:(line (A.move P)).eval z≠0):
  (line (A.move P)).eval z +
   ((line (A.move P)).eval z+(aNz (A.move P)).eval z*(D.c z-A.c z))*
    ((n:L)+1)=0:=by
 let v:=Polynomial.C (D.c z)
 let u:=v+(Polynomial.X-Polynomial.C D.α)^(n+1)
 have hu:D.hit u z:=by simp[Frame.hit,u,v]
 have hv:D.hit v z:=Polynomial.eval_C
 have hs:=Root.translate (D.a7c hu h)
 have ht:=Root.translate (D.a7c hv h)
 rw[b.auP,←aCr A] at hs ht
 have hd:delta A u z-delta A v z=Polynomial.X^(n+1)*1:=by
  rw[delta,delta,sub_sub_sub_cancel_right,←map_sub,show u-v=_ from add_sub_cancel_left ..,
   Polynomial.taylor_pow,b.auP,Polynomial.taylor_X_sub_C,mul_one]
 have h₀:(delta A u z).eval 0=D.c z-A.c z:=by
  rw[r7v,←b.auP,show u.eval D.α=D.c z from hu]
 have hl:=b.root z
 rw[←h₀] at hl
 have hx:=scp b.ready hd hs ht (right_ne_zero_of_mul (hl.trans_ne hn))
  (by simp) hl
 rw[mul_comm,hl,h₀] at hx
 exact hx
theorem Branch.upper(b:Branch P A D):¬ a9b^3∣D.shift P:=by
 intro h
 obtain⟨z,hz⟩:∃z:L,(line (A.move P)).eval z≠0:=by
  by_contra! h
  exact b.active (Polynomial.funext fun z=>by rw[h,Polynomial.eval_zero])
 have h₀:=b.aNd (n:=0) ((pow_dvd_pow _ (by decide:2≤3)).trans h) hz
 have h₁:=b.aNd (n:=1) h hz
 push_cast at h₀ h₁
 apply hz
 linear_combination 2*h₀-h₁
end
/- QuartzAlternate -/
section
def zeroX:Panel →ₐ[L] Panel:=bind₁ ![nrN,nrO,0,nrS]
theorem remainder(P:Panel):a9b∣P-zeroX P:=by
 induction P using MvPolynomial.induction_on with
 | C a=>simp[zeroX]
 | add P Q hp hq=>
  rw[map_add,add_sub_add_comm]
  exact dvd_add hp hq
 | mul_X P i hp=>
  rw[map_mul]
  have ht:a9b∣MvPolynomial.X i-zeroX (MvPolynomial.X i):=by
   fin_cases i<;>simp[zeroX,nrN,nrO,a9b,nrS]
  rw[show P*MvPolynomial.X i-zeroX P*zeroX (MvPolynomial.X i) =
   (P-zeroX P)*MvPolynomial.X i+zeroX P*(MvPolynomial.X i-zeroX (MvPolynomial.X i)) by ring]
  exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right ht _)
theorem Branch.translate(b:Branch P A D)(u:Fin 4→ L):
  eval u (zeroX (D.shift P)) =
   (insert (Polynomial.C (D.c (u 3)-A.c (u 3))) (Polynomial.C (u 0))
    (u 3) (A.move P)).eval 0:=by
 let l:=((eval u).comp zeroX.toRingHom).comp D.shift.toRingHom
 let r:=((Polynomial.evalRingHom 0).comp
  (insert (Polynomial.C (D.c (u 3)-A.c (u 3))) (Polynomial.C (u 0)) (u 3))).comp A.move.toRingHom
 have he:l=r:=by
  apply ringHom_ext
  · intro a
    simp[l,r,zeroX,nsr]
  · intro i
    fin_cases i
    · change eval u (zeroX (D.shift nrN)) =
       (insert _ _ _ (A.move nrN)).eval 0
      rw[Frame.nrc,map_add,nss,Frame.nsv,Frame.nrE,
       Frame.center,Frame.c,Frame.c]
      simp[zeroX,nrN,nrO,a9b,nrS]
    · change eval u (zeroX (D.shift nrO)) =
       (insert _ _ _ (A.move nrO)).eval 0
      rw[Frame.l5Q,nst,Frame.shift_v]
      simp[zeroX,nrN,nrO,a9b,nrS]
    · change eval u (zeroX (D.shift a9b)) =
       (insert _ _ _ (A.move a9b)).eval 0
      rw[Frame.nre,map_add,a7O,nsr,Frame.nrF,b.auP]
      simp[zeroX,nrN,nrO,a9b,nrS]
    · change eval u (zeroX (D.shift nrS)) =
       (insert _ _ _ (A.move nrS)).eval 0
      rw[Frame.nrf,nsu,Frame.nrG]
      simp[zeroX,nrN,nrO,a9b,nrS]
 exact DFunLike.congr_fun he P
theorem Branch.lower(b:Branch P A D):a9b^1∣D.shift P:=by
 have hh:zeroX (D.shift P)=0:=by
  apply MvPolynomial.funext
  intro u
  rw[b.translate,b.ready.value,Polynomial.eval_C,b.root,sub_self,mul_zero,map_zero]
 have hr:=remainder (D.shift P)
 rwa[pow_one,←sub_zero (D.shift P),←hh]
theorem Branch.exact(b:Branch P A D):
  ∃n,1≤n∧n≤2∧a9b^n∣D.shift P∧ ¬ a9b^(n+1)∣D.shift P:=by
 by_cases h:a9b^2∣D.shift P
 · exact⟨2,by decide,by decide,h,b.upper⟩
 · exact⟨1,by decide,by decide,b.lower,h⟩
end
/- QuartzAlternateLine -/
section
theorem leading(W:Root P z)(hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (ht:a9b^4∣A.shift P)(h:dcu (A.move P)):
  W.R.derivative.eval A.α*W.Q.eval A.α=6*(aNz (A.move P)).eval z ∧
  W.R.derivative.eval A.α*W.N.eval A.α =
    2*(line (A.move P)).eval z-6*(aNz (A.move P)).eval z*A.c z:=by
 have hr:W.R.eval A.α=0:=Polynomial.dvd_iff_isRoot.mp (W.trace₄ A hu hv ht)
 have he (u:Polynomial L):=scC W hu hv h u
 simp only[W.line hu hv,Polynomial.derivative_mul,Polynomial.eval_add,Polynomial.eval_mul,
  hr,zero_mul,add_zero,Root.aQI] at he
 have h₀:=he 0
 have h₁:=he 1
 rw[Polynomial.eval_zero] at h₀
 rw[Polynomial.eval_one] at h₁
 constructor
 · linear_combination h₁-h₀
 · linear_combination h₀
theorem fits(W:Root P z)(hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (ht:a9b^4∣A.shift P)(h:dcu (A.move P)):
  W.Q.eval A.α*(line (A.move P)).eval z =
   3*(aNz (A.move P)).eval z*(W.N.eval A.α+W.Q.eval A.α*A.c z):=by
 obtain⟨h₁,h₂⟩:=leading W hu hv ht h
 apply mul_left_cancel₀ Rigid.r9t
 linear_combination W.N.eval A.α*h₁-W.Q.eval A.α*h₂
theorem se5{Δ:Finset K}{s:Polynomial L}
  (hh:s.natDegree<Δ.card)(hs:∀y∈Δ,s.eval (label y)=0):s=0:=by
 by_contra hn
 have hd:Δ.image label⊆s.roots.toFinset:=by
  intro y hy
  obtain⟨x,hx,rfl⟩:=mem_image.mp hy
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hn).mpr (hs _ hx))
 have hc:=(card_le_card hd).trans ((Multiset.toFinset_card_le _).trans
  (Polynomial.card_roots' s))
 rw[card_image_of_injective _ label.injective] at hc
 exact hh.not_ge hc
end
/- QuartzAlternateFixed -/
section
open ajz.rZc (Fixed)
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{h:Input r g t B V F a w}{E:ℕ}(C₀:Fixed h E)
theorem derived(hs:aNz (A.move C₀.P)≠0)
  (ht:a9b^4∣A.shift C₀.P):
  C₀.D.Q.eval A.α≠0:=by
 intro hz
 apply hs
 apply se5 (Δ:=C₀.Δ)
 · have hr:=C₀.reduction
   have hd:=C₀.size
   have he:=C₀.lower
   exact(r7n.r7w ..).trans_lt ((A.a8j _).trans_lt
    ((Nat.add_le_add_left C₀.jet.le _).trans_lt (C₀.seed.trans_lt (by omega))))
 · intro y hy
   obtain⟨_,_,T,_,hs,_,_⟩:=C₀.pairs y hy
   have ht':=(leading T C₀.jet.le C₀.nua.le ht
    (ready C₀.irr C₀.jet.le C₀.nua ht)).1
   rw[hs,C₀.seL,hz,mul_zero,eq_comm] at ht'
   exact(mul_eq_zero.mp ht').resolve_left Rigid.sag
def other(A:Frame)(c:L):Frame:=
 ⟨A.α,A.c₀+3*c*((C₀.D.N 0).eval A.α/C₀.D.Q.eval A.α+A.c₀),
  A.c₁+3*c*(((C₀.D.N 1).eval A.α-(C₀.D.N 0).eval A.α)/C₀.D.Q.eval A.α+A.c₁)⟩
theorem se8(z c:L)(hs:C₀.D.Q.eval A.α≠0):
  C₀.D.Q.eval A.α*((other C₀ A c).c z-A.c z) =
   3*c*((C₀.D.N z).eval A.α+C₀.D.Q.eval A.α*A.c z):=by
 rw[C₀.D.affine z,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,
  Polynomial.eval_C]
 simp only[other,Frame.c]
 field_simp
 ring
theorem branch(ht:a9b^4∣A.shift C₀.P)
  (hk:line (A.move C₀.P)≠0)(hv:top (A.move C₀.P)≠0)
  {c:L}(hn:c≠0)
  (hc:aNz (A.move C₀.P)=Polynomial.C c*top (A.move C₀.P)):
  Branch C₀.P A (other C₀ A c):=by
 have hh:=ready C₀.irr C₀.jet.le C₀.nua ht
 have hs:=derived C₀ (hc.trans_ne (mul_ne_zero (Polynomial.C_ne_zero.mpr hn) hv)) ht
 let D:=other C₀ A c
 let R:=Polynomial.C (D.c₀-A.c₀)+Polynomial.C (D.c₁-A.c₁)*Polynomial.X
 have hd:R.natDegree≤1:=Polynomial.natDegree_add_le_of_degree_le
  (by simp) (Polynomial.natDegree_mul_le.trans (by rw[Polynomial.natDegree_C,Polynomial.natDegree_X]))
 have he (z:L):R.eval z=D.c z-A.c z:=by
  simp only[R,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
   Frame.c]
  ring
 refine⟨hh,rfl,?_,hk⟩
 have hzero:top (A.move C₀.P)*R-line (A.move C₀.P)=0:=by
  apply se5 (Δ:=C₀.Δ)
  · have hr:=C₀.reduction
    have hl:=C₀.size
    have hE:=C₀.lower
    have hm:=(A.a8j _).trans ((Nat.add_le_add_left C₀.jet.le _).trans C₀.seed)
    have hv':=(r7n.r7w (A.move C₀.P) 4 0 0).trans hm
    have hk':=(r7n.r7w (A.move C₀.P) 2 1 1).trans hm
    unfold top line
    exact(Polynomial.natDegree_sub_le ..).trans_lt
     (max_lt (Polynomial.natDegree_mul_le.trans_lt (by omega)) (by omega))
  · intro y hy
    obtain⟨_,_,T,hT,hQ,_,_⟩:=C₀.pairs y hy
    have hp:=fits T C₀.jet.le C₀.nua.le ht hh
    rw[hT,hQ,C₀.seL,hc,Polynomial.eval_mul,Polynomial.eval_C] at hp
    rw[Polynomial.eval_sub,Polynomial.eval_mul,he,sub_eq_zero]
    apply mul_left_cancel₀ hs
    change _*(_*((other C₀ A c).c _-_))=_
    linear_combination (top (A.move C₀.P)).eval (label y)*se8 C₀ (label y) c hs-hp
 intro z
 have hp:=congrArg (Polynomial.eval z) (sub_eq_zero.mp hzero)
 rw[Polynomial.eval_mul,he] at hp
 exact hp
end
end seV
namespace seY
open ajz ajz.r7o Germ
section
variable{P Q:Panel}{A D:Frame}{z:L}{n:ℕ}
variable{u v d:Polynomial L}{g:ℕ}
/- QuartzPulseDifference -/
section
def mode(P:Panel)(i:ℕ):=
 Polynomial.C ((i:L)+1)*top P+Polynomial.C (i:L)*aNz P
theorem se6(P:Panel)(i:ℕ)(z:L):
  (mode P i).eval z=((i:L)+1)*(top P).eval z+(i:L)*(aNz P).eval z:=by
 rw[mode,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,
  Polynomial.eval_C,Polynomial.eval_C]
theorem principal(h:dcu P)(hu:u-v=Polynomial.X^(n+1)*d)
  (hl:(top P).eval z*u.eval 0=(line P).eval z):
  (sample u z P).coeff (n+1)-(sample v z P).coeff (n+1) =
   d.eval 0*(u.eval 0)^3*(mode P (n+1)).eval z:=by
 obtain⟨Q,hQ⟩:=h.form
 have hd:Polynomial.X^(n+1)∣u-v:=⟨d,hu⟩
 have hh:=scd hu
 have hd':Polynomial.X^n∣u.derivative-v.derivative:=⟨_,hh⟩
 have hh':=scw ((pow_dvd_pow _ (Nat.le_succ _)).trans hd) hd' Q z
 have h₁:Polynomial.X^(n+1+1)∣Polynomial.X *
   ((small P z u-small P z v)+(aOe P z u-aOe P z v)*v.derivative):=by
  rw[pow_succ']
  exact mul_dvd_mul dvd_rfl (dvd_add (small_congr hd ..)
   (dvd_mul_of_dvd_left (sct hd ..) _))
 have h₂:Polynomial.X^(n+1+1)∣Polynomial.X^2*(sample u z Q-sample v z Q):=by
  rw[show n+1+1=2+n by omega,pow_add]
  exact mul_dvd_mul dvd_rfl hh'
 have he:(sample u z P-sample v z P -
   Polynomial.X*((small P z u-small P z v)+(aOe P z u-aOe P z v)*v.derivative)) -
   Polynomial.X^2*(sample u z Q-sample v z Q) =
   Polynomial.X^(n+1)*(d*difference P z u v+aOe P z u*leading n d):=by
  simp only[sample]
  rw[hQ u u.derivative,hQ v v.derivative]
  rw[pow_succ]
  linear_combination scj P z u v+difference P z u v*hu +
   Polynomial.X*aOe P z u*hh
 have hc (p:Polynomial L) (hp:Polynomial.X^(n+1+1)∣p):
   p.coeff (n+1)=0:=Polynomial.X_pow_dvd_iff.mp hp _ (by omega)
 have he':=congrArg (fun p:Polynomial L=>p.coeff (n+1)) he
 simp only[Polynomial.coeff_sub,hc _ h₁,hc _ h₂,sub_zero,Polynomial.coeff_X_pow_mul',
  le_refl,ite_true,tsub_self,Polynomial.coeff_zero_eq_eval_zero] at he'
 have h₀:u.eval 0=v.eval 0:=by
  have hh:=congrArg (Polynomial.eval 0) hu
  apply sub_eq_zero.mp
  simpa using hh
 rw[he',se6]
 simp only[difference,aOe,leading,Polynomial.eval_add,Polynomial.eval_mul,
  Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_C,Polynomial.eval_X,←h₀,
  ←hl,Nat.cast_add,Nat.cast_one]
 ring
end
/- QuartzPulseMode -/
section
variable{E i:ℕ}
def den(P:Panel)(g:ℕ):Polynomial L:=
 line P^3 * ∏j∈Icc 1 g,mode P j
def quotient(P:Panel)(g i:ℕ):Polynomial L:=
 ∏j∈(Icc 1 g).erase i,mode P j
theorem se1(hi:i∈Icc 1 g):
  den P g=line P^3*mode P i*quotient P g i:=by
 rw[den,quotient,mul_assoc,mul_prod_erase _ _ hi]
theorem se7(he:degreeOf 3 P≤E)(i:ℕ):(mode P i).natDegree≤E:=by
 refine(Polynomial.natDegree_add_le ..).trans (max_le ?_ ?_)
 · exact(Polynomial.natDegree_C_mul_le ..).trans ((r7n.r7w ..).trans he)
 · exact(Polynomial.natDegree_C_mul_le ..).trans ((r7n.r7w ..).trans he)
theorem se0(he:degreeOf 3 P≤E)(g:ℕ):
  (den P g).natDegree≤(g+3)*E:=by
 refine Polynomial.natDegree_mul_le.trans ?_
 rw[add_comm g,add_mul,Polynomial.natDegree_pow]
 refine Nat.add_le_add (Nat.mul_le_mul_left _ ((r7n.r7w ..).trans he))
  ((Polynomial.natDegree_prod_le ..).trans ?_)
 simpa only[sum_const,smul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  using sum_le_sum (s:=Icc 1 g) (fun i _=>se7 he i)
theorem se9(he:degreeOf 3 P≤E)(hi:i∈Icc 1 g):
  (quotient P g i).natDegree≤(g-1)*E:=by
 refine(Polynomial.natDegree_prod_le ..).trans ?_
 simpa only[sum_const,smul_eq_mul,card_erase_of_mem hi,Nat.card_Icc,Nat.add_sub_cancel]
  using sum_le_sum (s:=(Icc 1 g).erase i) (fun j _=>se7 he j)
theorem solved(h:dcu P)(hl:(top P).eval z*u.eval 0=(line P).eval z)
  (hs:sample u z P=0)(hi:i∈Icc 1 g):
  (top P).eval z*(den P g).eval z*u.coeff i =
   - (quotient P g i).eval z*((top P).eval z)^4 *
    (sample (u.erase i) z P).coeff i:=by
 obtain _|n:=i
 · simp at hi
 have he:u-u.erase (n+1)=Polynomial.X^(n+1)*Polynomial.C (u.coeff (n+1)):=by
  rw[sub_eq_iff_eq_add,mul_comm,Polynomial.C_mul_X_pow_eq_monomial,Polynomial.monomial_add_erase]
 have hh:=principal h he hl
 rw[hs,Polynomial.coeff_zero,zero_sub,Polynomial.eval_C] at hh
 rw[se1 hi,Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_pow,←hl]
 linear_combination -(quotient P g (n+1)).eval z*((top P).eval z)^4*hh
end
end
section
variable{ι:Type}{u v:ι→ L}{a b m n j k:ℕ}
/- QuartzPulseBand -/
section
structure abn(ι:Type) where
 z:ι→ L
 D:Polynomial L
 R:ℕ
 bound:D.natDegree≤R
namespace abn
variable{s:abn ι}
def Cover(s:abn ι)(n b:ℕ)(u:ι→ L):Prop:=
 ∃p:Polynomial L,p.natDegree≤n*s.R+b ∧
  ∀i,p.eval (s.z i)=(s.D.eval (s.z i))^n*u i
theorem base(s:abn ι){p:Polynomial L}(hb:p.natDegree≤b):
  s.Cover 0 b (fun i=>p.eval (s.z i)):=by
 exact⟨p,by simpa using hb,by simp⟩
theorem scalar(s:abn ι)(x:L):s.Cover 0 0 (fun _=>x):=by
 exact⟨Polynomial.C x,by simp,by simp⟩
theorem Cover.enlarge(hu:s.Cover n b u)(hn:n≤ m)(hb:b≤a):s.Cover m a u:=by
 obtain⟨p,hp,he⟩:=hu
 refine⟨s.D^(m-n)*p,Polynomial.natDegree_mul_le.trans ?_,fun i=> ?_⟩
 · rw[Polynomial.natDegree_pow]
   have hd:=Nat.mul_le_mul_left (m-n) s.bound
   rw[Nat.sub_mul _ _ s.R] at hd
   have hm:=Nat.mul_le_mul_right s.R hn
   omega
 · rw[Polynomial.eval_mul,Polynomial.eval_pow,he,←mul_assoc,←pow_add,Nat.sub_add_cancel hn]
theorem Cover.mono(hu:s.Cover n b u)(he:∀i,u i=v i):s.Cover n b v:=
 funext he ▸ hu
theorem zero(s:abn ι)(n b:ℕ):s.Cover n b (fun _=>0):=
 (s.scalar 0).enlarge (Nat.zero_le _) (Nat.zero_le _)
theorem Cover.add(hu:s.Cover n b u)(hv:s.Cover n b v):
  s.Cover n b (fun i=>u i+v i):=by
 obtain⟨p,hp,he⟩:=hu
 obtain⟨q,hq,hf⟩:=hv
 refine⟨p+q,Polynomial.natDegree_add_le_of_degree_le hp hq,fun i=> ?_⟩
 rw[Polynomial.eval_add,he,hf,mul_add]
theorem Cover.mul(hu:s.Cover n b u)(hv:s.Cover m a v):
  s.Cover (n+m) (b+a) (fun i=>u i*v i):=by
 obtain⟨p,hp,he⟩:=hu
 obtain⟨q,hq,hf⟩:=hv
 refine⟨p*q,Polynomial.natDegree_mul_le.trans ?_,fun i=> ?_⟩
 · rw[add_mul]
   omega
 · rw[Polynomial.eval_mul,he,hf,pow_add]
   ring
theorem Cover.neg(hu:s.Cover n b u):s.Cover n b (fun i=> -u i):=by
 simpa using ((s.scalar (-1)).mul hu)
theorem Cover.pow(hu:s.Cover n b u)(j:ℕ):s.Cover (j*n) (j*b) (fun i=>u i^j):=by
 induction j with
 | zero=>simpa using s.scalar 1
 | succ j ih=>simpa only[Nat.succ_mul,pow_succ] using ih.mul hu
theorem sum{α:Type}(T:Finset α)(F:α→ι→ L)
  (hu:∀j∈T,s.Cover n b (F j)):s.Cover n b (fun i=> ∑j∈T,F j i):=by
 induction T using Finset.induction_on with
 | empty=>simpa only[sum_empty] using s.zero n b
 | @insert a T ha ih=>
  simp only[sum_insert ha]
  exact(hu a (mem_insert_self ..)).add (ih fun j hj=>hu j (mem_insert_of_mem hj))
end abn
end
/- QuartzPulseSeries -/
section
structure Growth where
 J:ℕ
 cost:ℕ→ℕ
 sfb:∀i j,i+j≤J→cost i+cost j≤cost (i+j)
namespace abn
variable{s:abn ι}{c:Growth}{F G:ι→ Polynomial L}
def Series(s:abn ι)(c:Growth)(n b:ℕ)(F:ι→ Polynomial L):Prop:=
 ∀j,j≤c.J→s.Cover (c.cost j+n) b (fun i=>(F i).coeff j)
theorem Series.enlarge(hF:s.Series c n b F)(hn:n≤ m)(hb:b≤a):
  s.Series c m a F:=fun j hj=>(hF j hj).enlarge (Nat.add_le_add_left hn _) hb
theorem Series.mono(hF:s.Series c n b F)(he:∀i,F i=G i):s.Series c n b G:=
 funext he ▸ hF
theorem const(hu:s.Cover n b u):s.Series c n b (fun i=>Polynomial.C (u i)):=by
 intro j _
 by_cases hj:j=0
 · subst j
   simpa only[Polynomial.coeff_C_zero] using hu.enlarge (Nat.le_add_left n (c.cost 0)) le_rfl
 · simpa only[Polynomial.coeff_C,if_neg (Ne.symm hj),if_neg hj] using s.zero (c.cost j+n) b
theorem fixed(s:abn ι)(p:Polynomial L):s.Series c 0 0 (fun _=>p):=
 fun j _=>(s.scalar (p.coeff j)).enlarge (Nat.zero_le _) le_rfl
theorem Series.mul(hF:s.Series c n b F)(hG:s.Series c m a G):
  s.Series c (n+m) (b+a) (fun i=>F i*G i):=by
 intro j hj
 simp only[Polynomial.coeff_mul]
 refine abn.sum (Finset.antidiagonal j)
  (fun d i=>(F i).coeff d.1*(G i).coeff d.2) ?_
 intro d hd
 have h:=Finset.mem_antidiagonal.mp hd
 have hc:=c.sfb d.1 d.2 (h.le.trans hj)
 rw[h] at hc
 exact((hF d.1 (by omega)).mul (hG d.2 (by omega))).enlarge (by omega) le_rfl
theorem Series.pow(hF:s.Series c n b F)(j:ℕ):
  s.Series c (j*n) (j*b) (fun i=>F i^j):=by
 induction j with
 | zero=>simpa using s.fixed (c:=c) 1
 | succ j ih=>simpa only[Nat.succ_mul,pow_succ] using ih.mul hF
theorem sfa{α:Type}(T:Finset α)(G:α→ι→ Polynomial L)
  (hu:∀j∈T,s.Series c n b (G j)):
  s.Series c n b (fun i=> ∑j∈T,G j i):=by
 intro j hj
 simp only[Polynomial.finsetSum_coeff]
 exact abn.sum T (fun d i=>(G d i).coeff j) fun d hd=>hu d hd j hj
end abn
end
namespace abn
variable{s:abn ι}{c:Growth}{F G:ι→ Polynomial L}
variable{P:Panel}{t q E B w e:ℕ}{a:ι→ L}
/- QuartzPulseRead -/
section
theorem read(hU:s.Series c 0 E (fun i=>Polynomial.C (a i)*F i))
  (hV:s.Series c q E (fun i=>Polynomial.C (a i)*(Polynomial.X^t*G i)))
  (ha:s.Cover 0 E a)
  (hu:a7P P≤B)(hv:degreeOf 1 P*q≤w)(he:degreeOf 3 P≤e)
  (hx:∀d∈P.support,t*d 1≤d 2):
  s.Series c w (e+B*E)
   (fun i=>Polynomial.C (a i)^B*insert (F i) (G i) (s.z i) P):=by
 have hz:=const (c:=c) (s.base (p:=Polynomial.X) (by simp:(Polynomial.X:Polynomial L).natDegree≤1))
 rw[P.as_sum]
 simp only[map_sum,Finset.mul_sum,nsw]
 refine sfa P.support (fun d i=>Polynomial.C (a i)^B*(Polynomial.C (P.coeff d) *
  (F i^(d 0)*G i^(d 1)*Polynomial.X^(d 2)*Polynomial.C (s.z i)^(d 3)))) ?_
 intro d hd
 have hd₀:=nqS.mp hu d hd
 have hd₁:=(Nat.mul_le_mul_right q (le_degreeOf_of_mem_support 1 hd)).trans hv
 have hd₃:=(le_degreeOf_of_mem_support 3 hd).trans he
 have hc:=(const (c:=c) (s.scalar (P.coeff d))).mul
  (((((hU.pow (d 0)).mul (hV.pow (d 1))).mul
   ((const ha).pow (B-(d 0+d 1)))).mul (s.fixed (Polynomial.X^(d 2-t*d 1)))).mul
   (hz.pow (d 3)))
 refine(hc.enlarge ?_ ?_).mono ?_
 · simpa using hd₁
 · have h₀:=Nat.mul_le_mul_right E hd₀
   simp only[Nat.add_mul,Nat.sub_mul,zero_add,add_zero,mul_one] at h₀ ⊢
   omega
 · intro i
   rw[Polynomial.eval_X,mul_pow,mul_pow,mul_pow,←pow_mul]
   conv_rhs=>
    rw[←Nat.sub_add_cancel hd₀,pow_add,pow_add,
     ←Nat.sub_add_cancel (hx d hd),pow_add]
   ring
theorem aCb(hh:dcu P):
  ∀d∈P.support,1*d 1≤d 2:=by
 intro d hd
 by_contra! he
 have hu:=nqS.mp hh.jet d hd
 have hv:=degreeOf_le_iff.mp hh.slope d hd
 have hz:=r7n.dfp hd
 rw[show d 1=1 by omega,show d 2=0 by omega] at hz
 exact hz (r7n.r9I hh.slope ((pow_dvd_pow _ (show d 0+1≤4 by omega)).trans hh.order))
end
/- QuartzPulseStep -/
section
def aE7(j:ℕ):Growth where
 J:=j
 cost i:=if i=j then 2*i-2 else 2*i-1
 sfb:=by intro i k h;split_ifs<;>omega
def twice(j:ℕ):Growth where
 J:=j
 cost i:=2*i
 sfb:=by intro i k h;omega
theorem se2(hh:∀k<j,s.Cover (2*k-1) E (fun i=>a i*(F i).coeff k)):
  s.Series (aE7 j) 0 E (fun i=>Polynomial.C (a i)*(F i).erase j):=by
 intro k hk
 change k≤j at hk
 rcases lt_or_eq_of_le hk with h|rfl
 · simpa only[Polynomial.coeff_C_mul,Polynomial.coeff_erase,aE7,ite_eq_right h.ne,add_zero]
    using hh k h
 · simp only[Polynomial.coeff_C_mul,Polynomial.coeff_erase,ite_true,mul_zero]
   exact s.zero _ _
theorem Series.euler(hh:s.Series c 0 E (fun i=>Polynomial.C (a i)*F i)):
  s.Series c 0 E (fun i=>Polynomial.C (a i)*(Polynomial.X*(F i).derivative)):=by
 intro j hj
 obtain _|k:=j
 · simp only[Polynomial.coeff_C_mul,Polynomial.coeff_X_mul_zero,mul_zero]
   exact s.zero _ _
 · have he:=(hh _ hj).mul (s.scalar ((k:L)+1))
   simpa only[Polynomial.coeff_C_mul,Polynomial.coeff_X_mul,Polynomial.coeff_derivative,
    mul_assoc,add_zero] using he
theorem d5e(hh:∀k≤j+1,s.Cover (2*k-1) E (fun i=>a i*(F i).coeff k)):
  s.Series (twice j) 0 E (fun i=>Polynomial.C (a i)*F i) ∧
  s.Series (twice j) 1 E (fun i=>Polynomial.C (a i)*(Polynomial.X^0*(F i).derivative)):=by
 constructor
 · intro k hk
   change k≤j at hk
   simp only[Polynomial.coeff_C_mul]
   exact(hh k (by omega)).enlarge (by simp only[twice];omega) le_rfl
 · intro k hk
   change k≤j at hk
   have he:=(hh (k+1) (by omega)).mul (s.scalar ((k:L)+1))
   simpa only[Polynomial.coeff_C_mul,pow_zero,one_mul,Polynomial.coeff_derivative,
    mul_assoc,add_zero,twice,show 2*(k+1)-1=2*k+1 by omega] using he
end
/- QuartzPulseRule -/
section
theorem se3(h:dcu P)(he:degreeOf 3 P≤E)
  (ha:s.Cover 0 E a)
  (hh:∀k<j,s.Cover (2*k-1) E (fun i=>a i*(F i).coeff k)):
  s.Cover (2*j-2) (E+4*E)
   (fun i=>(a i)^4*(sample ((F i).erase j) (s.z i) P).coeff j):=by
 have hu:=se2 hh
 have hv:=hu.euler
 have hm:=read (t:=1) (G:=fun i=>Polynomial.derivative ((F i).erase j)) (q:=0)
  hu (by simpa only[pow_one] using hv) ha h.jet
  (w:=0) (by simp) he (aCb h)
 have hr:=hm j le_rfl
 simp only[aE7,ite_true,add_zero] at hr
 refine hr.mono fun i=> ?_
 rw[←map_pow,Polynomial.coeff_C_mul]
 rfl
theorem Cover.successor{a:ℕ}(hv:s.Cover n b v)
  (hb:b≤ s.R+a)(hu:∀i,v i=s.D.eval (s.z i)*u i):
  s.Cover (n+1) a u:=by
 obtain⟨p,hp,he⟩:=hv
 refine⟨p,by rw[Nat.succ_mul];omega,fun i=> ?_⟩
 rw[he,hu,pow_succ,mul_assoc]
end
/- QuartzPulseCurve -/
section
variable{g:ℕ}
theorem auO(h:dcu P)(he:degreeOf 3 P≤E)
  (hD:s.D=den P g)(hR:s.R=(g+3)*E)
  (hl:∀i,(top P).eval (s.z i)*(F i).eval 0=(line P).eval (s.z i))
  (hs:∀i,sample (F i) (s.z i) P=0)(hj:j≤g):
  s.Cover (2*j-1) E (fun i=>(top P).eval (s.z i)*(F i).coeff j):=by
 induction j using Nat.strong_induction_on with
 | ind j ih=>
  by_cases hzero:j=0
  · subst j
    refine(s.base ((r7n.r7w P 2 1 1).trans he)).mono fun i=> ?_
    rw[Polynomial.coeff_zero_eq_eval_zero]
    exact(hl _).symm
  have hm:j∈Icc 1 g:=mem_Icc.mpr ⟨by omega,hj⟩
  have ha:s.Cover 0 E (fun i=>(top P).eval (s.z i)):=
   s.base ((r7n.r7w ..).trans he)
  have hx:=se3 h he ha (F:=F) (j:=j) (fun k hk=>ih k hk (by omega))
  have hr:=(s.base (se9 he hm)).neg.mul hx
  rw[zero_add] at hr
  rw[show 2*j-1=2*j-2+1 by omega]
  refine hr.successor ?_ (fun i=> ?_)
  · have hh:=Nat.mul_le_mul_right E (show 1≤g by omega)
    rw[hR,Nat.add_mul,Nat.sub_mul]
    omega
  · rw[hD]
    linear_combination -(solved h (hl i) (hs i) hm)
theorem test{Q:Panel}(h:dcu P)(he:degreeOf 3 P≤E)
  (hD:s.D=den P g)(hR:s.R=(g+3)*E)
  (hl:∀i,(top P).eval (s.z i)*(F i).eval 0=(line P).eval (s.z i))
  (hs:∀i,sample (F i) (s.z i) P=0)(hj:j<g)
  (hu:a7P Q≤B)(hv:degreeOf 1 Q≤w)(hq:degreeOf 3 Q≤e):
  s.Cover (2*j+w) (e+B*E) (fun i=>
   (top P).eval (s.z i)^B*(sample (F i) (s.z i) Q).coeff j):=by
 have ha:s.Cover 0 E (fun i=>(top P).eval (s.z i)):=
  s.base ((r7n.r7w ..).trans he)
 obtain⟨hU,hV⟩:=d5e (F:=F) (a:=fun i=>(top P).eval (s.z i)) (j:=j)
  (fun k hk=>auO h he hD hR hl hs (hk.trans hj))
 have hr:=read hU hV ha hu (by simpa only[mul_one] using hv) hq (by simp)
 refine(hr j le_rfl).mono fun i=> ?_
 dsimp only
 rw[←map_pow,Polynomial.coeff_C_mul]
 rfl
end
/- QuartzPulseCode -/
section
open Module
def fCI(s:abn ι)(d:ℕ):Polynomial.degreeLT L (d+1) →ₗ[L] (ι→ L) where
 toFun p i:=p.val.eval (s.z i)
 map_add' p q:=by
  funext i
  simp[Polynomial.eval_add]
 map_smul' c p:=by
  funext i
  simp[Polynomial.eval_smul]
def code(s:abn ι)(d:ℕ):=LinearMap.range (s.fCI d)
instance finite (s:abn ι) (d:ℕ):Module.Finite L (s.code d):=by
 unfold code
 infer_instance
theorem rank(s:abn ι)(d:ℕ):finrank L (s.code d)≤d+1:=by
 refine(LinearMap.finrank_range_le _).trans ?_
 rw[(Polynomial.degreeLTEquiv L (d+1)).finrank_eq,finrank_pi,Fintype.card_fin]
theorem Cover.bk3(hu:s.Cover n b u):
  (fun i=>(s.D.eval (s.z i))^n*u i)∈s.code (n*s.R+b):=by
 obtain⟨p,hp,he⟩:=hu
 refine⟨⟨p,Polynomial.mem_degreeLT.mpr ?_⟩,funext he⟩
 by_cases hn:p=0
 · rw[hn,Polynomial.degree_zero]
   exact WithBot.bot_lt_coe _
 · exact(Polynomial.natDegree_lt_iff_degree_lt hn).mp (Nat.lt_succ_of_le hp)
def kvL(s:abn ι)(F:ι→ Polynomial L)(a:ι→ L)(j w B:ℕ):
  Panel →ₗ[L] (ι→ L) where
 toFun Q i:=(s.D.eval (s.z i))^(2*j+w)*(a i^B*(sample (F i) (s.z i) Q).coeff j)
 map_add' Q R:=by
  funext i
  simp only[map_add,Polynomial.coeff_add,mul_add,Pi.add_apply]
 map_smul' c Q:=by
  funext i
  simp only[Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
  rw[←C_mul',map_mul,sample,nsr,Polynomial.coeff_C_mul]
  ring
end
end abn
end
section
variable{P Q:Panel}{A D:Frame}{z:L}{n:ℕ}
open Module
variable{f:K→ Polynomial L}{Γ:Finset K}{g E B w S h j:ℕ}
/- QuartzPulseSite -/
section
structure boa(P:Panel) (A:Frame) (f:K→ Polynomial L) (Γ:Finset K) (E g:ℕ):Prop where
 ready:0<g→dcu (A.move P)
 degree:degreeOf 3 (A.move P)≤E
 solves:a6K f Γ P
namespace boa
def akR(A:Frame)(f:K→ Polynomial L)(Γ:Finset K):=
 Γ.filter fun y=> ¬A.hit (f y) (label y)
def boL(A:Frame)(f:K→ Polynomial L)(Γ:Finset K)(y:akR A f Γ):=
 delta A (f y) (label y)
variable(H:boa P A f Γ E g)
def scale:abn (akR A f Γ) where
 z y:=label y
 D:=den (A.move P) g
 R:=(g+3)*E
 bound:=se0 H.degree _
def symbol(P:Panel)(A:Frame)(f:K→ Polynomial L)(Γ:Finset K)
  (y:akR A f Γ):=(top (A.move P)).eval (label y)
theorem read{Q:Panel}(hQ:Q∈box B w S h)(hj:j<g):
  H.scale.kvL (boL A f Γ) (symbol P A f Γ) j w B (A.move Q) ∈
   H.scale.code ((2*j+w)*((g+3)*E)+(S+B+B*E)):=by
 have hu:a7P Q≤B:=nqS.mpr fun d hd=>(mem_box.mp hQ d hd).1
 have hv:degreeOf 1 Q≤w:=degreeOf_le_iff.mpr fun d hd=>(mem_box.mp hQ d hd).2.1
 have he:degreeOf 3 Q≤S:=degreeOf_le_iff.mpr fun d hd=>(mem_box.mp hQ d hd).2.2.1.le
 have hr:=H.ready (Nat.zero_le j |>.trans_lt hj)
 refine abn.Cover.bk3 (abn.test (s:=H.scale) (F:=boL A f Γ)
  hr H.degree rfl rfl ?_ ?_ hj ((A.a8h Q).trans hu) ((A.a8k Q).trans hv)
  ((A.a8j Q).trans (Nat.add_le_add he hu)))
 · intro i
   rw[boL,r7v]
   obtain⟨hi,hmiss⟩:=mem_filter.mp i.property
   exact r7N hr (H.solves _ hi) hmiss
 · intro i
   rw[boL,show H.scale.z i=label i from rfl,aCr,H.solves _ (mem_filter.mp i.property).1,map_zero]
end boa
end
/- QuartzPulseReport -/
section
namespace boa
variable(H:boa P A f Γ E g)
def cost(B w S E g:ℕ):ℕ:=
 g*(S+B+B*E+1)+(g*(g-1)+g*w)*((g+3)*E)
abbrev Report(B w S:ℕ) (H:boa P A f Γ E g):=
 (j:Fin g)→H.scale.code ((2*j.val+w)*((g+3)*E)+(S+B+B*E))
instance finite (B w S:ℕ):Module.Finite L (Report B w S H):=by
 unfold Report
 infer_instance
theorem sfc(g:ℕ):2*(∑j:Fin g,j.val)=g*(g-1):=by
 rw[Fin.sum_univ_eq_sum_range (fun j=>j) g]
 induction g with
 | zero=>simp
 | succ g ih=>
  rw[sum_range_succ,mul_add,ih,Nat.add_sub_cancel]
  cases g with
  | zero=>simp
  | succ g=>rw[Nat.add_sub_cancel];ring
theorem rank(B w S:ℕ):finrank L (Report B w S H)≤cost B w S E g:=by
 let _:∀j:Fin g,Module.Free L (H.scale.code ((2*j.val+w)*((g+3)*E)+(S+B+B*E))):=
  fun _=>inferInstance
 rw[finrank_pi_fintype]
 refine(sum_le_sum (s:=univ) fun (j:Fin g) _=>
  H.scale.rank ((2*j.val+w)*((g+3)*E)+(S+B+B*E))).trans ?_
 have he:=sfc g
 rw[sum_add_distrib,sum_add_distrib,←sum_mul,sum_add_distrib,←mul_sum,he]
 simp only[sum_const,card_univ,Fintype.card_fin,smul_eq_mul,cost]
 exact le_of_eq (by ring)
def report(B w S h:ℕ):box B w S h →ₗ[L] Report B w S H:=
 LinearMap.pi fun j=>
  ((H.scale.kvL (boL A f Γ) (symbol P A f Γ) j.val w B).comp
   (A.move.toLinearMap.comp (box B w S h).subtype)).codRestrict _
   fun Q=>H.read Q.property j.isLt
def aqL(P:Panel)(g:ℕ):Polynomial L:=top P*den P g
theorem adO{Q:box B w S h}(hq:H.report B w S h Q=0){y:K}(hy:y∈Γ)
  (hm:¬A.hit (f y) (label y))(hn:(aqL (A.move P) g).eval (label y)≠0):
  (Polynomial.X-Polynomial.C A.α)^g∣sample (f y) (label y) Q.val:=by
 let i:akR A f Γ:=⟨y,mem_filter.mpr ⟨hy,hm⟩⟩
 apply avX.a8E
 rw[←aCr,Polynomial.X_pow_dvd_iff]
 intro j hj
 have hh:=congrFun (congrArg Subtype.val (congrFun hq ⟨j,hj⟩)) i
 change (den (A.move P) g).eval (label y)^(2*j+w) *
  ((top (A.move P)).eval (label y)^B *
   (sample (delta A (f y) (label y)) (label y) (A.move Q.val)).coeff j)=0 at hh
 rw[aqL,Polynomial.eval_mul] at hn
 exact(mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left
  (pow_ne_zero _ (right_ne_zero_of_mul hn)))).resolve_left
  (pow_ne_zero _ (left_ne_zero_of_mul hn))
end boa
end
end
end seY
section
open Module
namespace seW
variable{M N D:Type} [AddCommGroup M][Module L M][AddCommGroup N][Module L N]
 [AddCommGroup D][Module L D]
/- QuartzDiscount -/
section
def inner(f:(M×N) →ₗ[L] D):=f.comp (LinearMap.inr L M N)
abbrev Space(f:(M×N) →ₗ[L] D):=D ⧸ LinearMap.range (inner f)
def outer(f:(M×N) →ₗ[L] D):M →ₗ[L] Space f:=
 (LinearMap.range (inner f)).mkQ.comp (f.comp (LinearMap.inl L M N))
theorem lift{f:(M×N) →ₗ[L] D}{x:M}(hz:outer f x=0):
  ∃y:N,f (x,y)=0:=by
 change (LinearMap.range (inner f)).mkQ (f (x,0))=0 at hz
 rw[Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hz
 obtain⟨y,hy⟩:=hz
 change f (0,y)=f (x,0) at hy
 exact⟨-y,by rw[show(x,-y)=(x,0)-(0,y) by simp,map_sub,hy,sub_self]⟩
theorem rank[Module.Finite L D](f:(M×N) →ₗ[L] D)
  (hi:∀y:N,f (0,y)=0→y=0):
  finrank L (Space f)+finrank L N=finrank L D:=by
 have h:Function.Injective (inner f):=by
  intro y z he
  apply sub_eq_zero.mp
  apply hi
  change inner f (y-z)=0
  rw[map_sub,he,sub_self]
 rw[←LinearMap.finrank_range_of_inj h]
 exact Submodule.finrank_quotient_add_finrank (LinearMap.range (inner f))
end
/- QuartzDiscountTrain -/
section
open Congruence
variable{P Q:Panel}{p:Scheme}{A A':I→Frame}{q q':I→ℕ}
 {J:Switch}{a b u w S h l:ℕ}{v:I→ℕ}
def ae1(P:Panel)(p:Scheme)(v q q':I→ℕ)(S h a u extra:ℕ):Prop:=
 let r:Scheme:=⟨p.B,p.w,v⟩
 (S-degreeOf 3 P)*aAM (p.B-4) (p.w-1) (h-ht P) +
  (S+p.B)*(p.a7H+r.a7H)+fee u p.w (S+p.B) a+extra <
 S*aAM p.B p.w h+(S-degreeOf 3 P-p.B)*(p.a8R q+r.a8R q') +
  fui u p.w (S-degreeOf 3 P) a
theorem sfd(hJ:a6E J a)(hi:Irreducible P)(hj:a7P P=4)
  (hv:degreeOf 1 P=1)(hh:Exact A P q)
  (hb:Bounds p P u S h)[Module.Finite L D][Module.Finite L N]
  (chk:box p.B p.w S h →ₗ[L] D)(hd:finrank L D≤l)
  (T:(box p.B p.w S h×M) →ₗ[L] N)(hiT:∀y,T (0,y)=0→y=0)
  (hm:(S-degreeOf 3 P-p.B)*(Scheme.mk p.B p.w v).a8R q'≤finrank L M)
  (hn:finrank L N≤(S+p.B)*(Scheme.mk p.B p.w v).a7H)
  (hc:ae1 P p v q q' S h a u l):
  ∃Q:box p.B p.w S h, ∃y:M, ¬P∣Q.val∧trained₄ A q p P Q.val ∧
   T (Q,y)=0∧residue J P Q.val p.B u∧chk Q=0:=by
 have hf:fits P p q S h a u (finrank L (Space T×D)):=by
  have hrk:=seW.rank T hiT
  unfold fits
  rw[finrank_prod]
  unfold ae1 at hc
  dsimp only at hc
  rw[Nat.mul_add (S+p.B),Nat.mul_add (S-degreeOf 3 P-p.B)] at hc
  omega
 obtain⟨Q,hQ,ht,hs,hchk⟩:=Congruence.nun hJ hi hj hv hh hb
  ((outer T).prod chk) hf
 obtain⟨y,hy⟩:=lift (f:=T) (x:=Q) (congrArg Prod.fst hchk)
 exact⟨Q,y,hQ,ht,hy,hs,congrArg Prod.snd hchk⟩
set_option profiler true in
set_option maxHeartbeats 1250000 in
theorem nun(hJ:a6E J a)(hi:Irreducible P)(hj:a7P P=4)
  (hv:degreeOf 1 P=1)(hh:Exact A P q)(hh':Exact A' P q')
  (hb:Bounds p P u S h)[Module.Finite L D]
  (chk:box p.B p.w S h →ₗ[L] D)(hd:finrank L D≤l)
  (hc:ae1 P p v q q' S h a u l):
  ∃Q:box p.B p.w S h, ¬P∣Q.val∧trained₄ A q p P Q.val ∧
   trained₄ A' q' ⟨p.B,p.w,v⟩ P Q.val∧residue J P Q.val p.B u∧chk Q=0:=by
 let r:Scheme:=⟨p.B,p.w,v⟩
 have hr:r.regular:=hb.regular
 let T:(box p.B p.w S h×r.Extra P q' S) →ₗ[L] r.Report S:=Scheme.a7L hr hj.le hv.le A' q' S h
 obtain⟨Q,y,hQ,ht,hy,hs,hchk⟩:= @sfd (r.Extra P q' S) (r.Report S) D inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance P p A q q' J a u S h l v
  hJ hi hj hv hh hb inferInstance inferInstance chk hd T
  (Scheme.a7I hh' (hp:=hr) (hu:=hj.le) (hv:=hv.le) (h:=h) (S:=S))
  (r.a7z P q' S).ge (r.a8F S) hc
 refine⟨Q,hQ,ht,?_,hs,hchk⟩
 intro i
 have hz:=Scheme.a7K (hp:=hr) (hu:=hj.le) (hv:=hv.le)
  (x:=(Q,y)) (A:=A') (q:=q') hy i
 rw[Scheme.a7J,trim_zero] at hz
 exact⟨_,hz⟩
end
end seW
end
/- QuartzPulseGroup -/
section
namespace seY
open ajz ajz.r7o Germ
variable{P Q:Panel}{A D:Frame}{z:L}{n:ℕ}
open Module
variable{f:K→ Polynomial L}{Γ:Finset K}{E B w S h j:ℕ}
variable{F:I→Frame}{v:I→ℕ}(H:∀i,boa P (F i) f Γ E (v i))
abbrev seZ(B w S:ℕ):=(i:I)→ boa.Report B w S (H i)
instance finite (B w S:ℕ):Module.Finite L (seZ H B w S):=by
 unfold seZ
 infer_instance
def dSc(v:I→ℕ)(B w S E:ℕ):ℕ:= ∑i,boa.cost B w S E (v i)
theorem rank(B w S:ℕ):finrank L (seZ H B w S)≤dSc v B w S E:=by
 let _:∀i:I,Module.Free L (boa.Report B w S (H i)):=fun _=>inferInstance
 rw[finrank_pi_fintype]
 exact sum_le_sum fun i _=>(H i).rank B w S
def gate(B w S h:ℕ):box B w S h →ₗ[L] seZ H B w S:=
 LinearMap.pi fun i=>(H i).report B w S h
def a8V(P Q:Panel)(F:I→Frame)(f:K→ Polynomial L)(Γ:Finset K)
  (v:I→ℕ):= ∀y∈Γ, ∀i, ¬(F i).hit (f y) (label y) →
  (boa.aqL ((F i).move P) (v i)).eval (label y)≠0 →
  (Polynomial.X-Polynomial.C (F i).α)^(v i)∣sample (f y) (label y) Q
theorem a7K{Q:box B w S h}(hq:gate H B w S h Q=0):
  a8V P Q.val F f Γ v:=fun y hy i=>
 (H i).adO (Q:=Q) (congrFun hq i) hy
end seY
end
end a6H
end a6I
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
/- QuartzDeck -/
noncomputable section
namespace a6I
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open Finset MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical
namespace a6H
namespace aaf
open Module ajz ajz.r7o seV seY
variable{P Q:Panel}{A D:Frame}{n g l E:ℕ}{z:L}
inductive Tag where
 | n₀ | n₁ | n₂ | n₃ | mobile | once | twice | forced | five
deriving DecidableEq
namespace Tag
def main:Tag→ℕ
 | n₀=>0 | n₁=>1 | n₂=>2 | n₃=>3 | five=>5 | _=>4
def second:Tag→ℕ
 | once=>1 | twice=>2 | c=>c.main
def amv:Tag→ℕ
 | once=>1 | twice=>2 | _=>0
def agu(c:Tag):Prop:=c=mobile
def simple(c:Tag):Prop:=c= once∨c=twice
def high(c:Tag):Prop:=c=forced∨c=five
end Tag
structure sfh(P:Panel):Prop where
 sfR:line P≠0
 sgo:top P≠0
 sfY:∀j∈Icc 1 128,mode P j≠0
theorem sfh.sfS(hm:sfh P)(hg:g≤128):boa.aqL P g≠0:=by
 refine mul_ne_zero hm.sgo (mul_ne_zero (pow_ne_zero 3 hm.sfR) ?_)
 refine Finset.prod_ne_zero_iff.mpr fun j hj=>hm.sfY j ?_
 exact mem_Icc.mpr ⟨(mem_Icc.mp hj).1,(mem_Icc.mp hj).2.trans hg⟩
theorem mTS(he:degreeOf 3 P≤E)(g:ℕ):
  (boa.aqL P g).natDegree≤(g+4)*E:=by
 exact Polynomial.natDegree_mul_le.trans ((Nat.add_le_add
  ((r7n.r7w P 4 0 0).trans he) (se0 he g)).trans (by rw[Nat.add_mul,Nat.add_mul];omega))
structure Entry(P:Panel) (A:Frame) (n:ℕ) where
 tag:Tag
 D:Frame
 auP:D.α=A.α
 main:tag.main=n
 action:a9b^tag.second∣D.shift P
 dXF:¬a9b^(tag.second+1)∣D.shift P
 mobile:tag.agu→sfh (A.move P)
 branch:tag.simple→Branch P A D
 forced:tag.high→line (A.move P)=0∨top (A.move P)=0
theorem sfX{j:ℕ}(hj:j∈Icc 1 128)(hz:mode P j=0):
  ∃c:L,c≠0∧aNz P=Polynomial.C c*top P:=by
 have hj₀:=mem_Icc.mp hj
 have h₁:(j:L)≠0:=by
  rw[Ne,CharP.cast_eq_zero_iff L K1.p]
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by change j<2130706433;omega)
 have h₂:(j:L)+1≠0:=by
  rw[←Nat.cast_succ,Ne,CharP.cast_eq_zero_iff L K1.p]
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by change j+1<2130706433;omega)
 refine⟨-((j:L)+1)/(j:L),div_ne_zero (neg_ne_zero.mpr h₂) h₁,?_⟩
 apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr h₁)
 rw[←mul_assoc,←map_mul,mul_div_cancel₀ _ h₁,map_neg,neg_mul]
 exact eq_neg_of_add_eq_zero_right hz
end aaf
end a6H
end a6I
end
/- A quartic contact has two possibilities. If the first two recurrence
coefficients are available, Pulse supplies both coefficients of a missed
solution. In the resonant case its second center is affine in the label,
so the box shifts without clearing a new denominator. -/
noncomputable section
namespace a6I
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open Finset MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical
section
namespace a6H
open Module
namespace a6F.aeH
open ajz ajz.r7o Germ avX seV
open ajz.rZc (Standard)
variable{P Q:Panel}{A D:Frame}{z:L}{n h E:ℕ}{f:K→ Polynomial L}
 {Γ:Finset K}
structure aCO(P:Panel) (E:ℕ) where
 D:Standard P
 Δ:Finset K
 fE9:E+1<Δ.card
 reg:∀y∈Δ,D.regular y
 irr:Irreducible P
 jet:a7P P=4
 nua:degreeOf 1 P=1
 seed:degreeOf 3 P+4≤E
namespace aCO
variable(C₀:aCO P E)
theorem derived(hs:aNz (A.move P)≠0)
  (ht:a9b^4∣A.shift P):
  C₀.D.Q.eval A.α≠0:=by
 intro hz
 apply hs
 apply se5 (Δ:=C₀.Δ)
 · have he:=C₀.fE9
   exact(r7n.r7w ..).trans_lt ((A.a8j _).trans_lt
    ((Nat.add_le_add_left C₀.jet.le _).trans_lt (C₀.seed.trans_lt (by omega))))
 · intro y hy
   obtain⟨T,hs,_⟩:=C₀.D.sdi (C₀.reg y hy)
   have ht':=(leading T C₀.jet.le C₀.nua.le ht
    (ready C₀.irr C₀.jet.le C₀.nua ht)).1
   rw[hs,hz,mul_zero,eq_comm] at ht'
   exact(mul_eq_zero.mp ht').resolve_left Rigid.sag
def other(A:Frame)(c:L):Frame:=
 ⟨A.α,A.c₀+3*c*((C₀.D.N 0).eval A.α/C₀.D.Q.eval A.α+A.c₀),
  A.c₁+3*c*(((C₀.D.N 1).eval A.α-(C₀.D.N 0).eval A.α)/C₀.D.Q.eval A.α+A.c₁)⟩
theorem se8(z c:L)(hs:C₀.D.Q.eval A.α≠0):
  C₀.D.Q.eval A.α*((other C₀ A c).c z-A.c z) =
   3*c*((C₀.D.N z).eval A.α+C₀.D.Q.eval A.α*A.c z):=by
 rw[C₀.D.affine z,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,
  Polynomial.eval_C]
 simp only[other,Frame.c]
 field_simp
 ring
theorem branch(ht:a9b^4∣A.shift P)
  (hk:line (A.move P)≠0)(hv:top (A.move P)≠0)
  {c:L}(hn:c≠0)
  (hc:aNz (A.move P)=Polynomial.C c*top (A.move P)):
  Branch P A (other C₀ A c):=by
 have hh:=ready C₀.irr C₀.jet.le C₀.nua ht
 have hs:=derived C₀ (hc.trans_ne (mul_ne_zero (Polynomial.C_ne_zero.mpr hn) hv)) ht
 let D:=other C₀ A c
 let R:=Polynomial.C (D.c₀-A.c₀)+Polynomial.C (D.c₁-A.c₁)*Polynomial.X
 have hd:R.natDegree≤1:=Polynomial.natDegree_add_le_of_degree_le
  (by simp) (Polynomial.natDegree_mul_le.trans (by rw[Polynomial.natDegree_C,Polynomial.natDegree_X]))
 have he (z:L):R.eval z=D.c z-A.c z:=by
  simp only[R,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
   Frame.c]
  ring
 refine⟨hh,rfl,?_,hk⟩
 have hzero:top (A.move P)*R-line (A.move P)=0:=by
  apply se5 (Δ:=C₀.Δ)
  · have hl:=C₀.fE9
    have hm:=(A.a8j _).trans ((Nat.add_le_add_left C₀.jet.le _).trans C₀.seed)
    have hv':=(r7n.r7w (A.move P) 4 0 0).trans hm
    have hk':=(r7n.r7w (A.move P) 2 1 1).trans hm
    unfold top line
    exact(Polynomial.natDegree_sub_le ..).trans_lt
     (max_lt (Polynomial.natDegree_mul_le.trans_lt (by omega)) (by omega))
  · intro y hy
    obtain⟨T,hQ,hT⟩:=C₀.D.sdi (C₀.reg y hy)
    have hp:=fits T C₀.jet.le C₀.nua.le ht hh
    rw[hT,hQ,hc,Polynomial.eval_mul,Polynomial.eval_C] at hp
    rw[Polynomial.eval_sub,Polynomial.eval_mul,he,sub_eq_zero]
    apply mul_left_cancel₀ hs
    change _*(_*((other C₀ A c).c _-_))=_
    linear_combination (top (A.move P)).eval (label y)*se8 C₀ (label y) c hs-hp
 intro z
 have hp:=congrArg (Polynomial.eval z) (sub_eq_zero.mp hzero)
 rw[Polynomial.eval_mul,he] at hp
 exact hp
end aCO
open seY
def marker(R:Panel):=
 if boa.aqL R 2=0 then if top R=0 then line R else top R else boa.aqL R 2
theorem sfU{R:Panel}(hr:dcu R):marker R≠0:=by
 unfold marker
 split
 · split
   · rename_i hh
     exact hr.nonempty.resolve_right (not_not.mpr hh)
   · assumption
 · assumption
theorem sfT{R:Panel}(he:degreeOf 3 R≤E):
  (marker R).natDegree≤6*E:=by
 unfold marker
 split
 · split
   · exact((r7n.r7w ..).trans he).trans (by omega)
   · exact((r7n.r7w ..).trans he).trans (by omega)
 · exact aaf.mTS he 2
theorem aNJ(C₀:aCO P E)(ht:a9b^4∣A.shift P)
  (hh:boa.aqL (A.move P) 2=0):
  ∃D:Frame,D.α=A.α∧ ∀(u:Polynomial L) (z:L),sample u z P=0 →
   ¬A.hit u z→(marker (A.move P)).eval z≠0→D.hit u z:=by
 have hr:=ready C₀.irr C₀.jet.le C₀.nua ht
 by_cases hv:top (A.move P)=0
 · refine⟨A,rfl,fun u z hs hm hk=> ?_⟩
   rw[marker,if_pos hh,if_pos hv] at hk
   have hu:=r7N hr hs hm
   rw[hv,Polynomial.eval_zero,zero_mul] at hu
   exact False.elim (hk hu.symm)
 by_cases hk:line (A.move P)=0
 · refine⟨A,rfl,fun u z hs hm hd=> ?_⟩
   rw[marker,if_pos hh,if_neg hv] at hd
   have hu:=r7N hr hs hm
   rw[hk,Polynomial.eval_zero] at hu
   exact sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_left hd)
 have hz:∃j∈Icc 1 2,seY.mode (A.move P) j=0:=by
  by_contra! hn
  exact mul_ne_zero hv (mul_ne_zero (pow_ne_zero _ hk) (Finset.prod_ne_zero_iff.mpr hn)) hh
 obtain⟨j,hj,hj'⟩:=hz
 obtain⟨c,hc,hc'⟩:=aaf.sfX (show j∈Icc 1 128 from
  mem_Icc.mpr ⟨(mem_Icc.mp hj).1,(mem_Icc.mp hj).2.trans Dp⟩) hj'
 have hb:=C₀.branch ht hk hv hc hc'
 refine⟨_,hb.auP,fun u z hs hm hd=> ?_⟩
 rw[marker,if_pos hh,if_neg hv] at hd
 exact hb.hit hs hm ((r7N hr hs hm).symm.trans_ne
  (mul_ne_zero hd (sub_ne_zero.mpr hm)))
abbrev hHt(E:ℕ):=(264*E+84)*49
abbrev Domain(E h:ℕ):=box 84 23 (264*E) h
abbrev Pad(E:ℕ):=Fin (hHt E)→ L
theorem site(C₀:aCO P E)(ht:a9b^4∣A.shift P)
  (hz:a6K f Γ P)(hE:2130706434≤E)(h:ℕ):
  ∃chk:Domain E h →ₗ[L] Pad E, ∀Q,chk Q=0→ ∀y∈Γ,
   ¬A.hit (f y) (label y)→(marker (A.move P)).eval (label y)≠0 →
   (Polynomial.X-Polynomial.C A.α)^2∣sample (f y) (label y) Q.val:=by
 have hw:finrank L (Pad E)=hHt E:=by rw[finrank_pi L,Fintype.card_fin]
 by_cases hm:boa.aqL (A.move P) 2=0
 · obtain⟨D,hd,hr⟩:=aNJ C₀ ht hm
   let J:Domain E h →ₗ[L] hub 84 23 (264*E+84) 2:=
    ((trim 2).comp (D.shift.toLinearMap.comp (Domain E h).subtype)).codRestrict _
     fun Q=>D.nt9 (a6X Q.property) _
   have ha:area 84 23 2=49:=by decide+kernel
   have hle:finrank L (hub 84 23 (264*E+84) 2)≤finrank L (Pad E):=by
    rw[hw,hHt,←ha]
    exact ntR ..
   obtain⟨φ,hφ⟩:=finrank_le_iff_exists_linearMap.mp hle
   refine⟨φ.comp J,fun Q hQ y hy hh hk=> ?_⟩
   have he:J Q=0:=hφ (hQ.trans (map_zero φ).symm)
   have he':a9b^2∣D.shift Q.val:=trim_zero.mp (congrArg Subtype.val he)
   rw[←hd]
   exact D.a7c (hr _ _ (hz y hy) hh hk) he'
 · let H:boa P A f Γ E 2:=
    ⟨fun _=>ready C₀.irr C₀.jet.le C₀.nua ht,
     (A.a8j _).trans ((Nat.add_le_add_left C₀.jet.le _).trans C₀.seed),hz⟩
   have hle:finrank L (boa.Report 84 23 (264*E) H)≤finrank L (Pad E):=by
    rw[hw]
    exact(H.rank ..).trans (by unfold boa.cost hHt;omega)
   obtain⟨φ,hφ⟩:=finrank_le_iff_exists_linearMap.mp hle
   refine⟨φ.comp (H.report 84 23 (264*E) h),fun Q hQ y hy hh hk=> ?_⟩
   rw[marker,if_neg hm] at hk
   exact H.adO (Q:=Q) (hφ (hQ.trans (map_zero φ).symm)) hy hh hk
abbrev hOd(q:I→ℕ) (E:ℕ):=
 ({i:I // i∈univ.filter (fun i=>q i=4)})→ Pad E
theorem sgi(q:I→ℕ)(E:ℕ):
  finrank L (hOd q E)=(264*E+84)*(quartic q*49):=by
 unfold hOd
 rw[finrank_pi_fintype]
 simp only[Pad,finrank_pi,Fintype.card_fin,sum_const,card_univ,Fintype.card_coe,
  smul_eq_mul,hHt,quartic]
 ring
theorem collect{A:I→Frame}{q:I→ℕ}(C₀:aCO P E)
  (hp:Exact A P q)(hz:a6K f Γ P)(hE:2130706434≤E)(h:ℕ):
  ∃chk:Domain E h →ₗ[L] hOd q E, ∀Q,chk Q=0→ ∀i,q i=4 →
   ∀y∈Γ, ¬(A i).hit (f y) (label y)→(marker ((A i).move P)).eval (label y)≠0 →
   (Polynomial.X-Polynomial.C (A i).α)^2∣sample (f y) (label y) Q.val:=by
 let S:=univ.filter fun i=>q i=4
 have ht (i:S):a9b^4∣(A i).shift P:=by
  have hi:q i=4:=(mem_filter.mp i.property).2
  exact(pow_dvd_pow _ hi.ge).trans (hp.acv i)
 choose chk hchk using fun i:S=>site C₀ (ht i) hz hE h
 refine⟨LinearMap.pi chk,fun Q hQ i hi=> ?_⟩
 let j:S:=⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
 exact hchk j Q (congrFun hQ j)
end a6F.aeH
end a6H
end
section
namespace a6H
open Module
namespace a6F.aeH
open Congruence ajz.r7o Germ avX
section
variable{P Q:Panel}{b w m u n k S h E r μ ν:ℕ}
  {A:I→Frame}{z:L}{q:I→ℕ}
/- QuartzMissFailure -/
section
variable{f:K→ Polynomial L}{Γ:Finset K}
def failure(P:Panel)(A:I→Frame)(q:I→ℕ)(g:Polynomial L)(z:L)
  (i:I):=q i=4∧ ¬(A i).hit g z∧(marker ((A i).move P)).eval z=0
def aJx(P:Panel)(A:I→Frame)(q:I→ℕ)(g:Polynomial L)(z:L):=
 (univ.filter (failure P A q g z)).card
def bad(ν:ℕ)(P:Panel)(A:I→Frame)(q:I→ℕ)
  (f:K→ Polynomial L)(Γ:Finset K):=
 Γ.filter fun z=>ν<aJx P A q (f z) (label z)
theorem scD(hi:Irreducible P)(hu:a7P P≤4)(hv:degreeOf 1 P=1)
  (he:degreeOf 3 P+4≤E)(hh:Exact A P q)(hf:a6K f Γ P)(i:I):
  (Γ.filter fun z=>failure P A q (f z) (label z) i).card ≤
   if 5≤ajz.sba.j95 q i then 6*E else 0:=by
 by_cases hq:q i=4
 · rw[ite_eq_left (show 5≤ajz.sba.j95 q i by rw[ajz.sba.j95,hq])]
   have hm:=ready hi hu hv (A:=A i) ((pow_dvd_pow _ hq.ge).trans (hh.acv i))
   have hd:=((A i).a8j P).trans ((Nat.add_le_add_left hu _).trans he)
   refine(Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero (sfU hm)
     label.injective.injOn ?_).trans (sfT hd)
   exact fun _ hz=>(mem_filter.mp hz).2.2.2
 · simp[failure,hq]
theorem nk7(hi:Irreducible P)(hu:a7P P≤4)(hv:degreeOf 1 P=1)
  (he:degreeOf 3 P+4≤E)(hh:Exact A P q)(hf:a6K f Γ P)(ν:ℕ):
  (ν+1)*(bad ν P A q f Γ).card≤cnt q 4*(6*E):=by
 rw[←ajz.sba.sbi]
 exact rWa Γ (ajz.sba.j95 q)
  (fun z=>failure P A q (f z) (label z)) (scD hi hu hv he hh hf)
end
/- QuartzMissCredit -/
section
variable{f:Polynomial L}
def weight(P:Panel)(A:I→Frame)(q:I→ℕ)(f:Polynomial L)(z:L)
  (m u r:ℕ)(i:I):=
 (if (A i).hit f z then (m+if 5≤q i then u else 0) else 0) +
  if failure P A q f z i then 0 else alt (q i) r
theorem balance(P:Panel)(A:I→Frame)(q:I→ℕ)(f:Polynomial L)(z:L)
  (b w m u r:ℕ):
  (av2 q b w m u).amv A f z+r*quartic q =
   (∑i,weight P A q f z m u r i)+r*aJx P A q f z:=by
 unfold Scheme.amv quartic aJx
 rw[Finset.card_filter,Finset.card_filter,mul_sum,mul_sum,
  ←sum_add_distrib,←sum_add_distrib]
 refine sum_congr rfl fun i _=> ?_
 by_cases h:failure P A q f z i
 · simp[weight,av2,h,h.1]
 · by_cases he:q i=4<;>simp[weight,av2,h,alt,he]
theorem amv(hs:target≤ score A f z)(hl:lost₄ A f z q≤μ)
  (hr:aJx P A q f z≤ν)(m u r:ℕ):
  m*target+u*(cnt q 5-μ)+r*(quartic q-ν) ≤
   ∑i,weight P A q f z m u r i:=by
 rw[Nat.mul_sub r]
 apply rWm (balance P A q f z 0 0 m u r) (rWn hs hl 0 0 m u)
  (Nat.mul_le_mul_left r hr)
 exact Nat.mul_le_mul_left _ (card_le_card fun i hi=>
  mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1⟩)
theorem order(hi:Irreducible P)(hu:a7P P≤4)(hv:degreeOf 1 P=1)
  (hh:Exact A P q)(he:sample f z P=0)(hq:a7P Q≤b)
  (ht:trained₄ A q (aXv q b w m u r) P Q)
  (hg:∀i,q i=4→ ¬(A i).hit f z→(marker ((A i).move P)).eval z≠0 →
   (Polynomial.X-Polynomial.C (A i).α)^r∣sample f z Q)(i:I):
  (Polynomial.X-Polynomial.C (A i).α)^(weight P A q f z m u r i)∣sample f z Q:=by
 by_cases hm:(A i).hit f z
 · obtain⟨M,hM⟩:=ht i
   have hx:=(A i).a7c hm hM
   rw[map_sub,map_mul,he,zero_mul,sub_zero] at hx
   rw[weight,ite_eq_left hm,ite_eq_right (show ¬failure P A q f z i from
    fun h=>h.2.1 hm)]
   exact hx
 · by_cases h₄:q i=4
   · by_cases hd:(marker ((A i).move P)).eval z=0
     · rw[weight,ite_eq_right hm,ite_eq_left (show failure P A q f z i from ⟨h₄,hm,hd⟩),
        zero_add,pow_zero]
       exact one_dvd _
     · rw[weight,ite_eq_right hm,ite_eq_right (show ¬failure P A q f z i from
        fun h=>hd h.2.2),zero_add]
       simpa only[alt,h₄,ite_true] using hg i h₄ hm hd
   · simp[weight,hm,alt,h₄]
end
end
section
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{f:a5j}{P Q:Panel}{q:I→ℕ}{z:K}
 {b v m u k l S h E μ ν:ℕ}
/- QuartzMissTrain -/
section
theorem fixed(hh:Input r g t B V F a w)(ho:Output B V F g f w t)
  (ha:Function.Injective fun i=>(frame r B V F w i).α)
  (hz:z∈t)(hi:Irreducible P)(hj:a7P P=4)(hv:degreeOf 1 P=1)
  (hex:Exact (frame r B V F w) P q)
  (he:sample (raw f z) (label z) P=0)(hq:a7P Q≤b)
  (ht:trained₄ (frame r B V F w) q (aXv q b v m u l) P Q)
  (hr:residue (dQK B V F w) P Q b k)
  (hg:∀i,q i=4→ ¬(frame r B V F w i).hit (raw f z) (label z) →
   (marker ((frame r B V F w i).move P)).eval (label z)≠0 →
   (Polynomial.X-Polynomial.C (frame r B V F w i).α)^l∣sample (raw f z) (label z) Q)
  (hl:lost₄ (frame r B V F w) (raw f z) (label z) q≤μ)
  (hm:aJx P (frame r B V F w) q (raw f z) (label z)≤ν)
  (hx:a6H.ht Q<depth q m u l k a μ ν):sample (raw f z) (label z) Q=0:=by
 by_contra hn
 have hd:=aJ2 hr (a6Q hh ho).toBase (nvF hh ho hz)
  (r7r hh hz _) hj hq he
 rw[nvG hh] at hd
 have hy:=r7y ha (ho.degree hh hz) hn hd (nvU (hh.safe z hz))
  _ (order hi hj.le hv hex he hq ht hg)
 rw[nvV,hh.height z hz] at hy
 exact hx.not_ge ((Nat.add_le_add_right (amv (ho.akt hh hz) hl hm _ _ _) _).trans hy)
end
/- QuartzMissReach -/
section
theorem aL8(C₀:aCO P E)(hE:2130706434≤E)(hh:Input r g t B V F a w)(ho:Output B V F g f w t)
  (hΓ:Γ⊆t)(hg:a6B (frame r B V F w) (raw f) Γ)
  (hi:Irreducible P)(hu:a7P P=4)(hv:degreeOf 1 P=1)
  (hprofile:Exact (frame r B V F w) P q)(hz:a6K (raw f) Γ P)
  (he:degreeOf 3 P+4≤E)(hb:Bounds (aXv q 84 23 m u 2) P k (264*E) h)
  (hd:h≤depth q m u 2 k a μ ν)
  (hl:∀z∈Γ,lost₄ (frame r B V F w) (raw f z) (label z) q≤μ)
  (hm:∀z∈Γ,aJx P (frame r B V F w) q (raw f z) (label z)≤ν)
  (hc:fits P (aXv q 84 23 m u 2) q (264*E) h a k ((264*E+84)*(quartic q*49))):
  let n:=84+3*23
  let c:=264*E+23*E+n
  10000*Γ.card≤10000*n+10000*c+89000*(n-1)*c:=by
 obtain⟨chk,hchk⟩:=collect C₀ hprofile hz hE h
 rw[←sgi] at hc
 obtain⟨V₀,hnd,hq,hr,ht⟩:= @Congruence.nun P a k (264*E) _ h
  (aXv q 84 23 m u 2) q (frame r B V F w) (r7F hh ho) hi hu hv hprofile hb
  (hOd q E) inferInstance inferInstance inferInstance chk hc
 let Q:=V₀.val
 have hQ:Q∈box 84 23 (264*E) h:=V₀.property
 have hne:Q≠0:=by
  intro hzQ
  apply hnd
  change P∣Q
  rw[hzQ]
  exact dvd_zero _
 obtain⟨h₀,h₁,hz',hx⟩:=aFA hQ hne
 have he':=(ntr P h₁).trans
  (Nat.add_le_add hz'.le (Nat.mul_le_mul_left _ (show degreeOf 3 P≤E by omega)))
 have hn:2≤84+3*23:=by decide
 refine hg.values (Subset.refl _) (ntq hi hv h₁ hnd) (ntp hv.le _ _)
  (cancel_degree₄ hu.le h₀ h₁) he' hn hb.size ?_
 intro z hz₀
 exact nts h₁ (hz z hz₀)
  (fixed hh ho hg.injective (hΓ hz₀) hi hu hv hprofile (hz z hz₀) h₀ hq hr
   (fun i hi=>hchk V₀ ht i hi z hz₀) (hl z hz₀) (hm z hz₀) (hx.trans_le hd))
end
end
end a6F.aeH
/- QuartzMissPrice -/
section
namespace a6F
open Congruence ajz.r7o Germ avX
open ajz
namespace aCN
variable(d:aCN)
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{f:a5j}{P Q:Panel}{q:I→ℕ}{z:K}
 {b v m u k l S h E μ ν:ℕ}
def sfg(r a m b j n x h:ℕ):Prop:=
 d.s*(d.scV j n+d₀*d.H+a*d.upper)+(d.s+d.B)*(n*d.am5) +
  r*(d.c*h+d.w*((d₀*d.B+x-h)+(d₀*d.B+x-h-d₀))+m*d.v+b*d.y)+1000000 ≤
 d.s*(d.C*h)+r*(d.sdF j n+d₀*d.t+d.c*(4*d₀+x)+a*d.lower)+n*(d.B*d.am5)
def sfe(a m b j n x h:ℕ):Prop:=
 d₀*d.B+x≤h+d₀+d₀∧d.sfg d.s a m b j n x h∧d.sfg (d.s-1) a m b j n x h
def sfk:Prop:=
 ∀(a m n j t x h:ℕ),
  d.lo≤j→j≤d.hi→a≤21100→aeH a m n j x→t+j=n →
  d.m*target+d.u*j+d.l*t+d.k*a≤h+d.u*d.μ+d.l*d.ν →
  d.sfe a m n j t x h
theorem sfP(hs:d.cfr)(hm:d.Match)
  {q:I→ℕ}(hq:∀i,q i≤5){a H x h r:ℕ}
  (hd:d₀*d.B+x≤h+d₀+d₀)(hh:4*d₀+x≤H)
  (hb:d.sfg r a (cnt q 3) (cnt q 4) (cnt q 5) (quartic q) x h):
  d.s*((d.scheme q).a7H+a*d.upper)+(d.s+d.B)*(quartic q*d.am5) +
   r*aAM (d.B-4) (d.w-1) (h-H)+1000000 ≤
  d.s*aAM d.B d.w h+r*((d.scheme q).a8R q+a*d.lower)+quartic q*(d.B*d.am5):=by
 have hc:=r8k hs.base.1 hs.base.2.2.1 hd hh
 rw[hm.base.2.2.1,hm.base.2.2.2.1] at hc
 have hl:=pf6 d.B d.w h
 rw[hm.base.1,hm.base.2.1] at hl
 have hm':=d.small hm hq
 rw[d.full hm]
 unfold sfg at hb
 linarith only[hb,Nat.mul_le_mul_left r hc,Nat.mul_le_mul_left r hm',
  Nat.mul_le_mul_left d.s hl]
theorem sfs(hs:d.cfr)(hm:d.Match){q:I→ℕ}
  (hq:∀i,q i≤5){a E h:ℕ}{P:Panel}
  (ha:a≤21100)(hE:2130706434≤E)(he:degreeOf 3 P≤E)
  (hH:4*d₀≤ht P)
  (hc:d.sfe a (cnt q 3) (cnt q 4) (cnt q 5) (quartic q) (ht P-4*d₀) h):
  fits P (d.scheme q) q (d.s*E) h a d.k (((d.s*E+d.B)*(quartic q*d.am5))):=by
 have hh:4*d₀+(ht P-4*d₀)≤ht P:=by omega
 change (d.s*E-degreeOf 3 P)*aAM (d.B-4) (d.w-1) (h-ht P) +
  (d.s*E+d.B)*(d.scheme q).a7H+Congruence.fee d.k d.w (d.s*E+d.B) a +
  ((d.s*E+d.B)*(quartic q*d.am5)) <
  d.s*E*aAM d.B d.w h+(d.s*E-degreeOf 3 P-d.B)*(d.scheme q).a8R q +
  Congruence.fui d.k d.w (d.s*E-degreeOf 3 P) a
 rw[d.ae4 hm,d.kbn hm]
 have hc':quartic q*(d.B*d.am5)≤d.B*(quartic q*d.am5):=by
  rw[mul_left_comm]
 have heq:(d.s*E+d.B+d.B*E)*(quartic q*d.am5)-E*(quartic q*(d.B*d.am5)) =
   (d.s*E+d.B)*(quartic q*d.am5):=by
  rw[add_mul (d.s*E+d.B)]
  have ht:d.B*E*(quartic q*d.am5)=E*(quartic q*(d.B*d.am5)):=by ring
  rw[ht,Nat.add_sub_cancel]
 rw[←heq]
 exact combine hs.base.2.2.2.1 he (d.sde hs hm hq ha hE) hc'
  (d.sfP hs hm hq hc.1 hh hc.2.1) (d.sfP hs hm hq hc.1 hh hc.2.2)
def sf0:aCN:=⟨⟨84,23,61,164,264,0,0,175,1764,83656,1610,72749,32872,280372,29578,1104,1081,254058⟩,2,26,311,2447,2185,49,8424,5819,576⟩
theorem sf2:sf0.cfr:=by
 exact⟨by unfold Plate.cfr;decide+kernel,by decide,by decide,by decide,by decide,
  by decide,by decide,by decide,by decide⟩
theorem sf1:sf0.Match:=by
 exact⟨by unfold Plate.Match;decide+kernel,by decide+kernel,by decide+kernel,
  by decide+kernel,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem sf3:sf0.sfk:=by
 simp only[sfk,aeH,sfe,sfg,scV,sdF,Plate.total,Plate.small,agI,
  d₀,target,sf0]
 intro a m n j t x h hlo hhi ha hv ht hh
 omega
end aCN
end a6F
end
namespace a6F.aeH
open Congruence ajz.r7o Germ avX
open ajz
open aCN
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{f:a5j}{P Q:Panel}{q:I→ℕ}{z:K}
 {b v m u k l S h E μ ν:ℕ}
/- QuartzMissPrice -/
section
theorem ank{A:I→Frame}{g:K→ Polynomial L}(hh:Exact A P q)
  (hi:Irreducible P)(hu:a7P P≤4)(hv:degreeOf 1 P=1)
  (he:degreeOf 3 P+4≤E)(hf:a6K g Γ P)(hk:cnt q 5≤ sf0.hi)(hn:cnt q 4≤ sf0.sdg):
  ∃Δ⊆Γ,Γ.card-Δ.card≤(sf0.dropped+2524)*E ∧
   (∀z∈Δ,lost₄ A (g z) (label z) q≤ sf0.μ) ∧
   (∀z∈Δ,aJx P A q (g z) (label z)≤ sf0.ν):=by
 let Λ:=Γ.filter fun z=> ¬sf0.μ<lost₄ A (g z) (label z) q
 let Δ:=Λ.filter fun z=> ¬sf0.ν<aJx P A q (g z) (label z)
 have hΛ:Λ⊆Γ:=filter_subset ..
 have hΔ:Δ⊆Λ:=filter_subset ..
 have h₁:(bad₄ sf0.μ A q g Γ).card+Λ.card=Γ.card:=
  card_filter_add_card_filter_not _
 have h₂:(bad sf0.ν P A q g Λ).card+Δ.card=Λ.card:=
  card_filter_add_card_filter_not _
 refine⟨Δ,hΔ.trans hΛ,?_,fun _ hz=>le_of_not_gt (mem_filter.mp (hΔ hz)).2,
  fun _ hz=>le_of_not_gt (mem_filter.mp hz).2⟩
 have ht:=sf0.toPlate.discard hh hi hu hv he hf hk
 have hs:=nk7 hi hu hv he hh (Γ:=Λ) (f:=g)
  (fun z hz=>hf z (hΛ hz)) sf0.ν
 have hb:=Nat.mul_le_mul_right (6*E) hn
 change 312*_≤_ at hs
 change _≤131248*(6*E) at hb
 rw[add_mul]
 omega
end
/- QuartzMissPrice -/
section
open ajz.rZc
theorem close(hh:Input r g t B V F a w)(ho:Output B V F g f w t)
  (hΓ:Γ⊆t)(hg:a6B (frame r B V F w) (raw f) Γ)
  (hi:Irreducible P)(hu:a7P P=4)(hv:degreeOf 1 P=1)
  (hb:degreeOf 0 (slope P)=3)
  (hprofile:Exact (frame r B V F w) P q)(hz:a6K (raw f) Γ P)
  (he:degreeOf 3 P+4≤E)(hE:2130706434≤E)(hq:∀i,q i≤5)
  (C:saz P)
  (hord:d₀+3*(ht P-4*d₀)<cnt q 3+cnt q 5+cnt q 4+cnt q 4)
  (hn:cnt q 4≤ht P-4*d₀)
  (hr:cnt q 3+cnt q 5+cnt q 4≤d₀+B.natDegree+a+2*(ht P-4*d₀))
  (hj:cnt q 5≤175)(hl:391972*E<Γ.card):
  Γ.card≤391972*E:=by
 have ha:a≤21100:=by have:=hh.lower;have:=hh.cap;omega
 have hc:=aCN.agt (nr5 q 3) hn hord
  (show B.natDegree≤a+5588 by have:=hh.upper;omega) hr
 have hx:=aCN.cap (nr5 q 3) (nr5 q 4) (nr5 q 5) hord
 have hn':cnt q 4≤ sf0.sdg:=by
  exact le_min (nr5 q 4) ((hc.2.1.trans hc.2.2.1).trans (Nat.add_le_add_left hj _))
 obtain⟨D⟩:=standard C
 obtain⟨Λ,_,hs,hreg⟩:=keep D hg hu.le hv.le hb
  (by omega:degreeOf 3 P≤E) hE (hc.2.2.1.trans (by omega))
 let C₀:aCO P E:=⟨D,Λ,by omega,fun y hy=>(hreg y hy).1,hi,hu,hv,he⟩
 obtain⟨Δ,hΔ,ad3,hu',hv'⟩:=ank hprofile hi hu.le hv he hz hj hn'
 have hva:=sf3 _ _ _ _ _ _ _ (Nat.zero_le _) hj ha hc
  (r7u q) (sf0.sdm q a)
 have hd:=sf0.sfs sf2 sf1 hq ha hE
  (show degreeOf 3 P≤E by omega) (rWp hu) hva
 have ht:=aL8 (m:=61) (u:=164) (k:=26) (h:=sf0.altitude q a)
  C₀ hE hh ho (hΔ.trans hΓ) (hg.mono hΔ) hi hu hv hprofile
  (fun z hz'=>hz z (hΔ hz')) he (sf0.aay sf2 ha hE hx q)
  le_rfl hu' hv' hd
 exact(show Γ.card≤Γ.card-Δ.card+Δ.card by omega).trans
  (Plate.rate (s:=264) (w:=23) hE (show 84+3*23≤448 by decide)
   (show(10000+89000*(84+3*23-1))*(264+23)+10000*(sf0.dropped+2524)
    ≤ 10000*391970 by decide) ad3 ht)
end
end a6F.aeH
end a6H
end
end a6I
end
/- Quartic contacts far from the small-count estimate admit the
two-term interpolation bound already used in the moving case. -/
noncomputable section
namespace a6I
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open Finset MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical
section
namespace a6H
namespace a6F.aCN
open ajz
def dense:aCN:=⟨⟨84,23,61,164,264,3,0,5000,1764,83656,1610,72749,32872,280372,29578,1104,1081,254058⟩,2,26,90,2447,2185,49,8424,5819,576⟩
theorem sfx:dense.cfr:=by
 exact⟨by unfold Plate.cfr;decide+kernel,by decide,by decide,by decide,by decide,
  by decide,by decide,by decide,by decide⟩
theorem sfw:dense.Match:=by
 exact⟨by unfold Plate.Match;decide+kernel,by decide+kernel,by decide+kernel,
  by decide+kernel,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem sfy{a m n j t x h:ℕ}(ha:a≤21100)(hm:m≤agI)
  (hn:100000≤n)(hj:j≤325)(ht:t+j=n)(hx:n≤x)
  (hx':x≤136000)(ho:m+j+n+n≤d₀+3*x)
  (hh:dense.m*target+dense.u*j+dense.l*t+dense.k*a ≤
   h+dense.u*dense.μ+dense.l*dense.ν):
  dense.rYO a m n j t x h:=by
 simp only[rYO,ajS,scV,sdF,Plate.total,Plate.small,agI,
  d₀,target,dense] at *
 omega
end a6F.aCN
open ajz a6F.aCN avX
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{f:a5j}{P:Panel}{q:I→ℕ}{E:ℕ}
theorem sf7(h:Input r g t B V F a w)(ho:Output B V F g f w t)
  (hΓ:Γ⊆t)(hg:a6B (frame r B V F w) (raw f) Γ)(hi:Irreducible P)
  (hu:a7P P=4)(hv:degreeOf 1 P=1)(hb:degreeOf 0 (slope P)=3)
  (he:degreeOf 3 P+4≤E)(hE:2130706434≤E)
  (hf:a6K (raw f) Γ P)(hq:∀i,q i≤5)(hh:Exact (frame r B V F w) P q)
  (ha:cnt q 3+cnt q 5+cnt q 4+cnt q 4≤d₀+3*(ht P-4*d₀)):
  Γ.card≤391972*E:=by
 by_cases hc:325<cnt q 5∨cnt q 4≤100000∨136000≤ht P-4*d₀
 · exact hg.r8m hi hu hv hb he hE hf hq hh ha hc
 by_cases h0:Γ.card≤391972*E
 · exact h0
 obtain⟨Δ,hΔ,hs,hreg⟩:=sba.aaS hg hu.le hv.le hb
  (by omega:degreeOf 3 P≤E) hE
 obtain⟨z,hz⟩:=card_pos.mp (show 0<Δ.card by omega)
 have hn:=(hreg z hz).1
 rw[nsT (rWe hu.le) 0 (raw f z)] at hn
 have hx:=rWc hh hg.injective (hg.degree z (hΔ hz)) hn hu.le hv.le
 have hsize:a≤21100:=by have:=h.lower;have:=h.cap;omega
 have hj:cnt q 5≤325:=by omega
 have hlim:ht P≤900000:=by unfold d₀ at *;omega
 have hcap:cnt q 4≤dense.sdg:=by
  change cnt q 4≤136073
  omega
 exact dense.agx sfx sfw h ho hΓ hg hi hu hv hh hf he hE hq
  (hj.trans Dp) hlim hcap (sfy hsize (nr5 q 3) (by omega)
   hj (a6F.r7u q) hx (by omega) ha (dense.sdm q a))
theorem sf6(h:Input r g t B V F a w)(ho:Output B V F g f w t)
  (hΓ:Γ⊆t)(hg:a6B (frame r B V F w) (raw f) Γ)(hi:Irreducible P)
  (hu:a7P P=4)(hv:degreeOf 1 P=1)(hb:degreeOf 0 (slope P)=3)
  (he:degreeOf 3 P+4≤E)(hE:2130706434≤E)
  (hf:a6K (raw f) Γ P){x y z:L}(hn:triangle P x y z≠0):
  Γ.card≤391972*E:=by
 obtain⟨q,hq,hh⟩:=exists_profile₄ (frame r B V F w) hi hu.le hv
 exact sf7 h ho hΓ hg hi hu hv hb he hE hf hq hh (rWu hh hg.injective hu.le hv.le hn)
namespace ajz
theorem sfQ(hx:Input r g t B V F a w)(hE:2130706434≤E)
  (h:say r g t B V F w E):nUE r g t B V F w E 3 391972:=by
 intro f Γ P ho hΓ hg hp hi hu hv hb he _
 by_cases ht:∀a b c,triangle P a b c=0
 · rcases saD hg hu.le hb he hE ht with hc|hc
   · omega
   obtain⟨C⟩:=hc
   obtain⟨q,hq,hh⟩:=exists_profile₄ (frame r B V F w) hi hu.le hv
   rcases lt_or_ge (d₀+3*(a6H.ht P-4*d₀))
     (cnt q 3+cnt q 5+cnt q 4+cnt q 4) with hl|hl
   · exact h ho hΓ hg hp hi hu hv hb he hq hh C hl
   · exact sf7 hx ho hΓ hg hi hu hv hb he hE hp hq hh hl
 · push Not at ht
   obtain⟨a,b,c,ht⟩:=ht
   exact sf6 hx ho hΓ hg hi hu hv hb he hE hp ht
end ajz
end a6H
end
section
namespace a6H
namespace ajz
open avX
namespace rZc
variable{H:Law}{f:a5j}
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{P:Panel}{q:I→ℕ}{z y:K}{E:ℕ}
/- QuartzProjectTall -/
section
theorem sft(h:Input r g t B V F a w)(hE:2130706434≤E)
  (hc:fzA h E)(ho:Output B V F g f w t)(hΓ:Γ⊆t)
  (hg:a6B (frame r B V F w) (raw f) Γ)(hp:a6K (raw f) Γ P)
  (hi:Irreducible P)(hu:a7P P=4)(hv:degreeOf 1 P=1)
  (hb:degreeOf 0 (slope P)=3)(he:degreeOf 3 P+4≤E)
  (htall:1000000000≤degreeOf 3 P)
  (hq:∀i,q i≤5)(hh:Exact (frame r B V F w) P q)(C:saz P)
  (ht:d₀+3*(a6H.ht P-4*d₀)<cnt q 3+cnt q 5+cnt q 4+cnt q 4):
  Γ.card≤391972*E:=by
 rcases sbw hg hi hu hv hb he hE hp hq hh ht with ad3|⟨hn,hx,_,hz⟩
 · exact ad3.trans (Nat.mul_le_mul_right _ Dp)
 by_cases hl:cnt q 3*1476+cnt q 4*1452+cnt q 5*1428 ≤
   204717*1476+2052*min (a6H.ht P-4*d₀) 268700
 · exact(hg.sbZ hi hu hv hh hp hE (by omega) hq hl).trans
    (Nat.mul_le_mul_right _ Dp)
 by_cases hbad:Γ.card≤391972*E
 · exact hbad
 have hw:∀z∈t, ∀y∈t,wedge B V F w P z y=0:=by
  by_contra! hneg
  obtain⟨z,hz',y,hy',hw⟩:=hneg
  have hm:=sbU h hh hu.le hv.le hz' hy' hw
  apply hbad
  by_cases hj0:cnt q 5≤175
  · exact a6F.aeH.close h ho hΓ hg hi hu hv hb hh hp he hE hq C ht hx hm hj0
     (lt_of_not_ge hbad)
  · exact a6F.aCN.agu hj0 h ho hΓ hg hi hu hv hh hp he hE hq ht hx hm
 rcases sbp h hΓ hg hh (show degreeOf 3 P≤E by omega) hE hu.le hv.le hb hw
  with hsmall|hnx
 · omega
 by_cases hrow:2*cnt q 3+cnt q 4+2*cnt q 5 ≤
   3*d₀+2*(a6H.ht P-4*d₀)+3*a+B.natDegree
 · exact agx h ho hΓ hg hi hu hv hh hp he hE hq ht hnx hrow
 have hc':sdK h P:=fun h₁ h₂ hw U T hs=>
  compatible h hh hg hu hv.le hrow hw h₁ h₂ U T hs
 rcases sba.kCH hg hh hi hu hv hb he hE hp hq ht (lt_of_not_ge hl) hn.le hx hz
  with hs|⟨h₁,h₂,h₃,hf⟩
 · exact hs
 obtain⟨D⟩:=standard C
 obtain⟨z,hz,U,hU,hN,hI,hf',htip⟩:=aTj D hg hh hi hu hv hb he hE hp ht
  (lt_of_not_ge hl) hx hf
 by_cases hjoint:2*cnt q 2+3*cnt q 3+3*cnt q 4+4*cnt q 5 ≤
   8*d₀+5*(a6H.ht P-4*d₀)+6*a+2*B.natDegree
 · exact amU h ho hΓ hg hi hu hv hh hp he hE hq ht hnx hjoint
 have hlim:a6H.ht P-4*d₀≤305835:=by
  have ht₁:=nr5 q 3
  have ht₂:=nr5 q 4
  have ht₃:=nr5 q 5
  unfold agI d₀ at *
  omega
 obtain⟨hd,Δ,hΔ,hs,hy⟩:=many h hΓ hg hu hv hb he hE hh hlim hjoint hw hc' D hz U hU hN hf'
  (lt_of_not_ge hbad)
 exact False.elim <| hc ⟨f,Γ,P,q,ho,hΓ,hg,hp,hi,hu,hv,hb,he,hq,hh,ht,hn,hnx,lt_of_not_ge hl,h₁,h₂,h₃,
  lt_of_not_ge hrow,lt_of_not_ge hjoint,hw,hc',hf,D,z,hz,U,hU,hN,hI,hf',htip,hd,Δ,hΔ,hs,hy,hE,
  lt_of_not_ge hbad⟩ htall
end
/- QuartzProjectReduction -/
section
theorem sf8(ho:Output B V F g f w t)(h:Input r g t B V F a w)
  (hΓ:Γ⊆t)(hg:a6B (frame r B V F w) (raw f) Γ)
  (hp:a6K (raw f) Γ P)(hi:Irreducible P)
  (hu:a7P P≤4)(hv:degreeOf 1 P=1)
  (he:degreeOf 3 P+4≤E)(hE:2130706434≤E)
  (hh:Irreducible H)(hvH:degreeOf 1 H=1)
  (hw:0<degreeOf 3 H)(huH:jetDegree H≤4)
  (ha:degreeOf 2 H≤450000)(hs:a8L H≤E)
  (hc:a6y g Γ H)(hl:fzA h E):
  Γ.card≤391972*E:=by
 by_cases hb:degreeOf 0 (slope P)≤2
 · refine saY ho h hΓ hg hp hi hu hv hb he hE Dp ?_
   intro _ _ _ _ _ _ _ _ _ _ _ _ hn
   omega
 have hud:=nua P
 have hu':a7P P=4:=by omega
 have hb':degreeOf 0 (slope P)=3:=by omega
 by_cases htall:degreeOf 3 P<1000000000
 · exact(lAN h ho hΓ hh hvH hw huH ha hs hE hc hi.ne_zero hv.le hu htall hp).trans
    (Nat.mul_le_mul_right E Dp)
 by_cases ht:∀a b c,a6H.triangle P a b c=0
 · rcases saD hg hu hb' he hE ht with hsmall|hcenter
   · omega
   obtain⟨C⟩:=hcenter
   obtain⟨q,hq,hq'⟩:=exists_profile₄ (frame r B V F w) hi hu hv
   rcases lt_or_ge (d₀+3*(a6H.ht P-4*d₀))
     (cnt q 3+cnt q 5+cnt q 4+cnt q 4) with hlim|hlim
   · exact sft h hE hl ho hΓ hg hp hi hu' hv hb' he (le_of_not_gt htall) hq hq' C hlim
   · exact sf7 h ho hΓ hg hi hu' hv hb' he hE hp hq hq' hlim
 · push Not at ht
   obtain⟨a,b,c,ht⟩:=ht
   exact sf6 h ho hΓ hg hi hu' hv hb' he hE hp ht
theorem sfM(ho:Output B V F g f w t)(h:Input r g t B V F a w)
  (hΓ:Γ⊆t)(hg:a6B (frame r B V F w) (raw f) Γ)
  (hf:a6K (raw f) Γ P)(hn:P≠0)
  (hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (he:degreeOf 3 P+4≤E)(hE:2130706434≤E)
  (hh:Irreducible H)(hvH:degreeOf 1 H=1)
  (hw:0<degreeOf 3 H)(huH:jetDegree H≤4)
  (ha:degreeOf 2 H≤450000)(hs:a8L H≤E)
  (hc:a6y g Γ H)(hl:fzA h E):
  Γ.card≤(391972+28)*E:=by
 rw[Nat.add_mul]
 by_cases hz:degreeOf 1 P=0
 · have hm:degreeOf 3 P≤E:=by omega
   have hc:=hg.values (Subset.refl _) hn hz ((nqx P).trans hu) hm
    Dp Dp hf
   omega
 obtain⟨Q,⟨R,rfl⟩,hi,hQ⟩:=a7C (show degreeOf 1 P=1 by omega)
 have hR:=right_ne_zero_of_mul hn
 have hj:a7P Q+a7P R≤4:=by
  rw[←show a7P (Q*R)=a7P Q+a7P R from weightedTotalDegree_mul _ Q R hi.ne_zero hR]
  exact hu
 rw[degreeOf_mul_eq hi.ne_zero hR] at he hv
 have hzR:degreeOf 1 R=0:=by omega
 let Δ:=Γ.filter fun z=>sample (raw f z) (label z) Q=0
 let Ω:=Γ.filter fun z=> ¬sample (raw f z) (label z) Q=0
 have hΔ:Δ⊆Γ:=filter_subset ..
 have hΩ:Ω⊆Γ:=filter_subset ..
 have hΔ':a6K (raw f) Δ Q:=fun _ hz=>(mem_filter.mp hz).2
 have hΩ':a6K (raw f) Ω R:=by
  intro z hz
  have hs:=hf z (hΩ hz)
  rw[map_mul] at hs
  exact(mul_eq_zero.mp hs).resolve_left (mem_filter.mp hz).2
 have hr:=hg.values hΩ hR hzR ((nqx R).trans (show a7P R≤4 by omega))
  (show degreeOf 3 R≤E by omega) Dp Dp hΩ'
 have hsize:Δ.card+Ω.card=Γ.card:=card_filter_add_card_filter_not _
 have hprice:=sf8 ho h (hΔ.trans hΓ) (hg.mono hΔ) hΔ' hi (by omega) hQ
  (by omega) hE hh hvH hw huH ha hs (fun z hz=>hc z (hΔ hz)) hl
 omega
end
end rZc
end ajz
end a6H
/- QuartzProjectDirect -/
section
namespace a6H
open avX
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{H:Law}{E:ℕ}
theorem sgm(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (hE:2130706434≤E)(hn:Irreducible H)
  (hx:jetDegree H≤4)(hv:degreeOf 1 H=1)
  (hw:0<degreeOf 3 H)(ha:degreeOf 2 H≤450000)
  (he:a8L H+9≤E)(hc:a6y g Γ H)(hl:ajz.rZc.fzA h E):
  Γ.card≤392000*E:=by
 obtain⟨f,hf⟩:=a8r h
 have ht:=a6Q h hf
 have hs:degreeOf 0 (pderiv 1 H)≤3:=by
  have:=nrI H
  omega
 obtain⟨P,hp,hu,hv',hb,hz,hP⟩:=r9f hn.ne_zero
  (ha.trans_lt Dp) hx hv.le hs le_rfl hc
 obtain⟨Q,hq,hj,hl',_,hd,hQ⟩:=
  ht.shift₄ hΓ hp hv' hu hb (show degreeOf 3 P+9≤E by omega) hP
 have hg:a6B (frame r B V F w) (raw f) t:=
  ⟨(algebraMap K L).injective.comp P1.node.injective,fun _ hz=>hf.degree h hz,
   fun _ hz=>hf.akt h hz,ht.nv8 h⟩
 exact ajz.rZc.sfM hf h hΓ (hg.mono hΓ) hQ hq hj hl' hd hE hn hv hw hx ha
  (by omega) hc hl
end a6H
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{H:Law}{b:ℕ}
theorem Input.sf9(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (hn:Irreducible H)(hx:jetDegree H≤4)(hv:degreeOf 1 H=1)
  (hw:0<degreeOf 3 H)(ha:degreeOf 2 H≤450000)(hb:degreeOf 3 H≤b)
  (hc:a6y g Γ H)
  (hl:a6H.ajz.rZc.fzA h (p*b+(degreeOf 2 H+100))):
  Γ.card≤392000*(p*b+(degreeOf 2 H+100)):=by
 exact a6H.sgm h hΓ (by unfold a6J.a6M.p;omega) hn hx hv hw ha
  (by unfold a8L a6J.a6M.p;omega) hc hl
end
namespace a6H
namespace aaf
open Module ajz ajz.r7o seV seY
section
variable{P Q:Panel}{A D:Frame}{n g l E:ℕ}{z:L}
/- QuartzDeckType -/
section
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{h:Input r g t B V F a w}(C₀:ajz.rZc.Fixed h E)
theorem sgg(hb:Branch P A D):Nonempty (Entry P A 4):=by
 obtain⟨n,hlo,hhi,h₀,h₁⟩:=hb.exact
 rcases (show n=1∨n=2 by omega) with rfl|rfl
 · exact⟨⟨.once,D,hb.auP,rfl,h₀,h₁,by simp[Tag.agu],fun _=>hb,by simp[Tag.high]⟩⟩
 · exact⟨⟨.twice,D,hb.auP,rfl,h₀,h₁,by simp[Tag.agu],fun _=>hb,by simp[Tag.high]⟩⟩
theorem classify(hn:n≤5)
  (h₀:a9b^n∣A.shift C₀.P)(h₁:¬a9b^(n+1)∣A.shift C₀.P):
  Nonempty (Entry C₀.P A n):=by
 interval_cases n
 · exact⟨⟨.n₀,A,rfl,rfl,h₀,h₁,by simp[Tag.agu],by simp[Tag.simple],by simp[Tag.high]⟩⟩
 · exact⟨⟨.n₁,A,rfl,rfl,h₀,h₁,by simp[Tag.agu],by simp[Tag.simple],by simp[Tag.high]⟩⟩
 · exact⟨⟨.n₂,A,rfl,rfl,h₀,h₁,by simp[Tag.agu],by simp[Tag.simple],by simp[Tag.high]⟩⟩
 · exact⟨⟨.n₃,A,rfl,rfl,h₀,h₁,by simp[Tag.agu],by simp[Tag.simple],by simp[Tag.high]⟩⟩
 · by_cases hf:line (A.move C₀.P)=0∨top (A.move C₀.P)=0
   · exact⟨⟨.forced,A,rfl,rfl,h₀,h₁,by simp[Tag.agu],by simp[Tag.simple],fun _=>hf⟩⟩
   by_cases hd:∃D,Branch C₀.P A D
   · obtain⟨D,hD⟩:=hd
     exact sgg hD
   have hm:sfh (A.move C₀.P):=by
    obtain⟨hk,hl⟩:=not_or.mp hf
    refine⟨hk,hl,fun j hj hz=> ?_⟩
    obtain⟨c,hc,ht⟩:=sfX hj hz
    exact hd ⟨_,branch C₀ h₀ hk hl hc ht⟩
   exact⟨⟨.mobile,A,rfl,rfl,h₀,h₁,fun _=>hm,by simp[Tag.simple],by simp[Tag.high]⟩⟩
 · refine⟨⟨.five,A,rfl,rfl,h₀,h₁,by simp[Tag.agu],by simp[Tag.simple],fun _=>Or.inl ?_⟩⟩
   rw[A.a8O] at h₀
   exact r7n.sav (r:=4) ((A.a8k _).trans C₀.nua.le) h₀ Dp
theorem sfu:Nonempty (∀i,Entry C₀.P (frame r B V F w i) (C₀.q i)):=by
 exact⟨fun i=>Classical.choice
  (classify C₀ (C₀.max i) (C₀.aNT.acv i) (C₀.aNT.nsd i))⟩
end
/- QuartzDeckMiss -/
section
namespace Entry
variable(e:Entry P A n){u:Polynomial L}
def sfD(P:Panel)(A:Frame):Polynomial L:=
 if line (A.move P)=0 then top (A.move P) else line (A.move P)
theorem sfF(hh:dcu (A.move P)):sfD P A≠0:=by
 rw[sfD]
 split
 · exact hh.nonempty.resolve_left (not_not.mpr ‹_›)
 · assumption
theorem sfE(he:degreeOf 3 (A.move P)≤E):
  (sfD P A).natDegree≤E:=by
 rw[sfD]
 split<;>exact(r7n.r7w ..).trans he
theorem sfG(hs:sample u z P=0)(hf:e.tag.high)(hh:dcu (A.move P))
  (hm:¬A.hit u z):(sfD P A).eval z=0:=by
 have he:=r7N hh hs hm
 rcases e.forced hf with hk|hl
 · rw[sfD,ite_eq_left hk]
   rw[hk,Polynomial.eval_zero] at he
   exact(mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hm)
 · rw[hl,Polynomial.eval_zero,zero_mul] at he
   rw[sfD]
   split
   · rw[hl,Polynomial.eval_zero]
   · exact he.symm
def stationary(e:Entry P A n)(u:Polynomial L)(z:L):Prop:=
 ¬A.hit u z∧(e.tag.simple∨e.tag.high)∧(sfD P A).eval z=0
def sgs(g:ℕ)(u:Polynomial L)(z:L):Prop:=
 ¬A.hit u z∧e.tag.agu∧(boa.aqL (A.move P) g).eval z=0
theorem sfq(hs:sample u z P=0)(hf:e.tag.simple)(hm:¬A.hit u z)
  (hx:¬e.stationary u z):e.D.hit u z:=by
 refine(e.branch hf).hit hs hm ?_
 intro hz
 apply hx
 exact⟨hm,Or.inl hf,by rw[sfD,ite_eq_right (e.branch hf).active,hz]⟩
theorem sf5(hf:e.tag.simple∨e.tag.high∨e.tag.agu):4≤n:=by
 rw[←e.main]
 unfold Tag.simple Tag.high Tag.agu at hf
 rcases hf with (h|h)|(h|h)|h<;>rw[h]<;>decide
theorem sga(hi:Irreducible P)(hu:a7P P≤4)(hv:degreeOf 1 P=1)
  (hh:a9b^n∣A.shift P)(hf:e.tag.simple∨e.tag.high∨e.tag.agu):
  dcu (A.move P):=
 ready hi hu hv ((pow_dvd_pow _ (e.sf5 hf)).trans hh)
theorem sfo(hs:sample u z P=0)(hm:¬A.hit u z)(hx:¬e.stationary u z):
  ∃D:Frame,D.α=A.α∧D.hit u z∧a9b^e.tag.amv∣D.shift P:=by
 by_cases hf:e.tag.simple
 · have ht:e.tag.amv=e.tag.second:=by
    rcases hf with h|h<;>rw[h]<;>rfl
   exact⟨_,e.auP,e.sfq hs hf hm hx,ht ▸ e.action⟩
 · have ht:e.tag.amv=0:=by
    cases h:e.tag<;>simp[h,Tag.simple,Tag.amv] at hf ⊢
   rw[ht]
   exact Projection.anJ.zero A P u z
end Entry
end
/- QuartzDeckPlan -/
section
structure a5l where
 B:ℕ
 w:ℕ
 m:ℕ
 k:ℕ
 bM:ℕ
 b₁:ℕ
 b₂:ℕ
 b₄:ℕ
 b₅:ℕ
namespace a5l
variable(d:a5l)(c:Tag)
def ap9:Tag→ℕ
 | .mobile=>d.bM
 | .once=>d.b₁
 | .twice=>d.b₂
 | .forced=>d.b₄
 | .five=>d.b₅
 | _=>0
def aaK:=d.ap9 c+d.k*c.amv
def pay:=d.m+d.aaK c-d.k*c.main
def aNd:=if c.agu then d.bM else 0
def sfr:=if c.simple then d.ap9 c else 0
def penalty:=max (max (d.aaK .once) (d.aaK .twice)) (max d.b₄ d.b₅)
theorem agv(h:¬ c.simple)(h':¬ c.agu)(h'':¬ c.high):
  d.ap9 c=0:=by
 cases c<;>simp[Tag.simple,Tag.agu,Tag.high,ap9] at *
theorem stationary(h:c.simple∨c.high):d.aaK c≤d.penalty:=by
 rcases h with (rfl|rfl)|(rfl|rfl)
 · exact le_trans (le_max_left _ _) (le_max_left _ _)
 · exact le_trans (le_max_right _ _) (le_max_left _ _)
 · simp only[aaK,ap9,Tag.amv,mul_zero,add_zero]
   exact le_trans (le_max_left _ _) (le_max_right _ _)
 · simp only[aaK,ap9,Tag.amv,mul_zero,add_zero]
   exact le_trans (le_max_right _ _) (le_max_right _ _)
def primary(t:I→Tag):Scheme:=⟨d.B,d.w,fun i=>d.pay (t i)⟩
def alternate(t:I→Tag):Scheme:=⟨d.B,d.w,fun i=>d.sfr (t i)⟩
variable(e:Entry P A n)(u:Polynomial L)(z:L)
def borrow:=if A.hit u z then n else if e.stationary u z then 0 else e.tag.amv
def nmm:=if A.hit u z then d.pay e.tag else
 if e.stationary u z∨e.sgs d.bM u z then 0 else d.ap9 e.tag
theorem point:
  (if A.hit u z then d.m else 0)+d.aaK e.tag ≤
  d.nmm e u z+d.k*borrow e u z +
   (if e.stationary u z then d.penalty else 0) +
   (if e.sgs d.bM u z then d.bM else 0):=by
 by_cases hh:A.hit u z
 · rw[ite_eq_left hh,nmm,ite_eq_left hh,borrow,ite_eq_left hh,pay,e.main]
   omega
 rw[ite_eq_right hh,nmm,ite_eq_right hh,borrow,ite_eq_right hh,zero_add]
 by_cases hx:e.stationary u z
 · simp only[ite_eq_left hx]
   have hp:=d.stationary _ hx.2.1
   omega
 simp only[ite_eq_right hx,add_zero]
 by_cases hy:e.sgs d.bM u z
 · rw[ite_eq_left hy]
   have hb:e.tag= .mobile:=hy.2.1
   rw[aaK,hb,ap9]
   omega
 · rw[ite_eq_right hy,ite_eq_right (not_or.mpr ⟨hx,hy⟩),aaK]
   omega
end a5l
end
end
section
variable{P Q:Panel}{A D:I→Frame}{q:I→ℕ}{n g l E:ℕ}{z:L}
variable{u:Polynomial L}{f:K→ Polynomial L}{Γ:Finset K}{d:a5l}
/- QuartzDeckCards -/
section
def nft(P:Panel)(A:I→Frame)(q:I→ℕ):= ∀i,Entry P (A i) (q i)
namespace nft
variable(R:nft P A q)
def tags(i:I):=(R i).tag
def alt(i:I):=(R i).D
def second(i:I):=(R.tags i).second
def mobile(d:a5l)(i:I):=d.aNd (R.tags i)
theorem exact:Exact R.alt P R.second:=
 ⟨fun i=>(R i).action,fun i=>(R i).dXF⟩
def stationary(u:Polynomial L)(z:L)(i:I):=(R i).stationary u z
def aaE(d:a5l)(u:Polynomial L)(z:L)(i:I):=(R i).sgs d.bM u z
def sfC(u:Polynomial L)(z:L):=(univ.filter (R.stationary u z)).card
def sf4(d:a5l)(u:Polynomial L)(z:L):=(univ.filter (R.aaE d u z)).card
theorem agI(d:a5l)(hi:Irreducible P)(hu:a7P P≤4)(hv:degreeOf 1 P=1)
  (he:degreeOf 3 P+4≤E)(hh:Exact A P q)(hp:a6K f Γ P)
  (i:I):seY.boa P (A i) f Γ E (R.mobile d i):=by
 refine⟨?_,((A i).a8j _).trans ((Nat.add_le_add_left hu _).trans he),hp⟩
 intro hn
 have hm:(R i).tag.agu:=by
  by_contra h
  simp[mobile,tags,a5l.aNd,h] at hn
 exact(R i).sga hi hu hv (hh.acv i) (Or.inr (Or.inr hm))
theorem allowed(hh:Exact A P q)(hp:sample u z P=0):
  Projection.anJ A P u z (fun i=>a5l.borrow (R i) u z):=by
 intro i
 dsimp only[a5l.borrow]
 split
 · exact⟨A i,rfl,by assumption,hh.acv i⟩
 · split
   · exact Projection.anJ.zero _ _ _ _
   · exact(R i).sfo hp (by assumption) (by assumption)
def pay(d:a5l)(u:Polynomial L)(z:L)(i:I):=d.nmm (R i) u z
def aaK(d:a5l):= ∑i,d.aaK (R.tags i)
theorem sgl(d:a5l)(u:Polynomial L)(z:L):
  d.m*score A u z+R.aaK d ≤
   (∑i,R.pay d u z i)+d.k*(∑i,a5l.borrow (R i) u z) +
    d.penalty*R.sfC u z+d.bM*R.sf4 d u z:=by
 have ht:=Finset.sum_le_sum (s:=univ) (fun i _=>d.point (R i) u z)
 simp only[sum_add_distrib,←mul_sum,←sum_filter,sum_const,smul_eq_mul] at ht
 unfold score aaK pay sf4 sfC stationary aaE tags
 rw[Nat.mul_comm d.m,Nat.mul_comm d.penalty,Nat.mul_comm d.bM]
 exact ht
end nft
end
namespace nft
variable(R:nft P A q)
/- QuartzDeckContact -/
section
theorem sgp{p:Scheme}(ht:trained₄ A q p P Q)(hp:sample u z P=0)
  (i:I)(hh:(A i).hit u z):
  (Polynomial.X-Polynomial.C (A i).α)^p.asW i∣sample u z Q:=by
 obtain⟨M,hM⟩:=ht i
 have he:=(A i).a7c hh hM
 rwa[map_sub,map_mul,hp,zero_mul,sub_zero] at he
theorem adO(hi:Irreducible P)(hu:a7P P≤4)(hv:degreeOf 1 P=1)
  (hh:Exact A P q){y:K}(hy:y∈Γ)(hp:sample (f y) (label y) P=0)
  (ht:trained₄ A q (d.primary R.tags) P Q)
  (ht':trained₄ R.alt R.second (d.alternate R.tags) P Q)
  (hm:seY.a8V P Q A f Γ (R.mobile d))(i:I):
  (Polynomial.X-Polynomial.C (A i).α)^(R.pay d (f y) (label y) i)∣sample (f y) (label y) Q:=by
 let e:=R i
 rw[pay,a5l.nmm]
 split
 · exact sgp ht hp i (by assumption)
 · rename_i hmiss
   split
   · rw[pow_zero];exact one_dvd _
   · rename_i hn
     obtain⟨hx,hy'⟩:=not_or.mp hn
     by_cases hs:e.tag.simple
     · have hd:=sgp ht' hp i (e.sfq hp hs hmiss hx)
       have ha:(R.alt i).α=(A i).α:=e.auP
       have hb:(d.alternate R.tags).asW i=d.ap9 (R i).tag:=
        ite_eq_left hs
       rwa[ha,hb] at hd
     by_cases hm':e.tag.agu
     · have hz:(seY.boa.aqL ((A i).move P) (R.mobile d i)).eval (label y)≠0:=by
        have hd:R.mobile d i=d.bM:=ite_eq_left hm'
        rw[hd]
        exact fun hh=>hy' ⟨hmiss,hm',hh⟩
       have hh:=hm y hy i hmiss hz
       have hb:R.mobile d i=d.ap9 (R i).tag:=by
        unfold mobile tags a5l.aNd
        change (if e.tag.agu then d.bM else 0)=d.ap9 e.tag
        rw[ite_eq_left hm',show e.tag= .mobile from hm']
        rfl
       rwa[hb] at hh
     have hf:¬ e.tag.high:=by
      intro he
      have hr:=e.sga hi hu hv (hh.acv i) (.inr (.inl he))
      exact hx ⟨hmiss,.inr he,e.sfG hp he hr hmiss⟩
     rw[d.agv _ hs hm' hf,pow_zero]
     exact one_dvd _
theorem amv{μ ν:ℕ}(hh:Exact A P q)(hp:sample u z P=0)
  (ha:target≤ score A u z)(hl:Projection.seX A P u z)
  (hs:R.sfC u z≤μ)(hm:R.sf4 d u z≤ν):
  d.m*target+R.aaK d≤(∑i,R.pay d u z i)+d.k*ht P+d.penalty*μ+d.bM*ν:=by
 exact(Nat.add_le_add_right (Nat.mul_le_mul_left d.m ha) _).trans
  ((R.sgl d u z).trans
   (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left
    (Nat.mul_le_mul_left d.k (hl _ (R.allowed hh hp))) _) (Nat.mul_le_mul_left _ hs))
    (Nat.mul_le_mul_left _ hm)))
end
/- QuartzDeckLoss -/
section
def count(t:I→Tag)(s:Tag→ Prop):=(univ.filter fun i=>s (t i)).card
def agJ(c:Tag):Prop:=c.simple∨c.high
theorem aDc{s:Tag→ Prop}(U:K→I→ Prop)
  {m:ℕ}(hh:∀i,(Γ.filter fun y=>U y i).card≤ if s (R.tags i) then E else 0):
  (m+1)*(Γ.filter fun y=>m<(univ.filter (U y)).card).card≤count R.tags s*E:=by
 let j (i:I):=if s (R.tags i) then 5 else 0
 have he (i:I):5≤j i↔s (R.tags i):=by by_cases h:s (R.tags i)<;>simp[j,h]
 unfold count
 simpa only[he] using rWa Γ j U (m:=m) (E:=E)
  (fun i=>by simpa only[he] using hh i)
theorem d2Z(hi:Irreducible P)(hu:a7P P≤4)(hv:degreeOf 1 P=1)
  (he:degreeOf 3 P+4≤E)(hh:Exact A P q)(f:K→ Polynomial L)
  (Γ:Finset K)(μ:ℕ):
  (μ+1)*(Γ.filter fun y=>μ<R.sfC (f y) (label y)).card ≤
   count R.tags agJ*E:=by
 refine R.aDc (fun y=>R.stationary (f y) (label y)) ?_
 intro i
 split
 · rename_i hf
   have hp:(R i).tag.simple∨(R i).tag.high∨(R i).tag.agu:=
    Or.imp_right Or.inl hf
   have hr:=(R i).sga hi hu hv (hh.acv i) hp
   have hd:=((A i).a8j _).trans ((Nat.add_le_add_left hu _).trans he)
   exact(Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
    (Entry.sfF hr) label.injective.injOn
    (fun _ h=>(mem_filter.mp h).2.2.2)).trans (Entry.sfE hd)
 · rename_i hf
   have hz:(Γ.filter fun y=>R.stationary (f y) (label y) i)= ∅ :=
    eq_empty_of_forall_notMem (fun _ h=>hf (mem_filter.mp h).2.2.1)
   rw[hz,card_empty]
theorem sfW(hu:a7P P≤4)(he:degreeOf 3 P+4≤E)
  (hd:d.bM≤128)(f:K→ Polynomial L)(Γ:Finset K)(ν:ℕ):
  (ν+1)*(Γ.filter fun y=>ν<R.sf4 d (f y) (label y)).card ≤
   count R.tags Tag.agu*((d.bM+4)*E):=by
 refine R.aDc (fun y=>R.aaE d (f y) (label y)) ?_
 intro i
 split
 · rename_i hf
   have hn:=(R i).mobile hf
   have he':=((A i).a8j _).trans ((Nat.add_le_add_left hu _).trans he)
   exact(Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
    (hn.sfS hd) label.injective.injOn
    (fun _ h=>(mem_filter.mp h).2.2.2)).trans (mTS he' _)
 · rename_i hf
   have hz:(Γ.filter fun y=>R.aaE d (f y) (label y) i)= ∅ :=
    eq_empty_of_forall_notMem (fun _ h=>hf (mem_filter.mp h).2.2.1)
   rw[hz,card_empty]
end
end nft
end
section
variable{P Q:Panel}{A:I→Frame}{q:I→ℕ}{E S h u μ ν:ℕ}{d:a5l}
open Congruence avX
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
/- QuartzDeckReach -/
section
variable{f:a5j}
def sgq(n c:ℕ):=10000*n+10000*c+89000*(n-1)*c
theorem sfv{j n μ E:ℕ}(hh:(μ+1)*j≤n*E):
  j≤((n+μ)/(μ+1))*E:=by
 have hle:n≤(μ+1)*((n+μ)/(μ+1)):=by
  have hm:=Nat.mod_lt (n+μ) (show 0<μ+1 by omega)
  have he:=Nat.mod_add_div (n+μ) (μ+1)
  omega
 apply Nat.le_of_mul_le_mul_left _ (Nat.zero_lt_succ μ)
 exact hh.trans ((Nat.mul_le_mul_right E hle).trans (by rw[mul_assoc]))
end
/- QuartzDeckPrice -/
section
variable{f:a5j}{s n o:ℕ}
def aJx(d:a5l)(t:I→Tag)(μ ν:ℕ):=
 (nft.count t nft.agJ+μ)/(μ+1) +
  (nft.count t Tag.agu*(d.bM+4)+ν)/(ν+1)
theorem agx{e:ℕ}(hmin:1000000000≤e)(hE:e≤E)(hn:n≤448)
  (hprice:(10000+89000*(n-1))*s+10000*(o+1)≤10000*391863):
  sgq n (s*e+n)+10000*(o*E)≤10000*(391863*E):=by
 have hsmall:10000*n+10000*n+89000*(n-1)*n≤10000*E:=by
  have hc:=Nat.mul_le_mul (show n-1≤448 by omega) hn
  rw[mul_assoc]
  omega
 have hs:=Nat.mul_le_mul_right E hprice
 rw[add_mul,mul_assoc _ (o+1),add_mul o 1,one_mul] at hs
 have h₁:=Nat.mul_le_mul_left ((10000+89000*(n-1))*s) hE
 unfold sgq
 calc
  _=10000*n+10000*n+89000*(n-1)*n+(10000+89000*(n-1))*s*e+10000*(o*E):=by ring
  _≤_:=by
   rw[mul_assoc 10000 391863] at hs
   rw[Nat.mul_add 10000 (o*E) E] at hs
   omega
end
end
end aaf
namespace Projection
open Module a6F
variable{P Q R:Panel}{d:Exp}{m n l r k:ℕ}
open ajz.rZc
/- QuartzProjectSeparate -/
section
abbrev aB3:=Polynomial Poly
def Split(P Q:Panel):Prop:= ∃b R,
 zp b*P=R+nrS^(40000000+4)*Q∧degreeOf 3 R<40000000
theorem sgj(hn:P≠0)(hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (hh:ht P<900001)(he:40000004≤degreeOf 3 P):
  ∃J:sej P,Split P J.Q:=by
 obtain⟨b,hb,hl,hg⟩:=gap P (l:=900001) (r:=4) (k:=40000000) Dp
 have h₀:zp b*P≠0:=mul_ne_zero (seT hb) hn
 have hd:∀d∈(zp b*P).support,d 3<40000000∨40000000+4≤d 3:=fun _=>blank hu hv hh hg
 obtain⟨R,Q,hq,hR,h₁,h₂⟩:=cut (by decide:0<40000000) hd
 obtain⟨hr,hr',hrv,hrs⟩:=seP h₁
 obtain⟨htt,hj,hv',hs⟩:=seP h₂
 obtain⟨h₃,h₄,h₅⟩:=seS b
 have hj':a7P (zp b*P)=a7P P:=by
  rw[a7P,weightedTotalDegree_mul _ _ _ (seT hb) hn,show weightedTotalDegree _ (zp b)=0 from h₃,zero_add]
  rfl
 have ht':ht (zp b*P)=ht P:=by
  rw[ht,weightedTotalDegree_mul _ _ _ (seT hb) hn,show weightedTotalDegree _ (zp b)=0 from h₅,zero_add]
  rfl
 have hQ:Q≠0:=by
  intro hz
  rw[hz,mul_zero,add_zero] at hq
  rw[←hq,degreeOf_mul_eq (seT hb) hn] at hR
  omega
 have hd':degreeOf 3 Q<degreeOf 3 P:=by
  rw[degreeOf_mul_eq (pow_ne_zero _ (X_ne_zero _)) hQ,degreeOf_mul_eq (seT hb) hn,
   degreeOf_pow_eq _ _ _ (X_ne_zero _),degreeOf_X_self] at hs
  have hs':=r7V b
  omega
 have hpn:nrS^(40000000+4)*Q≠0:=mul_ne_zero (pow_ne_zero _ (X_ne_zero _)) hQ
 refine⟨⟨Q,fun hd=>hd'.not_ge (dXP 3 hd hQ),?_,?_,hd',?_,?_⟩,b,R,hq,hR⟩
 · have hs:a7P Q≤a7P (nrS^(40000000+4)*Q):=by
    rw[a7P,a7P,weightedTotalDegree_mul _ _ _ (pow_ne_zero _ (X_ne_zero _)) hQ]
    exact Nat.le_add_left _ _
   exact hs.trans (hj.trans (hj'.le.trans hu))
 · exact(dXP 1 (dvd_mul_left ..) hpn).trans
    (hv'.trans ((degreeOf_mul_le ..).trans (by omega)))
 · have hs:ht Q≤ht (nrS^(40000000+4)*Q):=by
    rw[ht,ht,weightedTotalDegree_mul _ _ _ (pow_ne_zero _ (X_ne_zero _)) hQ]
    exact Nat.le_add_left _ _
   exact hs.trans (htt.trans ht'.le)
 · exact fun A _=>sey hq hR (hr'.trans (hj'.le.trans hu)) A
def expand(u:Poly):Panel →+* aB3:=
 eval₂Hom (Polynomial.C.comp Polynomial.C)
  ![Polynomial.C u,Polynomial.C u.derivative,Polynomial.C Polynomial.X,Polynomial.X]
theorem expand_eval(u:Poly)(P:Panel)(z:L):
  (expand u P).eval (Polynomial.C z)=sample u z P:=by
 have h:((Polynomial.evalRingHom (Polynomial.C z)).comp (expand u))=sample u z:=by
  ext i<;>simp only[RingHom.comp_apply,Polynomial.coe_evalRingHom,expand,sample,insert,
   eval₂Hom_C,eval₂Hom_X',Polynomial.eval_C]
  fin_cases i<;>simp
 exact DFunLike.congr_fun h P
theorem sfB(u:Poly)(P:Panel):
  (expand u P).natDegree≤degreeOf 3 P:=by
 conv_lhs=>rw[P.as_sum,map_sum]
 refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd=> ?_
 rw[expand,eval₂Hom_monomial,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),Fin.prod_univ_four]
 change (Polynomial.C (Polynomial.C (P.coeff d)) *
  ((Polynomial.C u:aB3)^d 0*Polynomial.C u.derivative^d 1 *
    Polynomial.C Polynomial.X^d 2*Polynomial.X^d 3)).natDegree≤_
 rw[←map_pow Polynomial.C,←map_pow Polynomial.C,←map_pow Polynomial.C,
  ←map_mul Polynomial.C,←map_mul Polynomial.C]
 refine(Polynomial.natDegree_C_mul_le ..).trans ((Polynomial.natDegree_C_mul_le ..).trans ?_)
 rw[Polynomial.natDegree_X_pow]
 exact le_degreeOf_of_mem_support _ hd
end
/- QuartzProjectGate -/
section
structure Gate(D:Panel→ Panel):Prop where
 simple:∀P Q,D (P+Q)=D P+D Q
 pure:∀(b:Poly) Q,D (zp b*Q)=zp b*D Q
 degree:∀P,degreeOf 3 (D P)≤degreeOf 3 P
theorem Gate.iter{D:Panel→ Panel}(g:Gate D)(i:Fin 4)(hi:i=0∨i=1):
  Gate (fun P=>pderiv i (D P)):=by
 refine⟨fun P Q=>by rw[g.simple,map_add],fun b Q=> ?_,
  fun P=>(degreeOf_pderiv_le ..).trans (g.degree P)⟩
 have h:degreeOf i (zp b)=0:=by
  rcases hi with rfl|rfl
  · exact Nat.eq_zero_of_le_zero ((nqx _).trans (r7W b).le)
  · exact Nat.eq_zero_of_le_zero ((a7h _).trans (r7W b).le)
 rw[g.pure,pderiv_mul,pderiv_eq_zero_of_degreeOf_eq_zero h,zero_mul,zero_add]
theorem sfK:Gate slope:=
 (show Gate id from ⟨fun _ _=>rfl,fun _ _=>rfl,fun _=>le_rfl⟩).iter 1 (Or.inr rfl)
theorem sfL:Gate tip:=
 (sfK.iter 0 (Or.inl rfl)).iter 0 (Or.inl rfl)
theorem sfJ:Gate crown:=sfL.iter 0 (Or.inl rfl)
variable{D:Panel→ Panel}{H J:aB3}
def equation(u:Poly)(D:Panel→ Panel)(H J:aB3)(P:Panel):=
 H*expand u (D P)-J*expand u (crown P)
theorem sfz(u:Poly)(g:Gate D)(hh:H.natDegree≤3)
  (hj:J.natDegree≤3)(P:Panel):
  (equation u D H J P).natDegree≤degreeOf 3 P+3:=by
 refine(Polynomial.natDegree_sub_le ..).trans (max_le ?_ ?_)
 · rw[Nat.add_comm]
   exact Polynomial.natDegree_mul_le.trans
    (Nat.add_le_add hh ((sfB ..).trans (g.degree _)))
 · rw[Nat.add_comm]
   exact Polynomial.natDegree_mul_le.trans
    (Nat.add_le_add hj ((sfB ..).trans (sfJ.degree _)))
theorem mGP(u:Poly)(g:Gate D)(hh:H.natDegree≤3)
  (hj:J.natDegree≤3){Δ:Finset K}(hc:degreeOf 3 P+3<Δ.card)
  (he:∀y∈Δ,H.eval (Polynomial.C (label y))*sample u (label y) (D P) =
   J.eval (Polynomial.C (label y))*sample u (label y) (crown P)):
  equation u D H J P=0:=by
 by_contra hn
 have hi:Function.Injective (fun y=>Polynomial.C (label y)):=
  Polynomial.C_injective.comp label.injective
 refine hc.not_ge ((Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hn
  hi.injOn ?_).trans (sfz u g hh hj _))
 intro y hy
 rw[equation,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_mul,
  expand_eval,expand_eval,he y hy,sub_self]
theorem sgk(u:Poly)(g:Gate D)(hh:H.natDegree≤3)(hj:J.natDegree≤3)
  (hs:Split P Q)(he:equation u D H J P=0):equation u D H J Q=0:=by
 obtain⟨b,R,hr,hk⟩:=hs
 have hp:equation u D H J (zp b*P)=0:=by
  unfold equation at *
  rw[g.pure,sfJ.pure,map_mul,map_mul]
  linear_combination expand u (zp b)*he
 rw[hr] at hp
 have hc:equation u D H J R+Polynomial.X^(40000000+4)*equation u D H J Q=0:=by
  unfold equation at *
  rw[g.simple,sfJ.simple,←r7U,←map_pow,g.pure,sfJ.pure,map_add,map_add,
   map_mul,map_mul,map_pow,r7U,map_pow,show expand u nrS=Polynomial.X from eval₂Hom_X' ..] at hp
  linear_combination hp
 by_contra hn
 have ht:=sfz u g hh hj R
 rw[eq_neg_of_add_eq_zero_left hc,Polynomial.natDegree_neg,
  Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hn,Polynomial.natDegree_X_pow] at ht
 omega
end
end Projection
namespace ajz
section
open avX
namespace rZc
/- QuartzProjectPhase -/
section
namespace gc6
variable{P:Panel}{z y:K}(J:gc6 P z y){a b:ℕ}
theorem sfZ(W:Root P (label z))(hu:a7P P≤4)
  (hv:degreeOf 1 P≤1)(u:Poly):
  6*W.Q^2*sample u (label z) (slope P) =
   W.I₀+3*W.aQI u*central W+W.R*W.aQI u^3:=by
 rw[W.identity hu hv u,sdL W hu hv u]
 ring
def side{S:Type} [CommRing S](I H G R f N:S):=
 I*f^3+H*f^2*N+G^3*R*N^3
theorem sgf(hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (hf:J.form 0 0=0)(ht:J.tangent 0 0=0)(u:Poly):
  (6*J.W.Q^3*J.g^3*J.W.R)*sample u (label y) (slope P) =
   side J.W.I₀ (3*J.g*central J.W) J.g J.W.R J.f (J.Y₀.aQI u) *
   sample u (label y) (crown P):=by
 have h₀:=J.sdD hu hv hf
 have h₁:J.f^2*J.Y₀.R*central J.W=J.g^2*J.W.R*central J.Y₀:=by
  apply sub_eq_zero.mp
  apply(mul_eq_zero.mp (show J.other=0 by rw[←J.sd5 hu hv 0 0,ht,mul_zero])).resolve_left J.bn
 have h₂:=sfZ J.Y₀ hu hv u
 rw[J.auP] at h₂
 rw[nsT (rWe hu) u 0,←J.Y₀.aGe,J.auP,side]
 linear_combination J.W.Q*J.g^3*J.W.R*h₂-J.W.Q*h₀ -
  3*J.W.Q*J.g*J.Y₀.aQI u*h₁
open Projection
def sfl(a b:Poly):aB3:=Polynomial.C a+Polynomial.X*Polynomial.C (b-a)
theorem sfm(a b:Poly):(sfl a b).natDegree≤1:=by
 apply(Polynomial.natDegree_add_le ..).trans
 exact max_le (by simp) (Polynomial.natDegree_mul_le.trans (by simp))
theorem sfn(a b:Poly)(z:L):(sfl a b).eval (Polynomial.C z) =
  a+Polynomial.C z*(b-a):=by simp[sfl]
theorem sge(I H G R:Poly){f N:aB3}(hf:f.natDegree≤1)(hN:N.natDegree≤1):
  (side (Polynomial.C I) (Polynomial.C H) (Polynomial.C G) (Polynomial.C R) f N).natDegree≤3:=by
 unfold side
 refine(Polynomial.natDegree_add_le ..).trans (max_le
  ((Polynomial.natDegree_add_le ..).trans (max_le ?_ ?_)) ?_)
 · refine(Polynomial.natDegree_C_mul_le ..).trans ?_
   rw[Polynomial.natDegree_pow]
   omega
 · rw[mul_assoc]
   refine(Polynomial.natDegree_C_mul_le ..).trans (Polynomial.natDegree_mul_le.trans ?_)
   rw[Polynomial.natDegree_pow]
   omega
 · rw[←map_pow Polynomial.C,←map_mul Polynomial.C]
   refine(Polynomial.natDegree_C_mul_le ..).trans ?_
   rw[Polynomial.natDegree_pow]
   omega
end gc6
end
section
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{P:Panel}{q:I→ℕ}{z y:K}{E:ℕ}
namespace Fixed
variable{h:Input r g t B V F a w}(C₀:Fixed h E)
/- QuartzProjectAligned -/
section
open Projection gc6
variable{G:Panel}
theorem fyA:degreeOf 3 C₀.P+3<C₀.Δ.card:=by
 have:=C₀.seed
 have:=C₀.size
 have:=C₀.reduction
 have:=C₀.lower
 omega
theorem sgn(hs:Split C₀.P G)(z:L):
  C₀.D.Q*sample 0 z (tip G)=C₀.D.N z*sample 0 z (crown G):=by
 let H:=Polynomial.C C₀.D.Q
 let J:=sfl (C₀.D.N 0) (C₀.D.N 1)
 have hh:H.natDegree≤3:=by simp[H]
 have hj:J.natDegree≤3:=(sfm ..).trans Dp
 have hp:Projection.equation 0 tip H J C₀.P=0:=by
  refine mGP _ sfL hh hj C₀.fyA fun y _=> ?_
  dsimp only[H,J]
  rw[Polynomial.eval_C,sfn,←C₀.D.affine]
  exact C₀.D.identity _
 have hq:=congrArg (Polynomial.eval (Polynomial.C z)) (sgk _ sfL hh hj hs hp)
 dsimp only[Projection.equation,H,J] at hq
 rw[Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_mul,expand_eval,expand_eval,
  Polynomial.eval_zero,Polynomial.eval_C,sfn,←C₀.D.affine] at hq
 exact sub_eq_zero.mp hq
theorem sgh(hs:Split C₀.P G)(z:L)(u:Poly):
  sample u z (slope G)*sample u z (crown C₀.P) =
  sample u z (slope C₀.P)*sample u z (crown G):=by
 let Z₀:=avX.lift (F C₀.z)
 let H:=6*C₀.U.Q^3*Z₀^3*C₀.U.R
 let L₀:=sfl (avX.lift (F 0)) (avX.lift (F 1))
 let N:=sfl (C₀.D.N 0+C₀.D.Q*u) (C₀.D.N 1+C₀.D.Q*u)
 let J:=side (Polynomial.C C₀.U.I₀) (Polynomial.C (3*Z₀*central C₀.U))
  (Polynomial.C Z₀) (Polynomial.C C₀.U.R) L₀ N
 have hj:J.natDegree≤3:=sge _ _ _ _ (sfm ..) (sfm ..)
 have hh:(Polynomial.C H:aB3).natDegree≤3:=by simp
 have hp:Projection.equation u slope (Polynomial.C H) J C₀.P=0:=by
  refine mGP _ sfK hh hj C₀.fyA fun y hy=> ?_
  obtain⟨_,_,T,hT,hq,hw,hf,ht⟩:=C₀.pairs y hy
  have hl:L₀.eval (Polynomial.C (label y))=avX.lift (F y):=by
   rw[sfn,h.affine y,map_add,map_mul,nvT,map_sub]
  have hn:N.eval (Polynomial.C (label y))=T.aQI u:=by
   rw[sfn,Root.aQI,hq,C₀.seL,hT,C₀.D.affine (label y)]
   ring
  simp only[J,side,Polynomial.eval_C,Polynomial.eval_add,Polynomial.eval_mul,
   Polynomial.eval_pow,hl,hn]
  exact(gc6.join h hq hw).sgf C₀.jet.le C₀.nua.le hf ht u
 have he (D:Panel) (hd:Projection.equation u slope (Polynomial.C H) J D=0):
   H*sample u z (slope D)=J.eval (Polynomial.C z)*sample u z (crown D):=by
  have he:=congrArg (Polynomial.eval (Polynomial.C z)) hd
  rw[Projection.equation,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_mul,expand_eval,
   expand_eval,Polynomial.eval_zero,Polynomial.eval_C] at he
  exact sub_eq_zero.mp he
 have hZ:Z₀≠0:=by
  intro he
  have hc:=nvU (h.safe C₀.z (C₀.sub C₀.aTj)) 0
  rw[show avX.lift (F C₀.z)=0 from he,Polynomial.eval_zero] at hc
  exact hc rfl
 have hn:H≠0:=mul_ne_zero (mul_ne_zero (mul_ne_zero Root.sbK
  (pow_ne_zero _ C₀.U.saW)) (pow_ne_zero _ hZ)) C₀.U.saZ
 apply mul_left_cancel₀ hn
 rw[←mul_assoc,←mul_assoc,he G (sgk _ sfK hh hj hs hp),he C₀.P hp]
 ring
end
/- QuartzProjectWitness -/
section
open Projection
def sfi(i:I):=C₀.Γ.filter fun y=>
 r7o.line ((frame r B V F w i).move C₀.P)≠0 ∧
 (r7o.line ((frame r B V F w i).move C₀.P)).eval (label y)=0
theorem sgc(i:I):(C₀.sfi i).card≤E:=by
 by_cases hn:r7o.line ((frame r B V F w i).move C₀.P)≠0
 · have hd:=((frame r B V F w i).a8j _).trans
    ((Nat.add_le_add_left C₀.jet.le _).trans C₀.seed)
   exact(Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hn label.injective.injOn
    (fun _ h=>(mem_filter.mp h).2.2)).trans ((r7n.r7w ..).trans hd)
 · simp[sfi,hn]
theorem sgb:(univ.biUnion C₀.sfi).card≤262144*E:=by
 apply card_biUnion_le.trans
 refine(sum_le_sum fun i _=>C₀.sgc i).trans ?_
 rw[sum_const,smul_eq_mul,card_univ,IRSProfile.card_index]
def Exc(J:sej C₀.P):=
 C₀.Γ.filter fun y=>sample (raw C₀.f y) (label y) J.Q=0
theorem sfA(J:sej C₀.P):(C₀.Exc J).card≤109*E:=by
 have he:degreeOf 3 C₀.P≤E:=(Nat.le_add_right ..).trans C₀.seed
 have hd:=(ntr C₀.P J.slope).trans
  (Nat.add_le_add (J.seed.le.trans he) (Nat.mul_le_mul_left _ he))
 have hΩ:C₀.Exc J⊆C₀.Γ:=filter_subset ..
 have hc:=C₀.aSW.values hΩ (ntq C₀.irr C₀.nua J.slope J.independent)
  (ntp C₀.nua.le _ _) (cancel_degree₄ C₀.jet.le J.jet J.slope) hd
  Dp Dp (fun z hz=>
   nts J.slope (C₀.solves z (hΩ hz)) (mem_filter.mp hz).2)
 have:=C₀.lower
 omega
structure Witness where
 J:sej C₀.P
 split:Split C₀.P J.Q
 y:K
 hy:y∈C₀.Δ
 active:sample (raw C₀.f y) (label y) J.Q≠0
 T:Root C₀.P (label y)
 auP:T.Q=C₀.U.Q
 center:T.N=C₀.D.N (label y)
 square:avX.lift B^2∣T.R
 phase:avX.lift B^2∣T.I₀
 sfO:T.I₀≠0
 regular:∀i,r7o.line ((frame r B V F w i).move C₀.P)≠0 →
  (r7o.line ((frame r B V F w i).move C₀.P)).eval (label y)≠0
private theorem covered{ι:Type} [Fintype ι](D:ι→Finset K)(j:ι){y:K}
  (hy:y∈D j)(S:Finset K)(hd:y∉S ∪ univ.biUnion D):False:=
 hd (mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,hy⟩))
theorem witness(hs:1000000000≤degreeOf 3 C₀.P):Nonempty (Witness C₀):=by
 have ht:ht C₀.P<900001:=by
  have:=C₀.ordered
  have:=nr5 C₀.q 3
  have:=nr5 C₀.q 4
  have:=nr5 C₀.q 5
  unfold agI d₀ at *
  omega
 obtain⟨J,hJ⟩:=sgj C₀.irr.ne_zero C₀.jet.le C₀.nua.le ht (by omega)
 have hi:(C₀.Exc J ∪ univ.biUnion C₀.sfi).card<(C₀.Ω ∩ C₀.Φ).card:=by
  have hu:C₀.Ω ∪ C₀.Φ⊆C₀.Δ:=union_subset (filter_subset ..) (filter_subset ..)
  have:=card_le_card hu
  have:=card_union_add_card_inter C₀.Ω C₀.Φ
  have:=C₀.seD
  have:=C₀.seC
  have:=C₀.reduction
  have:=C₀.lower
  have:=C₀.size
  have:=h.cap
  have:=(card_union_le ..).trans (Nat.add_le_add (C₀.sfA J) C₀.sgb)
  omega
 obtain⟨y,hy,hr⟩:=exists_mem_notMem_of_card_lt_card hi
 obtain⟨hy₁,hy₂⟩:=mem_inter.mp hy
 obtain⟨T,hT,hN,hd⟩:=C₀.aKV hy₁
 obtain⟨hy,hp⟩:=mem_filter.mp hy₂
 have hn:=C₀.seJ hy
 rw[C₀.seH T hT hN] at hp hn
 refine⟨⟨J,hJ,y,hy,?_,T,hT,hN,hd,hp,hn,?_⟩⟩
 · exact fun hf=>hr (mem_union_left _ (mem_filter.mpr ⟨C₀.subset hy,hf⟩))
 · intro i hi h₀
   have hh:y∈C₀.sfi i:=mem_filter.mpr ⟨C₀.subset hy,hi,h₀⟩
   exact covered C₀.sfi i hh (C₀.Exc J) hr
end
end Fixed
end
end rZc
end
section
open rZc Projection
variable{P:Panel}{y:K}{W:Root P (label y)}
/- QuartzProjectMate -/
section
structure Mate(W:Root P (label y)) where
 G:Panel
 R:Poly
 jet:a7P P≤4
 rRD:degreeOf 1 P≤1
 width:a7P G≤4
 bound:degreeOf 1 G≤1
 height:ht G≤ht P
 aGe:R*W.Q=sample 0 (label y) (crown G)
 low:R*W.N=sample 0 (label y) (tip G)
 adO:∀(A:Frame) (n:ℕ),a9b^n∣A.shift P→a9b^n∣A.shift G
 align:∀u,W.R*sample u (label y) (slope G)=R*sample u (label y) (slope P)
 active:∃u,sample u (label y) P=0∧sample u (label y) G≠0
namespace rZc.Fixed
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{E:ℕ}{h:Input r g t B V F a w}{C₀:Fixed h E}(U:Witness C₀)
theorem Witness.sfV:Nonempty (Mate U.T):=by
 have he:=C₀.sgn U.split (label U.y)
 rw[←U.center,←C₀.seL,←U.auP] at he
 have hd:U.T.Q∣sample 0 (label U.y) (crown U.J.Q):=by
  apply U.T.primitive.dvd_of_dvd_mul_left
  rw[←he]
  exact dvd_mul_right ..
 obtain⟨R,hr⟩:=hd
 have ht:R*U.T.Q=sample 0 (label U.y) (crown U.J.Q):=(mul_comm ..).trans hr.symm
 refine⟨⟨U.J.Q,R,C₀.jet.le,C₀.nua.le,U.J.jet,U.J.slope,U.J.height,ht,?_,U.J.adO,?_,
  raw C₀.f U.y,C₀.solves _ (C₀.subset U.hy),U.active⟩⟩
 · apply mul_left_cancel₀ U.T.saW
   rw[he,hr]
   ring
 · intro u
   have hh:=C₀.sgh U.split (label U.y) u
   rw[nsT (rWe C₀.jet.le) u 0,nsT (rWe U.J.jet) u 0,
    ←U.T.aGe,←ht] at hh
   apply mul_left_cancel₀ U.T.saW
   linear_combination hh
end rZc.Fixed
namespace Mate
variable(D:Mate W)
theorem sfp(hR:D.R≠0):∃V:Root D.G (label y),
  V.Q=W.Q∧V.N=W.N∧V.R=D.R:=by
 have hd:D.R.natDegree+W.Q.natDegree≤ht D.G-4*d₀:=by
  rw[←Polynomial.natDegree_mul hR W.saW,D.aGe]
  exact(dU9 (f:=0) (by simp) _ _).trans (rWf D.G)
 refine⟨⟨W.Q,W.N,D.R,W.saW,hR,W.primitive,D.aGe,D.low,hd,?_⟩,rfl,rfl,rfl⟩
 by_cases he:W.N=0
 · rw[he,Polynomial.natDegree_zero]
   omega
 rw[←Polynomial.natDegree_mul hR he,D.low]
 exact(dU9 (f:=0) (by simp) _ _).trans ((nrM D.G).trans
  (by unfold d₀;omega))
theorem radius:D.R.natDegree+gc6.radius W≤ht P-4*d₀:=by
 by_cases hR:D.R=0
 · rw[hR,Polynomial.natDegree_zero,zero_add]
   exact(Nat.le_add_left ..).trans (gc6.sd9 W)
 obtain⟨V,hQ,hN,hR⟩:=D.sfp hR
 have hh:=gc6.sd9 V
 rw[gc6.radius,hQ,hN,hR] at hh
 exact hh.trans (Nat.sub_le_sub_right D.height _)
end Mate
end
namespace sff
variable{M N:aB3}{u v:Poly}{j k n m:ℕ}
/- QuartzBiformSize -/
section
def Low(u:Poly)(j n:ℕ):Prop:=u≠0→u.natDegree+j≤n
theorem Low.sub(hu:Low u j n)(hv:Low v j n):Low (u-v) j n:=by
 by_cases h:v=0
 · rwa[h,sub_zero]
 by_cases h':u=0
 · rw[h',zero_sub]
   intro _
   rw[Polynomial.natDegree_neg]
   exact hv h
 intro _
 apply(Nat.add_le_add_right (Polynomial.natDegree_sub_le ..) _).trans
 rw[←max_add_add_right]
 exact max_le (hu h') (hv h)
theorem Low.mul(hu:Low u j n)(hv:v.natDegree≤k):Low (v*u) j (n+k):=by
 intro hn
 have:=hu (right_ne_zero_of_mul hn)
 exact(Nat.add_le_add_right Polynomial.natDegree_mul_le _).trans (by omega)
theorem Low.pure(hu:Low u j n)(hk:k≤j):Low u k n:=fun he=>
 (Nat.add_le_add_left hk _).trans (hu he)
def Small(M:aB3)(n:ℕ):Prop:= ∀i,Low (M.coeff i) (i*d₀) n
theorem Small.extend(hM:Small M n)(hn:n≤ m):Small M m:=
 fun i hi=>(hM i hi).trans hn
theorem Small.sub(hM:Small M n)(hN:Small N n):Small (M-N) n:=by
 intro i
 rw[Polynomial.coeff_sub]
 exact(hM i).sub (hN i)
theorem Small.mul(hM:Small M n)(hu:u.natDegree≤k):
  Small (Polynomial.C u*M) (n+k):=by
 intro i
 rw[Polynomial.coeff_C_mul]
 exact(hM i).mul hu
theorem Small.term(u:Poly)(h:u.natDegree+j*d₀≤n):
  Small (Polynomial.C u*Polynomial.X^j) n:=by
 intro i
 rw[Polynomial.coeff_C_mul_X_pow]
 split
 · subst i
   exact fun _=>h
 · exact fun hn=>(hn rfl).elim
theorem Small.sum{ι:Type}(s:Finset ι)(f:ι→aB3)
  (hf:∀i∈s,Small (f i) n):Small (∑i∈s,f i) n:=by
 intro k
 rw[Polynomial.finsetSum_coeff]
 intro hn
 obtain⟨i,hi,he⟩:=exists_ne_zero_of_sum_ne_zero hn
 have h₀:=hf i hi k he
 have hd:(∑i∈s,(f i).coeff k).natDegree≤n-k*d₀:=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi=>by
   by_cases hc:(f i).coeff k=0
   · rw[hc,Polynomial.natDegree_zero]
     exact Nat.zero_le _
   · exact Nat.le_sub_of_add_le (hf i hi k hc)
 omega
end
/- QuartzBiformPanel -/
section
def base(a z:L)(d:Exp):Poly:=
 Polynomial.C (a*0^d 1*z^d 3)*Polynomial.X^d 2
def value(z:L)(P:Panel):aB3:=
 ∑d∈P.support,Polynomial.C (base (P.coeff d) z d)*Polynomial.X^d 0
theorem apL(P:Panel)(z:L):(value z P).natDegree≤a7P P:=by
 refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd=> ?_
 refine(Polynomial.natDegree_C_mul_le ..).trans ?_
 rw[Polynomial.natDegree_X_pow]
 exact(Nat.le_add_right ..).trans (a7Q hd)
theorem h5F(P:Panel)(z:L):Small (value z P) (ht P):=by
 refine Small.sum _ _ fun d hd=>Small.term _ ?_
 have h:(base (P.coeff d) z d).natDegree≤d 2:=by
  refine(Polynomial.natDegree_C_mul_le ..).trans ?_
  rw[Polynomial.natDegree_X_pow]
 have:=nqQ hd
 rw[grade] at this
 unfold d₀ at *
 omega
theorem sgr(P:Panel)(z:L)(f:Poly):
  (value z P).eval f=insert f 0 z P:=by
 conv_rhs=>rw[P.as_sum,map_sum]
 rw[value,Polynomial.eval_finsetSum]
 refine sum_congr rfl fun d _=> ?_
 simp only[base,nsw,Polynomial.eval_mul,Polynomial.eval_C,
  Polynomial.eval_pow,Polynomial.eval_X,map_mul,map_pow,map_zero,Polynomial.eval_zero]
 ring
theorem decompose(hv:degreeOf 1 P≤1)(z:L)(f:Poly):
  sample f z P=(value z P).eval f+f.derivative*sample f z (slope P):=by
 rw[r7o.scx hv,sgr,sample]
 rw[P.as_sum,map_sum,map_sum,map_sum,←sum_sub_distrib,mul_sum,←sum_add_distrib]
 refine sum_congr rfl fun d hd=> ?_
 have hh:=degreeOf_le_iff.mp hv d hd
 rw[nsw,nsw,nsw]
 rcases show d 1=0∨d 1=1 by omega with he|he<;>rw[he]<;>ring
end
end sff
/- QuartzBiformMate -/
section
namespace Mate
variable(D:Mate W)
open sff
def form:=Polynomial.C W.R*value (label y) D.G-Polynomial.C D.R*value (label y) P
theorem sfH(f:Poly):D.form.eval f =
  W.R*sample f (label y) D.G-D.R*sample f (label y) P:=by
 rw[form,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_mul,
  Polynomial.eval_C,Polynomial.eval_C,decompose D.rRD,decompose D.bound]
 linear_combination -f.derivative*D.align f
theorem sfI:D.form≠0:=by
 obtain⟨u,h₁,h₂⟩:=D.active
 intro he
 have hm:=D.sfH u
 rw[he,Polynomial.eval_zero,h₁,mul_zero,sub_zero] at hm
 exact mul_ne_zero W.saZ h₂ hm.symm
theorem degree:D.form.natDegree≤4:=
 (Polynomial.natDegree_sub_le ..).trans (max_le
  ((Polynomial.natDegree_C_mul_le ..).trans ((apL ..).trans D.width))
  ((Polynomial.natDegree_C_mul_le ..).trans ((apL ..).trans D.jet)))
theorem small:Small D.form (4*d₀+2*(ht P-4*d₀)-gc6.radius W):=by
 have:=gc6.sd9 W
 have:=D.radius
 have:=D.height
 exact(((h5F D.G (label y)).mul (le_refl W.R.natDegree)).extend (by omega)).sub
  (((h5F P (label y)).mul (le_refl D.R.natDegree)).extend (by omega))
open gc6 (sdk)
variable{A:Frame}{q n:ℕ}
def sfj(A:Frame)(n:ℕ):=sdk A^n∣W.R∧sdk A^n∣D.R
theorem shares₀(A:Frame):D.sfj A 0:=by simp[sfj]
theorem shares₄(ht:a9b^4∣A.shift P):D.sfj A 1:=by
 unfold sfj
 rw[pow_one]
 refine⟨W.trace₄ A D.jet D.rRD ht,?_⟩
 by_cases hr:D.R=0
 · rw[hr];exact dvd_zero _
 obtain⟨V,hQ,hN,hR⟩:=D.sfp hr
 rw[←hR]
 exact V.trace₄ A D.width D.bound (D.adO A _ ht)
theorem sgd(hg:¬ W.amg A)
  (h:∀G,degreeOf 1 G≤1→a9b^q∣A.shift G→a9b^n∣A.shift (tip G))
  (ht:a9b^q∣A.shift P):D.sfj A n:=by
 refine⟨W.qs0 A D.jet D.rRD (h P D.rRD ht) hg,?_⟩
 by_cases hr:D.R=0
 · rw[hr];exact dvd_zero _
 obtain⟨V,hQ,hN,hR⟩:=D.sfp hr
 rw[←hR]
 refine V.qs0 A D.width D.bound (h _ D.bound (D.adO A _ ht)) ?_
 simpa only[Root.amg,Root.aQI,hQ,hN] using hg
theorem shares₃(hg:¬ W.amg A)(ht:a9b^3∣A.shift P):D.sfj A 1:=
 D.sgd hg (fun _=>A.tip_dvd₃) ht
theorem shares₅(hg:¬ W.amg A)(ht:a9b^5∣A.shift P):D.sfj A 2:=
 D.sgd hg (fun _=>A.tip_dvd₅) ht
theorem sfN(hs:D.sfj A n)(ht:a9b^q∣A.shift P){f:Poly}(hf:A.hit f (label y)):
  sdk A^(q+n)∣D.form.eval f:=by
 rw[D.sfH,pow_add,mul_comm (sdk A^q)]
 exact dvd_sub (mul_dvd_mul hs.1 (A.a7c hf (D.adO A _ ht)))
  (mul_dvd_mul hs.2 (A.a7c hf ht))
end Mate
end
end
end ajz
end a6H
end
end a6I
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
/- QuartzBiformCenter -/
noncomputable section
namespace a6I
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open Finset MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical
namespace a6H
namespace ajz
section
open rZc Projection
variable{P:Panel}{y:K}{W:Root P (label y)}
namespace sff
variable{M N:aB3}{u v:Poly}{j k n m:ℕ}
section
open gc6 (radius sdk)
variable(W:Root P (label y))
section
def axis:aB3:=Polynomial.C W.N+Polynomial.C W.Q*Polynomial.X
theorem sgz(u:Poly):(axis W).eval u=W.aQI u:=by
 simp[axis,Root.aQI]
def project(n:ℕ)(M:aB3):Poly:=
 ∑i∈M.support,M.coeff i*(-W.N)^i*W.Q^(n-i)
theorem d4x(hM:M.natDegree≤n)(h:Small M m):
  (project W n M).natDegree≤ m+n*radius W:=by
 refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi=> ?_
 have hx:=h i (Polynomial.mem_support_iff.mp hi)
 have hi':=(Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hi)).trans hM
 obtain⟨h₁,h₂⟩:=gc6.sd8 W
 refine Polynomial.natDegree_mul_le.trans
  ((Nat.add_le_add_right Polynomial.natDegree_mul_le _).trans ?_)
 rw[Polynomial.natDegree_pow,Polynomial.natDegree_pow,Polynomial.natDegree_neg]
 have hu:=Nat.mul_le_mul_left i h₁
 have hv:=Nat.mul_le_mul_left (n-i) h₂
 rw[Nat.mul_add] at hu
 have he:i*radius W+(n-i)*radius W=n*radius W:=by
  rw[←Nat.add_mul,Nat.add_sub_of_le hi']
 omega
theorem sgD(u:Poly)(hi:j≤n):
  axis W∣Polynomial.C W.Q^n*(Polynomial.C u*Polynomial.X^j) -
   Polynomial.C (u*(-W.N)^j*W.Q^(n-j)):=by
 have hh:axis W∣(Polynomial.C W.Q*Polynomial.X)^j -
   (Polynomial.C (-W.N):aB3)^j:=by
  refine dvd_trans ?_ (sub_dvd_pow_sub_pow ..)
  rw[map_neg,sub_neg_eq_add,add_comm]
  exact dvd_refl _
 have hm:(Polynomial.C W.Q:aB3)^n=Polynomial.C W.Q^j*Polynomial.C W.Q^(n-j):=by
  rw[←pow_add,Nat.add_sub_of_le hi]
 rw[hm,map_mul,map_mul,map_pow,map_pow]
 convert dvd_mul_of_dvd_right hh (Polynomial.C u*Polynomial.C W.Q^(n-j)) using 1
 rw[mul_pow]
 ring
theorem sgC(hM:M.natDegree≤n):
  axis W∣Polynomial.C W.Q^n*M-Polynomial.C (project W n M):=by
 unfold project
 conv_rhs=>lhs;rhs;rw[M.as_sum_support_C_mul_X_pow]
 rw[map_sum,mul_sum,←sum_sub_distrib]
 refine Finset.dvd_sum fun i hi=>sgD W _ ?_
 exact(Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hi)).trans hM
end
/- QuartzBiformDivide -/
section
theorem sgE:IsRelPrime (axis W) (Polynomial.C W.Q):=by
 intro D ha hd
 have hs:=Polynomial.natDegree_le_of_dvd hd (Polynomial.C_ne_zero.mpr W.saW)
 rw[Polynomial.natDegree_C] at hs
 have he:=Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hs)
 rw[he] at ha hd ⊢
 apply IsUnit.map
 refine W.primitive ?_ ?_
 · simpa using (Polynomial.C_dvd_iff_dvd_coeff _ _).mp hd 0
 · simpa[axis] using (Polynomial.C_dvd_iff_dvd_coeff _ _).mp ha 0
theorem sgx:(axis W).natDegree=1:=by
 rw[axis,Polynomial.natDegree_add_eq_right_of_natDegree_lt,Polynomial.natDegree_C_mul_X _ W.saW]
 rw[Polynomial.natDegree_C,Polynomial.natDegree_C_mul_X _ W.saW]
 decide
theorem sgB:axis W≠0:=by
 intro h
 have he:=sgx W
 rw[h,Polynomial.natDegree_zero] at he
 contradiction
theorem sgy(hM:M.natDegree≤n)(h:project W n M=0):axis W∣M:=by
 have he:=sgC W hM
 rw[h,map_zero,sub_zero] at he
 exact(sgE W).pow_right.dvd_of_dvd_mul_left he
theorem sg5(hM:M.natDegree≤n)(u:Poly):
  W.aQI u∣W.Q^n*M.eval u-project W n M:=by
 have he:=map_dvd (Polynomial.evalRingHom u) (sgC W hM)
 simpa only[Polynomial.coe_evalRingHom,sgz,Polynomial.eval_sub,Polynomial.eval_mul,
  Polynomial.eval_pow,Polynomial.eval_C] using he
theorem sg3{A:Frame}(hM:M.natDegree≤n)(hg:W.amg A)
  (hk:1≤k)(h:∀f,A.hit f (label y)→sdk A^k∣M.eval f):
  sdk A^k∣project W n M:=by
 obtain⟨f,hf,hh⟩:=W.sa0 A hg hk
 apply(dvd_sub_right (dvd_mul_of_dvd_right (h f hf) (W.Q^n))).mp
 exact hh.trans (sg5 W hM f)
theorem sg7{t:Poly}(hd:Polynomial.C t∣M):
  t∣project W n M:=by
 refine Finset.dvd_sum fun i _=>dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ?_ _) _
 exact(Polynomial.C_dvd_iff_dvd_coeff _ _).mp hd i
end
/- QuartzBiformQuotient -/
section
theorem Low.shn(h:Low u (j+k) n)(hv:v.natDegree≤k):Low (v*u) j n:=by
 intro he
 have:=h (right_ne_zero_of_mul he)
 exact(Nat.add_le_add_right Polynomial.natDegree_mul_le _).trans (by omega)
theorem Low.sgH(h:Low (v*u) j n)(hv:v≠0):Low u (j+v.natDegree) n:=by
 intro he
 have hh:=h (mul_ne_zero hv he)
 rw[Polynomial.natDegree_mul hv he] at hh
 omega
theorem sgv(M:aB3)(i:ℕ):
  (axis W*M).coeff (i+1)=W.N*M.coeff (i+1)+W.Q*M.coeff i:=by
 rw[axis,add_mul,mul_assoc,Polynomial.coeff_add,Polynomial.coeff_C_mul,
  Polynomial.coeff_C_mul,Polynomial.coeff_X_mul]
theorem sgw(M:aB3):
  (axis W*M).coeff 0=W.N*M.coeff 0:=by
 rw[axis,add_mul,mul_assoc,Polynomial.coeff_add,Polynomial.coeff_C_mul,
  Polynomial.coeff_C_mul,Polynomial.coeff_X_mul_zero,mul_zero,add_zero]
theorem sgG(h:Small (axis W*M) n)(i:ℕ):
  Low (M.coeff i) (i*d₀+(d₀+radius W)) n:=by
 let Ok (j:ℕ):=Low (M.coeff j) (j*d₀+(d₀+radius W)) n
 let S:=M.support.filter fun j=> ¬Ok j
 have hh (j:ℕ) (hj:¬Ok j):j∈S:=mem_filter.mpr
  ⟨Polynomial.mem_support_iff.mpr (fun he=>hj (fun hn=>(hn he).elim)),hj⟩
 by_contra hi
 have hs:S.Nonempty:=⟨i,hh i hi⟩
 obtain⟨hN,hQ⟩:=gc6.sd8 W
 by_cases he:W.Q.natDegree=radius W
 · let j:=S.max' hs
   have hj':Ok (j+1):=by
    by_contra hn
    exact Nat.not_succ_le_self j (le_max' S _ (hh _ hn))
   have h₁:=h (j+1)
   rw[sgv] at h₁
   have h₂:=h₁.sub (Low.shn hj' hN)
   rw[add_sub_cancel_left] at h₂
   have h₃:=h₂.sgH W.saW
   rw[Nat.add_mul,one_mul,he,Nat.add_assoc] at h₃
   exact(mem_filter.mp (S.max'_mem hs)).2 h₃
 · have hv:W.N.natDegree=d₀+radius W:=by
    unfold gc6.radius at *
    omega
   have hn:W.N≠0:=by
    intro hn
    rw[hn,Polynomial.natDegree_zero] at hv
    unfold d₀ at hv
    omega
   obtain⟨j,hj,hj'⟩:=S.exists_min_image id hs
   have h₁:=h j
   have h₂:Low (W.N*M.coeff j) (j*d₀) n:=by
    cases j with
    | zero=>rw[sgw] at h₁;exact h₁
    | succ j=>
     have hj₀:Ok j:=by
      by_contra hne
      exact Nat.not_succ_le_self j (hj' j (hh j hne))
     have hj₁:Low (M.coeff j) ((j+1)*d₀+radius W) n:=by
      rw[Nat.add_mul,one_mul,Nat.add_assoc]
      exact hj₀
     rw[sgv] at h₁
     have h₃:=h₁.sub (hj₁.shn hQ)
     rw[add_sub_cancel_right] at h₃
     exact h₃
   have h₃:=h₂.sgH hn
   rw[hv] at h₃
   exact(mem_filter.mp hj).2 h₃
theorem quotient(hM:M.natDegree≤j+1)(hn:M≠0)(hs:Small M n)
  (h:project W (j+1) M=0):∃J,M=axis W*J∧J≠0 ∧
   J.natDegree≤j∧Small J (n-(d₀+radius W))∧d₀+radius W≤n:=by
 obtain⟨J,hJ⟩:=sgy W hM h
 have hne:=right_ne_zero_of_mul (hJ.symm.trans_ne hn)
 rw[hJ,Polynomial.natDegree_mul (sgB W) hne,sgx] at hM
 rw[hJ] at hs
 refine⟨J,hJ,hne,by omega,fun i hi=> ?_,?_⟩
 · exact Nat.le_sub_of_add_le (by rw[Nat.add_assoc];exact sgG W hs i hi)
 · have:=sgG W hs _ (Polynomial.leadingCoeff_ne_zero.mpr hne)
   omega
end
end
section
open gc6 (sdk)
variable{A D:Frame}{z:L}
/- QuartzBiformVertical -/
section
def d4Q(A:Frame)(n:ℕ)(M:aB3):=Polynomial.C (sdk A^n)∣M
theorem bpb:d4Q A n M↔ ∀i,sdk A^n∣M.coeff i:=
 Polynomial.C_dvd_iff_dvd_coeff ..
theorem d4Q.eval(h:d4Q A n M)(f:Poly):sdk A^n∣M.eval f:=by
 simpa only[Polynomial.coe_evalRingHom,Polynomial.eval_C] using
  (map_dvd (Polynomial.evalRingHom f) (show Polynomial.C _∣M from h))
theorem d4Q.apx(h:d4Q A n M)(W:Root P (label y))(j:ℕ):
  sdk A^n∣project W j M:=sg7 W h
theorem d4Q.weak(h:d4Q A n M)(hj:j≤n):d4Q A j M:=
 (map_dvd Polynomial.C (pow_dvd_pow (sdk A) hj)).trans h
theorem shp(h:∀x:L,sdk A∣M.eval (Polynomial.C x)):
  Polynomial.C (sdk A)∣M:=by
 have hm:M.map (Polynomial.evalRingHom A.α)=0:=by
  apply Polynomial.funext
  intro x
  have he:=Polynomial.eval_map_apply (p:=M) (Polynomial.evalRingHom A.α) (Polynomial.C x)
  simp only[Polynomial.coe_evalRingHom,Polynomial.eval_C] at he
  rw[he,Polynomial.eval_zero]
  exact Polynomial.dvd_iff_isRoot.mp (h x)
 refine(Polynomial.C_dvd_iff_dvd_coeff _ _).mpr fun i=>Polynomial.dvd_iff_isRoot.mpr ?_
 have hh:=congrArg (fun p:Poly=>p.coeff i) hm
 simpa only[Polynomial.IsRoot.def,Polynomial.coeff_map,Polynomial.coe_evalRingHom,Polynomial.coeff_zero] using hh
theorem shq(h:∀x:L,sdk A^n∣M.eval (Polynomial.C x)):d4Q A n M:=by
 induction n generalizing M with
 | zero=>simp[d4Q]
 | succ n ih=>
  have hh:=shp (A:=A) (M:=M) (fun x=>
   (dvd_pow_self (sdk A) (Nat.succ_ne_zero n)).trans (h x))
  obtain⟨N,hn⟩:=hh
  rw[hn,d4Q,pow_succ',map_mul]
  refine mul_dvd_mul (dvd_refl _) (ih ?_)
  intro x
  have he:=h x
  rw[hn,pow_succ',Polynomial.eval_mul,Polynomial.eval_C] at he
  exact(mul_dvd_mul_iff_left (Polynomial.X_sub_C_ne_zero A.α)).mp he
def localize(A:Frame)(z:L)(M:aB3):=
 (Polynomial.taylor (Polynomial.C (A.c z)) M).comp (Polynomial.C (sdk A)*Polynomial.X)
def sgu(A:Frame)(z:L)(n:ℕ)(M:aB3):=d4Q A n (localize A z M)
theorem afE(h:∀f,A.hit f z→sdk A^n∣M.eval f):sgu A z n M:=by
 apply shq
 intro x
 rw[localize,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,
  Polynomial.taylor_eval]
 apply h
 simp[Frame.hit,sdk]
theorem sgu.hit(h:sgu A z n M)(hf:A.hit u z):sdk A^n∣M.eval u:=by
 have hs:sdk A∣u-Polynomial.C (A.c z):=by
  rw[sdk,Polynomial.dvd_iff_isRoot,Polynomial.IsRoot.def,Polynomial.eval_sub,
   Polynomial.eval_C,show u.eval A.α=A.c z from hf,sub_self]
 obtain⟨v,hv⟩:=hs
 have he:=d4Q.eval h v
 rwa[localize,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,
  Polynomial.taylor_eval,←hv,sub_add_cancel] at he
end
/- QuartzBiformThick -/
section
theorem aha{S:Type} [CommRing S][IsDomain S]{a b t:S}(ht:Prime t)
  (ha:¬t^(n+1)∣a)(h:t^(m+n)∣a*b):t^m∣b:=by
 induction n generalizing a with
 | zero=>
  rw[pow_one] at ha
  exact ht.pow_dvd_of_dvd_mul_left _ ha h
 | succ n ih=>
  by_cases he:t∣a
  · obtain⟨c,rfl⟩:=he
    apply ih (a:=c) (fun hd=>ha (by rw[pow_succ'];exact mul_dvd_mul_left _ hd))
    rw[←Nat.add_assoc,pow_succ',mul_assoc] at h
    exact(mul_dvd_mul_iff_left ht.ne_zero).mp h
  · exact ht.pow_dvd_of_dvd_mul_left _ he ((pow_dvd_pow _ (Nat.le_add_right ..)).trans h)
theorem vertical_strip(ha:¬d4Q A (n+1) M)(h:d4Q A (m+n) (M*N)):
  d4Q A m N:=by
 unfold d4Q at *
 rw[map_pow] at ha h ⊢
 exact aha (Polynomial.prime_C_iff.mpr (Polynomial.prime_X_sub_C _)) ha h
theorem sgA(A:Frame)(z:L)(W:Root P (label y)):
  localize A z (axis W) =
   Polynomial.C (W.aQI (Polynomial.C (A.c z))) +
   Polynomial.C (W.Q*sdk A)*Polynomial.X:=by
 rw[localize,axis,Root.aQI,map_add,Polynomial.taylor_mul,Polynomial.taylor_C,
  Polynomial.taylor_C,Polynomial.taylor_X,Polynomial.add_comp,Polynomial.C_comp,
  Polynomial.mul_comp,Polynomial.C_comp,Polynomial.add_comp,Polynomial.X_comp,Polynomial.C_comp,
  map_add,map_mul,map_mul]
 ring
theorem sgu.drop{W:Root P (label y)}(h:sgu A (label y) (m+n) (axis W*N))
  (hn:(W.amg A∧n=1)∨(¬W.amg A∧n=0)):sgu A (label y) m N:=by
 have he:¬d4Q A (n+1) (localize A (label y) (axis W)):=by
  rw[sgA,bpb]
  rintro hh
  rcases hn with ⟨hg,rfl⟩|⟨hg,rfl⟩
  · have h₁:=hh 1
    simp only[Polynomial.coeff_add,Polynomial.coeff_C,one_ne_zero,ite_false,
     Polynomial.coeff_mul_X,Polynomial.coeff_C_zero,zero_add] at h₁
    rw[pow_succ] at h₁
    have h₂:=(mul_dvd_mul_iff_right (Polynomial.X_sub_C_ne_zero A.α)).mp h₁
    rw[pow_one] at h₂
    exact W.saP A hg (Polynomial.dvd_iff_isRoot.mp h₂)
  · apply hg
    apply Polynomial.dvd_iff_isRoot.mp
    simpa[sdk] using hh 0
 apply vertical_strip he
 unfold sgu localize at h
 rw[Polynomial.taylor_mul,Polynomial.mul_comp] at h
 exact h
theorem sgu.weak(h:sgu A z n M)(hj:j≤n):sgu A z j M:=
 d4Q.weak h hj
theorem sgu.aFk(h:sgu A z n M)(i:ℕ)(hk:k+i≤n):
  sdk A^k∣(Polynomial.taylor (Polynomial.C (A.c z)) M).coeff i:=by
 have hh:=bpb.mp h i
 rw[localize,Polynomial.comp_C_mul_X_coeff] at hh
 have he:=(pow_dvd_pow _ hk).trans hh
 rw[pow_add] at he
 exact(mul_dvd_mul_iff_right (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero A.α))).mp he
theorem shr(u:Poly)(h:d4Q A n (Polynomial.taylor u M)):
  d4Q A n M:=by
 apply shq
 intro x
 have hd:=h.eval (Polynomial.C x-u)
 rwa[Polynomial.taylor_eval,sub_add_cancel] at hd
theorem sgu.vertical(h:sgu A z n M)(hM:M.natDegree≤j)(hk:k+j≤n):
  d4Q A k M:=by
 apply shr (Polynomial.C (A.c z))
 rw[bpb]
 intro i
 by_cases hi:i≤j
 · exact h.aFk i (by omega)
 rw[Polynomial.coeff_eq_zero_of_natDegree_lt (by rw[Polynomial.natDegree_taylor];omega)]
 exact dvd_zero _
end
/- QuartzBiformLeading -/
section
theorem aMm(hM:M.natDegree≤j)(u:Poly):
  (Polynomial.taylor u M).coeff j=M.coeff j:=by
 rcases hM.eq_or_lt with rfl|h
 · exact Polynomial.coeff_taylor_natDegree ..
 rw[Polynomial.coeff_eq_zero_of_natDegree_lt h,
  Polynomial.coeff_eq_zero_of_natDegree_lt (by rw[Polynomial.natDegree_taylor];exact h)]
def agZ(u:Poly)(j:ℕ)(M:aB3):=
 Polynomial.C (M.coeff j)*(Polynomial.X-Polynomial.C u)^j
theorem sgu.sgM(h:sgu A z n M)(hM:M.natDegree≤j)(hk:k+j≤n):
  d4Q A (k+1) (M-agZ (Polynomial.C (A.c z)) j M):=by
 apply shr (Polynomial.C (A.c z))
 rw[bpb,agZ,map_sub,Polynomial.taylor_mul,Polynomial.taylor_C,
  Polynomial.taylor_pow,map_sub,Polynomial.taylor_X,Polynomial.taylor_C,add_sub_cancel_right]
 intro i
 rw[Polynomial.coeff_sub,Polynomial.coeff_C_mul_X_pow]
 split
 · subst i
   rw[aMm hM,sub_self]
   exact dvd_zero _
 · rename_i hi
   rw[sub_zero]
   by_cases hl:i<j
   · exact h.aFk i (by omega)
   rw[Polynomial.coeff_eq_zero_of_natDegree_lt (by rw[Polynomial.natDegree_taylor];omega)]
   exact dvd_zero _
theorem sgu.av2(h:sgu A z n M)(hM:M.natDegree≤j)(hk:k+j≤n)
  (u:Poly)(hd:u.eval A.α≠A.c z)(he:sdk A^(k+1)∣M.eval u):
  d4Q A (k+1) M:=by
 let t:=Polynomial.C (A.c z)
 have hh:=h.sgM hM hk
 have hv:=hh.eval u
 rw[agZ,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
  Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] at hv
 have hu:=(dvd_sub_right he).mp hv
 have hc:IsCoprime (sdk A) (u-t):=
  (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr fun hh=>hd (by
   have he:=Polynomial.dvd_iff_isRoot.mp hh
   rw[Polynomial.IsRoot.def,Polynomial.eval_sub,show t.eval A.α=A.c z from Polynomial.eval_C,
    sub_eq_zero] at he
   exact he)
 have hm:=hc.pow.dvd_of_dvd_mul_right hu
 unfold d4Q at *
 exact(dvd_sub_left (dvd_mul_of_dvd_left (map_dvd Polynomial.C hm)
  ((Polynomial.X-Polynomial.C t)^j))).mp hh
theorem d4Q.sub{J:aB3}(h:d4Q A k (M-J))(hj:d4Q A k J):
  d4Q A k M:=(dvd_sub_left hj).mp h
theorem d4Q.divide{W:Root P (label y)}(h:d4Q A k (axis W*M)):
  d4Q A k M:=by
 have h₀:¬d4Q A (0+1) (axis W):=by
  rw[bpb]
  intro hh
  apply Polynomial.not_isUnit_X_sub_C A.α
  apply W.primitive
  · simpa[axis,sdk] using hh 1
  · simpa[axis,sdk] using hh 0
 exact vertical_strip h₀ h
end
end
end sff
section
open sff aaf gc6 seV
variable{A:Frame}{q:ℕ}{R:Entry P A q}{D:Mate W}
/- QuartzBiformStation -/
section
structure nrT(D:Mate W) (R:Entry P A q):Prop where
 main:a9b^q∣A.shift P
 line:r7o.line (A.move P)≠0→(r7o.line (A.move P)).eval (label y)≠0
namespace nrT
variable(S:nrT D R)
include S
theorem action:a9b^R.tag.main∣A.shift P:=by rw[R.main];exact S.main
theorem mGM(hs:R.tag.simple):
  R.D.c (label y)≠A.c (label y) ∧
   sdk A^(R.tag.second+1)∣D.form.eval (Polynomial.C (R.D.c (label y))):=by
 have b:=R.branch hs
 have h₄:a9b^4∣A.shift P:=by
  have he:R.tag.main=4:=by rcases hs with h|h<;>rw[h]<;>rfl
  have h:=S.action
  rwa[he] at h
 have hd:=D.shares₄ h₄
 have hk:sdk R.D=sdk A:=by rw[sdk,sdk,R.auP]
 have hh:D.sfj R.D 1:=by rwa[Mate.sfj,hk]
 refine⟨?_,?_⟩
 · exact sub_ne_zero.mp (right_ne_zero_of_mul ((b.root (label y)).trans_ne (S.line b.active)))
 · rw[←hk]
   exact D.sfN hh R.action Polynomial.eval_C
omit S in
theorem aum(ht:a9b^4∣A.shift P):
  sgu A (label y) 5 D.form∧d4Q A 1 D.form:=by
 have hh:sgu A (label y) 5 D.form:=
  afE (fun _=>D.sfN (D.shares₄ ht) ht)
 exact⟨hh,hh.vertical D.degree Dp⟩
theorem gjl(hs:R.tag.simple):d4Q A 2 D.form:=by
 have h₄:a9b^4∣A.shift P:=by
  have he:R.tag.main=4:=by rcases hs with h|h<;>rw[h]<;>rfl
  have h:=S.action
  rwa[he] at h
 obtain⟨hd,hm⟩:=S.mGM hs
 refine(aum (D:=D) h₄).1.av2 D.degree Dp _
  (by rwa[Polynomial.eval_C]) ?_
 refine(pow_dvd_pow _ ?_).trans hm
 rcases hs with h|h<;>rw[h]<;>decide
omit S in
theorem arP(ht:a9b^3∣A.shift P)(hg:¬ W.amg A):
  sgu A (label y) 4 D.form∧d4Q A 1 D.form:=by
 have hs:=D.shares₃ hg ht
 refine⟨afE (fun _=>D.sfN hs ht),?_⟩
 exact dvd_sub (dvd_mul_of_dvd_left (map_dvd Polynomial.C hs.1) _)
  (dvd_mul_of_dvd_left (map_dvd Polynomial.C hs.2) _)
omit S in
theorem m0p(ht:a9b^5∣A.shift P)(hg:¬ W.amg A):
  sgu A (label y) 7 D.form∧d4Q A 3 D.form:=by
 have hh:sgu A (label y) 7 D.form:=
  afE (fun _=>D.sfN (D.shares₅ hg ht) ht)
 exact⟨hh,hh.vertical D.degree Dp⟩
end nrT
end
/- QuartzBiformOrdinary -/
section
def sgS(D:Mate W):=W.R^3*sff.project W 4 D.form
def sgU:Tag→ℕ
 | .n₃=>3 | .mobile=>4 | .forced=>4 | .once=>5 | .twice=>5 | .five=>9 | _=>0
theorem sgT(D:Mate W):(sgS D).natDegree≤4*d₀+5*(ht P-4*d₀):=by
 refine Polynomial.natDegree_mul_le.trans ?_
 rw[Polynomial.natDegree_pow]
 have h₀:=sff.d4x W D.degree D.small
 have h₁:=gc6.sd9 W
 omega
namespace nrT
variable(S:nrT D R)
include S
theorem sgV(hh:R.tag.main=4):
  sdk A^(if R.tag.simple then 5 else 4)∣sgS D:=by
 have ht:=S.action
 rw[hh] at ht
 have h₀:sdk A^(1*3)∣W.R^3:=by
  rw[pow_mul]
  exact pow_dvd_pow_of_dvd (D.shares₄ ht).1 _
 split
 · rename_i hs
   rw[show 5=1*3+2 by decide,pow_add]
   exact mul_dvd_mul h₀ ((S.gjl hs).apx W 4)
 · have hm:=mul_dvd_mul h₀ ((aum (D:=D) ht).2.apx W 4)
   rw[←pow_add] at hm
   exact hm
theorem sgW:sdk A^(sgU R.tag)∣sgS D:=by
 have ht:=S.action
 by_cases hs:R.tag.main=4
 · have hw:sgU R.tag=if R.tag.simple then 5 else 4:=by
    revert hs
    generalize R.tag=v
    cases v<;>simp[Tag.simple,Tag.main,sgU]
   rw[hw]
   exact S.sgV hs
 by_cases hs':R.tag.main=5
 · have hw:sgU R.tag=9:=by
    revert hs' hs
    generalize R.tag=v
    cases v<;>decide
   rw[hw]
   rw[hs'] at ht
   by_cases hg:W.amg A
   · have hd:=D.shares₄ ((pow_dvd_pow _ (by decide:4≤5)).trans ht)
     rw[show 9=1*3+6 by decide,pow_add,pow_mul]
     exact mul_dvd_mul (pow_dvd_pow_of_dvd hd.1 _) (sg3 W D.degree hg Dp
      (fun _=>D.sfN hd ht))
   · rw[show 9=2*3+3 by decide,pow_add,pow_mul]
     exact mul_dvd_mul (pow_dvd_pow_of_dvd (D.shares₅ hg ht).1 _)
      ((m0p (D:=D) ht hg).2.apx W 4)
 by_cases h₃:R.tag.main=3
 · have hw:sgU R.tag=3:=by
    revert h₃ hs' hs
    generalize R.tag=v
    cases v<;>decide
   rw[hw]
   rw[h₃] at ht
   by_cases hg:W.amg A
   · exact dvd_mul_of_dvd_right (sg3 W D.degree hg Dp
      (fun _=>D.sfN (D.shares₀ A) ht)) _
   · have h:=(D.shares₃ hg ht).1
     rw[pow_one] at h
     exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h 3) _
 have hw:sgU R.tag=0:=by
  revert h₃ hs' hs
  generalize R.tag=v
  cases v<;>decide
 rw[hw,pow_zero]
 exact one_dvd _
end nrT
end
end
end
/- QuartzBiformPrice -/
section
open avX
namespace rZc
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{P:Panel}{q:I→ℕ}{z y:K}{E:ℕ}
namespace Fixed
variable{h:Input r g t B V F a w}(C₀:Fixed h E)
open Projection aaf
variable(R:nft C₀.P (frame r B V F w) C₀.q)
def Ordinary:Prop:=
 (∑i,sgU (R.tags i))+6*B.natDegree≤4*d₀+5*(ht C₀.P-4*d₀)
namespace Witness
variable{C₀}(U:Witness C₀)(D:Mate U.T)(R:nft C₀.P (frame r B V F w) C₀.q)
theorem shc(i:I):nrT D (R i):=⟨C₀.aNT.acv i,U.regular i⟩
theorem agv(hn:sff.project U.T 4 D.form≠0):Ordinary C₀ R:=by
 have hp:sgS D≠0:=mul_ne_zero (pow_ne_zero _ U.T.saZ) hn
 have hh:avX.lift B^6∣sgS D:=by
  rw[show 6=2*3 by decide,pow_mul]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd U.square _) _
 exact(aDc hp hh (fun i=>sgU (R.tags i)) (fun i=>(U.shc D R i).sgW)
  C₀.aSW.injective (nvU h.agI)).trans (sgT D)
end Witness
theorem sgI(hs:1000000000≤degreeOf 3 C₀.P):
  Ordinary C₀ R∨ ∃(U:Witness C₀) (D:Mate U.T) (M:aB3),
   D.form=sff.axis U.T*M∧M≠0∧M.natDegree≤3 ∧
   sff.Small M (3*d₀+2*(ht C₀.P-4*d₀)-2*gc6.radius U.T):=by
 obtain⟨U⟩:=C₀.witness hs
 obtain⟨D⟩:=U.sfV
 by_cases he:sff.project U.T 4 D.form=0
 · obtain⟨M,hm,hn,ha,hb,hc⟩:=sff.quotient (j:=3) U.T D.degree D.sfI D.small he
   exact Or.inr ⟨U,D,M,hm,hn,ha,hb.extend (by omega)⟩
 exact Or.inl (U.agv D R he)
end Fixed
end rZc
end
section
open rZc Projection
variable{P:Panel}{y:K}{W:Root P (label y)}
/- QuartzBiformResidue -/
section
namespace sff
variable{M N:aB3}{u v:Poly}{j k n m:ℕ}
open gc6 (radius sdk)
variable(W:Root P (label y))
theorem sgL(u:Poly)(M:aB3)(j:ℕ):(agZ u j M).natDegree≤j:=by
 refine(Polynomial.natDegree_C_mul_le ..).trans ?_
 rw[Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one]
theorem sg6(W:Root P (label y))(M N:aB3)(n:ℕ):
  project W n (M-N)=project W n M-project W n N:=by
 have h (J:aB3) (hJ:J.support⊆M.support ∪ N.support):
   project W n J =
    ∑i∈M.support ∪ N.support,J.coeff i*(-W.N)^i*W.Q^(n-i):=by
  refine Finset.sum_subset hJ fun i _ hi=> ?_
  rw[Polynomial.notMem_support_iff.mp hi,zero_mul,zero_mul]
 have hr:(M-N).support⊆M.support ∪ N.support:=by
  intro i hi
  rw[Finset.mem_union]
  by_contra! hn
  exact(Polynomial.mem_support_iff.mp hi) (by rw[Polynomial.coeff_sub,
   Polynomial.notMem_support_iff.mp hn.1,Polynomial.notMem_support_iff.mp hn.2,sub_zero])
 rw[h _ hr,h M subset_union_left,h N subset_union_right,←sum_sub_distrib]
 exact sum_congr rfl fun i _=>by rw[Polynomial.coeff_sub,sub_mul,sub_mul]
theorem sg4(u:Poly)(M:aB3)(j:ℕ):
  project W j (agZ u j M)=M.coeff j*(-W.aQI u)^j:=by
 have he:axis W∣(Polynomial.C W.Q*(Polynomial.X-Polynomial.C u))^j -
   (Polynomial.C (-W.aQI u):aB3)^j:=by
  refine dvd_trans ?_ (sub_dvd_pow_sub_pow ..)
  rw[Root.aQI,map_neg,map_add,map_mul]
  convert dvd_refl (axis W) using 1
  unfold axis
  ring
 have h:=dvd_mul_of_dvd_left he (Polynomial.C (M.coeff j))
 have hh:=dvd_sub h (sgC W (sgL u M j))
 have hc:axis W∣Polynomial.C (project W j (agZ u j M) -
   M.coeff j*(-W.aQI u)^j):=by
  convert hh using 1
  rw[agZ,map_sub,map_mul,map_pow,mul_pow]
  ring
 by_contra hn
 have:=Polynomial.natDegree_le_of_dvd hc (Polynomial.C_ne_zero.mpr (sub_ne_zero.mpr hn))
 rw[sgx,Polynomial.natDegree_C] at this
 omega
variable{A:Frame}
theorem shm(h:sgu A (label y) n M)(hM:M.natDegree≤j)(hk:k+j≤n):
  sdk A^(k+1)∣project W j M-M.coeff j*(-W.aQI (gc6.aN9 A y))^j:=by
 have hh:=(h.sgM hM hk).apx W j
 rw[sg6,sg4] at hh
 exact hh
theorem sgO(hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (ht:a9b^(k+1+1)∣A.shift P):
  sdk A^k∣W.I₀-W.R*(2*W.aQI (gc6.aN9 A y)^3):=by
 have hh:A.hit (gc6.aN9 A y) (label y):=Polynomial.eval_C
 have hs:sdk A^k∣sample (gc6.aN9 A y) (label y) (slope P):=
  A.a7c hh ((pow_dvd_pow _ (Nat.le_succ k)).trans (Root.sa2 A ht))
 have hm:=A.a7c hh (Root.mgo A hv ht)
 rw[W.identity hu hv (gc6.aN9 A y),add_sub_cancel_right]
 exact dvd_sub (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hs _) _)
  (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hm _) _)
end sff
end
section
open sff aaf gc6 seV
variable{A:Frame}{q:ℕ}{R:Entry P A q}{D:Mate W}
open gc6 (sdk)
variable{M:aB3}{n m j k:ℕ}
/- QuartzBiformCubic -/
section
structure Cubic(D:Mate W) where
 M:aB3
 eqn:D.form=sff.axis W*M
 nz:M≠0
 degree:M.natDegree≤3
 small:Small M (3*d₀+2*(ht P-4*d₀)-2*gc6.radius W)
theorem sgN(W:Root P (label y))(hu:a7P P=4):
  W.I₀.natDegree≤3*d₀+(ht P-4*d₀)+2*gc6.radius W:=by
 have h₆:(6:Poly).natDegree≤0:=by simp
 have h₂:(2:Poly).natDegree≤0:=by simp
 have hN:=(gc6.sd8 W).1
 have hQ:=(sd8 W).2
 have hR:=sd9 W
 have hh:=rWp hu
 have hI:W.I₀.natDegree≤3*d₀+(ht P-4*d₀)+2*gc6.radius W:=by
  unfold Root.I₀
  apply sdc
  · exact sda
     ((deg_mul (deg_mul h₆ (deg_pow hQ 2)) (scZ hh (label y))).trans (by omega))
     ((deg_mul (deg_mul (deg_mul h₆ hQ) hN) (scY hh (label y))).trans (by omega))
  · exact(deg_mul (deg_mul h₂ (le_refl _)) (deg_pow hN 3)).trans (by omega)
 exact hI
namespace Cubic
variable(J:Cubic D)
def p:=J.M.coeff 3
def middle:=sff.project W 3 J.M
def test:=2*W.R*J.middle+J.p*W.I₀
theorem nwh:J.p.natDegree≤2*(ht P-4*d₀)-2*gc6.radius W:=by
 by_cases hh:J.p=0
 · rw[hh,Polynomial.natDegree_zero]
   exact Nat.zero_le _
 unfold p at *
 have h:=J.small 3 hh
 unfold d₀ at *
 omega
theorem sgQ:J.middle.natDegree≤3*d₀+2*(ht P-4*d₀)+gc6.radius W:=by
 have:=gc6.sd9 W
 exact(sff.d4x W J.degree J.small).trans (by omega)
theorem she(hu:a7P P=4):
  J.test.natDegree≤3*d₀+3*(ht P-4*d₀):=by
 have h₂:(2:Poly).natDegree≤0:=by simp
 have hR:=gc6.sd9 W
 exact gc6.sdc ((gc6.deg_mul (gc6.deg_mul h₂ (le_refl _)) J.sgQ).trans (by omega))
  ((gc6.deg_mul J.nwh (sgN W hu)).trans (by omega))
theorem shl(ht:a9b^n∣A.shift P)(hs:D.sfj A k)
  (hg:W.amg A)(hl:j+1≤n+k):sgu A (label y) j J.M:=by
 have hh:=afE (M:=D.form) (A:=A) (z:=label y) (fun _=>D.sfN hs ht)
 rw[J.eqn] at hh
 exact(hh.weak hl).drop (Or.inl ⟨hg,rfl⟩)
theorem shk(ht:a9b^n∣A.shift P)(hs:D.sfj A k)
  (hg:¬ W.amg A):sgu A (label y) (n+k) J.M:=by
 have hh:=afE (M:=D.form) (A:=A) (z:=label y) (fun _=>D.sfN hs ht)
 rw[J.eqn] at hh
 exact sgu.drop (n:=0) hh (Or.inr ⟨hg,rfl⟩)
end Cubic
end
/- QuartzBiformCancellation -/
section
namespace Cubic
variable(J:Cubic D)
theorem top_div(h:d4Q A k J.M):sdk A^k∣J.p:=bpb.mp h 3
theorem sgR(ht:a9b^n∣A.shift P)(hs:D.sfj A k)
  (hg:W.amg A)(hl:j+1≤n+k)(hj:1≤j):sdk A^j∣J.middle:=
 sff.sg3 W J.degree hg hj (fun _=>(J.shl ht hs hg hl).hit)
theorem shh(ht:a9b^(n+1)∣A.shift P)(hs:D.sfj A k)
  (hg:W.amg A)(hn:1≤n)(hj:j=0∨j+3≤n+k)
  (hm:m≤k+(n+k))(hm':m≤j+n):sdk A^m∣J.test:=by
 have hx:sdk A^(k+(n+k))∣2*W.R*J.middle:=by
  rw[pow_add]
  exact mul_dvd_mul (dvd_mul_of_dvd_right hs.1 _) (J.sgR ht hs hg (by omega) (by omega))
 have hp:sdk A^j∣J.p:=by
  rcases hj with rfl|h
  · rw[pow_zero];exact one_dvd _
  exact J.top_div ((J.shl (j:=n+k) ht hs hg (by omega)).vertical J.degree h)
 refine dvd_add ((pow_dvd_pow _ hm).trans hx) ((pow_dvd_pow _ hm').trans ?_)
 rw[pow_add]
 exact mul_dvd_mul hp (W.adO A hg hn D.jet D.rRD ht)
theorem shd(ht:a9b^(n+1+1)∣A.shift P)(hs:D.sfj A k)
  (hg:¬ W.amg A)(hj:j+3≤n+1+1+k)
  (hm:m≤k+(j+1))(hm':m≤j+n):sdk A^m∣J.test:=by
 have hh:=J.shk ht hs hg
 have hp:=J.top_div (hh.vertical J.degree hj)
 have h₁:=sff.shm W hh J.degree hj
 have h₂:=sff.sgO W D.jet D.rRD ht
 let a:=W.aQI (gc6.aN9 A y)
 have hx:J.test =
   2*W.R*(J.middle-J.p*(-a)^3)+J.p*(W.I₀-W.R*(2*a^3)):=by
  unfold test
  ring
 rw[hx]
 refine dvd_add ((pow_dvd_pow _ hm).trans ?_) ((pow_dvd_pow _ hm').trans ?_)
 · rw[pow_add]
   exact mul_dvd_mul (dvd_mul_of_dvd_right hs.1 _) h₁
 · rw[pow_add]
   exact mul_dvd_mul hp h₂
theorem shj(ht:a9b^3∣A.shift P):sdk A^2∣J.test:=by
 by_cases hg:W.amg A
 · exact J.shh (n:=2) (j:=0) ht (D.shares₀ A) hg Dp
    (Or.inl rfl) Dp Dp
 · exact J.shd (n:=1) (j:=1) ht (D.shares₃ hg ht) hg Dp
    Dp Dp
theorem shg(ht:a9b^4∣A.shift P):sdk A^4∣J.test:=by
 by_cases hg:W.amg A
 · exact J.shh (n:=3) (j:=1) ht (D.shares₄ ht) hg Dp
    (Or.inr Dp) Dp Dp
 · exact J.shd (n:=2) (j:=2) ht (D.shares₄ ht) hg Dp
    Dp Dp
theorem shf(ht:a9b^5∣A.shift P):sdk A^6∣J.test:=by
 by_cases hg:W.amg A
 · exact J.shh (n:=4) (j:=2) ht
    (D.shares₄ ((pow_dvd_pow _ (by decide:4≤5)).trans ht)) hg Dp
    (Or.inr Dp) Dp Dp
 · exact J.shd (n:=3) (j:=4) ht (D.shares₅ hg ht) hg Dp
    Dp Dp
end Cubic
end
/- QuartzBiformPressure -/
section
namespace Cubic
variable(J:Cubic D)
def charge(q:ℕ):=
 (if 3≤q then 2 else 0)+(if 4≤q then 2 else 0)+(if 5≤q then 2 else 0)
theorem bgU{ι:Type} [Fintype ι](q:ι→ℕ):
  ∑i,charge (q i)=2*(univ.filter fun i=>3≤q i).card +
   2*(univ.filter fun i=>4≤q i).card+2*(univ.filter fun i=>5≤q i).card:=by
 simp only[charge,sum_add_distrib,←sum_filter,sum_const,smul_eq_mul,mul_comm 2]
theorem shi(ht:a9b^n∣A.shift P):sdk A^(charge n)∣J.test:=by
 by_cases h₅:5≤n
 · have hs:charge n=6:=by unfold charge;split_ifs<;>omega
   rw[hs]
   exact J.shf ((pow_dvd_pow _ h₅).trans ht)
 by_cases h₄:4≤n
 · have hs:charge n=4:=by unfold charge;split_ifs<;>omega
   rw[hs]
   exact J.shg ((pow_dvd_pow _ h₄).trans ht)
 by_cases h₃:3≤n
 · have hs:charge n=2:=by unfold charge;split_ifs<;>omega
   rw[hs]
   exact J.shj ((pow_dvd_pow _ h₃).trans ht)
 have hs:charge n=0:=by unfold charge;split_ifs<;>omega
 rw[hs,pow_zero]
 exact one_dvd _
end Cubic
namespace rZc.Fixed
open avX
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{E:ℕ}{h:Input r g t B V F a w}(C₀:Fixed h E)
def Balanced:Prop:=
 2*cnt C₀.q 3+2*cnt C₀.q 4+2*cnt C₀.q 5+2*B.natDegree ≤
  3*d₀+3*(ht C₀.P-4*d₀)
namespace Witness
variable{C₀}(U:Witness C₀){D:Mate U.T}(J:Cubic D)
theorem balanced(hn:J.test≠0):Balanced C₀:=by
 have hh:avX.lift B^2∣J.test:=dvd_add
  (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right U.square _) _) (dvd_mul_of_dvd_right U.phase _)
 unfold Balanced cnt
 rw[←Cubic.bgU]
 exact(aDc hn hh _ (fun i=>J.shi (C₀.aNT.acv i))
  C₀.aSW.injective (nvU h.agI)).trans (J.she C₀.jet)
end Witness
theorem sg8(hs:1000000000≤degreeOf 3 C₀.P)
  (R:nft C₀.P (frame r B V F w) C₀.q):
  Ordinary C₀ R∨Balanced C₀ ∨
   ∃(U:Witness C₀) (D:Mate U.T) (J:Cubic D),J.test=0:=by
 rcases C₀.sgI R hs with h₀|⟨U,D,M,hm,hn,ha,hb⟩
 · exact Or.inl h₀
 let J:Cubic D:=⟨M,hm,hn,ha,hb⟩
 by_cases he:J.test=0
 · exact Or.inr (Or.inr ⟨U,D,J,he⟩)
 exact Or.inr (Or.inl (U.balanced J he))
end rZc.Fixed
end
/- QuartzBiformAlternate -/
section
namespace Cubic
variable(J:Cubic D)
theorem primary(ht:a9b^n∣A.shift P)(hs:D.sfj A k)
  (hg:¬ W.amg A)(hj:j+3≤n+k):d4Q A j J.M:=
 (J.shk ht hs hg).vertical J.degree hj
theorem alternate(S:nrT D R)(ht:R.tag= .twice):
  ¬ W.amg R.D:=by
 have hs:R.tag.simple:=Or.inr ht
 have b:=R.branch hs
 have hn:=S.line b.active
 have h₄:=S.action
 rw[ht,show Tag.twice.main=4 from rfl] at h₄
 have h₂:=R.action
 rw[ht,Tag.second] at h₂
 have he:=b.aNd (n:=0) h₂ hn
 push_cast at he
 intro hg
 unfold Root.amg at hg
 rw[b.auP] at hg
 have ho:=r7o.lEi W D.jet D.rRD h₄ b.ready hg
 rw[Polynomial.eval_C] at ho
 have h₅:(5:L)≠0:=by
  change ((5:ℕ):L)≠0
  rw[Ne,CharP.cast_eq_zero_iff L K1.p]
  decide
 apply hn
 apply(mul_eq_zero.mp (show 5*(r7o.line (A.move P)).eval (label y)=0 from ?_)).resolve_left h₅
 linear_combination 3*he-ho
theorem twice(S:nrT D R)(ht:R.tag= .twice)(hg:¬ W.amg A):
  d4Q A 3 J.M:=by
 have h₄:=S.action
 rw[ht,show Tag.twice.main=4 from rfl] at h₄
 obtain⟨hd,hm⟩:=S.mGM (Or.inr ht)
 rw[ht,Tag.second,J.eqn,Polynomial.eval_mul,sgz] at hm
 have hc:IsCoprime (sdk A) (W.aQI (Polynomial.C (R.D.c (label y)))):=
  (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr fun hh=>
   alternate S ht (by rw[Root.amg,R.auP];exact Polynomial.dvd_iff_isRoot.mp hh)
 exact(J.shk h₄ (D.shares₄ h₄) hg).av2 J.degree Dp _
  (by rwa[Polynomial.eval_C]) (hc.pow_left.dvd_of_dvd_mul_left hm)
def row:Tag→ℕ
 | .n₃=>2 | .mobile=>3 | .forced=>3 | .once=>3 | .twice=>4 | .five=>6 | _=>0
def fAl:=W.R*J.middle
theorem sgX:J.fAl.natDegree≤3*d₀+3*(ht P-4*d₀):=by
 have:=gc6.sd9 W
 exact(gc6.deg_mul (le_refl _) J.sgQ).trans (by omega)
theorem sg1(ht:a9b^3∣A.shift P):sdk A^2∣J.fAl:=by
 by_cases hg:W.amg A
 · exact dvd_mul_of_dvd_right (J.sgR ht (D.shares₀ A) hg Dp Dp) _
 · have hs:=D.shares₃ hg ht
   have he:=mul_dvd_mul hs.1 ((J.primary (j:=1) ht hs hg Dp).apx W 3)
   rw[←pow_add] at he
   exact he
theorem sgZ(ht:a9b^4∣A.shift P):sdk A^3∣J.fAl:=by
 have hs:=D.shares₄ ht
 rw[show 3=1+2 by decide,pow_add]
 apply mul_dvd_mul hs.1
 by_cases hg:W.amg A
 · exact J.sgR ht hs hg Dp Dp
 · exact(J.primary ht hs hg Dp).apx W 3
theorem sgY(ht:a9b^5∣A.shift P):sdk A^6∣J.fAl:=by
 by_cases hg:W.amg A
 · have hs:=D.shares₄ ((pow_dvd_pow _ (by decide:4≤5)).trans ht)
   rw[show 6=1+5 by decide,pow_add]
   exact mul_dvd_mul hs.1 (J.sgR ht hs hg Dp Dp)
 · have hs:=D.shares₅ hg ht
   rw[show 6=2+4 by decide,pow_add]
   exact mul_dvd_mul hs.1 ((J.primary (j:=4) ht hs hg Dp).apx W 3)
end Cubic
end
end
/- QuartzBiformDivisor -/
section
namespace sff
variable{M N:aB3}{u v:Poly}{j k n m:ℕ}
open gc6 (sdk)
variable{A D:Frame}{z:L}
theorem shb(Δ:Finset K)(hl:M.natDegree<Δ.card)
  (h:∀y∈Δ,u∣M.eval (Polynomial.C (label y))):
  Polynomial.C u∣M:=by
 induction Δ using Finset.induction_on generalizing M with
 | empty=>simp at hl
 | @insert y Δ hy ih=>
  let c:=Polynomial.C (label y)
  have hd:u∣M.eval c:=h y (mem_insert_self ..)
  have hv:=map_dvd (Polynomial.C:Poly →+* aB3) hd
  by_cases hc:M=Polynomial.C (M.eval c)
  · exact hc.symm ▸ hv
  have hh:M-Polynomial.C (M.eval c)≠0:=sub_ne_zero.mpr hc
  obtain⟨Q,hQ⟩:=Polynomial.dvd_iff_isRoot.mpr
   (show(M-Polynomial.C (M.eval c)).IsRoot c by
    rw[Polynomial.IsRoot.def,Polynomial.eval_sub,Polynomial.eval_C,sub_self])
  have hn:=right_ne_zero_of_mul (hQ.symm.trans_ne hh)
  have hdeg:=(Polynomial.natDegree_sub_le M (Polynomial.C (M.eval c)))
  rw[hQ,Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) hn,
   Polynomial.natDegree_X_sub_C,Polynomial.natDegree_C] at hdeg
  rw[card_insert_of_notMem hy] at hl
  apply(dvd_sub_left hv).mp
  rw[hQ]
  apply dvd_mul_of_dvd_right
  apply ih (by omega)
  intro z hz
  have hu:IsUnit (Polynomial.C (label z)-c):=by
   rw[show c=Polynomial.C (label y) from rfl,←map_sub]
   exact(isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (label.injective.ne
    (show z≠y by rintro rfl;contradiction)))).map Polynomial.C
  have he:=congrArg (Polynomial.eval (Polynomial.C (label z))) hQ
  rw[Polynomial.eval_sub,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_sub,
   Polynomial.eval_X,Polynomial.eval_C] at he
  apply hu.dvd_mul_left.mp
  rw[←he]
  exact dvd_sub (h _ (mem_insert_of_mem hz)) hd
theorem sgK(hv:Polynomial.C u∣M+Polynomial.X^n*N)(hm:M.natDegree<n):
  Polynomial.C u∣N:=by
 rw[Polynomial.C_dvd_iff_dvd_coeff] at hv ⊢
 intro i
 have hh:=hv (i+n)
 rw[Polynomial.coeff_add,Polynomial.coeff_X_pow_mul,Polynomial.coeff_eq_zero_of_natDegree_lt
  (show M.natDegree< i+n by omega),zero_add] at hh
 exact hh
theorem sha{Q:Panel}(hs:Split P Q)
  (hd:Polynomial.C u∣Projection.expand 0 (crown P)):Polynomial.C u∣Projection.expand 0 (crown Q):=by
 obtain⟨b,R,hr,hk⟩:=hs
 have hv:=dvd_mul_of_dvd_right hd (Projection.expand 0 (a6F.zp b))
 rw[←map_mul,←sfJ.pure,hr,sfJ.simple,←a6F.r7U,←map_pow,
  sfJ.pure,map_add,map_mul,map_pow,a6F.r7U,map_pow,
  show Projection.expand 0 nrS=Polynomial.X from eval₂Hom_X' ..] at hv
 exact sgK hv ((sfB ..).trans_lt ((sfJ.degree _).trans_lt (by omega)))
end sff
end
end
/- QuartzBiformSquare -/
section
open avX
namespace rZc
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{P:Panel}{q:I→ℕ}{z y:K}{E:ℕ}
namespace Fixed
variable{h:Input r g t B V F a w}(C₀:Fixed h E)
open Projection aaf
variable(R:nft C₀.P (frame r B V F w) C₀.q)
variable{C₀}(U:Witness C₀){D:Mate U.T}
theorem Witness.sg9:∃D:Mate U.T,Split C₀.P D.G:=by
 have he:=C₀.sgn U.split (label U.y)
 rw[←U.center,←C₀.seL,←U.auP] at he
 have hd:U.T.Q∣sample 0 (label U.y) (crown U.J.Q):=by
  apply U.T.primitive.dvd_of_dvd_mul_left
  rw[←he]
  exact dvd_mul_right ..
 obtain⟨R,hr⟩:=hd
 have ht:R*U.T.Q=sample 0 (label U.y) (crown U.J.Q):=(mul_comm ..).trans hr.symm
 refine⟨⟨U.J.Q,R,C₀.jet.le,C₀.nua.le,U.J.jet,U.J.slope,U.J.height,ht,?_,U.J.adO,?_,
  raw C₀.f U.y,C₀.solves _ (C₀.subset U.hy),U.active⟩,U.split⟩
 · apply mul_left_cancel₀ U.T.saW
   rw[he,hr]
   ring
 · intro u
   have hh:=C₀.sgh U.split (label U.y) u
   rw[nsT (rWe C₀.jet.le) u 0,nsT (rWe U.J.jet) u 0,
    ←U.T.aGe,←ht] at hh
   apply mul_left_cancel₀ U.T.saW
   linear_combination hh
theorem Witness.den:avX.lift B∣U.T.Q:=by
 rw[U.auP,C₀.seL]
 exact C₀.denominator
theorem Witness.aDU(hs:Split C₀.P D.G):avX.lift B^2∣D.R:=by
 have hh:Polynomial.C (avX.lift B^2*U.T.Q)∣Projection.expand 0 (crown C₀.P):=by
  apply sff.shb C₀.Ω
  · have h₁:=C₀.alC
    have h₂:=C₀.seed
    have h₃:=C₀.size
    have h₄:=C₀.lower
    exact(sfB ..).trans_lt ((sfJ.degree _).trans_lt (by omega))
  intro y hy
  obtain⟨T,hT,_,hd⟩:=C₀.aKV hy
  rw[expand_eval,←T.aGe,hT,U.auP]
  exact mul_dvd_mul hd (dvd_refl _)
 have ht:=map_dvd (Polynomial.evalRingHom (Polynomial.C (label U.y))) (sff.sha hs hh)
 rw[Polynomial.coe_evalRingHom,Polynomial.eval_C,expand_eval,←D.aGe] at ht
 exact(mul_dvd_mul_iff_right U.T.saW).mp ht
theorem Witness.sgJ(hs:Split C₀.P D.G):Polynomial.C (avX.lift B^2)∣D.form:=
 dvd_sub (dvd_mul_of_dvd_left (map_dvd Polynomial.C U.square) _)
  (dvd_mul_of_dvd_left (map_dvd Polynomial.C (U.aDU hs)) _)
theorem Witness.divide{M:aB3}
  (hd:Polynomial.C (avX.lift B^2)∣sff.axis U.T*M):
  Polynomial.C (avX.lift B^2)∣M:=by
 have hh:IsRelPrime (Polynomial.C (avX.lift B):aB3) (sff.axis U.T):=
  (sff.sgE U.T).symm.of_dvd_left (map_dvd Polynomial.C U.den)
 rw[map_pow] at hd ⊢
 exact hh.pow_left.dvd_of_dvd_mul_left hd
theorem Witness.sgF(hs:Split C₀.P D.G)(J:Cubic D):
  Polynomial.C (avX.lift B^2)∣J.M:=U.divide (J.eqn ▸ U.sgJ hs)
end Fixed
end rZc
end
/- QuartzBiformFirst -/
section
open rZc Projection
variable{P:Panel}{y:K}{W:Root P (label y)}
open sff aaf gc6 seV
variable{A:Frame}{q:ℕ}{R:Entry P A q}{D:Mate W}
open gc6 (sdk)
variable{M:aB3}{n m j k:ℕ}
namespace Cubic
variable(J:Cubic D)
theorem sg2(S:nrT D R)(ht:R.tag= .twice):sdk A^4∣J.fAl:=by
 have h₄:=S.action
 rw[ht,show Tag.twice.main=4 from rfl] at h₄
 by_cases hg:W.amg A
 · exact dvd_mul_of_dvd_right (J.sgR h₄ (D.shares₄ h₄) hg Dp Dp) _
 have he:=mul_dvd_mul (D.shares₄ h₄).1 ((J.twice S ht hg).apx W 3)
 rw[←pow_add] at he
 exact he
theorem sg0(S:nrT D R):sdk A^(row R.tag)∣J.fAl:=by
 have h:=S.action
 cases he:R.tag<;>rw[he] at h
 · simp[row]
 · simp[row]
 · simp[row]
 · exact J.sg1 h
 · exact J.sgZ h
 · exact J.sgZ h
 · exact J.sg2 S he
 · exact J.sgZ h
 · exact J.sgY h
theorem thin(hi:W.I₀≠0)(ht:J.test=0)(hm:J.middle=0):
  J.M.natDegree≤2:=by
 rw[test,hm,mul_zero,zero_add] at ht
 have hp:=(mul_eq_zero.mp ht).resolve_right hi
 have:=J.degree
 by_contra hn
 unfold p at hp
 rw[←show J.M.natDegree=3 by omega] at hp
 exact(Polynomial.leadingCoeff_ne_zero.mpr J.nz) hp
theorem sgP(h:J.M.natDegree≤2):
  J.middle=sff.project W 2 J.M*W.Q:=by
 rw[middle,sff.project,sff.project,sum_mul]
 refine sum_congr rfl fun i hi=> ?_
 have hs:=(Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hi)).trans h
 rw[mul_assoc (_*_),←pow_succ,show 2-i+1=3-i by omega]
end Cubic
structure sgt(D:Mate W) where
 J:Cubic D
 N:aB3
 eqn:J.M=sff.axis W*N
 nz:N≠0
 degree:N.natDegree≤1
 small:Small N (2*d₀+2*(ht P-4*d₀)-3*gc6.radius W)
 agE:3*gc6.radius W≤2*d₀+2*(ht P-4*d₀)
theorem Cubic.linear(J:Cubic D)(hi:W.I₀≠0)(ht:J.test=0)
  (hm:J.middle=0):Nonempty (sgt D):=by
 have h:=J.thin hi ht hm
 rw[J.sgP h] at hm
 obtain⟨N,hn,h₀,h₁,h₂,h₃⟩:=sff.quotient (j:=1) W h J.nz J.small
  ((mul_eq_zero.mp hm).resolve_right W.saW)
 exact⟨⟨J,N,hn,h₀,h₁,h₂.extend (by omega),by unfold d₀ at *;omega⟩⟩
end
end ajz
end a6H
end a6I
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
/- QuartzBiformPhase -/
noncomputable section
namespace a6I
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open Finset MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical
namespace a6H
namespace ajz
section
open avX
namespace rZc
namespace gc6
variable{P:Panel}{z y:K}(J:gc6 P z y){a b:ℕ}
variable{J}
theorem shP(h:J.Size a b)(hf:J.f≠0)(he:J.f.natDegree=a):
  radius J.W≤radius J.Y₀:=by
 have hQ:=(sd8 J.Y₀).2
 have hN:=(sd8 J.Y₀).1
 rw[J.auP] at hQ
 have hs:J.W.N.natDegree≤d₀+radius J.Y₀:=by
  by_cases hn:J.W.N=0
  · rw[hn,Polynomial.natDegree_zero]
    exact Nat.zero_le _
  have hx:=J.gluing
  rw[mul_sub,sub_eq_iff_eq_add] at hx
  have hh:=sdc ((deg_mul hQ h.bnG).trans
   (show _≤b+(a+(d₀+radius J.Y₀)) by omega)) (deg_mul h.base.le (deg_mul h.down hN))
  rw[←hx,Polynomial.natDegree_mul J.bn (mul_ne_zero hf hn),Polynomial.natDegree_mul hf hn,
   h.base,he] at hh
  omega
 exact max_le hQ (Nat.sub_le_iff_le_add.mpr (by omega))
end gc6
namespace Fixed
open Projection aaf
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{E:ℕ}{h:Input r g t B V F a w}(C₀:Fixed h E)
variable(R:nft C₀.P (frame r B V F w) C₀.q)
def rY9:Prop:=
 (∑i,Cubic.row (R.tags i))+4*B.natDegree≤3*d₀+3*(ht C₀.P-4*d₀)
namespace Witness
variable{C₀}(U:Witness C₀){D:Mate U.T}(J:Cubic D)
variable(R:nft C₀.P (frame r B V F w) C₀.q)
theorem row(hs:Split C₀.P D.G)(hn:J.middle≠0):rY9 C₀ R:=by
 have hp:J.fAl≠0:=mul_ne_zero U.T.saZ hn
 have hh:avX.lift B^4∣J.fAl:=by
  rw[show avX.lift B^4=avX.lift B^2*avX.lift B^2 from pow_add _ 2 2]
  exact mul_dvd_mul U.square (sff.sg7 U.T (U.sgF hs J))
 exact(aDc hp hh (fun i=>Cubic.row (R.tags i)) (fun i=>J.sg0 (U.shc D R i))
  C₀.aSW.injective (nvU h.agI)).trans J.sgX
theorem radius:gc6.radius C₀.U≤gc6.radius U.T:=by
 have hz:=C₀.sub C₀.aTj
 have hy:=(C₀.pairs U.y U.hy).1
 have hw:=C₀.seE C₀.z hz U.y hy
 have hf:avX.lift (F U.y)≠0:=by
  intro he
  have hh:=nvU (h.safe U.y hy) 0
  rw[he,Polynomial.eval_zero] at hh
  exact hh rfl
 have he:(avX.lift (F U.y)).natDegree=a:=by rw[nvV,h.height _ hy]
 exact gc6.shP (gc6.sdj h U.auP hw hz hy) hf he
theorem good(i:I)(hg:U.T.amg (frame r B V F w i)):C₀.U.amg (frame r B V F w i):=by
 have hz:=C₀.sub C₀.aTj
 have hy:=(C₀.pairs U.y U.hy).1
 have hw:=C₀.seE C₀.z hz U.y hy
 have hl:IsCoprime (gc6.sdk (frame r B V F w i)) (avX.lift (F U.y)):=
  (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
   (fun hd=>nvU (h.safe U.y hy) i (Polynomial.dvd_iff_isRoot.mp hd))
 exact of_not_not (fun hu=>gc6.back (gc6.scW h U.auP hw i)
  (gc6.scX h U.auP hw i) hl hu hg)
end Witness
theorem shz:gc6.force C₀.U≠0:=by
 have hq:=C₀.force
 rw[gc6.nTf C₀.U C₀.jet.le C₀.nua.le] at hq
 exact right_ne_zero_of_mul hq
end Fixed
end rZc
end
section
open rZc Projection
variable{P:Panel}{y:K}{W:Root P (label y)}
open sff aaf gc6 seV
variable{A:Frame}{q:ℕ}{R:Entry P A q}{D:Mate W}
open gc6 (sdk)
variable{M:aB3}{n m j k:ℕ}
/- QuartzBiformSecond -/
section
namespace sgt
variable(L₀:sgt D)
def fAl:=sff.project W 1 L₀.N
theorem sgX:L₀.fAl.natDegree≤2*d₀+2*(ht P-4*d₀)-2*gc6.radius W:=by
 have:=L₀.agE
 exact(sff.d4x W L₀.degree L₀.small).trans (by omega)
theorem shA(ht:a9b^n∣A.shift P)(hg:W.amg A)(hs:D.sfj A k)
  (hj:j+2≤n+k):sgu A (label y) j L₀.N:=by
 have he:=L₀.J.shl (j:=j+1) ht hs hg hj
 rw[L₀.eqn] at he
 exact he.drop (Or.inl ⟨hg,rfl⟩)
theorem sht(ht:a9b^n∣A.shift P)(hg:¬ W.amg A)(hs:D.sfj A k):
  sgu A (label y) (n+k) L₀.N:=by
 have he:=L₀.J.shk ht hs hg
 rw[L₀.eqn] at he
 exact sgu.drop (n:=0) he (Or.inr ⟨hg,rfl⟩)
variable{f:Poly}
theorem shO(ht:a9b^n∣A.shift P)(hg:W.amg A)(hs:D.sfj A k)
  (hf:sdk A^n∣f)(hj:j+2≤n+k)(hj':1≤j)(hm:m≤j*2+n):
  sdk A^m∣L₀.fAl^2*f:=by
 have hd:sdk A^j∣L₀.fAl:=sff.sg3 W L₀.degree hg hj'
  (fun _=>(L₀.shA ht hg hs hj).hit)
 refine(pow_dvd_pow _ hm).trans ?_
 rw[pow_add,pow_mul]
 exact mul_dvd_mul (pow_dvd_pow_of_dvd hd _) hf
theorem shN(ht:a9b^n∣A.shift P)(hg:¬ W.amg A)(hs:D.sfj A k)
  (hj:j+1≤n+k)(hm:m≤j*2)(f:Poly):
  sdk A^m∣L₀.fAl^2*f:=by
 have hd:sdk A^j∣L₀.fAl:=((L₀.sht ht hg hs).vertical L₀.degree hj).apx W 1
 refine(pow_dvd_pow _ hm).trans ?_
 rw[pow_mul]
 exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hd _) _
def cost(n:ℕ):=
 (if 3≤n then 5 else 0)+(if 4≤n then 3 else 0)+(if 5≤n then 4 else 0)
theorem pJh{ι:Type} [Fintype ι](q:ι→ℕ):
  ∑i,cost (q i)=5*(univ.filter fun i=>3≤q i).card +
   3*(univ.filter fun i=>4≤q i).card+4*(univ.filter fun i=>5≤q i).card:=by
 simp only[cost,sum_add_distrib,←sum_filter,sum_const,smul_eq_mul,mul_comm 5,mul_comm 3,mul_comm 4]
theorem shK(ht:a9b^n∣A.shift P)(hf:W.amg A→sdk A^n∣f):
  sdk A^(cost n)∣L₀.fAl^2*f:=by
 have hs (j:ℕ) (hj:j≤n):=(pow_dvd_pow _ hj).trans ht
 have hp (j:ℕ) (hj:j≤n) (hg:W.amg A):=(pow_dvd_pow _ hj).trans (hf hg)
 by_cases h₅:5≤n
 · rw[show cost n=12 by unfold cost;split_ifs<;>omega]
   by_cases hg:W.amg A
   · exact L₀.shO (hs 5 h₅) hg (D.shares₄ (hs 4 (by omega))) (hp 5 h₅ hg)
      (j:=4) Dp Dp Dp
   · exact L₀.shN (hs 5 h₅) hg (D.shares₅ hg (hs 5 h₅)) (j:=6)
      Dp Dp _
 by_cases h₄:4≤n
 · rw[show cost n=8 by unfold cost;split_ifs<;>omega]
   by_cases hg:W.amg A
   · exact L₀.shO (hs 4 h₄) hg (D.shares₄ (hs 4 h₄)) (hp 4 h₄ hg)
      (j:=3) Dp Dp Dp
   · exact L₀.shN (hs 4 h₄) hg (D.shares₄ (hs 4 h₄)) (j:=4)
      Dp Dp _
 by_cases h₃:3≤n
 · rw[show cost n=5 by unfold cost;split_ifs;omega]
   by_cases hg:W.amg A
   · exact L₀.shO (hs 3 h₃) hg (D.shares₀ A) (hp 3 h₃ hg)
      (j:=1) Dp Dp Dp
   · exact L₀.shN (hs 3 h₃) hg (D.shares₃ hg (hs 3 h₃)) (j:=3)
      Dp Dp _
 rw[show cost n=0 by unfold cost;split_ifs;omega,pow_zero]
 exact one_dvd _
end sgt
end
/- QuartzBiformThird -/
section
structure shs(D:Mate W) where
 H:sgt D
 p:Poly
 eqn:H.N=sff.axis W*Polynomial.C p
 nz:p≠0
 degree:p.natDegree+4*gc6.radius W≤d₀+2*(ht P-4*d₀)
theorem sgt.scalar(L₀:sgt D)(h:L₀.fAl=0):Nonempty (shs D):=by
 obtain⟨M,he,hn,hd,hs,hk⟩:=sff.quotient (j:=0) W L₀.degree L₀.nz L₀.small h
 have hc:=Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd)
 rw[hc] at he hn
 refine⟨⟨L₀,_,he,Polynomial.C_ne_zero.mp hn,?_⟩⟩
 have hh:=hs 0 (Polynomial.C_ne_zero.mp hn)
 rw[zero_mul,add_zero] at hh
 exact(show ∀d x u p:ℕ,3*u≤2*d+2*x→d+u≤2*d+2*x-3*u →
  p≤2*d+2*x-3*u-(d+u)→p+4*u≤d+2*x by intros;omega) d₀ _ _ _ L₀.agE hk hh
namespace shs
variable(L₀:shs D)
variable{f:Poly}
theorem shO(ht:a9b^n∣A.shift P)(hg:W.amg A)(hs:D.sfj A k)
  (hf:sdk A^n∣f)(hj:j+3≤n+k)(hm:m≤j+n):
  sdk A^m∣L₀.p*f:=by
 have he:=L₀.H.shA (j:=j+1) ht hg hs hj
 rw[L₀.eqn] at he
 have hx:=he.drop (Or.inl ⟨hg,rfl⟩)
 have hd:=hx.hit (u:=gc6.aN9 A y) Polynomial.eval_C
 rw[Polynomial.eval_C] at hd
 refine(pow_dvd_pow _ hm).trans ?_
 rw[pow_add]
 exact mul_dvd_mul hd hf
theorem shN(ht:a9b^n∣A.shift P)(hg:¬ W.amg A)(hs:D.sfj A k)
  (hm:m≤n+k)(f:Poly):sdk A^m∣L₀.p*f:=by
 have he:=L₀.H.sht ht hg hs
 rw[L₀.eqn] at he
 have hx:=sgu.drop (n:=0) he (Or.inr ⟨hg,rfl⟩)
 have hd:=hx.hit (u:=gc6.aN9 A y) Polynomial.eval_C
 rw[Polynomial.eval_C] at hd
 exact dvd_mul_of_dvd_left ((pow_dvd_pow _ hm).trans hd) _
def cost(n:ℕ):=
 (if 3≤n then 3 else 0)+(if 4≤n then 2 else 0)+(if 5≤n then 2 else 0)
theorem pJh{ι:Type} [Fintype ι](q:ι→ℕ):
  ∑i,cost (q i)=3*(univ.filter fun i=>3≤q i).card +
   2*(univ.filter fun i=>4≤q i).card+2*(univ.filter fun i=>5≤q i).card:=by
 simp only[cost,sum_add_distrib,←sum_filter,sum_const,smul_eq_mul,mul_comm 3,mul_comm 2]
theorem shK(ht:a9b^n∣A.shift P)(hf:W.amg A→sdk A^n∣f):
  sdk A^(cost n)∣L₀.p*f:=by
 have hs (j:ℕ) (hj:j≤n):=(pow_dvd_pow _ hj).trans ht
 have hp (j:ℕ) (hj:j≤n) (hg:W.amg A):=(pow_dvd_pow _ hj).trans (hf hg)
 by_cases h₅:5≤n
 · rw[show cost n=7 by unfold cost;split_ifs<;>omega]
   by_cases hg:W.amg A
   · exact L₀.shO (hs 5 h₅) hg (D.shares₄ (hs 4 (by omega))) (hp 5 h₅ hg)
      (j:=3) Dp Dp
   · exact L₀.shN (hs 5 h₅) hg (D.shares₅ hg (hs 5 h₅)) Dp _
 by_cases h₄:4≤n
 · rw[show cost n=5 by unfold cost;split_ifs<;>omega]
   by_cases hg:W.amg A
   · exact L₀.shO (hs 4 h₄) hg (D.shares₄ (hs 4 h₄)) (hp 4 h₄ hg)
      (j:=2) Dp Dp
   · exact L₀.shN (hs 4 h₄) hg (D.shares₄ (hs 4 h₄)) Dp _
 by_cases h₃:3≤n
 · rw[show cost n=3 by unfold cost;split_ifs;omega]
   by_cases hg:W.amg A
   · exact L₀.shO (hs 3 h₃) hg (D.shares₀ A) (hp 3 h₃ hg)
      (j:=0) Dp Dp
   · exact L₀.shN (hs 3 h₃) hg (D.shares₃ hg (hs 3 h₃)) Dp _
 rw[show cost n=0 by unfold cost;split_ifs;omega,pow_zero]
 exact one_dvd _
end shs
end
end
section
open avX
namespace rZc
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{P:Panel}{q:I→ℕ}{z y:K}{E:ℕ}
namespace Fixed
variable{h:Input r g t B V F a w}(C₀:Fixed h E)
open Projection aaf
variable(R:nft C₀.P (frame r B V F w) C₀.q)
/- QuartzBiformLimits -/
section
def rZb:Prop:=
 5*cnt C₀.q 3+3*cnt C₀.q 4+4*cnt C₀.q 5+4*B.natDegree ≤
  8*d₀+5*(ht C₀.P-4*d₀)
def rZd:Prop:=
 3*cnt C₀.q 3+2*cnt C₀.q 4+2*cnt C₀.q 5+2*B.natDegree ≤
  5*d₀+3*(ht C₀.P-4*d₀)
namespace Witness
variable{C₀}(U:Witness C₀){D:Mate U.T}
theorem sh2(L₀:sgt D)(hs:Split C₀.P D.G):
  Polynomial.C (avX.lift B^2)∣L₀.N:=U.divide (L₀.eqn ▸ U.sgF hs L₀.J)
theorem sh3(L₀:shs D)(hs:Split C₀.P D.G):
  avX.lift B^2∣L₀.p:=by
 have hx:=U.divide (L₀.eqn ▸ U.sh2 L₀.H hs)
 simpa using (Polynomial.C_dvd_iff_dvd_coeff _ _).mp hx 0
theorem second(L₀:sgt D)(hs:Split C₀.P D.G)(hp:L₀.fAl≠0):
  rZb C₀:=by
 have hf:=C₀.shz
 have hn:=mul_ne_zero (pow_ne_zero 2 hp) hf
 have hd:avX.lift B^2∣L₀.fAl:=sff.sg7 U.T (U.sh2 L₀ hs)
 have hh:avX.lift B^4∣L₀.fAl^2*gc6.force C₀.U:=by
  rw[show avX.lift B^4=(avX.lift B^2)^2 from pow_mul _ 2 2]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hd _) _
 unfold rZb cnt
 rw[←sgt.pJh]
 refine(aDc hn hh _ ?_ C₀.aSW.injective (nvU h.agI)).trans ?_
 · exact fun i=>L₀.shK (C₀.aNT.acv i) fun hg=>
    gc6.sdU C₀.U C₀.jet.le C₀.nua.le (U.good i hg) (C₀.aNT.acv i)
 · have:=L₀.agE
   have:=U.radius
   exact(gc6.deg_mul (gc6.deg_pow L₀.sgX 2)
    (gc6.sdT C₀.U C₀.jet C₀.nua.le)).trans (by omega)
theorem arP(L₀:shs D)(hs:Split C₀.P D.G):rZd C₀:=by
 have hn:=mul_ne_zero L₀.nz C₀.shz
 have hh:=dvd_mul_of_dvd_left (U.sh3 L₀ hs) (gc6.force C₀.U)
 unfold rZd cnt
 rw[←shs.pJh]
 refine(aDc hn hh _ ?_ C₀.aSW.injective (nvU h.agI)).trans ?_
 · exact fun i=>L₀.shK (C₀.aNT.acv i) fun hg=>
    gc6.sdU C₀.U C₀.jet.le C₀.nua.le (U.good i hg) (C₀.aNT.acv i)
 · have:=L₀.degree
   have:=U.radius
   exact(gc6.deg_mul (le_refl _)
    (gc6.sdT C₀.U C₀.jet C₀.nua.le)).trans (by omega)
end Witness
theorem aEO(hs:1000000000≤degreeOf 3 C₀.P):
  Ordinary C₀ R∨Balanced C₀∨rY9 C₀ R∨rZb C₀∨rZd C₀:=by
 obtain⟨U⟩:=C₀.witness hs
 obtain⟨D,hd⟩:=U.sg9
 by_cases h₀:sff.project U.T 4 D.form=0
 · obtain⟨M,hm,hn,ha,hb,hc⟩:=sff.quotient (j:=3) U.T D.degree D.sfI D.small h₀
   let J:Cubic D:=⟨M,hm,hn,ha,hb.extend (by omega)⟩
   right
   by_cases ht:J.test=0
   · right
     by_cases hh:J.middle=0
     · right
       obtain⟨L₀⟩:=J.linear U.sfO ht hh
       by_cases he:L₀.fAl=0
       · obtain⟨L₁⟩:=L₀.scalar he
         exact Or.inr (U.arP L₁ hd)
       exact Or.inl (U.second L₀ hd he)
     exact Or.inl (U.row J R hd hh)
   exact Or.inl (U.balanced J ht)
 exact Or.inl (U.agv D R h₀)
end
/- QuartzScalarDense -/
section
def sh0(J:sej C₀.P):=
 (C₀.Ω ∩ C₀.Φ) \ (C₀.Exc J ∪ univ.biUnion C₀.sfi)
private theorem blocks{ι:Type} [Fintype ι](D:ι→Finset K)(j:ι){y:K}
  (hy:y∈D j)(S:Finset K)(hd:y∉S ∪ univ.biUnion D):False:=
 hd (mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,hy⟩))
theorem apE(J:sej C₀.P):2*E<(C₀.sh0 J).card:=by
 have hi:(C₀.Exc J ∪ univ.biUnion C₀.sfi).card+2*E<(C₀.Ω ∩ C₀.Φ).card:=by
  have hu:C₀.Ω ∪ C₀.Φ⊆C₀.Δ:=union_subset (filter_subset ..) (filter_subset ..)
  have:=card_le_card hu
  have:=card_union_add_card_inter C₀.Ω C₀.Φ
  have:=C₀.seD
  have:=C₀.seC
  have:=C₀.reduction
  have:=C₀.lower
  have:=C₀.size
  have:=h.cap
  have:=(card_union_le ..).trans (Nat.add_le_add (C₀.sfA J) C₀.sgb)
  omega
 unfold sh0
 have hr:=Finset.le_card_sdiff (C₀.Exc J ∪ univ.biUnion C₀.sfi) (C₀.Ω ∩ C₀.Φ)
 omega
theorem realize{J:sej C₀.P}(hJ:Split C₀.P J.Q)(hv:y∈C₀.sh0 J):
  ∃U:Witness C₀,U.y=y∧U.J=J:=by
 obtain⟨hy,hr⟩:=mem_sdiff.mp hv
 obtain⟨hy₁,hy₂⟩:=mem_inter.mp hy
 obtain⟨T,hT,hN,hd⟩:=C₀.aKV hy₁
 obtain⟨hy,hp⟩:=mem_filter.mp hy₂
 have hn:=C₀.seJ hy
 rw[C₀.seH T hT hN] at hp hn
 refine⟨⟨J,hJ,y,hy,?_,T,hT,hN,hd,hp,hn,?_⟩,rfl,rfl⟩
 · exact fun hf=>hr (mem_union_left _ (mem_filter.mpr ⟨C₀.subset hy,hf⟩))
 · intro i hi h₀
   have hh:y∈C₀.sfi i:=mem_filter.mpr ⟨C₀.subset hy,hi,h₀⟩
   exact blocks C₀.sfi i hh (C₀.Exc J) hr
variable{C₀}(U:Witness C₀)
theorem Witness.shy:∃D:Mate U.T,D.G=U.J.Q:=by
 have he:=C₀.sgn U.split (label U.y)
 rw[←U.center,←C₀.seL,←U.auP] at he
 have hd:U.T.Q∣sample 0 (label U.y) (crown U.J.Q):=by
  apply U.T.primitive.dvd_of_dvd_mul_left
  rw[←he]
  exact dvd_mul_right ..
 obtain⟨R,hr⟩:=hd
 have ht:R*U.T.Q=sample 0 (label U.y) (crown U.J.Q):=(mul_comm ..).trans hr.symm
 refine⟨⟨U.J.Q,R,C₀.jet.le,C₀.nua.le,U.J.jet,U.J.slope,U.J.height,ht,?_,U.J.adO,?_,
  raw C₀.f U.y,C₀.solves _ (C₀.subset U.hy),U.active⟩,rfl⟩
 · apply mul_left_cancel₀ U.T.saW
   rw[he,hr]
   ring
 · intro u
   have hh:=C₀.sgh U.split (label U.y) u
   rw[nsT (rWe C₀.jet.le) u 0,nsT (rWe U.J.jet) u 0,
    ←U.T.aGe,←ht] at hh
   apply mul_left_cancel₀ U.T.saW
   linear_combination hh
theorem Witness.shY(R:nft C₀.P (frame r B V F w) C₀.q)
  (ho:¬ Ordinary C₀ R)(hb:¬ Balanced C₀)(hc:¬ rY9 C₀ R)(hk:¬ rZb C₀):
  ∃(D:Mate U.T),D.G=U.J.Q∧Nonempty (shs D):=by
 obtain⟨D,hd⟩:=U.shy
 have hs:Split C₀.P D.G:=hd.symm ▸ U.split
 have he:sff.project U.T 4 D.form=0:=Classical.byContradiction (fun h=>ho (U.agv D R h))
 obtain⟨M,hm,hn,ha,hb',hc'⟩:=sff.quotient (j:=3) U.T D.degree D.sfI D.small he
 let J:Cubic D:=⟨M,hm,hn,ha,hb'.extend (by omega)⟩
 have ht:J.test=0:=Classical.byContradiction (fun h=>hb (U.balanced J h))
 have hj:J.middle=0:=Classical.byContradiction (fun h=>hc (U.row J R hs h))
 obtain⟨L₀⟩:=J.linear U.sfO ht hj
 have hf:L₀.fAl=0:=Classical.byContradiction (fun h=>hk (U.second L₀ hs h))
 exact⟨D,hd,L₀.scalar hf⟩
end
end Fixed
end rZc
end
/- QuartzScalarDet -/
section
open rZc Projection
variable{P:Panel}{y:K}{W:Root P (label y)}
open sff aaf gc6 seV
variable{A:Frame}{q:ℕ}{R:Entry P A q}{D:Mate W}
open gc6 (sdk)
variable{M:aB3}{n m j k:ℕ}
namespace shs
variable(L₀:shs D)
include L₀ in
theorem determinant(ht:a9b^4∣A.shift P)(hh:r7o.dcu (A.move P))
  (hl:(r7o.line (A.move P)).eval (label y)≠0)(u f:Poly):
  sdk A^5∣sample u (label y) (tip P)*sample f (label y) D.G -
   sample u (label y) (tip D.G)*sample f (label y) P:=by
 have hg:¬ W.amg A:=by
  intro he
  have ho:=r7o.lEi W D.jet D.rRD ht hh (u:=Polynomial.C (A.c (label y))) he
  rw[Polynomial.eval_C,sub_self,mul_zero,add_zero] at ho
  exact hl ho
 have h₅:sdk A^5∣L₀.p:=by
  simpa only[mul_one] using L₀.shN ht hg (D.shares₄ ht) (by decide:5≤4+1) 1
 have h₆:sdk A^5∣D.form.eval f:=by
  rw[L₀.H.J.eqn,L₀.H.eqn,L₀.eqn,Polynomial.eval_mul,Polynomial.eval_mul,
   Polynomial.eval_mul,Polynomial.eval_C]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h₅ _) _) _
 rw[D.sfH] at h₆
 rw[W.line D.jet D.rRD,rWr D.width D.bound,←D.low,←D.aGe]
 convert dvd_mul_of_dvd_left h₆ (W.aQI u) using 1
 unfold Root.aQI
 ring
theorem sia(hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (u:Poly)(z:L):
  sample u z (tip P)=sample (u+1) z (slope P)+sample (u-1) z (slope P) -
   2*sample u z (slope P):=by
 have ht:=Root.cubic ((nua P).trans (by omega)) (nub hv)
 apply mul_left_cancel₀ Root.sbK
 rw[rWr hu hv]
 unfold crown tip mixed
 unfold slope at *
 linear_combination -ht (u+1) z-ht (u-1) z+2*(ht u z)
theorem sib(hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (h:r7o.dcu (A.move P))(z:L)(hl:(r7o.line (A.move P)).eval z≠0):
  ¬sdk A^2∣sample (Polynomial.C (A.c z)) z (tip P):=by
 have hh:(sample (Polynomial.C (A.c z)) z (tip P)).derivative.eval A.α =
   2*(r7o.line (A.move P)).eval z:=by
  rw[sia hu hv,two_mul,Polynomial.derivative_sub,Polynomial.derivative_add,
   Polynomial.derivative_add,Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_add,
   r7o.scy h,r7o.scy h,r7o.scy h,
   Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_C]
  ring
 rintro ⟨g,hg⟩
 have hx:2*(r7o.line (A.move P)).eval z=0:=by
  rw[←hh,hg,pow_two]
  simp[Polynomial.derivative_mul,sdk]
 exact mul_ne_zero Rigid.r9t hl hx
end shs
end
/- QuartzScalarSpread -/
section
open avX
namespace rZc
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{P:Panel}{q:I→ℕ}{z y:K}{E:ℕ}
namespace Fixed
variable{h:Input r g t B V F a w}(C₀:Fixed h E)
open Projection aaf
variable(R:nft C₀.P (frame r B V F w) C₀.q)
open gc6 (sdk)
structure rZa:Prop where
 first:¬ Ordinary C₀ R
 second:¬ Balanced C₀
 arP:¬ rY9 C₀ R
 aum:¬ rZb C₀
theorem sh6{J:sej C₀.P}(hJ:Split C₀.P J.Q)(he:rZa C₀ R)
  (i:I)(ht:a9b^4∣(frame r B V F w i).shift C₀.P)
  (hl:r7o.line ((frame r B V F w i).move C₀.P)≠0)(u f:Poly)(z:L):
  sdk (frame r B V F w i)^5∣sample u z (tip C₀.P)*sample f z J.Q -
   sample u z (tip J.Q)*sample f z C₀.P:=by
 let A₀:=frame r B V F w i
 let H:=expand u (tip C₀.P)*expand f J.Q-expand u (tip J.Q)*expand f C₀.P
 have hs:degreeOf 3 C₀.P≤E:=(Nat.le_add_right ..).trans C₀.seed
 have hs':=J.seed.le.trans hs
 have hd:H.natDegree≤2*E:=by
  rw[two_mul]
  exact(Polynomial.natDegree_sub_le ..).trans (max_le
   (Polynomial.natDegree_mul_le.trans (Nat.add_le_add
    ((sfB ..).trans ((sfL.degree _).trans hs)) ((sfB ..).trans hs')))
   (Polynomial.natDegree_mul_le.trans (Nat.add_le_add
    ((sfB ..).trans ((sfL.degree _).trans hs')) ((sfB ..).trans hs))))
 have hh:Polynomial.C (sdk A₀^5)∣H:=by
  apply sff.shb (C₀.sh0 J) (hd.trans_lt (C₀.apE J))
  intro y hy
  obtain⟨U,rfl,rfl⟩:=C₀.realize hJ hy
  obtain⟨D,hD,⟨L₀⟩⟩:=U.shY R he.first he.second he.arP he.aum
  have hv:=L₀.determinant ht (r7o.ready C₀.irr C₀.jet.le C₀.nua ht) (U.regular i hl) u f
  rw[hD] at hv
  simp only[H,Polynomial.eval_sub,Polynomial.eval_mul,expand_eval]
  exact hv
 have hv:=map_dvd (Polynomial.evalRingHom (Polynomial.C z)) hh
 simp only[H,Polynomial.coe_evalRingHom,Polynomial.eval_C,Polynomial.eval_sub,
  Polynomial.eval_mul,expand_eval] at hv
 exact hv
theorem ai3{J:sej C₀.P}(hJ:Split C₀.P J.Q)(he:rZa C₀ R)
  (i:I)(ht:a9b^4∣(frame r B V F w i).shift C₀.P)
  {z:L}{f:Poly}(hp:sample f z C₀.P=0)
  (hl:(r7o.line ((frame r B V F w i).move C₀.P)).eval z≠0):
  sdk (frame r B V F w i)^4∣sample f z J.Q:=by
 have hh:=r7o.ready C₀.irr C₀.jet.le C₀.nua ht
 have hs:=shs.sib C₀.jet.le C₀.nua.le hh z hl
 refine sff.aha (n:=1) (Polynomial.prime_X_sub_C _) hs ?_
 have hx:=C₀.sh6 R hJ he i ht (fun h=>hl (by rw[h,Polynomial.eval_zero]))
  (Polynomial.C ((frame r B V F w i).c z)) f z
 rw[hp,mul_zero,sub_zero] at hx
 exact hx
end Fixed
end rZc
end
end ajz
namespace Slope
open ajz ajz.r7o seV Germ a6F
/- QuartzSlopeRead -/
section
abbrev Poly:=Polynomial L
variable{P Q:Panel}{A D:Frame}{z c a b:L}{n w B E S h:ℕ}
variable{u v f:Poly}
def tap(P:Panel)(c:L):Poly:=
 ∑d∈P.support,Polynomial.monomial (d 3)
  (if d 2=1 then P.coeff d*(c^d 0*(0:L)^d 1) else 0)
theorem sh7(P:Panel)(c:L):(tap P c).natDegree≤degreeOf 3 P:=
 Polynomial.natDegree_sum_le_of_forall_le _ _ fun _ hd=>
  (Polynomial.natDegree_monomial_le _).trans (le_degreeOf_of_mem_support _ hd)
theorem sh8(P:Panel)(c z:L):
  (tap P c).eval z=(insert (Polynomial.C c) 0 z P).coeff 1:=by
 conv_rhs=>rw[P.as_sum,map_sum,Polynomial.finsetSum_coeff]
 rw[tap,Polynomial.eval_finsetSum]
 refine sum_congr rfl fun d hd=> ?_
 rw[nsw,Polynomial.eval_monomial]
 have he (t:L):(Polynomial.C t*(Polynomial.X:Poly)^d 2).coeff 1 =
   if d 2=1 then t else 0:=by
  rw[Polynomial.C_mul_X_pow_eq_monomial,Polynomial.coeff_monomial,Finsupp.single_apply]
 rw[show Polynomial.C (P.coeff d)*(Polynomial.C c^d 0*(0:Poly)^d 1 *
   Polynomial.X^d 2*Polynomial.C z^d 3) =
   Polynomial.C (P.coeff d*(c^d 0*0^d 1)*z^d 3)*Polynomial.X^d 2 by
    rw[map_mul,map_mul,map_mul,map_pow,map_pow,map_zero Polynomial.C,map_pow];ring,he]
 split<;>simp
def aIb(P:Panel):=tap P 1-tap P 0
def bnG(P:Panel):=tap P 0
theorem shB(P:Panel):(aIb P).natDegree≤degreeOf 3 P:=
 (Polynomial.natDegree_sub_le ..).trans (max_le (sh7 ..) (sh7 ..))
theorem ntj(P:Panel):(bnG P).natDegree≤degreeOf 3 P:=sh7 ..
theorem shM(e:D.α=A.α)(u v:Poly)(z:L)(P:Panel):
  insert u v z (D.move P) =
  insert (u+Polynomial.C (D.c z-A.c z)) v z (A.move P):=by
 have h:(insert u v z).comp D.move.toRingHom =
   (insert (u+Polynomial.C (D.c z-A.c z)) v z).comp A.move.toRingHom:=by
  apply ringHom_ext
  · intro a
    simp only[RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
     Frame.nq8,nsr]
  · intro i
    fin_cases i
    · change insert u v z (D.move nrN)=insert (u+Polynomial.C (D.c z-A.c z)) v z (A.move nrN)
      rw[Frame.nrc,Frame.nrc,map_add,map_add,nss,nss,
       Frame.nsv,Frame.nsv,map_sub]
      ring
    · change insert u v z (D.move nrO)=insert (u+Polynomial.C (D.c z-A.c z)) v z (A.move nrO)
      rw[Frame.l5Q,Frame.l5Q,nst,nst]
    · change insert u v z (D.move a9b)=insert (u+Polynomial.C (D.c z-A.c z)) v z (A.move a9b)
      rw[Frame.nre,Frame.nre,map_add,map_add,a7O,a7O,nsr,nsr,e]
    · change insert u v z (D.move nrS)=insert (u+Polynomial.C (D.c z-A.c z)) v z (A.move nrS)
      rw[Frame.nrf,Frame.nrf,nsu,nsu]
 exact DFunLike.congr_fun h P
theorem aef(D:Frame)(u v:Poly)(z:L)(P:Panel):
  insert u v z (D.shift P) =
   insert (Polynomial.X*u) (u+Polynomial.X*v) z (D.move P):=by
 rw[D.a8O]
 have h:(insert u v z).comp scale.toRingHom=insert (Polynomial.X*u) (u+Polynomial.X*v) z:=by
  apply ringHom_ext
  · intro c
    simp[nsr]
  · intro i
    fin_cases i<;>simp[insert,nrN,a9b,nrO,nrS]
 exact DFunLike.congr_fun h _
end
section
variable{P Q:Panel}{A D:Frame}{z c a b:L}{n w B E S h:ℕ}
variable{u v f:Poly}
/- QuartzSlopeAffine -/
section
theorem shL(e:(top P).eval z*c=(line P).eval z)(u:Poly):
  (lower P z (Polynomial.X*u+Polynomial.C c)).coeff 1 =
   c^2*(line P).eval z*u.eval 0:=by
 have h:lower P z (Polynomial.X*u+Polynomial.C c) =
   Polynomial.X*((Polynomial.X*u+Polynomial.C c)^3 *
    Polynomial.C ((top P).eval z)*u):=by
  rw[lower,←e,map_mul]
  ring
 rw[h,Polynomial.coeff_X_mul,Polynomial.coeff_zero_eq_eval_zero,←e]
 simp only[Polynomial.eval_pow,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,
  Polynomial.eval_C]
 ring
theorem first(j:Branch P A D)(u v:Poly)(z:L):
  (insert u v z (D.shift P)).coeff 1 =
   (D.c z-A.c z)^2*(2*(line (A.move P)).eval z +
    (aNz (A.move P)).eval z*(D.c z-A.c z))*u.eval 0 +
   (small (A.move P) z (Polynomial.C (D.c z-A.c z))).eval 0:=by
 rw[aef,shM j.auP,scf j.ready,shL (j.root z)]
 simp only[small,Polynomial.eval_pow,Polynomial.eval_mul,Polynomial.eval_add,
  Polynomial.eval_C,Polynomial.eval_X,zero_mul,zero_add,add_zero]
 ring
theorem linear(j:Branch P A D)(u v:Poly)(z:L):
  (insert u v z (D.shift P)).coeff 1 =
   (aIb (D.shift P)).eval z*u.eval 0+(bnG (D.shift P)).eval z:=by
 rw[aIb,bnG,Polynomial.eval_sub,sh8,sh8,first j,first j,first j,
  Polynomial.eval_C,Polynomial.eval_C]
 ring
theorem shv(j:Branch P A D)(hs:sample f z P=0)(hd:D.hit f z):
  (aIb (D.shift P)).eval z*(delta D f z).derivative.eval 0 +
   (bnG (D.shift P)).eval z=0:=by
 have hx:Polynomial.X∣delta D f z:=Polynomial.X_dvd_iff.mpr (by
  rw[Polynomial.coeff_zero_eq_eval_zero,r7v,sub_eq_zero];exact hd)
 obtain⟨u,hu⟩:=hx
 have ht:=Germ.aCr D f z P
 rw[hs,map_zero,sample,hu,Polynomial.derivative_mul,Polynomial.derivative_X,one_mul,
  ←aef] at ht
 have he:=linear j u u.derivative z
 rw[ht,Polynomial.coeff_zero] at he
 rw[hu,Polynomial.derivative_mul,Polynomial.derivative_X,one_mul,Polynomial.eval_add,
  Polynomial.eval_mul,Polynomial.eval_X,zero_mul,add_zero]
 exact he.symm
end
/- QuartzSlopePick -/
section
theorem aK2(P:Panel)(p:Fin 4→ L):
  eval p (zeroX P)=(insert (Polynomial.C (p 0)) (Polynomial.C (p 1)) (p 3) P).eval 0:=by
 let right:=(Polynomial.evalRingHom 0).comp (insert (Polynomial.C (p 0))
  (Polynomial.C (p 1)) (p 3))
 have he:(eval p).comp zeroX.toRingHom=right:=by
  apply ringHom_ext
  · intro a
    simp[right,nsr,zeroX]
  · intro i
    fin_cases i<;>simp[right,insert,zeroX,nrN,nrO,a9b,nrS]
 exact DFunLike.congr_fun he P
theorem ajR(j:Branch P A D)(hn:¬a9b^2∣D.shift P):
  aIb (D.shift P)≠0∨bnG (D.shift P)≠0:=by
 by_contra! he
 obtain⟨Q,hQ⟩:=j.lower
 rw[pow_one] at hQ
 have hz:zeroX Q=0:=by
  apply MvPolynomial.funext
  intro p
  rw[aK2,map_zero]
  have h:=linear j (Polynomial.C (p 0)) (Polynomial.C (p 1)) (p 3)
  rw[he.1,he.2,Polynomial.eval_zero,zero_mul,add_zero,hQ,map_mul,a7O,
   Polynomial.coeff_X_mul,Polynomial.coeff_zero_eq_eval_zero] at h
  exact h
 have hx:=remainder Q
 rw[hz,sub_zero] at hx
 exact hn (by rw[hQ,pow_two];exact mul_dvd_mul_left _ hx)
def key(P:Panel):Poly:=if aIb P=0 then bnG P else aIb P
theorem shF(j:Branch P A D)(hn:¬a9b^2∣D.shift P):
  key (D.shift P)≠0:=by
 unfold key
 split
 · exact(ajR j hn).resolve_left (not_not.mpr ‹_›)
 · assumption
theorem shD(P:Panel):(key P).natDegree≤degreeOf 3 P:=by
 unfold key
 split
 · exact ntj _
 · exact shB _
theorem shE(j:Branch P A D)(hs:sample f z P=0)(hd:D.hit f z)
  (hk:(key (D.shift P)).eval z≠0):(aIb (D.shift P)).eval z≠0:=by
 intro he
 have h:=shv j hs hd
 rw[he,zero_mul,zero_add] at h
 unfold key at hk
 split at hk<;>contradiction
end
section
variable{s t:Poly}{d:Exp}
/- QuartzSlopeChart -/
section
def ordinate(t:Poly):Panel:= -zp t*a9b+a9b^2*nrO+a9b^3*nrN
def tangent(t:Poly):Panel:= -zp t+MvPolynomial.C 2*a9b*nrO
def term(s t:Poly)(w:ℕ)(d:Exp):=
 zp s^(w-d 1)*ordinate t^d 0*tangent t^d 1*(zp s*a9b)^d 2*nrS^d 3
def aeX(s t:Poly)(w:ℕ):Panel →ₗ[L] Panel:=
 (MvPolynomial.basisMonomials (Fin 4) L).constr L (term s t w)
theorem mono(s t:Poly)(w:ℕ)(d:Exp)(c:L):
  aeX s t w (monomial d c)=MvPolynomial.C c*term s t w d:=by
 have hh:aeX s t w (monomial d 1)=term s t w d:=by
  simpa only[aeX,coe_basisMonomials] using
   (MvPolynomial.basisMonomials (Fin 4) L).constr_basis L (term s t w) d
 have he:monomial d c=c•(monomial d 1:Panel):=by
  rw[smul_monomial,smul_eq_mul,mul_one]
 rw[he,map_smul,hh,smul_eq_C_mul]
def aLJ(a:L):Poly:=Polynomial.C (a⁻¹)*Polynomial.X
def read(u v:Poly)(z a:L):Panel →+* Poly:=
 eval₂Hom Polynomial.C ![u,v,aLJ a,Polynomial.C z]
theorem shQ(u v:Poly)(z a c:L):
  read u v z a (MvPolynomial.C c)=Polynomial.C c:=eval₂Hom_C ..
theorem shT(u v:Poly)(z a:L):read u v z a a9b=aLJ a:=eval₂Hom_X' ..
theorem shU(u v:Poly)(z a:L):read u v z a nrS=Polynomial.C z:=eval₂Hom_X' ..
theorem shR(u v:Poly)(z a:L):read u v z a nrN=u:=eval₂Hom_X' ..
theorem shS(u v:Poly)(z a:L):read u v z a nrO=v:=eval₂Hom_X' ..
theorem shX(u v:Poly)(z a:L)(p:Poly):
  read u v z a (zp p)=Polynomial.C (p.eval z):=by
 induction p using Polynomial.induction_on' with
 | add P Q hP hQ=>rw[map_add,map_add,hP,hQ,Polynomial.eval_add,map_add]
 | monomial n c=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,r7T,r7U,
   map_mul,map_pow,shQ,shU,Polynomial.eval_mul,Polynomial.eval_C,
   Polynomial.eval_pow,Polynomial.eval_X,map_mul,map_pow]
theorem shW(h:a9b^n∣P)(u v:Poly)(z a:L):
  Polynomial.X^n∣read u v z a P:=by
 have hh:=map_dvd (read u v z a) h
 rw[map_pow,shT,aLJ,mul_pow] at hh
 exact(dvd_mul_left ..).trans hh
end
/- QuartzSlopeWarp -/
section
def shH(u v:Poly)(a b:L):Poly:=
 -Polynomial.C b*aLJ a+aLJ a^2*v+aLJ a^3*u
def shJ(v:Poly)(a b:L):Poly:= -Polynomial.C b+2*aLJ a*v
theorem shw(ha:a≠0):
  Polynomial.C a*aLJ a=Polynomial.X:=by
 rw[aLJ,←mul_assoc,←map_mul,mul_inv_cancel₀ ha,map_one,one_mul]
theorem shV(hw:degreeOf 1 P≤w)(ha:s.eval z≠0){g:Poly}
  (hv:shJ v (s.eval z) (t.eval z)=Polynomial.C (s.eval z)*g)(u:Poly):
  read u v z (s.eval z) (aeX s t w P) =
   Polynomial.C (s.eval z)^w*insert (shH u v (s.eval z) (t.eval z)) g z P:=by
 have hU:read u v z (s.eval z) (ordinate t)=shH u v (s.eval z) (t.eval z):=by
  simp only[ordinate,shH,map_add,map_mul,map_pow,map_neg,shX,shT,shS,shR]
 have hV:read u v z (s.eval z) (tangent t)=Polynomial.C (s.eval z)*g:=by
  rw[←hv,tangent,shJ,map_add,map_mul,map_mul,map_neg,shX,shQ,map_ofNat,
   shT,shS]
 rw[P.as_sum,map_sum,map_sum,map_sum,mul_sum]
 refine sum_congr rfl fun d hd=> ?_
 have h:=degreeOf_le_iff.mp hw d hd
 rw[mono,term,map_mul,shQ,map_mul,map_mul,map_mul,map_mul,map_pow,shX,map_pow,hU,
  map_pow,hV,map_pow,map_mul,shX,shT,shw ha,map_pow,shU,nsw,mul_pow]
 conv_rhs=>lhs;rw[←Nat.sub_add_cancel h,pow_add]
 ring
theorem split(hf:f.eval 0=0):
  ∃p:Poly,f=Polynomial.X*(Polynomial.C (f.derivative.eval 0)+Polynomial.X*p):=by
 obtain⟨g,hg⟩:=Polynomial.X_dvd_iff.mpr
  (show f.coeff 0=0 by rwa[Polynomial.coeff_zero_eq_eval_zero])
 have h:f.derivative.eval 0=g.eval 0:=by
  rw[hg,Polynomial.derivative_mul,Polynomial.derivative_X,one_mul,
   Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,zero_mul,add_zero]
 obtain⟨p,hp⟩:=Polynomial.X_dvd_iff.mpr
  (show(g-Polynomial.C (f.derivative.eval 0)).coeff 0=0 by
   rw[Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_sub,Polynomial.eval_C,h,sub_self])
 refine⟨p,?_⟩
 rw[←hp,add_sub_cancel,hg]
end
/- QuartzSlopeTangent -/
section
theorem lift(ha:a≠0)(hf:f.eval 0=0)(he:a*f.derivative.eval 0+b=0):
  ∃u v,shH u v a b=f∧shJ v a b=Polynomial.C a*f.derivative:=by
 obtain⟨p,hp⟩:=split hf
 obtain⟨q,hq⟩:(2:Poly)∣p.derivative:=by
  refine⟨Polynomial.C (2:L)⁻¹*p.derivative,?_⟩
  rw[←mul_assoc,←show Polynomial.C (2:L)=(2:Poly) from map_ofNat _ _,
   ←map_mul,mul_inv_cancel₀ Rigid.r9t,map_one,one_mul]
 let s:=Polynomial.C a
 have hx:s*aLJ a=Polynomial.X:=shw ha
 have hb: -Polynomial.C b=s*Polynomial.C (f.derivative.eval 0):=by
  rw[←map_neg,show -b=_ from (eq_neg_of_add_eq_zero_left he).symm,map_mul]
 refine⟨-s^3*q,s^2*(p+Polynomial.X*q),?_,?_⟩
 · conv_rhs=>rw[hp]
   rw[shH,hb,←hx]
   ring
 · have hd:f.derivative=Polynomial.C (f.derivative.eval 0) +
     2*Polynomial.X*p+Polynomial.X^2*(2*q):=by
    conv_lhs=>rw[hp]
    rw[Polynomial.derivative_mul,Polynomial.derivative_X,map_add,Polynomial.derivative_C,
     Polynomial.derivative_mul,Polynomial.derivative_X,hq]
    ring
   conv_rhs=>rw[hd]
   rw[shJ,hb,←hx]
   change _=s*_
   ring
theorem transfer(hw:degreeOf 1 Q≤w)
  (ha:s.eval z≠0)(hf:f.eval 0=0)
  (he:s.eval z*f.derivative.eval 0+t.eval z=0)
  (hp:sample f z P=0)(hv:degreeOf 1 P≤1)(R:Panel)
  (ht:a9b^n∣aeX s t w Q-aeX s t 1 P*R):
  Polynomial.X^n∣sample f z Q:=by
 obtain⟨u,v,hu,hv'⟩:=lift ha hf he
 have hh:=shW ht u v z (s.eval z)
 unfold sample at hp
 rw[map_sub,map_mul,shV hw ha hv',shV hv ha hv',hu,
  hp,mul_zero,zero_mul,sub_zero] at hh
 exact(((isUnit_iff_ne_zero.mpr ha).map Polynomial.C).pow w).dvd_mul_left.mp hh
theorem adO(j:Branch P A D)(hw:degreeOf 1 Q≤w)
  (hv:degreeOf 1 P≤1)(hs:sample f z P=0)(hd:D.hit f z)
  (hk:(key (D.shift P)).eval z≠0)
  (R:Panel)(ht:a9b^n ∣
   aeX (aIb (D.shift P)) (bnG (D.shift P)) w (D.move Q) -
   aeX (aIb (D.shift P)) (bnG (D.shift P)) 1 (D.move P)*R):
  (Polynomial.X-Polynomial.C D.α)^n∣sample f z Q:=by
 apply avX.a8E
 rw[←aCr]
 refine transfer ((D.a8k _).trans hw) (shE j hs hd hk) ?_
  (shv j hs hd) ?_ ((D.a8k _).trans hv) R ht
 · rw[r7v,sub_eq_zero];exact hd
 · rw[aCr,hs,map_zero]
end
/- QuartzSlopeDifference -/
section
theorem shC{d:Poly}(hu:d∣u-v)(f:Poly)
  (Q:Panel)(z:L):
  d∣insert u f z Q-insert v f z Q:=by
 induction Q using MvPolynomial.induction_on with
 | C a=>rw[nsr,nsr,sub_self];exact dvd_zero _
 | add P Q hP hQ=>
  rw[map_add,map_add,add_sub_add_comm]
  exact dvd_add hP hQ
 | mul_X P i hP=>
  rw[map_mul,map_mul]
  apply scA hP
  fin_cases i
  · change d∣insert u f z nrN-insert v f z nrN
    rw[nss,nss]
    exact hu
  · change d∣insert u f z nrO-insert v f z nrO
    rw[nst,nst,sub_self]
    exact dvd_zero _
  · change d∣insert u f z a9b-insert v f z a9b
    rw[a7O,a7O,sub_self]
    exact dvd_zero _
  · change d∣insert u f z nrS-insert v f z nrS
    rw[nsu,nsu,sub_self]
    exact dvd_zero _
theorem residue(h:dcu P)(hu:Polynomial.X^3∣u-v)
  (hf:Polynomial.X^4∣insert u f z P-insert v f z P):
  Polynomial.X^4∣(u-v)*difference P z u v:=by
 obtain⟨Q,hQ⟩:=h.form
 have hc:Polynomial.X^4∣Polynomial.X^2*(insert u f z Q-insert v f z Q):=by
  rw[show(Polynomial.X:Poly)^4=Polynomial.X^2*Polynomial.X^2 from pow_add _ 2 2]
  exact mul_dvd_mul_left _ ((pow_dvd_pow _ (by decide:2≤3)).trans (shC hu f Q z))
 have hx:Polynomial.X^4∣Polynomial.X *
   (small P z u+aOe P z u*f-(small P z v+aOe P z v*f)):=by
  rw[pow_succ',add_sub_add_comm,←sub_mul]
  exact mul_dvd_mul_left _ (dvd_add (small_congr hu _ _) (dvd_mul_of_dvd_left (sct hu _ _) _))
 rw[hQ,hQ,add_sub_add_comm,add_sub_add_comm,←mul_sub,←mul_sub,scj] at hf
 exact(dvd_add_left hx).mp ((dvd_add_left hc).mp hf)
theorem shx(h:dcu P)(hl:(line P).eval z≠0)
  (ht:(top P).eval z*c=(line P).eval z)(hu:u.eval 0=c)(hv:v.eval 0=c)
  (hd:u-v=Polynomial.X^3)(f:Poly):
  ¬ Polynomial.X^4∣insert u f z P-insert v f z P:=by
 intro hh
 have hr:=residue h (show Polynomial.X^3∣u-v by rw[hd]) hh
 rw[hd,pow_succ (Polynomial.X:Poly) 3] at hr
 have hg:=(mul_dvd_mul_iff_left (pow_ne_zero _ Polynomial.X_ne_zero)).mp hr
 rw[Polynomial.X_dvd_iff,Polynomial.coeff_zero_eq_eval_zero] at hg
 simp only[difference,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,
  Polynomial.eval_pow,Polynomial.eval_C,hu,hv,ht,sub_self,mul_zero,add_zero] at hg
 exact mul_ne_zero (pow_ne_zero 3 (right_ne_zero_of_mul (ht.trans_ne hl)))
  (left_ne_zero_of_mul (ht.trans_ne hl)) hg
end
/- QuartzSlopeSharp -/
section
theorem shi(j:Branch P A D)(hv:degreeOf 1 P≤1)
  (ha:s.eval z≠0)(hl:(line (A.move P)).eval z≠0)
  (t:Poly):¬ a9b^4∣aeX s t 1 (D.move P):=by
 intro hd
 let a:=s.eval z
 let b:=t.eval z
 let shift:=D.c z-A.c z
 let g:Poly:= -Polynomial.C (b/a)
 let rep (u:Poly):=shH u 0 a b+Polynomial.C shift
 have he:shJ 0 (s.eval z) (t.eval z)=Polynomial.C (s.eval z)*g:=by
  unfold shJ g
  rw[mul_zero,add_zero,mul_neg,←map_mul,mul_div_cancel₀ _ ha]
 have hh (u:Poly):Polynomial.X^4∣insert (rep u) g z (A.move P):=by
  have hx:=shW hd u 0 z (s.eval z)
  rw[shV ((D.a8k P).trans hv) ha he,shM j.auP] at hx
  exact(((isUnit_iff_ne_zero.mpr ha).map Polynomial.C).pow 1).dvd_mul_left.mp hx
 have hn (u:Poly):(rep u).eval 0=shift:=by simp[rep,shH,aLJ]
 have hm:rep (Polynomial.C a^3)-rep 0=Polynomial.X^3:=by
  rw[←shw (show a≠0 from ha)]
  unfold rep shH
  ring
 exact shx j.ready hl (j.root z) (hn _) (hn _) hm g (dvd_sub (hh _) (hh _))
theorem dXF(j:Branch P A D)(hv:degreeOf 1 P≤1)(hs:s≠0)(t:Poly):
  ¬ a9b^4∣aeX s t 1 (D.move P):=by
 obtain⟨z,hz⟩:∃z,(s*line (A.move P)).eval z≠0:=by
  by_contra! hn
  exact mul_ne_zero hs j.active (Polynomial.funext (fun z=>by rw[hn,Polynomial.eval_zero]))
 rw[Polynomial.eval_mul] at hz
 exact shi j hv (left_ne_zero_of_mul hz) (right_ne_zero_of_mul hz) t
theorem free(j:Branch P A D)(hv:degreeOf 1 P≤1)
  (hs:s≠0)(t:Poly)(h:a9b^n∣aeX s t 1 (D.move P)*Q):
  a9b^(n-3)∣Q:=by
 by_cases hn:n≤3
 · rw[Nat.sub_eq_zero_of_le hn,pow_zero]
   exact one_dvd _
 exact ajz.sff.aha (n:=3) (prime_X (i:=(2:Fin 4))) (dXF j hv hs t)
  (by rwa[Nat.sub_add_cancel (by omega:3≤n)])
end
section
variable{H J:ℕ}
/- QuartzSlopeShape -/
section
def fits(E H:ℕ)(d:Exp):=
 d 1+3*d 0≤d 2∧d 3+E*(2*d 1+3*d 0)≤H+E*d 2
def Shape(E H:ℕ)(P:Panel):= ∀d∈P.support,fits E H d
namespace Shape
theorem extend(p:Shape E H P)(h:H≤J):Shape E J P:=
 fun d hd=>⟨(p d hd).1,(p d hd).2.trans (Nat.add_le_add_right h _)⟩
theorem add(p:Shape E H P)(q:Shape E H Q):Shape E H (P+Q):=by
 intro d hd
 exact(mem_union.mp (support_add hd)).elim (p d) (q d)
theorem mul(p:Shape E H P)(q:Shape E J Q):Shape E (H+J) (P*Q):=by
 intro d hd
 obtain⟨a,ha,b,hb,rfl⟩:=Finset.mem_add.mp (support_mul _ _ hd)
 obtain⟨h₁,h₂⟩:=p a ha
 obtain⟨h₃,h₄⟩:=q b hb
 simp only[fits,Finsupp.add_apply,Nat.mul_add] at *
 omega
theorem pow(p:Shape E H P)(n:ℕ):Shape E (n*H) (P^n):=by
 induction n with
 | zero=>
  rw[pow_zero]
  intro d hd
  rw[support_one,mem_singleton] at hd
  simp[fits,hd]
 | succ n ih=>
  rw[pow_succ,Nat.succ_mul]
  exact ih.mul p
theorem sum{ι:Type}{s:Finset ι}{f:ι→ Panel}
  (h:∀i∈s,Shape E H (f i)):Shape E H (∑i∈s,f i):=by
 intro d hd
 obtain⟨i,hi,hf⟩:=mem_biUnion.mp (support_sum hd)
 exact h i hi _ hf
theorem neg(p:Shape E H P):Shape E H (-P):=by
 intro d hd
 rw[support_neg] at hd
 exact p d hd
theorem constant(c:L):Shape E 0 (MvPolynomial.C c):=by
 intro d hd
 have h:d=0:=by
  rw[MvPolynomial.C_apply,support_monomial] at hd
  split at hd
  · exact(notMem_empty _ hd).elim
  exact mem_singleton.mp hd
 simp[h,fits]
theorem sic:Shape E 1 nrS:=by
 intro d hd
 rw[nrS,support_X,mem_singleton] at hd
 simp[hd,fits]
theorem seed(h:s.natDegree≤H):Shape E H (zp s):=by
 intro d hd
 have h₁:=nqS.mp (r7W s).le d hd
 have h₂:=(le_degreeOf_of_mem_support 3 hd).trans ((r7V _).trans h)
 have h₃:d 0=0:=by omega
 have h₄:d 1=0:=by omega
 simp only[fits,h₃,h₄,Nat.mul_zero]
 omega
theorem d5e(p:Shape E E P):Shape E 0 (P*a9b):=by
 intro d hd
 obtain⟨a,ha,b,hb,rfl⟩:=Finset.mem_add.mp (support_mul _ _ hd)
 rw[a9b,support_X,mem_singleton] at hb
 obtain⟨h₁,h₂⟩:=p a ha
 simp[fits,hb,Nat.mul_add]
 rw[Nat.mul_add] at h₂
 omega
theorem atom{i:Fin 4}{k:ℕ}
  (hh:fits E H (Finsupp.single 2 k+Finsupp.single i 1)):
  Shape E H (a9b^k*MvPolynomial.X i):=by
 intro d hd
 obtain⟨a,ha,b,hb,rfl⟩:=Finset.mem_add.mp (support_mul _ _ hd)
 rw[a9b,X_pow_eq_monomial,support_monomial,ite_eq_right one_ne_zero,mem_singleton] at ha
 rw[support_X,mem_singleton] at hb
 rwa[ha,hb]
theorem agv(h:t.natDegree≤E):Shape E 0 (ordinate t):=by
 refine((seed h).neg.d5e.add (atom ?_)).add (atom ?_)<;>simp[fits]<;>omega
theorem differential(h:t.natDegree≤E):Shape E E (tangent t):=by
 rw[tangent,mul_assoc]
 apply(seed h).neg.add
 have hc:Shape E E (a9b*nrO):=by
  simpa only[pow_one] using (atom (k:=1) (H:=E) (E:=E) (i:=1)
   (by simp[fits];omega))
 simpa only[zero_add] using (constant 2).mul hc
end Shape
end
/- QuartzSlopeCap -/
section
theorem sh9(hs:s.natDegree≤E)(ht:t.natDegree≤E)(hv:d 1≤w)
  (hz:d 3≤H):Shape E (H+w*E) (term s t w d):=by
 have h:=(((((Shape.seed (E:=E) hs).pow (w-d 1)).mul ((Shape.agv ht).pow (d 0))).mul
  ((Shape.differential ht).pow (d 1))).mul ((Shape.seed (E:=E) hs).d5e.pow (d 2))).mul
   ((Shape.sic (E:=E)).pow (d 3))
 refine h.extend ?_
 rw[Nat.sub_mul,Nat.mul_zero,Nat.mul_zero,Nat.mul_one]
 have:=Nat.mul_le_mul_right E hv
 omega
theorem shu(hs:s.natDegree≤E)(ht:t.natDegree≤E)
  (hv:degreeOf 1 P≤w)(hz:degreeOf 3 P≤H):
  Shape E (H+w*E) (aeX s t w P):=by
 rw[P.as_sum,map_sum]
 apply Shape.sum
 intro d hd
 rw[mono]
 simpa only[zero_add] using (Shape.constant (E:=E) (P.coeff d)).mul (sh9 (d:=d) hs ht
  (degreeOf_le_iff.mp hv d hd) ((le_degreeOf_of_mem_support 3 hd).trans hz))
theorem sh4(D:Frame)(hu:a7P P≤4)(he:degreeOf 3 P+4≤E):
  degreeOf 3 (D.shift P)≤E:=by
 rw[D.a8O]
 exact(Projection.seN _).trans
  ((D.a8j _).trans ((Nat.add_le_add_left hu _).trans he))
def project(D:Frame)(P:Panel)(w:ℕ):=
 (aeX (aIb (D.shift P)) (bnG (D.shift P)) w).comp D.move.toLinearMap
theorem shG(hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (he:degreeOf 3 P+4≤E)(D:Frame):
  Shape E (2*E) (project D P 1 P):=by
 have hs:=sh4 D hu he
 have hz:=(D.a8j P).trans ((Nat.add_le_add_left hu _).trans he)
 rw[show 2*E=E+1*E by omega]
 exact shu (s:=aIb (D.shift P)) (t:=bnG (D.shift P)) ((shB _).trans hs) ((ntj _).trans hs)
  ((D.a8k P).trans hv) hz
theorem shZ(hu:a7P P≤4)(he:degreeOf 3 P+4≤E)(D:Frame)
  (hp:Q∈box B w S h):
  Shape E (S+B+w*E) (project D P w Q):=by
 have hs:=sh4 D hu he
 by_cases hn:Q=0
 · rw[hn,map_zero]
   intro d hd
   rw[support_zero] at hd
   exact(notMem_empty d hd).elim
 obtain⟨hu',hv',hz,_⟩:=aFA hp hn
 exact shu (s:=aIb (D.shift P)) (t:=bnG (D.shift P)) ((shB _).trans hs) ((ntj _).trans hs)
  ((D.a8k Q).trans hv') ((D.a8j _).trans (Nat.add_le_add hz.le hu'))
end
end
end
end
end Slope
end a6H
end a6I
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
/- QuartzSlopeTick -/
noncomputable section
namespace a6I
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open Finset MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical
namespace a6H
namespace Slope
open ajz ajz.r7o seV Germ a6F
variable{P Q:Panel}{A D:Frame}{z c a b:L}{n w B E S h:ℕ}
variable{u v f:Poly}
variable{s t:Poly}{d:Exp}
variable{H J:ℕ}
section
def width(E H l i:ℕ):=H+1+E*(l-i)-E*i
@[ext] structure fxY (E H n:ℕ) where
 j:ℕ
 l:ℕ
 i:ℕ
 z:ℕ
 hj:j<n
 hl:l<n-3*j
 hi:i≤l
 hz:z<width E H l i
namespace fxY
def aLv(E H n:ℕ):
  fxY E H n ≃ ((j:Fin n)×(l:Fin (n-3*j.val)) ×
   (i:Fin (l.val+1))×Fin (width E H l.val i.val)) where
 toFun t:=⟨⟨t.j,t.hj⟩,⟨t.l,t.hl⟩,⟨t.i,Nat.lt_succ_of_le t.hi⟩,⟨t.z,t.hz⟩⟩
 invFun t:=⟨t.1,t.2.1,t.2.2.1,t.2.2.2,t.1.isLt,t.2.1.isLt,Nat.le_of_lt_succ t.2.2.1.isLt,
  t.2.2.2.isLt⟩
 left_inv _:=rfl
 right_inv _:=rfl
instance finite (E H n:ℕ):Fintype (fxY E H n):=
 Fintype.ofEquiv _ (aLv E H n).symm
def jet(t:fxY E H n):=vector t.j t.i (t.l+3*t.j) t.z
theorem injective:Function.Injective (jet (E:=E) (H:=H) (n:=n)):=by
 intro t s he
 have h₁:t.j=s.j:=DFunLike.congr_fun he 0
 have h₂:t.l+3*t.j=s.l+3*s.j:=DFunLike.congr_fun he 2
 exact fxY.ext h₁ (by omega) (DFunLike.congr_fun he 1) (DFunLike.congr_fun he 3)
theorem siU{j l i z:ℕ}(hi:i≤l):
  z<width E H l i↔z+E*(2*i+3*j)≤H+E*(l+3*j):=by
 unfold width
 rw[Nat.mul_sub,two_mul,Nat.mul_add,Nat.mul_add,Nat.mul_add]
 have:=Nat.mul_le_mul_left E hi
 omega
theorem mem:
  d∈Set.range (jet:fxY E H n→Exp)↔fits E H d∧d 2<n:=by
 constructor
 · rintro ⟨t,rfl⟩
   simp only[jet,fits,vector₀,vector₁,vector₂,vector₃]
   have hh:=t.hl
   exact⟨⟨Nat.add_le_add_right t.hi _,(siU t.hi).mp t.hz⟩,by omega⟩
 · rintro ⟨⟨hi,hz⟩,hl⟩
   refine⟨⟨d 0,d 2-3*d 0,d 1,d 3,by omega,by omega,by omega,?_⟩,?_⟩
   · rw[siU (j:=d 0) (by omega),Nat.sub_add_cancel (by omega)]
     exact hz
   · ext i
     fin_cases i<;>simp[jet]<;>omega
end fxY
end
/- QuartzSlopeTickCount -/
section
def size(n:ℕ):= ∑j∈range n, ∑l∈range (n-3*j),(l+1)
theorem siQ{l:ℕ}(h:E*l≤H+1):
  ∑i∈range (l+1),width E H l i=(l+1)*(H+1):=by
 have he (i:ℕ) (hi:i∈range (l+1)):
   width E H l i+E*i=H+1+E*(l-i):=by
  apply Nat.sub_add_cancel
  exact(Nat.mul_le_mul_left E (Nat.le_of_lt_succ (mem_range.mp hi))).trans
   (h.trans (Nat.le_add_right ..))
 have ht:=sum_congr (s₁:=range (l+1)) rfl he
 have hm:=sum_range_reflect (fun i=>E*i) (l+1)
 simp only[Nat.add_sub_cancel] at hm
 rw[sum_add_distrib,sum_add_distrib,sum_const,card_range,smul_eq_mul,hm] at ht
 exact Nat.add_right_cancel ht
theorem card(h:E*n≤H+1):Fintype.card (fxY E H n)=size n*(H+1):=by
 rw[Fintype.card_congr (fxY.aLv E H n)]
 simp only[Fintype.card_sigma,Fintype.card_fin]
 rw[size,sum_mul,←Fin.sum_univ_eq_sum_range]
 refine sum_congr rfl fun j _=> ?_
 rw[sum_mul,←Fin.sum_univ_eq_sum_range]
 refine sum_congr rfl fun l _=> ?_
 rw[Fin.sum_univ_eq_sum_range (fun i=>width E H l.val i)]
 exact siQ ((Nat.mul_le_mul_left E (l.isLt.le.trans (Nat.sub_le ..))).trans h)
open Module
def d31(E H n:ℕ):Submodule L Panel:=
 restrictSupport L (Set.range (fxY.jet:fxY E H n→Exp))
def siF(E H n:ℕ):Basis (fxY E H n) L (d31 E H n):=
 (basisRestrictSupport L (Set.range (fxY.jet:fxY E H n→Exp))).reindex
  (Equiv.ofInjective _ fxY.injective).symm
instance (E H n:ℕ):Module.Finite L (d31 E H n):= .of_basis (siF E H n)
theorem siG(hh:E*n≤H+1):finrank L (d31 E H n)=size n*(H+1):=
 (finrank_eq_card_basis (siF E H n)).trans (card hh)
theorem siu(h:P∈d31 E H n)(hd:d∈P.support):fits E H d∧d 2<n:=by
 rw[d31,mem_restrictSupport_iff] at h
 exact fxY.mem.mp (h hd)
theorem siH(Q:d31 E H n):Shape E H Q.val:=
 fun _ hd=>(siu Q.property hd).1
theorem siI(Q:d31 E H n)(h:a9b^n∣Q.val):Q=0:=by
 apply Subtype.ext
 change Q.val=0
 by_contra hn
 obtain⟨d,hd⟩:=support_nonempty.mpr hn
 exact(siu Q.property hd).2.not_ge (a7r.mp h d hd)
def test(E H n:ℕ):Panel →ₗ[L] (fxY E H n→ L):=
 LinearMap.pi (fun i=>MvPolynomial.lcoeff L (fxY.jet i))
theorem siR(h:Shape E H P)(hz:test E H n P=0):a9b^n∣P:=by
 refine a7r.mpr fun d hd=>le_of_not_gt fun h'=> ?_
 obtain⟨i,rfl⟩:=fxY.mem.mpr ⟨h d hd,h'⟩
 exact mem_support_iff.mp hd (congrFun hz i)
end
/- QuartzSlopeReport -/
section
open Module
abbrev aK5(B w S E:ℕ):=S+B+w*E
abbrev Pad(B w S E n:ℕ):=d31 E (aK5 B w S E-2*E) (n-3)
def a6V(P:Panel)(D:Frame)(B w S h E n:ℕ):
  (box B w S h×Pad B w S E n) →ₗ[L] (fxY E (aK5 B w S E) n→ L):=
 (test E (aK5 B w S E) n).comp (LinearMap.coprod
  ((project D P w).comp (box B w S h).subtype)
  ((LinearMap.mulLeft L (project D P 1 P)).comp
   (d31 E (aK5 B w S E-2*E) (n-3)).subtype))
def Active(P:Panel)(A D:Frame)(n:ℕ):=
 n≠0→Branch P A D∧aIb (D.shift P)≠0
theorem sif(hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (he:degreeOf 3 P+4≤E)(hs:(n+2)*E≤S)
  {R:Pad B w S E n}{U:box B w S h}
  (hz:a6V P D B w S h E n (U,R)=0):
  a9b^n∣project D P w U.val+project D P 1 P*R.val:=by
 have hm:2*E+(aK5 B w S E-2*E)=aK5 B w S E:=by
  unfold aK5
  rw[add_mul] at hs
  omega
 have ht:=(shG hu hv he D).mul (siH R)
 rw[hm] at ht
 exact siR ((shZ hu he D U.property).add ht) hz
theorem kdP(hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (he:degreeOf 3 P+4≤E)(hs:(n+2)*E≤S)
  (ha:Active P A D n)
  (R:Pad B w S E n)(hz:a6V P D B w S h E n (0,R)=0):R=0:=by
 have hd:=sif hu hv he hs hz
 rw[Submodule.coe_zero,map_zero,zero_add] at hd
 apply siI
 by_cases hn:n=0
 · subst n;change a9b^0∣R.val;rw[pow_zero];exact one_dvd _
 obtain⟨j,hj⟩:=ha hn
 exact free j hv hj (bnG (D.shift P)) hd
abbrev Report(P:Panel) (D:Frame) (B w S h E n:ℕ):=
 seW.Space (a6V P D B w S h E n)
def cost(B w S E n:ℕ):=
 size n*(aK5 B w S E+1)-size (n-3)*(aK5 B w S E-2*E+1)
theorem rank(hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (he:degreeOf 3 P+4≤E)(hs:(n+2)*E≤S)
  (ha:Active P A D n)(B w h:ℕ):
  finrank L (Report P D B w S h E n)=cost B w S E n:=by
 have hh:=seW.rank _ (kdP (h:=h) (B:=B) (w:=w) hu hv he hs ha)
 have h₀:E*n≤aK5 B w S E+1:=by
  unfold aK5
  rw[add_mul,mul_comm n E] at hs
  omega
 have h₁:E*(n-3)≤aK5 B w S E-2*E+1:=by
  unfold aK5
  rw[add_mul,mul_comm n E] at hs
  rw[Nat.mul_sub]
  omega
 rw[finrank_pi L,card h₀,siG h₁] at hh
 exact Nat.eq_sub_of_add_eq hh
theorem siD(hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (he:degreeOf 3 P+4≤E)(hs:(n+2)*E≤S)
  (ha:Active P A D n){U:box B w S h}
  (hz:seW.outer (a6V P D B w S h E n) U=0)
  (hp:sample f z P=0)(hd:D.hit f z)(hk:(key (D.shift P)).eval z≠0):
  (Polynomial.X-Polynomial.C D.α)^n∣sample f z U.val:=by
 by_cases hn:n=0
 · rw[hn,pow_zero];exact one_dvd _
 obtain⟨R,hR⟩:=seW.lift hz
 have ht:=sif hu hv he hs hR
 have hw:degreeOf 1 U.val≤w:=degreeOf_le_iff.mpr fun d hd=>(mem_box.mp U.property d hd).2.1
 apply adO (ha hn).1 hw hv hp hd hk (-R.val)
 rw[mul_neg,sub_neg_eq_add]
 exact ht
end
end Slope
namespace aaf
open Module ajz ajz.r7o seV seY
variable{P Q:Panel}{A D:I→Frame}{q:I→ℕ}{E S h u μ ν:ℕ}{d:a5l}
open Congruence avX
variable{f:K→ Polynomial L}{Γ:Finset K}
/- QuartzSlopeGroup -/
section
namespace nft
variable(R:nft P A q)
def order(d:a5l)(i:I):=
 if R.tags i= .once∧Slope.aIb ((R.alt i).shift P)≠0 then d.b₁ else 0
def siJ(d:a5l)(S E:ℕ)(t:Tag):=
 if t= .once then Slope.cost d.B d.w S E d.b₁ else 0
abbrev rHy(d:a5l) (S h E:ℕ):=
 (i:I)→ Slope.Report P (R.alt i) d.B d.w S h E (R.order d i)
instance (d:a5l) (S h E:ℕ):Module.Finite L (R.rHy d S h E):=by
 unfold rHy
 infer_instance
def siK(d:a5l)(S h E:ℕ):
  box d.B d.w S h →ₗ[L] R.rHy d S h E:=
 LinearMap.pi fun i=>seW.outer (Slope.a6V P (R.alt i) d.B d.w S h E (R.order d i))
theorem akE(d:a5l)(i:I):Slope.Active P (A i) (R.alt i) (R.order d i):=by
 intro hn
 rw[order] at hn
 split at hn
 · rename_i h
   exact⟨(R i).branch (Or.inl h.1),h.2⟩
 · contradiction
theorem agE(hs:(d.b₁+2)*E≤S)(i:I):(R.order d i+2)*E≤S:=by
 refine le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right ?_ _)) hs
 unfold order
 split<;>omega
theorem rank(hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (he:degreeOf 3 P+4≤E)(hs:(d.b₁+2)*E≤S)(h:ℕ):
  finrank L (R.rHy d S h E)≤ ∑i,siJ d S E (R.tags i):=by
 let _:∀i:I,Module.Free L (Slope.Report P (R.alt i) d.B d.w S h E (R.order d i)):=
  fun _=>inferInstance
 unfold rHy
 rw[finrank_pi_fintype]
 refine sum_le_sum fun i _=> ?_
 rw[Slope.rank hu hv he (R.agE hs i) (R.akE d i)]
 unfold order siJ
 split
 · rename_i h
   rw[ite_eq_left h.1]
 · simp only[Slope.cost,Slope.size,range_zero,sum_empty,zero_mul,zero_tsub,zero_le]
def sir(d:a5l)(P':Panel)(f:K→ Polynomial L)(Γ:Finset K):=
 ∀y∈Γ, ∀i,(R i).tag= .once→(R.alt i).hit (f y) (label y) →
  (Slope.key ((R.alt i).shift P)).eval (label y)≠0 →
  (Polynomial.X-Polynomial.C (A i).α)^d.b₁∣sample (f y) (label y) P'
theorem siq(hu:a7P P≤4)(hv:degreeOf 1 P≤1)
  (he:degreeOf 3 P+4≤E)(hs:(d.b₁+2)*E≤S)
  (hp:a6K f Γ P){U:box d.B d.w S h}
  (hz:R.siK d S h E U=0):R.sir d U.val f Γ:=by
 intro y hy i ho hh hk
 have hg:=Slope.shE ((R i).branch (Or.inl ho)) (hp y hy) hh hk
 have hn:Slope.aIb ((R.alt i).shift P)≠0:=
  fun e=>hg (by rw[show(R i).D=R.alt i from rfl,e,Polynomial.eval_zero])
 have hx:=Slope.siD hu hv he (R.agE hs i) (R.akE d i) (U:=U)
  (congrFun hz i) (hp y hy) hh hk
 have hi:(R.alt i).α=(A i).α:=(R i).auP
 rwa[hi,order,ite_eq_left (And.intro (show R.tags i= .once from ho) hn)] at hx
end nft
end
section
variable{m:Bool}
namespace rY8
/- QuartzSlopePlan -/
section
def charge(m:Bool)(t:Tag):=
 if m=true∧(t.simple∨t.agu) then 4 else t.amv
def aaK(m:Bool)(d:a5l)(t:Tag):=d.ap9 t+d.k*charge m t
def asW(m:Bool)(d:a5l)(t:Tag):=d.m+aaK m d t-d.k*t.main
def limit(m:Bool)(d:a5l):=
 max (max (aaK m d .once) (aaK m d .twice))
  (max (aaK m d .mobile) (max (aaK m d .forced) (aaK m d .five)))
def sfr(d:a5l)(t:Tag):=if t= .twice then d.b₂ else 0
def primary(m:Bool)(d:a5l)(t:I→Tag):Scheme:=
 ⟨d.B,d.w,fun i=>asW m d (t i)⟩
def mGM(d:a5l)(t:I→Tag):Scheme:=
 ⟨d.B,d.w,fun i=>sfr d (t i)⟩
theorem under(m:Bool)(d:a5l){t:Tag}(h:4≤t.main):
  aaK m d t≤limit m d:=by
 unfold limit
 cases t<;>first | contradiction | simp[Tag.main] at h | omega
 all_goals omega
variable{A:Frame}{n:ℕ}(e:Entry P A n)(u:Polynomial L)(z:L)
def aqL(e:Entry P A n):=
 Entry.sfD P A*if e.tag= .once then Slope.key (e.D.shift P) else 1
def ajE:= ¬ A.hit u z∧4≤n∧(aqL e).eval z=0
theorem sip(hh:¬ajE e u z):¬ e.stationary u z:=by
 intro hs
 apply hh
 refine⟨hs.1,e.sf5 (Or.imp_right Or.inl hs.2.1),?_⟩
 rw[aqL,Polynomial.eval_mul,hs.2.2,zero_mul]
theorem cfy(hm:¬ A.hit u z)(hh:¬ajE e u z)
  (hs:e.tag.simple∨e.tag.agu):(line (A.move P)).eval z≠0:=by
 have hn:line (A.move P)≠0:=
  hs.elim (fun g=>(e.branch g).active) (fun g=>(e.mobile g).sfR)
 have hc:=e.sf5 (Or.imp_right Or.inr hs)
 intro he
 apply hh
 refine⟨hm,hc,?_⟩
 rw[aqL,Entry.sfD,ite_eq_right hn,Polynomial.eval_mul,he,zero_mul]
theorem akE(hm:¬ A.hit u z)(hh:¬ajE e u z)(hs:e.tag= .once):
  (Slope.key (e.D.shift P)).eval z≠0:=by
 intro he
 apply hh
 refine⟨hm,e.sf5 (Or.inl (Or.inl hs)),?_⟩
 rw[aqL,ite_eq_left hs,Polynomial.eval_mul,he,mul_zero]
def se4(m:Bool):=if A.hit u z then n else if ajE e u z then 0 else charge m e.tag
def value(m:Bool)(d:a5l):=if A.hit u z then asW m d e.tag else
  if ajE e u z∨e.sgs d.bM u z then 0 else d.ap9 e.tag
theorem sis(m:Bool)(d:a5l):
  (if A.hit u z then d.m else 0)+aaK m d e.tag ≤
  value e u z m d+d.k*se4 e u z m +
   (if ajE e u z then limit m d else 0) +
   (if e.sgs d.bM u z then d.bM else 0):=by
 by_cases hh:A.hit u z
 · rw[ite_eq_left hh,value,ite_eq_left hh,se4,ite_eq_left hh,asW,e.main]
   omega
 rw[ite_eq_right hh,value,ite_eq_right hh,se4,ite_eq_right hh,zero_add]
 by_cases hx:ajE e u z
 · simp only[ite_eq_left hx]
   have hp:=under m d (t:=e.tag) (by rw[e.main];exact hx.2.1)
   omega
 simp only[ite_eq_right hx,add_zero]
 by_cases hy:e.sgs d.bM u z
 · rw[ite_eq_left hy]
   have hb:e.tag= .mobile:=hy.2.1
   rw[aaK,hb,a5l.ap9]
   omega
 · rw[ite_eq_right hy,ite_eq_right (not_or.mpr ⟨hx,hy⟩),aaK]
   omega
end
/- QuartzSlopeDebit -/
section
variable(R:nft P A q)
theorem aAN{D:Frame}{n:ℕ}(e:Entry P D n)
  (hi:Irreducible P)(hu:a7P P≤4)(hv:degreeOf 1 P=1)
  (he:degreeOf 3 P+4≤E)(hh:a9b^n∣D.shift P)(hn:4≤n):
  aqL e≠0∧(aqL e).natDegree≤2*E:=by
 have hr:=r7o.ready hi hu hv ((pow_dvd_pow _ hn).trans hh)
 have hm:=(D.a8j P).trans ((Nat.add_le_add_left hu _).trans he)
 have hj:=Entry.sfF hr
 have hd:=Entry.sfE hm
 rw[aqL,two_mul]
 split
 · rename_i ht
   have hs:=e.dXF
   rw[ht,Tag.second] at hs
   exact⟨mul_ne_zero hj (Slope.shF (e.branch (Or.inl ht)) hs),
    Polynomial.natDegree_mul_le.trans (Nat.add_le_add hd ((Slope.shD _).trans
     (Slope.sh4 e.D hu he)))⟩
 rw[mul_one]
 exact⟨hj,hd.trans (Nat.le_add_right ..)⟩
def dWK(f:Polynomial L)(z:L):=(univ.filter fun i=>ajE (R i) f z).card
theorem aDc(hi:Irreducible P)(hu:a7P P≤4)(hv:degreeOf 1 P=1)
  (he:degreeOf 3 P+4≤E)(hh:Exact A P q)(f:K→ Polynomial L)
  (Γ:Finset K)(μ:ℕ):
  (μ+1)*(Γ.filter fun y=>μ<dWK R (f y) (label y)).card≤2*cnt q 4*E:=by
 have hc:nft.count R.tags (fun t=>4≤t.main)=cnt q 4:=by
  simp only[nft.count,nft.tags,Entry.main,cnt]
 rw[←hc,mul_comm 2,mul_assoc]
 refine R.aDc (fun y i=>ajE (R i) (f y) (label y)) ?_
 intro i
 simp only[nft.tags,Entry.main]
 split
 · rename_i hn
   obtain⟨hm,hd⟩:=aAN (R i) hi hu hv he (hh.acv i) hn
   exact(Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hm label.injective.injOn
    (fun _ h=>(mem_filter.mp h).2.2.2)).trans hd
 · rename_i hn
   have hz:(Γ.filter fun y=>ajE (R i) (f y) (label y))= ∅ :=
    eq_empty_of_forall_notMem (fun _ h=>hn (mem_filter.mp h).2.2.1)
   rw[hz,card_empty]
def total(m:Bool)(d:a5l):= ∑i,aaK m d (R.tags i)
def seX(m:Bool)(f:Polynomial L)(z:L):=(∑i,se4 (R i) f z m)≤ht P
theorem amv{f:Polynomial L}{z:L}(ha:target≤ score A f z)
  (hl:seX R m f z)(hs:dWK R f z≤μ)(hm:R.sf4 d f z≤ν):
  d.m*target+total R m d≤(∑i,value (R i) f z m d) +
   d.k*ht P+limit m d*μ+d.bM*ν:=by
 have ht:=sum_le_sum (s:=univ) fun i _=>sis (R i) f z m d
 simp only[sum_add_distrib,←mul_sum,←sum_filter,sum_const,smul_eq_mul] at ht
 have hc:=Nat.mul_le_mul_left d.m ha
 have hd:=Nat.mul_le_mul_left d.k hl
 have hf:=Nat.mul_le_mul_left (limit m d) hs
 have hg:=Nat.mul_le_mul_left d.bM hm
 unfold score at hc
 unfold dWK at hf
 unfold nft.sf4 nft.aaE at hg
 unfold total nft.tags
 rw[Nat.mul_comm d.m (Finset.card _)] at hc
 rw[Nat.mul_comm (limit m d) (Finset.card _)] at hf
 rw[Nat.mul_comm d.bM (Finset.card _)] at hg
 exact(Nat.add_le_add_right hc _).trans (ht.trans
  (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hd _) hf) hg))
theorem basic{u:Polynomial L}{z:L}(hh:Exact A P q)(hp:sample u z P=0)
  (hl:Projection.seX A P u z):seX R false u z:=by
 apply hl
 intro i
 dsimp only[se4]
 split
 · exact⟨A i,rfl,by assumption,hh.acv i⟩
 split
 · exact Projection.anJ.zero _ _ _ _
 · have he:charge false (R i).tag=(R i).tag.amv:=by simp[charge]
   rw[he]
   exact(R i).sfo hp (by assumption) (sip _ _ _ (by assumption))
end
end rY8
end
end aaf
/- QuartzSlopeAdvance -/
section
namespace ajz
open avX
namespace rZc
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{P:Panel}{q:I→ℕ}{z y:K}{E:ℕ}
namespace Fixed
variable{h:Input r g t B V F a w}(C₀:Fixed h E)
open Projection aaf
variable(R:nft C₀.P (frame r B V F w) C₀.q)
open aaf.rY8
theorem sij{J:sej C₀.P}(hJ:Split C₀.P J.Q)(he:rZa C₀ R)
  (hy:y∈C₀.Γ)(hn:sample (raw C₀.f y) (label y) J.Q≠0):
  rY8.seX R true (raw C₀.f y) (label y):=by
 have hp:=C₀.solves _ hy
 refine(a7o C₀.aSW.injective (C₀.aSW.degree y hy) hn _ ?_).trans J.height
 intro i
 dsimp only[se4]
 have hx:=C₀.aNT.acv i
 split
 · exact(frame r B V F w i).a7c (by assumption) (J.adO _ _ hx)
 · rename_i hf
   split
   · rw[pow_zero];exact one_dvd _
   · rename_i hh
     by_cases hb:(R i).tag.simple∨(R i).tag.agu
     · rw[charge,ite_eq_left (And.intro rfl hb)]
       have h₄:=(R i).sf5 (Or.imp_right Or.inr hb)
       exact C₀.ai3 R hJ he i ((pow_dvd_pow _ h₄).trans hx) hp (cfy _ _ _ hf hh hb)
     have hc:charge true (R i).tag=0:=by
      rw[charge,ite_eq_right (by simp[hb])]
      cases hi:(R i).tag<;>simp[hi,Tag.simple,Tag.agu,Tag.amv] at hb ⊢
     rw[hc,pow_zero]
     exact one_dvd _
theorem sil(hs:1000000000≤degreeOf 3 C₀.P)
  {m:Bool}(he:m=true→ rZa C₀ R):
  ∃Δ⊆C₀.Γ,C₀.Γ.card≤Δ.card+109*E ∧
   ∀z∈Δ,rY8.seX R m (raw C₀.f z) (label z):=by
 obtain⟨U⟩:=C₀.witness hs
 let Δ:=C₀.Γ.filter (fun y=> ¬sample (raw C₀.f y) (label y) U.J.Q=0)
 have hΔ:Δ⊆C₀.Γ:=filter_subset ..
 refine⟨Δ,hΔ,?_,?_⟩
 · have hc:(C₀.Exc U.J).card+Δ.card=C₀.Γ.card:=card_filter_add_card_filter_not _
   have:=C₀.sfA U.J
   omega
 · intro z hz
   have hn:=(mem_filter.mp hz).2
   cases m
   · exact basic R C₀.aNT (C₀.solves _ (hΔ hz)) (U.J.se4 C₀.aSW (hΔ hz) hn)
   · exact C₀.sij R U.split (he rfl) (hΔ hz) hn
end Fixed
end rZc
end ajz
end
namespace aaf
open Module ajz ajz.r7o seV seY
variable{P Q:Panel}{A D:I→Frame}{q:I→ℕ}{E S h u μ ν:ℕ}{d:a5l}
open Congruence avX
section
variable{f:K→ Polynomial L}{Γ:Finset K}
variable{m:Bool}
namespace rY8
/- QuartzSlopeContact -/
section
variable(R:nft P A q)
theorem adO(hi:Irreducible P)(hu:a7P P≤4)(hv:degreeOf 1 P=1)
  (hh:Exact A P q){y:K}(hy:y∈Γ)(hp:sample (f y) (label y) P=0)
  (ht:trained₄ A q (primary m d R.tags) P Q)
  (ht':trained₄ R.alt R.second (mGM d R.tags) P Q)
  (hm:seY.a8V P Q A f Γ (R.mobile d))(hl:R.sir d Q f Γ)(i:I):
  (Polynomial.X-Polynomial.C (A i).α)^(value (R i) (f y) (label y) m d)∣sample (f y) (label y) Q:=by
 let e:=R i
 rw[value]
 split
 · exact nft.sgp ht hp i (by assumption)
 · rename_i hmiss
   split
   · rw[pow_zero];exact one_dvd _
   · rename_i hn
     obtain⟨hk,hy'⟩:=not_or.mp hn
     have hx:=sip _ _ _ hk
     by_cases hs:e.tag.simple
     · have hh:=e.sfq hp hs hmiss hx
       rcases hs with h₁|h₂
       · rw[show(R i).tag= .once from h₁,a5l.ap9]
         exact hl y hy i h₁ hh (akE _ _ _ hmiss hk h₁)
       · have hd:=nft.sgp ht' hp i hh
         have ha:(R.alt i).α=(A i).α:=e.auP
         have hb:(mGM d R.tags).asW i=d.ap9 (R i).tag:=by
          simp only[mGM,sfr,nft.tags,show(R i).tag= .twice from h₂,
           ite_true,a5l.ap9]
         rwa[ha,hb] at hd
     by_cases hm':e.tag.agu
     · have hz:(seY.boa.aqL ((A i).move P) (R.mobile d i)).eval (label y)≠0:=by
        have hd:R.mobile d i=d.bM:=ite_eq_left hm'
        rw[hd]
        exact fun hh=>hy' ⟨hmiss,hm',hh⟩
       have hh:=hm y hy i hmiss hz
       have hb:R.mobile d i=d.ap9 (R i).tag:=by
        unfold nft.mobile nft.tags a5l.aNd
        change (if e.tag.agu then d.bM else 0)=d.ap9 e.tag
        rw[ite_eq_left hm',show e.tag= .mobile from hm']
        rfl
       rwa[hb] at hh
     have hf:¬ e.tag.high:=by
      intro he
      have hr:=e.sga hi hu hv (hh.acv i) (.inr (.inl he))
      exact hx ⟨hmiss,.inr he,e.sfG hp he hr hmiss⟩
     rw[d.agv _ hs hm' hf,pow_zero]
     exact one_dvd _
end
/- QuartzSlopeTrain -/
section
namespace dRW
variable{Samples₀ Rows₀ k Space₀:Type*} [Field k][AddCommGroup Space₀][Module k Space₀]
/-- Charge each incidence once, by summing over the supporting indices. -/
theorem aid[Fintype Rows₀](Γ:Finset Samples₀)(U:Samples₀→Rows₀→ Prop)(s:Rows₀→ Prop)
  [∀z,DecidablePred (U z)] [∀j,DecidablePred fun z=>U z j][DecidablePred s]
  {E:ℕ}(hb:∀j,(Γ.filter fun z=>U z j).card≤ if s j then E else 0):
  (∑z∈Γ,(univ.filter (U z)).card)≤(univ.filter s).card*E:=by
 calc
  _= ∑j,(Γ.filter fun z=>U z j).card:=by
   simp only[Finset.card_filter]
   rw[sum_comm]
  _≤ ∑j,if s j then E else 0:=sum_le_sum fun j _=>hb j
  _=_:=by rw[←sum_filter,sum_const,smul_eq_mul]
/-- The slots at each sample record coefficients in decreasing degree order. -/
abbrev hOd(Γ:Finset Samples₀) (δ:Samples₀→ℕ):=Σ z:Γ,Fin (δ z)
def gate(Γ:Finset Samples₀)(δ:Samples₀→ℕ)(h:ℕ)(F:Samples₀→ Space₀ →ₗ[k] Polynomial k):
  Space₀ →ₗ[k] (hOd Γ δ→k):=
 LinearMap.pi fun t=>(Polynomial.lcoeff k (h-1-t.2.val)).comp (F t.1)
theorem rank(k:Type*)[Field k](Γ:Finset Samples₀)(δ:Samples₀→ℕ):
  finrank k (hOd Γ δ→k)= ∑z∈Γ,δ z:=by
 simp only[Module.finrank_pi,hOd,Fintype.card_sigma,Fintype.card_fin,
  Finset.univ_eq_attach,Finset.sum_attach]
theorem degree{Γ:Finset Samples₀}{δ:Samples₀→ℕ}{h:ℕ}{F:Samples₀→ Space₀ →ₗ[k] Polynomial k}
  {Q:Space₀}{z:Samples₀}(hg:gate Γ δ h F Q=0)(hz:z∈Γ)
  (hn:F z Q≠0)(hh:(F z Q).natDegree<h):
  (F z Q).natDegree+δ z<h:=by
 by_contra! bad
 let n:=(F z Q).natDegree
 have hx:h-1-n<δ z:=by unfold n;omega
 have hc:=congrFun hg (⟨⟨z,hz⟩,⟨h-1-n,hx⟩⟩:hOd Γ δ)
 change (F z Q).coeff (h-1-(h-1-n))=0 at hc
 rw[show h-1-(h-1-n)=(F z Q).natDegree by unfold n;omega,
  Polynomial.coeff_natDegree] at hc
 exact Polynomial.leadingCoeff_ne_zero.mpr hn hc
set_option backward.isDefEq.respectTransparency true in
/-- Count forced zeros before applying the above per-sample saving. -/
theorem floor[Fintype Rows₀]{D F:Polynomial k}{u:ℕ}{α:Rows₀→k}
  (ha:Function.Injective α)(hn:F≠0)(hd:D^u∣F)
  (hs:∀j,D.eval (α j)≠0)(m:Rows₀→ℕ)
  (hm:∀j,(Polynomial.X-Polynomial.C (α j))^(m j)∣F):
  (∑j,m j)+u*D.natDegree≤F.natDegree:=by
 let b (j:Rows₀):=(Polynomial.X-Polynomial.C (α j))^m j
 have hg:(∏j,b j)∣F:=
  Fintype.prod_dvd_of_coprime (fun i j hij=>
   (Polynomial.pairwise_coprime_X_sub_C ha hij).pow) hm
 have hp:IsCoprime (∏j,b j) (D^u):=by
  refine IsCoprime.prod_left fun i _=> ?_
  exact((Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
   fun h=>hs i (Polynomial.dvd_iff_isRoot.mp h)).pow
 have hh:=Polynomial.natDegree_le_of_dvd (hp.mul_dvd hg hd) hn
 rw[Polynomial.natDegree_mul (ne_zero_of_dvd_ne_zero hn hg) (ne_zero_of_dvd_ne_zero hn hd),
  Polynomial.natDegree_prod_of_monic _ _ (fun i _=>(Polynomial.monic_X_sub_C _).pow _)] at hh
 simpa only[b,Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one] using hh
end dRW
def agd(R:nft P A q)(m:Bool)(d:a5l)(f:K→ Polynomial L)(z:K):=
 limit m d*dWK R (f z) (label z)+d.bM*R.sf4 d (f z) (label z)
theorem sik(R:nft P A q)(hi:Irreducible P)(hu:a7P P≤4)
  (hv:degreeOf 1 P=1)(he:degreeOf 3 P+4≤E)(hh:Exact A P q)
  (f:K→ Polynomial L)(Γ:Finset K):
  (∑z∈Γ,dWK R (f z) (label z))≤2*cnt q 4*E:=by
 let U (z:K) (i:I):=ajE (R i) (f z) (label z)
 have hbound (i:I):
   (Γ.filter fun z=>U z i).card≤ if 4≤q i then 2*E else 0:=by
  unfold U
  split
  · rename_i hn
    obtain⟨hm,hd⟩:=aAN (R i) hi hu hv he (hh.acv i) hn
    exact(Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hm label.injective.injOn
     (fun _ h=>(mem_filter.mp h).2.2.2)).trans hd
  · rename_i hn
    have hz:(Γ.filter fun y=>ajE (R i) (f y) (label y))= ∅ :=
     eq_empty_of_forall_notMem (fun _ h=>hn (mem_filter.mp h).2.2.1)
    rw[hz,card_empty]
 unfold dWK cnt
 rw[mul_comm 2,mul_assoc]
 calc
  _= ∑i,(Γ.filter fun z=>U z i).card:=by
   unfold U
   simp only[Finset.card_filter]
   rw[sum_comm]
  _≤ ∑i,if 4≤q i then 2*E else 0:=sum_le_sum fun i _=>hbound i
  _=_:=by rw[←sum_filter,sum_const,smul_eq_mul]
theorem siy(R:nft P A q)(hu:a7P P≤4)(he:degreeOf 3 P+4≤E)
  (hd:d.bM≤128)(f:K→ Polynomial L)(Γ:Finset K):
  (∑z∈Γ,R.sf4 d (f z) (label z)) ≤
   nft.count R.tags Tag.agu*((d.bM+4)*E):=by
 refine dRW.aid Γ (fun z=>R.aaE d (f z) (label z))
  (fun i=>Tag.agu (R.tags i)) (E:=(d.bM+4)*E) ?_
 intro i
 split
 · rename_i hf
   have hn:=(R i).mobile hf
   have he':=((A i).a8j _).trans ((Nat.add_le_add_left hu _).trans he)
   exact(Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
    (hn.sfS hd) label.injective.injOn
    (fun _ h=>(mem_filter.mp h).2.2.2)).trans (mTS he' _)
 · rename_i hf
   have hz:(Γ.filter fun y=>R.aaE d (f y) (label y) i)= ∅ :=
    eq_empty_of_forall_notMem (fun _ h=>hf (mem_filter.mp h).2.2.1)
   rw[hz,card_empty]
theorem sih(R:nft P A q)(m:Bool)(hi:Irreducible P)(hu:a7P P≤4)
  (hv:degreeOf 1 P=1)(he:degreeOf 3 P+4≤E)(hh:Exact A P q)
  (hd:d.bM≤128)(f:K→ Polynomial L)(Γ:Finset K):
  finrank L (dRW.hOd Γ (agd R m d f)→ L) ≤
   E*(2*cnt q 4*limit m d+nft.count R.tags Tag.agu*d.bM*(d.bM+4)):=by
 rw[dRW.rank]
 simp only[agd,sum_add_distrib, ←mul_sum]
 refine(Nat.add_le_add (Nat.mul_le_mul_left _ (sik R hi hu hv he hh f Γ))
  (Nat.mul_le_mul_left _ (siy R hu he hd f Γ))).trans ?_
 exact le_of_eq (by ring)
set_option backward.isDefEq.respectTransparency true in
def siE(U:Submodule L Panel)(f:K→ Polynomial L)(z:K):
  U →ₗ[L] Polynomial L where
 toFun Q:=sample (f z) (label z) Q.val
 map_add' Q T:=by
  change sample (f z) (label z) (Q.val+T.val)=_
  rw[map_add]
 map_smul' c Q:=by
  change sample (f z) (label z) (c•Q.val)=c•sample (f z) (label z) Q.val
  rw[MvPolynomial.smul_eq_C_mul,map_mul,sample,nsr,Polynomial.smul_eq_C_mul]
def fit(R:nft P A q)(m:Bool)(d:a5l)(S h a u E:ℕ):=
 seW.ae1 P (primary m d R.tags) (fun i=>sfr d (R.tags i)) q R.second S h a u
  ((seY.dSc (R.mobile d) d.B d.w S E + ∑i,nft.siJ d S E (R.tags i)) +
   E*(2*cnt q 4*limit m d+nft.count R.tags Tag.agu*d.bM*(d.bM+4)))
theorem nun{a:ℕ}{f:K→ Polynomial L}(R:nft P A q)
  {J:Switch}(hJ:a6E J a)
  (hi:Irreducible P)(hu:a7P P=4)(hv:degreeOf 1 P=1)
  (hh:Exact A P q)(hz:a6K f Γ P)(he:degreeOf 3 P+4≤E)
  (hs:(d.b₁+2)*E≤S)(hd:d.bM≤128)
  (hb:Bounds (primary m d R.tags) P u S h)(hc:fit R m d S h a u E):
  ∃Q∈box d.B d.w S h, ¬P∣Q∧trained₄ A q (primary m d R.tags) P Q ∧
   trained₄ R.alt R.second (mGM d R.tags) P Q∧residue J P Q d.B u ∧
   seY.a8V P Q A f Γ (R.mobile d)∧R.sir d Q f Γ ∧
   ∀z∈Γ,(f z).natDegree≤d₀→sample (f z) (label z) Q≠0 →
    (sample (f z) (label z) Q).natDegree+agd R m d f z<h:=by
 have H:=R.agI d hi hu.le hv he hh hz
 have hh':finrank L ((seY.seZ H d.B d.w S×R.rHy d S h E) ×
   (dRW.hOd Γ (agd R m d f)→ L)) ≤
   (seY.dSc (R.mobile d) d.B d.w S E + ∑i,nft.siJ d S E (R.tags i)) +
   E*(2*cnt q 4*limit m d+nft.count R.tags Tag.agu*d.bM*(d.bM+4)):=by
  rw[finrank_prod,finrank_prod]
  exact Nat.add_le_add
   (Nat.add_le_add (seY.rank H d.B d.w S) (R.rank hu.le hv.le he hs h))
   (sih R m hi hu.le hv he hh hd f Γ)
 let F:=siE (box d.B d.w S h) f
 obtain⟨Q,hn,ht,ht',hr,hq⟩:= @seW.nun
  ((seY.seZ H d.B d.w S×R.rHy d S h E)×(dRW.hOd Γ (agd R m d f)→ L))
  inferInstance inferInstance P (primary m d R.tags) A R.alt q R.second J a u S h
  ((seY.dSc (R.mobile d) d.B d.w S E + ∑i,nft.siJ d S E (R.tags i)) +
   E*(2*cnt q 4*limit m d+nft.count R.tags Tag.agu*d.bM*(d.bM+4)))
  (fun i=>sfr d (R.tags i)) hJ hi hu hv hh R.exact hb inferInstance
  (((seY.gate H d.B d.w S h).prod (R.siK d S h E)).prod
   (dRW.gate Γ (agd R m d f) h F)) hh' hc
 have hpair:=congrArg Prod.fst hq
 refine⟨Q,Q.property,hn,ht,ht',hr,seY.a7K H (Q:=Q) (congrArg Prod.fst hpair),
  R.siq hu.le hv.le he hs hz (U:=Q) (congrArg Prod.snd hpair), ?_⟩
 intro z hz' hf hne
 have hn':Q.val≠0:=by
  intro heq
  apply hn
  rw[heq]
  exact dvd_zero _
 have htop:a6H.ht Q.val<h:=(aFA Q.property hn').2.2.2
 have hgate:dRW.gate Γ (agd R m d f) h F Q=0:=congrArg Prod.snd hq
 have hstep:=dRW.degree hgate hz'
 have heval:F z Q=sample (f z) (label z) Q.val:=rfl
 rw[heval] at hstep
 exact hstep hne ((dU9 hf (label z) Q.val).trans_lt htop)
end
end rY8
end
section
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{f:a5j}{z:K}{s n o:ℕ}
variable{m:Bool}
namespace rY8
/- QuartzSlopeReach -/
section
theorem zero(R:nft P (frame r B V F w) q)
  (hh:Input r g t B V F a w)(ho:Output B V F g f w t)
  (hg:a6B (frame r B V F w) (raw f) Γ)
  (hΓ:Γ⊆t)(hy:z∈Γ)(hi:Irreducible P)(hu:a7P P=4)
  (hv:degreeOf 1 P=1)(hp:Exact (frame r B V F w) P q)
  (he:sample (raw f z) (label z) P=0)(hq:a7P Q≤d.B)
  (ht:trained₄ (frame r B V F w) q (primary m d R.tags) P Q)
  (ht':trained₄ R.alt R.second (mGM d R.tags) P Q)
  (hr:residue (dQK B V F w) P Q d.B u)
  (hm:seY.a8V P Q (frame r B V F w) (raw f) Γ (R.mobile d))
  (hi':R.sir d Q (raw f) Γ)
  (hl:seX R m (raw f z) (label z))
  (hdeg:sample (raw f z) (label z) Q≠0 →
   (sample (raw f z) (label z) Q).natDegree+agd R m d (raw f) z<h)
  (hx:h+d.k*a6H.ht P≤d.m*target+total R m d+u*a):
  sample (raw f z) (label z) Q=0:=by
 by_contra hn
 have hz:=hΓ hy
 have h₀:=aJ2 hr (a6Q hh ho).toBase (nvF hh ho hz)
  (r7r hh hz _) hu hq he
 rw[nvG hh] at h₀
 have h₁:=dRW.floor hg.injective hn h₀ (nvU (hh.safe z hz))
  _ (adO R hi hu.le hv hp hy he ht ht' hm hi')
 rw[nvV,hh.height z hz] at h₁
 have h₂:=amv (d:=d) R (hg.akt z hy) hl le_rfl le_rfl
 have h₃:=hdeg hn
 unfold agd at h₃
 omega
theorem aL8(R:nft P (frame r B V F w) q)
  (hh:Input r g t B V F a w)(ho:Output B V F g f w t)
  (hΓ:Γ⊆t)(hg:a6B (frame r B V F w) (raw f) Γ)
  (hi:Irreducible P)(hu:a7P P=4)(hv:degreeOf 1 P=1)
  (hp:Exact (frame r B V F w) P q)(hz:a6K (raw f) Γ P)
  (he:degreeOf 3 P+4≤E)(hb:Bounds (primary m d R.tags) P u S h)
  (hs':(d.b₁+2)*E≤S)
  (hl:∀z∈Γ,seX R m (raw f z) (label z))
  (hd:d.bM≤128)
  (hx:h+d.k*ht P≤d.m*target+total R m d+u*a)
  (hc:fit R m d S h a u E):
  let n:=d.B+3*d.w
  let c:=S+d.w*E+n
  10000*Γ.card≤10000*n+10000*c+89000*(n-1)*c:=by
 obtain⟨Q,hQ,hnd,ht,ht',hr,hm,hi',hdeg⟩:=nun R (r7F hh ho) hi hu hv hp hz he hs' hd hb hc
 have hn:Q≠0:=fun hz=>hnd (hz ▸ dvd_zero _)
 obtain⟨h₀,h₁,h₂,h₃⟩:=aFA hQ hn
 have he':=(ntr P h₁).trans
  (Nat.add_le_add h₂.le (Nat.mul_le_mul_left _ (show degreeOf 3 P≤E by omega)))
 have hmin:2≤d.B+3*d.w:=by have:4≤d.B:=hb.regular.1;omega
 refine hg.values (Subset.refl _) (ntq hi hv h₁ hnd) (ntp hv.le _ _)
  (cancel_degree₄ hu.le h₀ h₁) he' hmin hb.size ?_
 intro z hy
 exact nts h₁ (hz z hy)
  (zero R hh ho hg hΓ hy hi hu hv hp (hz z hy) h₀ ht ht' hr hm hi' (hl z hy)
   (hdeg z hy (ho.degree hh (hΓ hy))) hx)
end
/- QuartzSlopePrice -/
section
def aCv(d:a5l)(t:I→Tag)(q:I→ℕ)(μ ν:ℕ):ℕ:=0
/-- A unit of the second height. The physical height is rounded up to thirty units. -/
def siS(d:ℕ):=(d+33)/30
theorem siT(d:ℕ):
  d+4≤30*siS d∧30*siS d≤d+33:=by
 unfold siS
 omega
theorem siA{n k s d E:ℕ}(he:d+4≤E)(hmin:1000000000≤d)
  (hn:n≤448)(hh:(10000+89000*(n-1))*s+300000≤300000*391863)
  (hr:10000*k≤10000*n+10000*(s*siS d+n)+89000*(n-1)*(s*siS d+n)):
  k≤391863*E:=by
 have ht:10000*n+10000*n+89000*(n-1)*n +
   10000*391862*29≤10000*E:=by
  have hu:=Nat.mul_le_mul (show n-1≤448 by omega) hn
  rw[Nat.mul_assoc 89000]
  omega
 have hc:=Nat.mul_le_mul_right (siS d) (show
   (10000+89000*(n-1))*s≤300000*391862 by omega)
 have hx:=(siT d).2
 linarith only[hr,ht,hc,hx,he]
theorem sim(R:nft P (frame r B V F w) q)
  (hh:Input r g t B V F a w)(ho:Output B V F g f w t)
  (hΓ:Γ⊆t)(hg:a6B (frame r B V F w) (raw f) Γ)
  (hi:Irreducible P)(hu:a7P P=4)(hv:degreeOf 1 P=1)
  (hp:Exact (frame r B V F w) P q)(hz:a6K (raw f) Γ P)
  (he:degreeOf 3 P+4≤E)(hmin:1000000000≤degreeOf 3 P)
  (hb:Bounds (primary m d R.tags) P u (s*siS (degreeOf 3 P)) h)
  (hs':(d.b₁+2)*30≤ s)
  (hl:∀z∈Γ,seX R m (raw f z) (label z))
  (hx:h+d.k*ht P+limit m d*μ+d.bM*ν≤d.m*target+total R m d+u*a)
  (hc:fit R m d (s*siS (degreeOf 3 P)) h a u (30*siS (degreeOf 3 P)))
  (hd:d.bM≤128)
  (hp':(10000+89000*(d.B+3*d.w-1))*(s+30*d.w)+300000≤300000*391863):Γ.card≤391863*E:=by
 have hx':h+d.k*ht P≤d.m*target+total R m d+u*a:=by omega
 have hw:(d.b₁+2)*(30*siS (degreeOf 3 P))≤ s*siS (degreeOf 3 P):=by
  rw[←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ hs'
 have hc':=aL8 R hh ho hΓ hg hi hu hv hp hz (siT _).1 hb hw hl hd hx' hc
 apply siA he hmin hb.size hp'
 dsimp only at hc'
 rw[show(s+30*d.w)*siS (degreeOf 3 P) =
   s*siS (degreeOf 3 P)+d.w*(30*siS (degreeOf 3 P)) by ring]
 exact hc'
end
end rY8
end
end aaf
end a6H
/- QuartzSlopeTall -/
section
namespace a6H
namespace aaf
open Module ajz ajz.r7o seV seY
variable{P Q:Panel}{A D:Frame}{n g l E:ℕ}{z:L}
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{h:Input r g t B V F a w}(C₀:ajz.rZc.Fixed h E)
open Congruence
namespace rY8
def Valid(R:nft C₀.P (frame r B V F w) C₀.q)(m:Bool)(d:a5l)(s H u μ ν:ℕ):Prop:=
 let e:=siS (degreeOf 3 C₀.P)
 (m=true→ C₀.rZa R)∧(d.b₁+2)*30≤ s ∧
 Bounds (primary m d R.tags) C₀.P u (s*e) H ∧
 H+d.k*ht C₀.P+limit m d*μ+d.bM*ν≤d.m*target+total R m d+u*a ∧
 fit R m d (s*e) H a u (30*e)∧d.bM≤128 ∧
 (10000+89000*(d.B+3*d.w-1))*(s+30*d.w)+300000≤300000*391863
def rHA(h:Input r g t B V F a w)(E:ℕ):Prop:=
 ∀C:ajz.rZc.Fixed h E,1000000000≤degreeOf 3 C.P →
  ∀R:nft C.P (frame r B V F w) C.q, ∃m d s H u μ ν,Valid C R m d s H u μ ν
theorem aTs(hc:rHA h E):ajz.rZc.fzA h E:=by
 intro C hs
 obtain⟨R⟩:=sfu C
 obtain⟨m,d,s,H,u,μ,ν,hc',hb',hb,hx,hf,hd,hp⟩:=hc C hs R
 obtain⟨Δ,hΔ,hsize,hl⟩:=C.sil R hs hc'
 have ht:=sim R h C.out (hΔ.trans C.sub) (C.aSW.mono hΔ)
  C.irr C.jet C.nua C.aNT (fun z hz=>C.solves z (hΔ hz))
  C.seed hs hb hb' hl hx hf hd hp
 have hh:=C.size
 omega
end rY8
end aaf
end a6H
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{H:Law}{b:ℕ}
theorem Input.rZl(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (hn:Irreducible H)(hx:jetDegree H≤4)(hv:degreeOf 1 H=1)
  (ha:degreeOf 2 H≤450000)(hw:0<degreeOf 3 H)(hb:degreeOf 3 H≤b)
  (hc:a6y g Γ H)
  (hl:a6H.aaf.rY8.rHA h (p*b+(degreeOf 2 H+100))):
  Γ.card≤392000*(p*b+(degreeOf 2 H+100)):=by
 exact h.sf9 hΓ hn hx hv hw ha hb hc (a6H.aaf.rY8.aTs hl)
end
namespace a6H
namespace aaf
open Module ajz ajz.r7o seV seY
variable{P Q:Panel}{A D:I→Frame}{q:I→ℕ}{E S h u μ ν:ℕ}{d:a5l}
open Congruence avX
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{f:a5j}{z:K}{s n o:ℕ}
variable{m:Bool}
namespace rY8
/- QuartzRound -/
section
structure a4v where
 low:ℕ
 arP:ℕ
 mobile:ℕ
 once:ℕ
 twice:ℕ
 m0p:ℕ
def a4v.sie(v:a4v):Tag→ℕ
 | .n₃=>v.arP
 | .five=>v.m0p
 | .mobile | .forced=>v.mobile
 | .once=>v.once
 | .twice=>v.twice
 | _=>v.low
structure Round where
 d:a5l
 av2:Bool
 s:ℕ
 u:ℕ
 μ:ℕ
 ν:ℕ
 drop:ℕ
 full:ℕ
 big:ℕ
 sub:ℕ
 small:ℕ
 siB:ℕ
 dQK:ℕ
 aav:a4v
namespace Round
variable(p:Round)
def main(t:Tag):=asW p.av2 p.d t
def sid(t:Tag):=area p.d.B p.d.w (p.main t)+area p.d.B p.d.w (sfr p.d t)
def shadow(t:Tag):=
 area (p.d.B-4) (p.d.w-1) (p.main t-t.main) +
 area (p.d.B-4) (p.d.w-1) (sfr p.d t-t.second)
def siv(t:Tag):=
 let v:=p.d.aNd t
 v*(p.s+30*p.d.B)+30*(v*(v-1)+v*p.d.w)*(v+3)
def plus(t:Tag):=if t= .once then Slope.size p.d.b₁ else 0
def minus(t:Tag):=if t= .once then Slope.size (p.d.b₁-3) else 0
def extra(t:Tag):=p.siv t+p.plus t*(p.s+30*p.d.w)-p.minus t*(p.s+30*p.d.w-60)
def amg(t:Tag):=
 p.s*p.sid t+p.extra t≤p.aav.sie t+(p.s-30)*p.shadow t ∧
 p.sid t+p.shadow t+p.d.aNd t+p.plus t≤10000000 ∧
 p.minus t*(p.s+30*p.d.w-60)≤p.plus t*(p.s+30*p.d.w)
def cfr:=
 4≤p.d.B∧p.d.B≤170∧1≤p.d.w∧p.d.w≤45∧p.d.B+3*p.d.w≤448 ∧
 4≤p.u∧p.u≤250∧p.d.bM≤128∧(p.d.b₁+2)*30≤p.s ∧
 p.d.b₄=aaK p.av2 p.d .mobile ∧
 (10000+89000*(p.d.B+3*p.d.w-1))*(p.s+30*p.d.w)+300000*(p.drop+1)≤300000*391863
def Match:=
 kcB p.d.B p.d.w=p.full∧weights p.d.B p.d.w=p.big ∧
 kcB (p.d.B-4) (p.d.w-1)=p.sub∧weights (p.d.B-4) (p.d.w-1)=p.small ∧
 p.s*p.full=p.siB+(p.s-30)*p.sub ∧
 p.s*(p.d.w+1)*tri p.u=p.dQK+(p.s-30)*p.d.w*tri (p.u-4) ∧
 tri p.u≤32000∧p.sub≤10000
def aEg:=
 p.amg .n₀∧p.amg .n₁∧p.amg .n₂∧p.amg .n₃∧p.amg .mobile ∧
 p.amg .once∧p.amg .twice∧p.amg .forced∧p.amg .five
structure Sound:Prop where
 safe:p.cfr
 sit:p.Match
 checked:p.aEg
theorem good(h:p.aEg)(t:Tag):p.amg t:=by
 obtain⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩:=h
 cases t<;>assumption
end Round
end
/- QuartzRoundEval -/
section
namespace Round
variable(p:Round)
def aNd(d:a5l):Tag→ℕ
 | .mobile=>d.bM
 | _=>0
theorem siC(d:a5l)(t:Tag):d.aNd t=aNd d t:=by
 cases t<;>simp[aNd,a5l.aNd,Tag.agu]
def adO(m:Bool):Tag→ℕ
 | .mobile=>if m then 4 else 0
 | .once=>if m then 4 else 1
 | .twice=>if m then 4 else 2
 | _=>0
theorem aqa(m:Bool)(t:Tag):charge m t=adO m t:=by
 cases m<;>cases t<;>simp[adO,charge,Tag.simple,Tag.agu,Tag.amv]
end Round
end
/- QuartzRoundProfile -/
section
structure Profile where
 a:ℕ
 b:ℕ
 m:ℕ
 n:ℕ
 j:ℕ
 x:ℕ
 M:ℕ
 R:ℕ
 low:ℕ
 arP:ℕ
 once:ℕ
namespace Profile
variable(v:Profile)
def Condition:=(v.a+891≤v.b∧1097≤v.b+v.a)∧v.b≤v.a+5588∧v.b≤21100 ∧
 v.m+v.low=agI∧v.n+v.arP=v.m∧v.j+v.M+v.R+v.once=v.n ∧
 d₀+3*v.x≤v.m+2*v.n+v.j∧v.n+3*v.b≤v.x ∧
 2*v.m+v.n+3*v.j+6*v.b≤3*d₀+3*v.x∧3*v.m+v.n+4*v.j+8*v.b≤4*d₀+5*v.x ∧
 3*d₀+2*v.x+3*v.a+v.b≤2*v.m+v.n+2*v.j ∧
 8*d₀+5*v.x+6*v.a+2*v.b≤2*agI+3*v.m+3*v.n+4*v.j ∧
 204717*1476+2052*v.x≤1476*v.m+1452*v.n+1428*v.j ∧
 5903≤v.n∧32000≤v.x
def agv:=3*v.m+2*v.n+4*v.j+6*v.b≤4*d₀+5*v.x+v.M
def balanced:=2*v.m+2*v.n+2*v.j+2*v.b≤3*d₀+3*v.x
def cubic:=2*v.m+v.n+3*v.j+v.R+4*v.b≤3*d₀+3*v.x
def second:=5*v.m+3*v.n+4*v.j+4*v.b≤8*d₀+5*v.x
def rZm:=3*v.m+2*v.n+2*v.j+2*v.b≤5*d₀+3*v.x
def charge(p:Round):=v.low*p.aav.low+v.arP*p.aav.arP+v.M*p.aav.mobile +
  v.once*p.aav.once+v.R*p.aav.twice+v.j*p.aav.m0p
def penalty(p:Round):=
 2*v.n*limit p.av2 p.d+v.M*p.d.bM*(p.d.bM+4)
def amv(p:Round):=
  v.M*aaK p.av2 p.d .mobile+v.once*aaK p.av2 p.d .once +
  v.R*aaK p.av2 p.d .twice+v.j*p.d.b₅
end Profile
namespace Round
variable(p:Round)(v:Profile)
def aaP:=p.d.m*target+v.amv p+p.u*v.a
def aDd:=p.d.k*(4*d₀+v.x)+limit p.av2 p.d*p.μ+p.d.bM*p.ν
def balance:=
  (v.charge p+30*v.penalty p)+p.dQK*v.a+24000000+p.s*d₀*p.big+p.siB*p.aDd v ≤
  p.siB*p.aaP v+(p.s-30)*(d₀*p.small+p.sub*(4*d₀+v.x))
def floor:=d₀*p.d.B+v.x+p.aDd v≤p.aaP v
def af6:=p.aaP v≤80000000+p.aDd v
def dcu:=p.balance v∧p.floor v∧p.af6 v
def Failure:= ¬p.balance v∨ ¬p.floor v∨ ¬p.af6 v
theorem failure(h:¬p.dcu v):p.Failure v:=by
 unfold Failure
 unfold dcu at h
 tauto
end Round
end
section
variable(R:nft P A q)
/- QuartzRoundTally -/
section
def mobile(t:Tag):=t=Tag.mobile∨t= .forced
def gbX(R:nft P A q)(a b:ℕ):Profile:=
 ⟨a,b,cnt q 3,cnt q 4,cnt q 5,ht P-4*d₀,
  nft.count R.tags mobile,nft.count R.tags (· = .twice),
  nft.count R.tags (fun t=>t.main≤2),nft.count R.tags (· = .n₃),
  nft.count R.tags (· = .once)⟩
def Profile.weight(v:Profile)(b:a4v):=
 v.low*b.low+v.arP*b.arP+v.M*b.mobile+v.once*b.once+v.R*b.twice+v.j*b.m0p
theorem aem(t:Tag)(b:a4v):b.sie t =
  (if t.main≤2 then b.low else 0) +
  (if t= .n₃ then b.arP else 0) +
  (if mobile t then b.mobile else 0) +
  (if t= .once then b.once else 0) +
  (if t= .twice then b.twice else 0) +
  (if 5≤t.main then b.m0p else 0):=by
 cases t<;>simp[Tag.main,a4v.sie,mobile]
theorem weight(R:nft P A q)(a b:ℕ)(B:a4v):
  ∑i,B.sie (R.tags i)=(gbX R a b).weight B:=by
 simp only[aem,sum_add_distrib,←sum_filter,sum_const,smul_eq_mul,Profile.weight,gbX,
  nft.count,nft.tags,Entry.main,cnt]
theorem siP(R:nft P A q)(a b:ℕ)(B:a4v)(c:Tag→ℕ)
  (h:∀t,c t=B.sie t):
  ∑i,c (R.tags i)=(gbX R a b).weight B:=by
 rw[←weight]
 exact sum_congr rfl fun i _=>h _
theorem siM(R:nft P A q)(a b k:ℕ)(B:a4v)
  (h:∀t,(if k≤t.main then 1 else 0)=B.sie t):
  cnt q k=(gbX R a b).weight B:=by
 have hh:=siP R a b B _ h
 simp only[nft.tags,Entry.main,←sum_filter,sum_const,smul_eq_mul,mul_one] at hh
 exact hh
theorem sio{ι:Type} [Fintype ι]{v:ℕ}(hc:Fintype.card ι=agI)
  (hs:(∑_:ι,1)=v):agI=v:=by
 rwa[sum_const,smul_eq_mul,mul_one,card_univ,hc] at hs
theorem siL(R:nft P A q)(a b:ℕ):
  agI=(gbX R a b).weight ⟨1,1,1,1,1,1⟩:=by
 have hh:=siP R a b ⟨1,1,1,1,1,1⟩ (fun _=>1) (fun t=>by cases t<;>rfl)
 exact sio (ι:=I) (by rw[IRSProfile.card_index]) hh
end
/- QuartzRoundFacts -/
section
variable(b:ℕ)
theorem tally₃:(gbX R a b).m=(gbX R a b).weight ⟨0,1,1,1,1,1⟩:=by
 dsimp only[gbX]
 exact siM R a b 3 ⟨0,1,1,1,1,1⟩ (by intro t;cases t<;>decide)
theorem tally₄:(gbX R a b).n=(gbX R a b).weight ⟨0,0,1,1,1,1⟩:=by
 simp only[gbX]
 exact siM R a b 4 ⟨0,0,1,1,1,1⟩ (by intro t;cases t<;>decide)
theorem aA6:
  (gbX R a b).m+(gbX R a b).low=agI ∧
  (gbX R a b).n+(gbX R a b).arP=(gbX R a b).m ∧
  (gbX R a b).j+(gbX R a b).M+(gbX R a b).R+(gbX R a b).once =
   (gbX R a b).n:=by
 have ht:=siL R a b
 have h₁:=tally₃ (a:=a) R b
 have h₂:=tally₄ (a:=a) R b
 simp only[Profile.weight,mul_one,mul_zero] at ht h₁ h₂
 omega
theorem siw:nft.count R.tags Tag.agu≤(gbX R a b).M:=by
 simp only[gbX,nft.count]
 apply card_le_card
 intro i hi
 exact mem_filter.mpr ⟨mem_univ _,Or.inl (mem_filter.mp hi).2⟩
theorem siN(p:Round):
  (∑i,p.aav.sie (R.tags i))=(gbX R a b).charge p:=
 weight R a b p.aav
theorem siO{p:Round}(hs:p.cfr):
  total R p.av2 p.d=(gbX R a b).amv p:=by
 have he:=hs.2.2.2.2.2.2.2.2.2.1
 let B₀:a4v:=⟨0,0,aaK p.av2 p.d .mobile,aaK p.av2 p.d .once,
  aaK p.av2 p.d .twice,p.d.b₅⟩
 have equal (t:Tag):aaK p.av2 p.d t=B₀.sie t:=by
  cases t<;>simp[B₀,aaK,a5l.ap9,charge,Tag.amv,Tag.simple,Tag.agu,a4v.sie]
  simpa[aaK,a5l.ap9,charge,Tag.amv,Tag.simple,Tag.agu] using he
 have ht:=siP R a b B₀ _ equal
 unfold total Profile.amv
 simpa only[B₀,Profile.weight,mul_zero,zero_add] using ht
end
end
end rY8
end aaf
/- QuartzRoundInputs -/
section
namespace ajz
open avX
namespace rZc
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{P:Panel}{q:I→ℕ}{z y:K}{E:ℕ}
namespace Fixed
variable{h:Input r g t B V F a w}(C₀:Fixed h E)
open Projection aaf aaf.rY8
variable(R:nft C₀.P (frame r B V F w) C₀.q)
abbrev facts:=gbX R a B.natDegree
theorem af6:ht C₀.P-4*d₀≤243346:=by
 have:=C₀.ordered
 have:=C₀.seQ
 have:=C₀.seF
 have:=nr5 C₀.q 3
 have:=h.lower
 unfold d₀ agI at *
 omega
theorem condition:(C₀.facts R).Condition:=by
 obtain⟨h₁,h₂,h₃⟩:=aA6 (a:=a) R B.natDegree
 simp only[Profile.Condition,facts,gbX] at h₁ h₂ h₃ ⊢
 refine⟨by have:=h.lower;omega,by have:=h.upper;omega,h.cap,h₁,h₂,h₃,?_,C₀.seQ,C₀.seF,C₀.sev,
  C₀.cost.le,?_,?_,C₀.high.le,C₀.height.le⟩
 · have:=C₀.ordered
   omega
 · have:=C₀.joint
   have:=nr5 C₀.q 2
   omega
 · have hh:=C₀.range
   rw[min_eq_left (C₀.af6.trans (by decide))] at hh
   omega
theorem rZk(hc:Ordinary C₀ R):(C₀.facts R).agv:=by
 have ht:=siP R a B.natDegree ⟨0,3,4,5,5,9⟩ sgU (by intro t;cases t<;>rfl)
 unfold Ordinary at hc
 rw[ht] at hc
 have hh:=C₀.condition R
 unfold Profile.Condition at hh
 change (C₀.facts R).weight _+6*(C₀.facts R).b≤4*d₀+5*(C₀.facts R).x at hc
 simp only[Profile.weight] at hc
 unfold Profile.agv
 omega
theorem rZj(hc:rY9 C₀ R):(C₀.facts R).cubic:=by
 have ht:=siP R a B.natDegree ⟨0,2,3,3,4,6⟩ Cubic.row (by intro t;cases t<;>rfl)
 unfold rY9 at hc
 rw[ht] at hc
 have hh:=C₀.condition R
 unfold Profile.Condition at hh
 change (C₀.facts R).weight _+4*(C₀.facts R).b≤3*d₀+3*(C₀.facts R).x at hc
 simp only[Profile.weight] at hc
 unfold Profile.cubic
 omega
end Fixed
end rZc
end ajz
end
/- QuartzRoundFee -/
section
namespace aaf
open Module ajz ajz.r7o seV seY
variable{P Q:Panel}{A D:I→Frame}{q:I→ℕ}{E S h u μ ν:ℕ}{d:a5l}
open Congruence avX
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{f:a5j}{z:K}{s n o:ℕ}
variable{m:Bool}
namespace rY8
namespace Round
variable(p:Round)
variable{e:ℕ}(t:Tag)
theorem width(hs:p.cfr):60≤p.s:=by
 have h:=hs.2.2.2.2.2.2.2.2.1
 omega
theorem delta(hs:p.cfr):
  (p.s-30)*E+30*E=p.s*E:=by
 rw[←Nat.add_mul,Nat.sub_add_cancel ((by decide:30≤60).trans (p.width hs))]
theorem slope(hs:p.cfr):
  nft.siJ p.d (p.s*E) (30*E) t =
  p.plus t*((p.s+30*p.d.w)*E+p.d.B+1) -
  p.minus t*((p.s+30*p.d.w-60)*E+p.d.B+1):=by
 have hh:Slope.aK5 p.d.B p.d.w (p.s*E) (30*E)=(p.s+30*p.d.w)*E+p.d.B:=by
  unfold Slope.aK5
  ring
 have h₂:(p.s+30*p.d.w)*E+p.d.B-2*(30*E)=(p.s+30*p.d.w-60)*E+p.d.B:=by
  have h:=Nat.mul_le_mul_right E (show 60≤p.s+30*p.d.w from
   (p.width hs).trans (Nat.le_add_right _ _))
  rw[Nat.sub_mul]
  omega
 by_cases ht:t= .once
 · simp only[nft.siJ,ht,ite_true,Slope.cost,plus,minus,hh,h₂]
 · simp[nft.siJ,ht,plus,minus]
theorem sii(hs:p.Sound):
  seY.boa.cost p.d.B p.d.w (p.s*E) (30*E) (p.d.aNd t) +
   nft.siJ p.d (p.s*E) (30*E) t ≤
  E*p.extra t+(p.d.B+1)*(p.d.aNd t+p.plus t):=by
 have he:=(p.good hs.checked t).2.2
 have hl:=Nat.sub_add_cancel (he.trans (Nat.le_add_left _ (p.siv t)))
 have hm:seY.boa.cost p.d.B p.d.w (p.s*E) (30*E) (p.d.aNd t) =
   E*p.siv t+(p.d.B+1)*p.d.aNd t:=by
  unfold seY.boa.cost siv
  ring
 rw[hm,p.slope t hs.safe]
 have hd:p.siv t+p.plus t*(p.s+30*p.d.w)=p.extra t+p.minus t*(p.s+30*p.d.w-60):=hl.symm
 have hz:p.plus t*((p.s+30*p.d.w)*E+p.d.B+1) -
   p.minus t*((p.s+30*p.d.w-60)*E+p.d.B+1) ≤
   E*(p.plus t*(p.s+30*p.d.w)-p.minus t*(p.s+30*p.d.w-60))+(p.d.B+1)*p.plus t:=by
  rw[Nat.sub_le_iff_le_add]
  have hx:=Nat.sub_add_cancel he
  linarith only[congrArg (E*·) hx,Nat.zero_le ((p.d.B+1)*p.minus t)]
 linarith only[hz,congrArg (E*·) hd,congrArg (E*·) (Nat.sub_add_cancel he)]
theorem siz(hs:p.Sound)(he:e≤30*E):
  (p.s*E+p.d.B)*p.sid t +
    (seY.boa.cost p.d.B p.d.w (p.s*E) (30*E) (p.d.aNd t) +
     nft.siJ p.d (p.s*E) (30*E) t) ≤
   E*p.aav.sie t+(p.s*E-e-p.d.B)*p.shadow t+(p.d.B+1)*10000000:=by
 obtain⟨h₁,h₂,_⟩:=p.good hs.checked t
 have hh:(p.s-30)*E≤p.s*E-e-p.d.B+p.d.B:=by
  have:=p.delta (E:=E) hs.safe
  omega
 linarith only[p.sii (E:=E) t hs,Nat.mul_le_mul_left E h₁,
  Nat.mul_le_mul_left (p.d.B+1) h₂,Nat.mul_le_mul_right (p.shadow t) hh,
  Nat.zero_le (p.sid t),Nat.zero_le (p.shadow t)]
end Round
end rY8
end aaf
end
end a6H
end a6I
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
/- QuartzRoundBundle -/
noncomputable section
namespace a6I
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open Finset MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical
namespace a6H
namespace aaf
open Module ajz ajz.r7o seV seY
variable{P Q:Panel}{A D:I→Frame}{q:I→ℕ}{E S h u μ ν:ℕ}{d:a5l}
open Congruence avX
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{f:a5j}{z:K}{s n o:ℕ}
variable{m:Bool}
namespace rY8
namespace Round
variable(p:Round)
section
variable{b e:ℕ}(R:nft P A q)
theorem si1{ι:Type} [Fintype ι](hc:Fintype.card ι=agI)(k:ℕ):
  (∑_:ι,k)=agI*k:=by
 rw[sum_const,smul_eq_mul,card_univ,hc]
theorem aLv(hs:p.Sound)(he:e≤30*E):
  (p.s*E+p.d.B)*
   ((primary p.av2 p.d R.tags).a7H+(mGM p.d R.tags).a7H) +
   (seY.dSc (R.mobile p.d) p.d.B p.d.w (p.s*E) (30*E) +
    ∑i,nft.siJ p.d (p.s*E) (30*E) (R.tags i)) ≤
  E*(gbX R a b).charge p+(p.s*E-e-p.d.B)*
   ((primary p.av2 p.d R.tags).a8R q+(mGM p.d R.tags).a8R R.second) +
    agI*((p.d.B+1)*10000000):=by
 have h:=sum_le_sum (s:=(univ:Finset I)) fun i _=>p.siz (R.tags i) hs he
 simp only[sum_add_distrib,←mul_sum] at h
 rw[si1 (ι:=I) (by rw[IRSProfile.card_index]),siN (a:=a) R b p] at h
 simp only[primary,mGM,Scheme.a7H,Scheme.a8R,seY.dSc,nft.mobile,
  nft.second,nft.tags,sid,main,shadow,Entry.main,sum_add_distrib] at h ⊢
 rw[Nat.mul_left_comm agI (p.d.B+1) 10000000]
 exact h
theorem siY(hs:p.Sound)(he:e≤30*E):
  Congruence.fee p.u p.d.w (p.s*E+p.d.B) a≤E*(p.dQK*a) +
   Congruence.fui p.u p.d.w (p.s*E-e) a +
   p.d.B*(p.d.w+1)*a*tri p.u+(p.d.w+1)*p.u*(p.u*100000000):=by
 have h₁:=hs.sit.2.2.2.2.2.1
 have h₂:(p.s-30)*E≤p.s*E-e:=by
  have:=p.delta (E:=E) hs.safe
  omega
 unfold Congruence.fee Congruence.fui
 linarith only[congrArg ((E*a)*·) h₁,Nat.mul_le_mul_right (p.d.w*a*tri (p.u-4)) h₂]
theorem ati{M:ℕ}(hs:p.Sound)(ha:a≤21100)
  (he:1000000000≤30*E)(hM:M≤10000*80000000):
  33*M+agI*((p.d.B+1)*10000000)+p.d.B*(p.d.w+1)*a*tri p.u +
   (p.d.w+1)*p.u*(p.u*100000000)<24000000*E:=by
 obtain⟨_,hB,_,hw,_,_,hu,_⟩:=hs.safe
 have ht:=hs.sit.2.2.2.2.2.2.1
 have hw':p.d.w+1≤46:=by omega
 have h₁:=Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB hw') ha) ht
 have h₂:=Nat.mul_le_mul (Nat.mul_le_mul hw' hu) (Nat.mul_le_mul_right 100000000 hu)
 unfold agI
 omega
end
/- QuartzRoundYield -/
section
variable(v:Profile)
def height:=p.aaP v-p.aDd v
theorem agE(hr:p.dcu v):
  d₀*p.d.B+v.x≤p.height v∧p.height v≤80000000 ∧
  p.height v+p.aDd v=p.aaP v:=by
 obtain⟨_,hf,hc⟩:=hr
 unfold floor at hf
 unfold af6 at hc
 unfold height
 omega
theorem dQ6(hs:p.Sound)(hr:p.dcu v):
  let H:=p.height v
  let M:=aAM (p.d.B-4) (p.d.w-1) (H-(4*d₀+v.x))
  M≤10000*80000000 ∧
  (p.s-30)*M+(v.charge p+30*v.penalty p)+p.dQK*v.a+24000000 ≤
   p.s*aAM p.d.B p.d.w H:=by
 dsimp only
 obtain⟨h₁,h₂,h₃⟩:=p.agE v hr
 obtain⟨hB,_,hw,_⟩:=hs.safe
 obtain⟨hF,hG,hS,hT,hP,_,_,hZ⟩:=hs.sit
 have hl:=ajz.linear (w:=p.d.w) ((Nat.le_add_right _ v.x).trans h₁)
 have hm:=ajz.cut hB hw h₁ (Nat.zero_le _) (H:=4*d₀+v.x) (by omega)
 rw[hF,hG] at hl
 rw[hS,hT,Nat.add_zero,Nat.mul_zero,Nat.add_zero] at hm
 constructor
 · exact le_trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hm))
    (Nat.mul_le_mul hZ h₂)
 · have h₀:=hr.1
   unfold balance at h₀
   linarith only[h₀,congrArg (p.s*·) hl,Nat.mul_le_mul_left (p.s-30) hm,
    congrArg (· * p.height v) hP,congrArg (p.siB*·) h₃]
end
/- QuartzRoundStack -/
section
variable(v:Profile){b e:ℕ}
theorem stack{f x g:ℕ}(hs:p.Sound)(hr:p.dcu v)
  (ha:v.a≤21100)(he:1000000000≤e)(he':e+4≤30*E∧30*E≤e+33)
  (hb:(p.s*E+p.d.B)*f+x≤E*(v.charge p+30*v.penalty p)+(p.s*E-e-p.d.B)*g +
   agI*((p.d.B+1)*10000000)):
  (p.s*E-e)*aAM (p.d.B-4) (p.d.w-1) (p.height v-(4*d₀+v.x)) +
   (p.s*E+p.d.B)*f+Congruence.fee p.u p.d.w (p.s*E+p.d.B) v.a+x <
  p.s*E*aAM p.d.B p.d.w (p.height v)+(p.s*E-e-p.d.B)*g +
   Congruence.fui p.u p.d.w (p.s*E-e) v.a:=by
 obtain⟨ht,hm⟩:=p.dQ6 v hs hr
 have hx:=p.ati (E:=E) hs ha (by omega) ht
 have hp:=p.siY (E:=E) (a:=v.a) (e:=e) hs (by omega)
 have hw:p.s*E-e≤(p.s-30)*E+33:=by
  have:=p.delta (E:=E) hs.safe
  omega
 have hw':=Nat.mul_le_mul_right (aAM (p.d.B-4) (p.d.w-1) (p.height v-(4*d₀+v.x))) hw
 linarith only[hp,hx,hb,hw',Nat.mul_le_mul_left E hm]
private theorem siW{l x c r w E a b:ℕ}
  (h:l+x≤E*c+r+w)(hk:a≤b):
  l+(x+30*E*a)≤E*(c+30*b)+r+w:=by
 linarith only[h,Nat.mul_le_mul_left (30*E) hk]
theorem si3(R:nft P A q)(hs:p.Sound)(hr:p.dcu (gbX R a b))
  (ha:a≤21100)(he:1000000000≤degreeOf 3 P)(hP:4*d₀≤ht P):
  let E:=siS (degreeOf 3 P)
  fit R p.av2 p.d (p.s*E) (p.height (gbX R a b)) a p.u (30*E):=by
 have hy:2*cnt q 4*limit p.av2 p.d +
   nft.count R.tags Tag.agu*p.d.bM*(p.d.bM+4)≤(gbX R a b).penalty p:=by
  have hx:=siw (a:=a) R b
  simp only[Profile.penalty,gbX] at hx ⊢
  exact Nat.add_le_add_left (Nat.mul_le_mul_right (p.d.bM+4)
   (Nat.mul_le_mul_right p.d.bM hx)) (2*cnt q 4*limit p.av2 p.d)
 have h:=p.stack (gbX R a b) hs hr ha he (siT _)
  (siW (p.aLv (E:=siS (degreeOf 3 P)) (a:=a) (b:=b) R hs
   (show degreeOf 3 P≤30*siS (degreeOf 3 P) from
    (Nat.le_add_right _ _).trans (siT _).1)) hy)
 have hh:4*d₀+(gbX R a b).x=ht P:=Nat.add_sub_of_le hP
 rw[hh] at h
 simp only[fit,seW.ae1,primary,mGM,gbX] at h ⊢
 exact h
end
end Round
end rY8
end aaf
/- QuartzRoundUse -/
section
namespace ajz
open avX
namespace rZc
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{P:Panel}{q:I→ℕ}{z y:K}{E:ℕ}
namespace Fixed
variable{h:Input r g t B V F a w}(C₀:Fixed h E)
open Projection aaf aaf.rY8
variable(R:nft C₀.P (frame r B V F w) C₀.q)
theorem valid{p:Round}(hs:1000000000≤degreeOf 3 C₀.P)
  (he:p.av2=true→ C₀.rZa R)(h₁:p.Sound)(h₂:p.dcu (C₀.facts R)):
  Valid C₀ R p.av2 p.d p.s (p.height (C₀.facts R)) p.u p.μ p.ν:=by
 obtain⟨hB,_,hw,_,hsize,hmin,hmax,hM,hb,_,hpaid⟩:=h₁.safe
 obtain⟨_,hgt,hi⟩:=p.agE (C₀.facts R) h₂
 have hP:4*d₀≤ht C₀.P:=by
  have hh:=C₀.height
  clear * - hh
  omega
 have hx:ht C₀.P≤900000:=by
  have:=C₀.af6
  clear * - this
  unfold d₀ at *
  omega
 have ha:a≤21100:=by
  have h₃:=h.cap
  have h₄:=h.lower
  clear * - h₃ h₄
  omega
 refine⟨he,hb,⟨⟨hB,hw⟩,hsize,hmin,hmax.trans (by decide),?_,hx,hgt⟩,?_,
  p.si3 R h₁ h₂ ha hs hP,hM,?_⟩
 · have hm:=Nat.le_mul_of_pos_left (siS (degreeOf 3 C₀.P))
    (show 0<p.s from lt_of_lt_of_le (by decide) (p.width h₁.safe))
   have hg:=(siT (degreeOf 3 C₀.P)).1
   clear * - hs hm hmax hg
   simp only[primary]
   omega
 · have hc:=siO (a:=a) R B.natDegree h₁.safe
   have hh:4*d₀+(C₀.facts R).x=ht C₀.P:=Nat.add_sub_of_le hP
   rw[Round.aaP,Round.aDd,hh] at hi
   rw[hc]
   clear * - hi
   simp only[facts,gbX] at hi ⊢
   omega
 · exact le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_right 300000 (Nat.succ_pos p.drop)) _) hpaid
end Fixed
end rZc
end ajz
end
end a6H
end a6I
end
/- QuartzRoundRow -/
noncomputable section
namespace a6I
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open Finset MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical
section
namespace a6H
namespace aaf
open Module ajz ajz.r7o seV seY
variable{P Q:Panel}{A D:I→Frame}{q:I→ℕ}{E S h u μ ν:ℕ}{d:a5l}
open Congruence avX
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{f:a5j}{z:K}{s n o:ℕ}
variable{m:Bool}
namespace rY8
namespace Round
structure Row where
 a:ℤ
 b:ℤ
 m:ℤ
 n:ℤ
 j:ℤ
 x:ℤ
 M:ℤ
 R:ℤ
 c:ℤ
 deriving DecidableEq
namespace Row
variable(r s:Row)(v:Profile)
def dot:=
 r.a*v.a+r.b*v.b+r.m*v.m+r.n*v.n+r.j*v.j+r.x*v.x+r.M*v.M+r.R*v.R+r.c
def aMy:=r.dot v≤0
def add:=
 mk (r.a+s.a) (r.b+s.b) (r.m+s.m) (r.n+s.n) (r.j+s.j) (r.x+s.x)
  (r.M+s.M) (r.R+s.R) (r.c+s.c)
def times(k:ℕ):=
 mk (k*r.a) (k*r.b) (k*r.m) (k*r.n) (k*r.j) (k*r.x) (k*r.M) (k*r.R) (k*r.c)
def check:=decide (262144*((-r.a).toNat+(-r.b).toNat+(-r.m).toNat +
 (-r.n).toNat+(-r.j).toNat+(-r.x).toNat+(-r.M).toNat+(-r.R).toNat)<r.c)
variable{r s v}
theorem sum(h₁:r.aMy v)(h₂:s.aMy v):(r.add s).aMy v:=by
 unfold aMy dot at *
 simp only[add]
 linarith only[h₁,h₂]
theorem mul(h₁:r.aMy v)(k:ℕ):(r.times k).aMy v:=by
 unfold aMy dot at *
 simp only[times]
 linarith only[mul_le_mul_of_nonneg_left h₁ (Int.natCast_nonneg k)]
theorem term(a:ℤ){n:ℕ}(hn:n≤262144):
  0≤a*(n:ℤ)+262144*((-a).toNat:ℤ):=by
 by_cases ha:0≤a
 · positivity
 · have hp:((-a).toNat:ℤ)= -a:=by omega
   rw[hp]
   have h:(n:ℤ)≤262144:=by omega
   linarith only[mul_le_mul_of_nonneg_left h (show 0≤ -a by omega)]
def Bounded(v:Profile):=v.a≤262144∧v.b≤262144∧v.m≤262144 ∧
  v.n≤262144∧v.j≤262144∧v.x≤262144∧v.M≤262144∧v.R≤262144
theorem bounded(h:v.Condition):Bounded v:=by
 unfold Profile.Condition agI d₀ at h
 unfold Bounded
 omega
theorem aPM(hc:Bounded v)(h:r.aMy v)(ht:r.check=true):False:=by
 obtain⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩:=hc
 unfold aMy dot at h
 unfold check at ht
 have hm:=of_decide_eq_true ht
 push_cast at hm
 linarith only[hm,h,term r.a h₀,term r.b h₁,term r.m h₂,term r.n h₃,
  term r.j h₄,term r.x h₅,term r.M h₆,term r.R h₇]
end Row
end Round
end rY8
end aaf
end a6H
end
section
namespace a6H
namespace aaf
open Module ajz ajz.r7o seV seY
variable{P Q:Panel}{A D:I→Frame}{q:I→ℕ}{E S h u μ ν:ℕ}{d:a5l}
open Congruence avX
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{f:a5j}{z:K}{s n o:ℕ}
variable{m:Bool}
namespace rY8
namespace Round
variable(p:Round)
variable(v:Profile)
/- QuartzRoundLine -/
section
def r5h:Row:=
 let c:ℤ:=aaK p.av2 p.d .once
 ⟨p.u,0,0,c,(p.d.b₅:ℤ)-c,-(p.d.k:ℤ),
  (aaK p.av2 p.d .mobile:ℤ)-c,(aaK p.av2 p.d .twice:ℤ)-c,
  (p.d.m:ℤ)*target-p.d.k*(4*(d₀:ℤ))-limit p.av2 p.d*p.μ-p.d.bM*p.ν⟩
def lKq:Row:=
 let b:=p.aav
 ⟨0,0,(b.arP:ℤ)-b.low,(b.once:ℤ)-b.arP+60*limit p.av2 p.d,(b.m0p:ℤ)-b.once,0,
  (b.mobile:ℤ)-b.once+30*(p.d.bM:ℤ)*(p.d.bM+4),(b.twice:ℤ)-b.once,b.low*agI⟩
theorem sjc(h:v.Condition):
  p.r5h.dot v=(p.aaP v:ℤ)-p.aDd v:=by
 obtain⟨_,_,_,_,_,ht,_⟩:=h
 unfold r5h Row.dot aaP aDd Profile.amv
 simp only
 zify at ht
 push_cast
 rw[←ht]
 ring
theorem si6(h:v.Condition):p.lKq.dot v=(v.charge p:ℤ)+30*v.penalty p:=by
 obtain⟨_,_,_,h₁,h₂,h₃,_⟩:=h
 unfold Row.dot lKq Profile.charge Profile.penalty
 simp only
 zify at h₁ h₂ h₃
 push_cast
 rw[←h₁,←h₂,←h₃]
 ring
def aEZ:Row:=
 let c:ℤ:=(p.s-30:ℕ)
 ((p.r5h.times p.siB).add (Row.mk (-(p.dQK:ℤ)) 0 0 0 0
  (c*p.sub) 0 0
  (c*(d₀*p.small+p.sub*(4*(d₀:ℤ)))-p.s*(d₀:ℤ)*p.big-24000000))).add
  ⟨-p.lKq.a,-p.lKq.b,-p.lKq.m,-p.lKq.n,-p.lKq.j,-p.lKq.x,
   -p.lKq.M,-p.lKq.R,-p.lKq.c⟩
def rZp:Row:=p.r5h.add ⟨0,0,0,0,0,-1,0,0,-((d₀:ℤ)*p.d.B)⟩
def rZn:Row:=
 let y:=p.r5h
 ⟨-y.a,-y.b,-y.m,-y.n,-y.j,-y.x,-y.M,-y.R,80000000-y.c⟩
theorem si7:
  p.aEZ.dot v=p.siB*p.r5h.dot v-p.lKq.dot v -
   p.dQK*(v.a:ℤ)+(p.s-30:ℕ)*((d₀:ℤ)*p.small+p.sub*(4*(d₀:ℤ)+v.x)) -
   p.s*(d₀:ℤ)*p.big-24000000:=by
 simp only[Row.dot,aEZ,Row.add,Row.times]
 push_cast
 ring
theorem si4:
  p.rZp.dot v=p.r5h.dot v-(d₀:ℤ)*p.d.B-v.x:=by
 simp only[Row.dot,rZp,Row.add]
 ring
theorem si0:
  p.rZn.dot v=80000000-p.r5h.dot v:=by
 simp only[Row.dot,rZn]
 ring
end
/- QuartzRoundConflict -/
section
def siV:=p.aEZ.aMy v∨p.rZp.aMy v∨p.rZn.aMy v
theorem conflict(hc:v.Condition)(h:¬p.dcu v):p.siV v:=by
 rcases p.failure v h with h₀ | h₁ | h₃
 · left
   rw[Row.aMy,p.si7,p.sjc v hc,p.si6 v hc]
   unfold balance at h₀
   zify at h₀
   push_cast
   linarith only[h₀]
 · right;left
   rw[Row.aMy,p.si4,p.sjc v hc]
   unfold floor at h₁
   zify at h₁
   push_cast
   linarith only[h₁]
 · right;right
   rw[Row.aMy,p.si0,p.sjc v hc]
   unfold af6 at h₃
   zify at h₃
   linarith only[h₃]
def anK(v:Profile)(b:Bool):=
 ∃p:Round,p.Sound∧p.av2=b∧p.dcu v
theorem omitted{b:Bool}(hc:v.Condition)(h:¬anK v b)
  (hs:p.Sound)(hb:p.av2=b):p.siV v:=
 p.conflict v hc (fun ht=>h ⟨p,hs,hb,ht⟩)
end
end Round
end rY8
end aaf
end a6H
end
end a6I
end
/- QuartzRoundBase -/
noncomputable section
namespace a6I
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open Finset MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical
section
namespace a6H
namespace aaf
open Module ajz ajz.r7o seV seY
variable{P Q:Panel}{A D:I→Frame}{q:I→ℕ}{E S h u μ ν:ℕ}{d:a5l}
open Congruence avX
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{f:a5j}{z:K}{s n o:ℕ}
variable{m:Bool}
namespace rY8
namespace Round
variable(v:Profile)
structure Base:Prop where
 h0:Row.aMy ⟨1,-1,0,0,0,0,0,0,891⟩ v
 h1:Row.aMy ⟨-1,1,0,0,0,0,0,0,-5588⟩ v
 h2:Row.aMy ⟨0,1,0,0,0,0,0,0,-21100⟩ v
 h3:Row.aMy ⟨0,0,1,0,0,0,0,0,-262144⟩ v
 h4:Row.aMy ⟨0,0,-1,1,0,0,0,0,0⟩ v
 h5:Row.aMy ⟨0,0,0,-1,1,0,1,1,0⟩ v
 h6:Row.aMy ⟨0,0,-1,-2,-1,3,0,0,131071⟩ v
 h7:Row.aMy ⟨0,3,0,1,0,-1,0,0,0⟩ v
 h8:Row.aMy ⟨0,6,2,1,3,-3,0,0,-393213⟩ v
 h9:Row.aMy ⟨0,8,3,1,4,-5,0,0,-524284⟩ v
 h10:Row.aMy ⟨3,1,-2,-1,-2,2,0,0,393213⟩ v
 h11:Row.aMy ⟨6,2,-3,-3,-4,5,0,0,524280⟩ v
 h12:Row.aMy ⟨0,0,-1476,-1452,-1428,2052,0,0,302162292⟩ v
 h13:Row.aMy ⟨0,0,0,-1,0,0,0,0,5400⟩ v
 h14:Row.aMy ⟨0,0,0,0,0,-1,0,0,31000⟩ v
 h15:Row.aMy ⟨0,0,0,0,0,0,1,0,-262144⟩ v
 h16:Row.aMy ⟨0,0,0,0,0,0,-1,0,0⟩ v
 h17:Row.aMy ⟨-1,-1,0,0,0,0,0,0,1097⟩ v
theorem base(h:v.Condition):Base v:=by
 unfold Profile.Condition agI d₀ at h
 constructor<;>simp only[Row.aMy,Row.dot]<;>omega
theorem si8(h:v.agv):Row.aMy ⟨0,6,3,2,4,-5,-1,0,-524284⟩ v:=by
 unfold Profile.agv d₀ at h
 simp only[Row.aMy,Row.dot]
 omega
theorem siX(h:v.balanced):Row.aMy ⟨0,2,2,2,2,-3,0,0,-393213⟩ v:=by
 unfold Profile.balanced d₀ at h
 simp only[Row.aMy,Row.dot]
 omega
theorem si2(h:v.cubic):Row.aMy ⟨0,4,2,1,3,-3,0,1,-393213⟩ v:=by
 unfold Profile.cubic d₀ at h
 simp only[Row.aMy,Row.dot]
 omega
theorem sja(h:v.second):Row.aMy ⟨0,4,5,3,4,-5,0,0,-1048568⟩ v:=by
 unfold Profile.second d₀ at h
 simp only[Row.aMy,Row.dot]
 omega
theorem sjb(h:v.rZm):Row.aMy ⟨0,2,3,2,2,-3,0,0,-655355⟩ v:=by
 unfold Profile.rZm d₀ at h
 simp only[Row.aMy,Row.dot]
 omega
end Round
end rY8
end aaf
end a6H
end
section
namespace a6H
namespace aaf
open Module ajz ajz.r7o seV seY
variable{P Q:Panel}{A D:I→Frame}{q:I→ℕ}{E S h u μ ν:ℕ}{d:a5l}
open Congruence avX
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{f:a5j}{z:K}{s n o:ℕ}
variable{m:Bool}
namespace rY8
namespace Round
variable(p:Round)
/- QuartzRoundFast -/
section
theorem aOu(m z:ℕ):
  ∑i∈range z,(m-2*i) =
   min z ((m+1)/2)*(m+1)-min z ((m+1)/2)*min z ((m+1)/2):=by
 induction z with
 | zero=>simp
 | succ z ih=>
  rw[sum_range_succ,ih]
  by_cases h:z<(m+1)/2
  · rw[min_eq_left h.le,min_eq_left h]
    have hx:=Nat.mul_le_mul_left z (show z≤ m+1 by omega)
    have ht:(z+1)*(m+1)+z*z+2*z=z*(m+1)+m+(z+1)*(z+1):=by ring
    omega
  · have hx:(m+1)/2≤z:=by omega
    rw[min_eq_right hx,min_eq_right (Nat.le_succ_of_le hx)]
    rw[Nat.sub_eq_zero_of_le (by omega:m≤2*z),add_zero]
def row(w m l:ℕ):=
 let v:=m+min l w-l+1
 let k:=min (min l w+1) (v/2)
 k*v-k*k
def rows(w m:ℕ):ℕ→ℕ
 | 0=>0
 | l+1=>rows w m l+row w m l
theorem si9(w m l:ℕ):
  ∑k∈range l,(∑j∈range (min k w+1),(m+min k w-k-2*j)) =
   rows w m l:=by
 induction l with
 | zero=>simp[rows]
 | succ l ih=>
  rw[sum_range_succ,ih,aOu,rows,row]
theorem quick(B w m:ℕ):area B w m=rows w m (B+1):=si9 w m (B+1)
end
/- QuartzRoundChecker -/
section
def due(t:Tag):=p.d.m+(p.d.ap9 t+p.d.k*adO p.av2 t)-p.d.k*t.main
def si5(t:Tag):Bool:=
 let a:=rows p.d.w (p.due t) (p.d.B+1)+rows p.d.w (sfr p.d t) (p.d.B+1)
 let b:=rows (p.d.w-1) (p.due t-t.main) (p.d.B-4+1) +
  rows (p.d.w-1) (sfr p.d t-t.second) (p.d.B-4+1)
 let v:=aNd p.d t
 let e:=v*(p.s+30*p.d.B)+30*(v*(v-1)+v*p.d.w)*(v+3)
 let l:=p.plus t*(p.s+30*p.d.w)
 let r:=p.minus t*(p.s+30*p.d.w-60)
 decide (p.s*a+(e+l-r)≤p.aav.sie t+(p.s-30)*b ∧
  a+b+v+p.plus t≤10000000∧r≤l)
theorem siZ{t:Tag}(h:p.si5 t):p.amg t:=by
 rw[si5] at h
 simpa only[amg,sid,shadow,main,asW,aaK,aqa,extra,siv,
  siC,quick,due] using of_decide_eq_true h
def lAZ:=
 p.si5 .n₀ && p.si5 .n₁ && p.si5 .n₂ && p.si5 .n₃ &&
 p.si5 .mobile && p.si5 .once && p.si5 .twice && p.si5 .forced && p.si5 .five
theorem pfZ(h:p.lAZ):p.aEg:=by
 simp only[lAZ,Bool.and_eq_true] at h
 obtain⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩,i⟩,j⟩:=h
 exact⟨p.siZ a,p.siZ b,p.siZ c,p.siZ d,p.siZ e,p.siZ f,
  p.siZ g,p.siZ i,p.siZ j⟩
end
end Round
end rY8
end aaf
end a6H
end
end a6I
end
end
