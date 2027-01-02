import ProximityPrize.SubmissionLower.PeakVenues7114
import ProximityPrize.SubmissionLower.MinorUse20
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 36000000
set_option maxRecDepth 65536
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
set_option backward.isDefEq.respectTransparency false
section
namespace ahk.Certificate.a9e.a9c
open Finset ahk.Geo ahk.Certificate.Data
variable{ι:Type}{ayn:Finset ι}{w t:ι→ℚ}
variable{M k:ℕ}{E:ℚ}{i:Bin}{L:aeP (value M)}
variable{a:Interval.gio E}
def nX3(M:ℕ)(i:Bin)(a:Interval.gio E)(r:nXP):Bool:=
 decide (i.hi≤8420∧M≤100000000∧r.w r.last≤153200000000) &&
  r.anE 1024 100000000 M 215000 i.stop i.gap a.gl hKg nXZ
   (unbounded 1024 100000000) nXW nXX
def nXQ(M:ℕ)(a:Interval.gio E):Prop:=
 ∀i∈(bp0 :: kRQ), ∃r,nX3 M i a r=true
theorem nXQ.dSc(h:nXQ M a)(hi:i∈(bp0 :: kRQ)):rat 200 i.hi≤421/10:=by
 obtain⟨_,h⟩:=h i hi
 have u:=(of_decide_eq_true (Bool.and_eq_true_iff.mp h).1).1
 exact((hKl (by decide:0<200)).mpr u).trans (by norm_num[rat])
theorem nXQ.bound(h:nXQ M a)(hi:i∈(bp0 :: kRQ))
  (h₀:kBq L (value 215000) (value i.gap) (E*Dual.V) ayn w t)
  (ht:∀P∈ayn,t P≤value i.stop):(∑P∈ayn,w P)≤1532:=by
 obtain⟨r,hr⟩:=h i hi
 obtain⟨hc,hh⟩:=Bool.and_eq_true_iff.mp hr
 obtain⟨_,hm,hf⟩:=of_decide_eq_true hc
 have he:a.g.E*a.g.V=E*Dual.V:=by rw[a.gc.agl,a.gc.volume]
 rw[←he] at h₀
 have hl:value M≤1:=(Dual.val_le.mpr hm).trans (by norm_num[Dual.val,Dual.unit,rat])
 have hg:=nXP.nX9 (J:=r) h₀ (hJ7.free (by decide) (by decide) hl L) nXU a.gv hh
 have hu:=(aAv.row hg r.last le_rfl).prefix h₀.nonneg (hG6 _ _) (aAv.last hg)
 rw[filter_true_of_mem ht] at hu
 exact hu.trans ((Dual.val_le.mpr hf).trans (by norm_num[Dual.val,Dual.unit,rat]))
def nX2(i:Bin)(T r p:ℕ):nXP:=
 ⟨⟨0,fun _=>153200000000,fun b=>if b=0 then 215000 else i.stop+1⟩,
  fun _=>T,fun _=>r,fun _=>p⟩
def nXR(i:Bin):nXP:=
 if i.lo=0 then nX2 i 3622004 10070394 10183008158068882 else
 if i.lo=1250 then nX2 i 3622004 9675336 10092879343103842 else
 if i.lo=2602 then nX2 i 3622004 9574123 10145297271467778 else
 if i.lo=4072 then nX2 i 3622004 9199612 10149522445544898 else
 if i.lo=4832 then nX2 i 3622004 8688310 10066690780015554 else
 if i.lo=5067 then nX2 i 3622004 8710716 10125784161299410 else
 if i.lo=5190 then nX2 i 3622004 8569972 10099060874783538 else
 if i.lo=5294 then nX2 i 3622004 8449261 10073621783489202 else
 if i.lo=5408 then nX2 i 3622004 8468312 10111791157848770 else
 if i.lo=5504 then nX2 i 3622004 8342388 10086890011208242 else
 if i.lo=5544 then nX2 i 3622004 8285888 10075390236273138 else
 if i.lo=5591 then nX2 i 3622004 8332797 10110038811191842 else
 if i.lo=5640 then nX2 i 3622004 8262805 10095874009049554 else
 if i.lo=5693 then nX2 i 3622004 8183409 10080654792436082 else
 if i.lo=5738 then nX2 i 3622004 8116849 10070889110546706 else
 if i.lo=5788 then nX2 i 3622004 8147027 10098386564917570 else
 if i.lo=5830 then nX2 i 3622004 8131409 10110585345780002 else
 if i.lo=5878 then nX2 i 3622004 8052657 10095177150605506 else
 if i.lo=5936 then nX2 i 3622004 7954405 10077270358206530 else
 if i.lo=5997 then nX2 i 3622004 7935524 10096345381709858 else
 if i.lo=6066 then nX2 i 3622004 7807097 10073911693780850 else
 if i.lo=6137 then nX2 i 3622004 7774088 10094701482977090 else
 if i.lo=6216 then nX2 i 3622004 7687488 10100715510933186 else
 if i.lo=6270 then nX2 i 3622004 7560170 10080446486521346 else
 if i.lo=6297 then nX2 i 3622004 7561791 10097797080655378 else
 if i.lo=6331 then nX2 i 3622004 7464034 10084199214196082 else
 if i.lo=6379 then nX2 i 3622004 7362318 10075674777855186 else
 if i.lo=6404 then nX2 i 3622004 7345211 10086254356047026 else
 if i.lo=6424 then nX2 i 3622004 7283042 10075790741972050 else
 if i.lo=6463 then nX2 i 3622004 7260201 10094160317096994 else
 if i.lo=6554 then nX2 i 3622004 7080294 10087300180583154 else
 if i.lo=6658 then nX2 i 3622004 6836385 10088744363335970 else
 if i.lo=6769 then nX2 i 3622004 6424548 10056272263093714 else
 if i.lo=6883 then nX2 i 3622004 6006832 10038937775086066 else
 if i.lo=6999 then nX2 i 3622004 6045585 10057196754803282 else
 if i.lo=7115 then nX2 i 3622004 6084842 10075633975663282 else
 if i.lo=7240 then nX2 i 3622004 6133203 10096056545155890 else
 if i.lo=7293 then nX2 i 3622004 6159117 10107701275237234 else
 if i.lo=7351 then nX2 i 3622004 6182338 10119834557848482 else
 if i.lo=7443 then nX2 i 3622004 6226350 10138491895782418 else
 nX2 i 0 0 0
theorem nU8:nXQ 11168834 Interval.nUR:=by
 have h:(bp0::kRQ).all (fun i=>nX3 11168834 i Interval.nUR (nXR i))=true:=by decide+kernel
 exact fun i hi=>⟨nXR i,List.all_eq_true.mp h i hi⟩
end ahk.Certificate.a9e.a9c
noncomputable section
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Dual
open scoped Classical
variable{N:Net Ω (Fin 5)}{C:ℕ}{E:ℚ}
variable{g:a5j}{w:K}{Γ Δ:Finset K}{cut:K→Ideal R}{i j:Bin}
open a9c
variable{τ:ℚ}{M G k f:ℕ}{L:aeP (value M)}{J P:Ideal R}
variable{a:Certificate.Interval.gio E}
namespace Regular
variable(q:Regular N C i j g w Γ Δ cut)
include q
theorem nX5(s:idp N G C E L f (bp0 :: kRQ) i j)
  (h:nXQ M a):
  (∑P∈hFt N C i Δ cut,nX7 hHf E P)≤1532 ∧
  (∑P∈hFt N C i Δ cut,nX7 idy E P)≤1532:=by
 have reg:=q.register E (fun _=> .base) s.hFQ.gap
 exact⟨h.bound s.hFQ.row (reg.outer s.hFy s.hFQ.valid hHf Entry.H
   s.hFy.left reg.first (fun P hp he=>(reg.idle P hp he).2.1)) reg.stop,
  h.bound s.hFQ.row (reg.outer s.hFy s.hFQ.valid idy Entry.J
   s.hFy.right reg.second (fun P hp he=>(reg.idle P hp he).2.2)) reg.stop⟩
theorem nX4(s:idp N G C E L f (bp0 :: kRQ) i j)
  (h:nXQ M a)(hm:E≤20):
  (∑A∈hGd Δ cut,hF9 N C i A)≤2105000000000 +
   nX0 (hGd Δ cut) (fun A=>hE5 i N C (hFq N C i A)):=by
 let R:=hGd Δ cut
 have hx:q.children.due idy E≤421/10:=by
  let c:=q.children
  have u:c.due idy E<rat 200 i.hi:=
   s.hFQ.cfa (Or.inr rfl) s.hFy.right s.hFy.weights s.hFy.scale
    c.separate c.valid c.d5e c.nonneg c.stop
  exact u.le.trans (h.dSc s.hFQ.row)
 have he:=s.hFy.scale.aaS
 have ht (A) (ha:A∈R):=(hFo N C i A).low q.time (q.kid ha).1 (q.kid ha).2.2.1
 unfold nX0 nXY
 rw[sum_filter]
 apply le_trans _ (add_le_add
  (show 50000000000*q.children.due idy E≤2105000000000 by linarith only[hx]) le_rfl)
 unfold Children.due
 rw[mul_sum]
 change (∑A∈R,hF9 N C i A) ≤
  (∑A∈R,50000000000*idy.cfa E (value 170000)
   (hE5 i N C (hFq N C i A)-value 215000) A (nX8 A))+_
 rw[←sum_add_distrib]
 apply sum_le_sum
 intro A ha
 have hc:=(q.kid ha).2.2.2
 unfold hF9
 by_cases hf:nX8 A=1
 · rw[if_pos hf,if_neg (not_not.mpr hf),add_zero,hf]
   exact nYb ((hc.resolve_left (fun z=>by have:=z.1;omega)).2) he hm (ht A ha)
 rw[if_neg hf,if_pos hf]
 exact le_add_of_nonneg_left (mul_nonneg (by norm_num)
  (idy.hFR he (Dual.gcn _) (q.children.nonneg A ha) hc))
theorem nX6(s:idp N G C E L f (bp0 :: kRQ) i j)
  (h:nXQ M a)(hm:E≤20):
  (∑P∈hFt N C i Δ cut,nXT N C i E Δ cut P) ≤
   nX0 (hGd Δ cut) (fun A=>hE5 i N C (hFq N C i A))+965/1000*f8Q.scale:=by
 have kar:∀A∈hGd Δ cut,hFq N C i A∈hFt N C i Δ cut:=by
  intro A ha
  obtain⟨z,hz,rfl⟩:=mem_image.mp (mem_filter.mp ha).1
  exact mem_insert_of_mem (mem_image_of_mem (aSG N C i cut) hz)
 unfold nXT nYa hGf
 rw[sum_add_distrib,sum_fiberwise_of_maps_to kar,sum_add_distrib,←mul_sum,←mul_sum]
 obtain⟨h₁,h₂⟩:=q.nX5 s h
 unfold f8Q.scale
 linarith only[h₁,h₂,q.nX4 s h hm]
theorem nU9(s:idp N G C E L f (bp0 :: kRQ) i j)
  (h:nXQ M a)(hm:E≤20)(pick:Ideal R→Family):
  (Δ.card:ℚ) ≤
   (∑P∈hFt N C i Δ cut,(h4y N C i E Δ cut pick P).N)*f8Q.scale +
   (nX0 (hGd Δ cut) (fun A=>hE5 i N C (hFq N C i A))+965/1000*f8Q.scale):=by
 apply le_trans _ (add_le_add le_rfl (q.nX6 s h hm))
 rw[←q.nXV,Finset.sum_mul,←sum_add_distrib]
 exact sum_le_sum fun P hp=>nX1 _ (q.nXS s.hFy.scale.aaS P hp)
end Regular
end ahk.Certificate.a9e.Section
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy
open ahk.Geo ahk.aeH Finset ahk.Certificate.Data Interval
open baw baw.baA baw.avW abk.Geometry
open aOL.bpD (nft)
section
variable{G C k:ℕ}{E:ℚ}{L:aeP (value 11168834)}{i j:Bin}
variable{F:aeH}{mode d factor:ℕ}{rt pt:ℕ→ℕ}{cut:ℚ}{cfg:nfu}
variable{ι:Type}{I:Finset ι}{w t N' u:ι→ℚ}{m:bpA}{a:nh5}{c:nft}{p:avX}
variable{W z h:ℕ}
theorem oAz{N:Net Ω (Fin 5)}{cost:ℕ→ℕ→ Prop}{l:List Bin}
  (sv:baH N G C E L)(loc:nXC N C L cost l i j)
  (hc:m.hE4 i=true):hJ7 L 8192 100000000 (idt i m.gxn):=by
 have hq:hJ6 L (value 215000) (value i.gap) (value (i.stop-215000))
   (value 170000) (rat 200 i.lo):=
  fun a ha hr hz=>n4O.row loc.lower sv.left sv.right a ha hr hz
 obtain⟨hs,hδ,hδs⟩:=nfD loc.valid
 unfold bpA.hE4 at hc
 unfold idt
 by_cases hlo:i.lo=0
 · rw[ite_eq_left hlo] at hc ⊢
   have ha:11168834≤100000000:=by decide
   apply hJ7.free (by decide) (by decide)
   exact(Dual.val_le.mpr ha).trans (by norm_num[Dual.val,Dual.unit,rat])
 simp only[hlo,if_false] at hc ⊢
 have hp:=Nat.pos_of_ne_zero hlo
 have hj:=sv.nh8 loc.lower (hKp (by decide) hp)
 have hx:=hJz.hKa.pay hs hδ hδs hp hc hq le_rfl hj
 exact aOL.bpD.nig hx.valid
  (hJz.hKa.width hs hδ hδs hp hc hq le_rfl hj)
theorem nie{s v:ℚ}(hc:kBq L (value 215000) s v I u t)
  (hn:∀x∈I,0≤w x)(hu:∀x∈I,w x≤u x):
  kBq L (value 215000) s v I w t:=by
 refine⟨hn,hc.start,hc.gap,?_⟩
 intro J sub pos i hi hr ht
 obtain⟨q,hq⟩:=hc.axa J sub (pos.trans_le (sum_le_sum fun x hx=>hu x (sub hx))) i hi hr ht
 refine⟨q,le_trans ?_ hq⟩
 unfold oA8
 exact sum_le_sum fun x hx=>mul_le_mul_of_nonneg_right (hu x (sub hx))
  (mul_nonneg (le_max_left ..) (le_max_left ..))
theorem nif(hf:0<factor)(ha:factor*h≤W)
  (mc:kC4 I (fun x=>w x/factor) t (value h) (value z)):
  kC4 I w t (value W) (value z):=by
 intro J sub hp hw
 have hf':0<(factor:ℚ):=by exact_mod_cast hf
 have ht:0 < ∑x∈J,w x/factor:=by rw[←sum_div];exact div_pos hp hf'
 have hv:value h≤ ∑x∈J,w x/factor:=by
  rw[←sum_div,le_div_iff₀ hf']
  apply le_trans _ hw
  convert (Dual.val_le.mpr ha) using 1<;>try rfl
  unfold value Dual.val Dual.unit rat
  push_cast
  ring
 have goal:=mc J sub ht hv
 have eq:mean J (fun x=>w x/factor) t=mean J w t:=by
  unfold mean
  simp only[div_mul_eq_mul_div,←sum_div]
  field_simp
 rwa[eq] at goal
def oA3(L:aeP (value 11168834))(i:Bin)(I:Finset ι)(w t:ι→ℚ):=
 kBq L (value 215000) (value i.gap) ((14875/1000)*Dual.V) I w t
theorem d06.boundary(ok:d06 m i p)
  (hx:hJ7 L 8192 100000000 (idt i m.gxn))
  (hc:oA3 L i I w t)(hs:m.outer.has z W 1 h=true):
  kC4 I w t (value W) (value z):=by
 obtain⟨hl,hz,hw⟩:=of_decide_eq_true hs
 rw[one_mul] at hw
 unfold oA3 at hc
 rw[←nUR.hc.agl,←nUR.hc.volume] at hc
 have pay:=aOL.bpD.nic (F:=nU3) hc aOL.bpD.average hx n4U
  (hJ9.mp ok.outer h hl)
 exact pay.mono (Dual.val_le.mpr hw) (Dual.val_le.mpr hz)
theorem d06.wide(ok:d06 m i p)
  (hx:hJ7 L 8192 100000000 (idt i m.gxn))
  (hc:oA3 L i I u t)(hf:0<factor)
  (hn:∀x∈I,0≤w x)(hu:∀x∈I,w x≤factor*u x)
  (hs:m.outer.has z W factor h=true):
  kC4 I w t (value W) (value z):=by
 obtain⟨hl,hz,hw⟩:=of_decide_eq_true hs
 have hf':0<(factor:ℚ):=by exact_mod_cast hf
 apply nif hf hw
 refine ok.boundary hx (nie hc (fun x tx=>div_nonneg (hn x tx) hf'.le)
  (fun x tx=>(div_le_iff₀ hf').mpr (by rw[mul_comm];exact hu x tx))) (h:=h) ?_
 exact decide_eq_true ⟨hl,hz,by simp⟩
def nhY(c:nft)(d:nfu)(I:Finset ι)(w t:ι→ℚ):=
 ∀{z W h},c.m2j d z W h=true→kC4 I w t (value W) (value z)
theorem oA6(H:F.kC6 cut mode L I w t N' (value 215000) (value i.gap)
  (value (i.stop-215000)) (value 170000) (rat 200 i.lo))
  (hd:d=if mode=3 then 2 else 3)
  (hR:Roots 8192 100000000 (d+1) rt pt)
  (hX:hJ7 L 8192 100000000 (idt i m.gxn))
  (hi:i.check=true)(hC:cfg.Valid F 100000000 cut)
  (dLS:c.ok (config i d) 11168834 rt pt (idt i m.gxn)=true):
  nhY c cfg I w t:=by
 obtain⟨hs,hδ,hδs⟩:=nfD hi
 intro z W h hit
 exact aOL.bpD.pay (m:=config i d) H hd hs hδ hδs hR hX hC dLS hit
theorem d06.ranges(ok:d06 m i p)
  (hx:hJ7 L 8192 100000000 (idt i m.gxn))
  (hc:oA3 L i I u t)(hf:0<factor)
  (hn:∀x∈I,0≤w x)(hu:∀x∈I,w x≤factor*u x)
  (cap:(∑x∈I,u x)≤1532)
  (nia:nhY c cfg I w t)(go:a.goal i m.outer factor c cfg=true):
  a.ranges.dcu 100000000 215000 i.stop I w t:=by
 apply Rows.ready (by decide) go
 intro j hj hg
 dsimp only at hg
 split at hg
 · rename_i big
   intro J sub _ hw
   have ub:(∑x∈J,w x)≤factor*1532:=by
    apply le_trans (sum_le_sum fun x tx=>hu x (sub tx))
    rw[←mul_sum]
    exact mul_le_mul_of_nonneg_left
     ((sum_le_sum_of_subset_of_nonneg sub (fun x tx _=>hc.nonneg x tx)).trans cap)
     (Nat.cast_nonneg _)
   have lt:=nid (by decide:0<100000000) big
   have eq:rat 100000000 (factor*153200000000)=(factor:ℚ)*1532:=by
    norm_num[rat];ring
   exact(lt.not_ge ((hw.trans ub).trans eq.ge)).elim
 split at hg
 · exact ok.wide hx hc hf hn hu hg
 exact nia hg
end
section
variable{G C:ℕ}{L:aeP (value 11168834)}{i j:Bin}{N:Net Ω (Fin 5)}
variable{ayn:Finset (Ideal R)}{r:Ideal R→Dual.Entry}{b:Ideal R→Bool}
variable{m:bpA}{p:avX}{z:Ideal R→ℚ}
def dPx(L:aeP (value 11168834))(i:Bin)(ayn:Finset (Ideal R))
  (r:Ideal R→Dual.Entry)(z:Ideal R→ℚ):=
 nU2.kC6 (hEZ.ahw nU2) 3 L ayn z
  (fun P=>(r P).t) (fun P=>(r P).N)
  (value 215000) (value i.gap) (value (i.stop-215000)) (value 170000) (rat 200 i.lo)
theorem d06.dHd(ok:d06 m i p)
  (s:idp N G C (14875/1000) L 5201012 (bp0::kRQ) i j)
  (src:nXB nUR N C L i ayn r)(reg:Register N C (14875/1000) i ayn b r)
  (m0p:dPx L i ayn r z)(hz:∀P∈ayn,z P≤2*(r P).H)
  (a:Lot)(ha:a∈p.rate.fE9):
  nh2 ayn (fun P=>row (r P) (z P) a.anp) a:=by
 have sv:=s.hFy
 have hx:=oAz sv s.hFQ ok.hE4
 have base:=nU8.bound s.hFQ.row src.B reg.stop
 have capJ:=nU8.bound s.hFQ.row src.J reg.stop
 have hg:∀P∈ayn,(r P).g≤2*(r P).H:=by
   intro P hp
   have h₀:0≤(r P).H:=src.B.nonneg P hp
   unfold Dual.Entry.g
   split
   · rename_i h
     by_cases he:P= ⊥
     · rw[(reg.idle P hp he).1] at h
       contradiction
     have hhalf:=oA5 P _ sv.scale.aaS (reg.parent P hp he)
     rw[reg.jet P hp he,reg.first P hp he]
     linarith only[hhalf]
   exact mul_nonneg (by norm_num) h₀
 have hh:∀P∈ayn,(r P).h≤(r P).H:=by
  intro P hp
  unfold Dual.Entry.h
  split
  · exact le_rfl
  exact src.B.nonneg P hp
 have cg:nhY m.g.mTK n4S ayn (fun P=>(r P).g) (fun P=>(r P).t):=oA6 src.jet rfl aOL.bpD.cubic hx s.hFQ.valid nUR.gv
  (Bool.and_eq_true_iff.mp ok.base).1
 have ch:nhY m.h.mTK n4T ayn (fun P=>(r P).h) (fun P=>(r P).t):=oA6 src.plane rfl aOL.bpD.quartic hx s.hFQ.valid nUR.hv
  (Bool.and_eq_true_iff.mp ok.front).1
 have cz:nhY m.z oA4 ayn z (fun P=>(r P).t):=oA6 m0p rfl aOL.bpD.cubic hx s.hFQ.valid oA7 ok.m0p
 have rg:=ok.ranges hx src.B (by decide:0<2) src.jet.nonneg
  (by simpa only[Nat.cast_ofNat] using hg) base cg ok.g
 have rh:=ok.ranges hx src.B (by decide:0<1) src.plane.nonneg
  (by simpa only[Nat.cast_one,one_mul] using hh) base ch ok.h
 have rz:=ok.ranges hx src.B (by decide:0<2) m0p.nonneg
  (by simpa only[Nat.cast_ofNat] using hz) base cz ok.z
 have rb:=ok.ranges hx src.B (by decide:0<1) src.B.nonneg
  (by simp) base (c:=[]) (cfg:=n4S) (by intro _ _ _ h;simp[aOL.bpD.nft.m2j] at h) ok.side
 have rj:=ok.ranges hx src.J (by decide:0<1) src.J.nonneg
  (by simp) capJ (c:=[]) (cfg:=n4S) (by intro _ _ _ h;simp[aOL.bpD.nft.m2j] at h) ok.side
 obtain⟨hs,good⟩:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok.ajC a ha)
 have lim:a.anp≤4:=of_decide_eq_true hs
 let u:=(m.choose a.anp).ranges
 refine⟨u.last,fun j=>value (u.w j),fun j=>value (u.z j),
  value 215000,value i.stop,?_,⟨?_,reg.time,reg.stop⟩,Lot.cost good⟩
 · unfold u
   match he:a.anp with
   | 0=>exact rg
   | 1=>exact rh
   | 2=>exact rb
   | 3=>exact rj
   | 4=>exact rz
   | _+5=>omega
 match he:a.anp with
 | 0=>exact src.jet.nonneg
 | 1=>exact src.plane.nonneg
 | 2=>exact src.B.nonneg
 | 3=>exact src.J.nonneg
 | 4=>exact m0p.nonneg
 | _+5=>omega
end
end ahk.Certificate.a9e.a9c.aAy
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy
section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo
open scoped Classical
def nUC.ak5(c:nUC):f8P:=⟨c.core.ag9,c.stop,c.scripts⟩
section
open ahk.Dual
def poJ(p:f8P):f8P:={p with stop:=p.ag9.tick p.ag9.n}
def nUW(p:f8P):Bool:=
 decide (p.stop≤p.ag9.tick p.ag9.n∧900000<p.stop) && (poJ p).gak
variable{p:f8P}{e:Entry}
theorem nVx(h:nUW p=true):(poJ p).gak=true:=
 (Bool.and_eq_true_iff.mp h).2
theorem nUU{k:ℕ}(h:nUW p=true)(hk:k∈kinds):
  ∃s∈p.scripts,s.kind=k:=by
 have hh:=f8P.script (nVx h) hk
 exact hh
theorem nUV(h:nUW p=true):
  p.ag9.tick 0=215000∧p.stop≤p.ag9.tick p.ag9.n ∧
  900000<p.stop∧0<p.ag9.law.tax.C:=by
 have w:p.stop≤p.ag9.tick p.ag9.n∧900000<p.stop:=
  of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
 have a:=f8P.gb5 (nVx h)
 exact⟨a.1,w.1,w.2,a.2.2.2⟩
theorem nVy(h:f8O p e)(a:nUW p=true):f8O (poJ p) e:=
 ⟨h.start,h.stop.trans (val_le.mpr (nUV a).2.1),h.count,h.af6,h.aDc,h.pay,
  h.control,h.degree,h.height,h.other,h.low,h.abu,h.plain,h.rows⟩
end
structure poD(b:f8P):Prop where
 ok:nUW b=true
 lines:hDi.dcu b.ag9.law (14875/1000)
 frame:hEk.poz b.ag9.law.phase (14875/1000)
 upper:b.ag9.law.hi≤8420
 initial:11186≤b.ag9.law.phase.L₀
 side:30996≤b.ag9.law.phase.L
 base:2*(59883+11186)≤b.ag9.law.phase.L₂
private theorem poF{i:Bin}{l:List Bin}
  (h:poD (gaj i).ak5)(t:∀j∈l,poD (gaj j).ak5):
  ∀j∈i::l,poD (gaj j).ak5:=by
 intro j hj
 rcases List.mem_cons.mp hj with hj|hj
 · exact hj.symm ▸ h
 exact t j hj
theorem nUP:∀i∈bp0 :: kRQ,poD (gaj i).ak5:=by
 exact
  poF (i:=bp0) (by constructor<;>decide+kernel) <|
  poF (i:=bp1) (by constructor<;>decide+kernel) <|
  poF (i:=bp2) (by constructor<;>decide+kernel) <|
  poF (i:=bp3) (by constructor<;>decide+kernel) <|
  poF (i:=bp4) (by constructor<;>decide+kernel) <|
  poF (i:=bp5) (by constructor<;>decide+kernel) <|
  poF (i:=bp6) (by constructor<;>decide+kernel) <|
  poF (i:=bp7) (by constructor<;>decide+kernel) <|
  poF (i:=bp8) (by constructor<;>decide+kernel) <|
  poF (i:=bp9) (by constructor<;>decide+kernel) <|
  poF (i:=bpJ) (by constructor<;>decide+kernel) <|
  poF (i:=bpP) (by constructor<;>decide+kernel) <|
  poF (i:=bpV) (by constructor<;>decide+kernel) <|
  poF (i:=bqb) (by constructor<;>decide+kernel) <|
  poF (i:=bqh) (by constructor<;>decide+kernel) <|
  poF (i:=bqn) (by constructor<;>decide+kernel) <|
  poF (i:=bqt) (by constructor<;>decide+kernel) <|
  poF (i:=bqz) (by constructor<;>decide+kernel) <|
  poF (i:=bqF) (by constructor<;>decide+kernel) <|
  poF (i:=bqL) (by constructor<;>decide+kernel) <|
  poF (i:=bqW) (by constructor<;>decide+kernel) <|
  poF (i:=bq2) (by constructor<;>decide+kernel) <|
  poF (i:=bq8) (by constructor<;>decide+kernel) <|
  poF (i:=bxz) (by constructor<;>decide+kernel) <|
  poF (i:=brf) (by constructor<;>decide+kernel) <|
  poF (i:=brl) (by constructor<;>decide+kernel) <|
  poF (i:=brr) (by constructor<;>decide+kernel) <|
  poF (i:=brx) (by constructor<;>decide+kernel) <|
  poF (i:=brD) (by constructor<;>decide+kernel) <|
  poF (i:=brJ) (by constructor<;>decide+kernel) <|
  poF (i:=brV) (by constructor<;>decide+kernel) <|
  poF (i:=br2) (by constructor<;>decide+kernel) <|
  poF (i:=br9) (by constructor<;>decide+kernel) <|
  poF (i:=bsf) (by constructor<;>decide+kernel) <|
  poF (i:=bsq) (by constructor<;>decide+kernel) <|
  poF (i:=bsE) (by constructor<;>decide+kernel) <|
  poF (i:=bsL) (by constructor<;>decide+kernel) <|
  poF (i:=bsW) (by constructor<;>decide+kernel) <|
  poF (i:=bs7) (by constructor<;>decide+kernel) <|
  poF (i:=btj) (by constructor<;>decide+kernel) <|
  fun _ h=>by simp at h
variable{N:Net Ω (Fin 5)}{G C h:ℕ}{L:aeP (value 11168834)}
variable{g:a5j}{w:K}{t:Finset K}{i j:Bin}
theorem service(pk:gc8 g w t h)(lo:1145≤h)(hi:h≤1336)
  (s:idp N G C (14875/1000) L 5201012 (bp0::kRQ) i j):
  oAm g w t N C i j (14875/1000) (gaj i).ak5:=by
 let p:=(gaj i).ak5
 have u:poD p:=nUP i s.hFQ.row
 have hh:p.ag9.law.hi=i.hi:=(nUO i s.hFQ.row).high
 have hj:hEw h=11186:=by simp[hEw,hi]
 have arY:gdb p.ag9.law.phase h:=by
  have:=u.base
  refine⟨by omega,by omega,?_,?_,by omega⟩
  · rw[hj];exact u.initial
  simpa only[hEy,if_pos hi] using u.side
 refine⟨hDi.hEe pk (by omega) (by omega) s hh u.lines,?_⟩
 intro c J hj hd Γ hg hon e r hr he
 unfold Children.afs Children.ajE
 rw[if_pos hd]
 exact hEk.hEh s c hj hd (hh.symm.trans_le u.upper) (by decide) hr he pk arY
  (hEk.frame u.frame) hg hon
end
section
open ahk.Geo ahk.aae ahk.gc6 ahk.Dual
theorem poI:2*max (59883+((11186:ℕ):ℚ)) ((513+((11186:ℕ):ℚ))/θ)≤((142138:ℕ):ℚ):=by norm_num[θ]
theorem poM:((30996:ℕ):ℚ)≤((142138:ℕ):ℚ)*Plane.a θ:=by norm_num[Plane.a,θ]
def poC(i:Bin):=m8D (gaj i).core.ag9.law∧n8w (gaj i).ak5
private theorem poG{i:Bin}{l:List Bin}
  (h:poC i)(t:∀j∈l,poC j):∀j∈i::l,poC j:=by
 intro j hj
 rcases List.mem_cons.mp hj with hj|hj
 · exact hj.symm ▸ h
 exact t j hj
theorem oaG:∀i∈bp0 :: kRQ,poC i:=by
 exact
  poG (i:=bp0) ⟨⟨poI,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,poM⟩,by decide+kernel⟩ <|
  poG (i:=bp1) ⟨⟨poI,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,poM⟩,by decide+kernel⟩ <|
  poG (i:=bp2) ⟨⟨poI,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,poM⟩,by decide+kernel⟩ <|
  poG (i:=bp3) ⟨⟨poI,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,poM⟩,by decide+kernel⟩ <|
  poG (i:=bp4) ⟨⟨poI,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,poM⟩,by decide+kernel⟩ <|
  poG (i:=bp5) ⟨⟨poI,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,poM⟩,by decide+kernel⟩ <|
  poG (i:=bp6) ⟨⟨poI,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,poM⟩,by decide+kernel⟩ <|
  poG (i:=bp7) ⟨⟨poI,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,poM⟩,by decide+kernel⟩ <|
  poG (i:=bp8) ⟨⟨poI,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,poM⟩,by decide+kernel⟩ <|
  poG (i:=bp9) ⟨⟨poI,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,poM⟩,by decide+kernel⟩ <|
  poG (i:=bpJ) ⟨⟨poI,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,poM⟩,by decide+kernel⟩ <|
  poG (i:=bpP) ⟨⟨poI,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,poM⟩,by decide+kernel⟩ <|
  poG (i:=bpV) ⟨⟨poI,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,poM⟩,by decide+kernel⟩ <|
  poG (i:=bqb) ⟨⟨poI,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,poM⟩,by decide+kernel⟩ <|
  poG (i:=bqh) ⟨⟨poI,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,poM⟩,by decide+kernel⟩ <|
  poG (i:=bqn) ⟨⟨poI,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,poM⟩,by decide+kernel⟩ <|
  poG (i:=bqt) ⟨⟨poI,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,poM⟩,by decide+kernel⟩ <|
  poG (i:=bqz) ⟨⟨poI,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,poM⟩,by decide+kernel⟩ <|
  poG (i:=bqF) ⟨⟨poI,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,poM⟩,by decide+kernel⟩ <|
  poG (i:=bqL) ⟨⟨poI,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,poM⟩,by decide+kernel⟩ <|
  poG (i:=bqW) ⟨⟨poI,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,poM⟩,by decide+kernel⟩ <|
  poG (i:=bq2) ⟨⟨poI,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,poM⟩,by decide+kernel⟩ <|
  poG (i:=bq8) ⟨⟨poI,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,poM⟩,by decide+kernel⟩ <|
  poG (i:=bxz) ⟨⟨poI,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,poM⟩,by decide+kernel⟩ <|
  poG (i:=brf) ⟨⟨poI,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,poM⟩,by decide+kernel⟩ <|
  poG (i:=brl) ⟨⟨poI,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,poM⟩,by decide+kernel⟩ <|
  poG (i:=brr) ⟨⟨poI,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,poM⟩,by decide+kernel⟩ <|
  poG (i:=brx) ⟨⟨poI,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,poM⟩,by decide+kernel⟩ <|
  poG (i:=brD) ⟨⟨poI,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,poM⟩,by decide+kernel⟩ <|
  poG (i:=brJ) ⟨⟨poI,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,poM⟩,by decide+kernel⟩ <|
  poG (i:=brV) ⟨⟨poI,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,poM⟩,by decide+kernel⟩ <|
  poG (i:=br2) ⟨⟨poI,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,poM⟩,by decide+kernel⟩ <|
  poG (i:=br9) ⟨⟨poI,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,poM⟩,by decide+kernel⟩ <|
  poG (i:=bsf) ⟨⟨poI,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,poM⟩,by decide+kernel⟩ <|
  poG (i:=bsq) ⟨⟨poI,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,poM⟩,by decide+kernel⟩ <|
  poG (i:=bsE) ⟨⟨poI,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,poM⟩,by decide+kernel⟩ <|
  poG (i:=bsL) ⟨⟨poI,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,poM⟩,by decide+kernel⟩ <|
  poG (i:=bsW) ⟨⟨poI,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,poM⟩,by decide+kernel⟩ <|
  poG (i:=bs7) ⟨⟨poI,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,poM⟩,by decide+kernel⟩ <|
  poG (i:=btj) ⟨⟨poI,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,poM⟩,by decide+kernel⟩ <|
  fun _ h=>by simp at h
theorem poD.oaM{p:f8P}{h:ℕ}(u:poD p)
  (lo:1145≤h)(hi:h≤1336):gdb p.ag9.law.phase h:=by
 have hj:hEw h=11186:=by simp[hEw,hi]
 have:=u.base
 refine⟨by omega,by omega,?_,?_,by omega⟩
 · rw[hj];exact u.initial
 simpa only[hEy,if_pos hi] using u.side
end
end ahk.Certificate.a9e.a9c.aAy
end
noncomputable section
namespace ahk.Certificate.a9e.a9c
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo
open scoped Classical
variable{M G C f h height:ℕ}{N:Net Ω (Fin 5)}{L:aeP (value M)}
variable{laneNo:ℕ}{i j:Bin}{p:f8P}{base:Scheme}
variable{J:Ideal R}{τ E r:ℚ}{g:a5j}{w:K}{t Γ:Finset K}
variable{e:Dual.Entry}{c:Children N C i j}
theorem Batch.oAN(u:Batch c g w t E e)(s:idp N G C E L f (bp0::kRQ) i j)
  (frame:hEk.Frame p.ag9.law.phase E)(arY:gdb p.ag9.law.phase h)
  (pk:gc8 g w t h)(he:i.hi≤8420)(hM:5411000≤M)
  (hj:J∈u.nodes)(hd:c.dim J=1)(ht:value 900000<e.t):
  hHL J p.ag9.law.phase g w (u.fibre J):=by
 have h₀:=c.valid J (u.some hj)
 rw[hd] at h₀
 have hp:hEX J:=(h₀.resolve_left (by simp)).2
 have hz:=u.time J hj
 obtain⟨hH,hn⟩:=hEk.sizes s c (u.some hj) hd hp he frame.slope ht hz
 have ga9:=hEk.hFM s c (u.some hj) hd hp he hM ht hz pk arY frame (u.subset J hj) (u.afe J hj)
 refine⟨hp.prime,hp.size,hp.dGM,hH,hn,u.afe J hj,⟨t,h,pk,arY,u.subset J hj⟩,frame.bound,?_⟩
 apply ga9.1.mono
 rw[show Dual.val 101000000=101/100 by norm_num[Dual.val,rat,Dual.unit]]
 exact hHO frame.slope ht
end ahk.Certificate.a9e.a9c
end
noncomputable section
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
section
open ahk.Geo a9c
open scoped Classical
variable{N:Net Ω (Fin 5)}{C G M k f θ h:ℕ}{L:aeP (value M)}
variable{g:a5j}{w:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{i j:Bin}{A P:Ideal R}{E:ℚ}{p:f8P}
variable{v:Dual.Family}{D:Certificate.Interval.gio E}
variable{base:Scheme}{top:ℕ}
theorem Regular.oAM(q:Regular N C i j g w Γ Δ cut)
  (s:idp N G C E L f (bp0::kRQ) i j)(hp:P∈hFt N C i Δ cut)(hn:P≠ ⊥)
  (frame:hEk.Frame p.ag9.law.phase E)(arY:gdb p.ag9.law.phase h)
  (pk:gc8 g w Γ h)(limit:i.hi≤8420)(hM:5411000≤M)
  (srv:oAm g w Γ N C i j E p)(cz:nXQ M D)
  (boundJ:(nVa N C i D Δ cut P).J≤1460)
  (a:poB p (hEJ (nVa N C i D Δ cut P) v) P):
  cfp p (hEJ (nVa N C i D Δ cut P) v):=by
 cases a with
 | small hs=>exact .small hs
 | axis hk hu gb4 bound=>exact .axis hk hu gb4 bound
 | @curve k b=>
  let e:=hEJ (nVa N C i D Δ cut P) v
  let B:=(q.batch (D:=D) s hp).hFf v
  have ep:0<e.G:=(Dual.val_pos (by decide:0<15000000)).trans_le b.minDegree
  have he:=s.hFy.scale.aaS
  have par:=(q.hFr hp hn).1
  rw[b.agv] at par
  have hdeg:a7k P=e.G:=by
   simp[e,hEJ,nVa,h4y,hn,b.agv,akY]
  have hs:h4A B p:=⟨srv,frame,
   fun J hj hd=>B.oAN s frame arY pk limit hM hj hd,ep,by
    simp only[e,hEJ,nVa,h4y,ite_eq_right hn,b.agv]
    exact oA5 P _ he par⟩
  have hv:poA B N G C M P L:=by
   refine⟨s.hFy,par,ep,hdeg,?_,?_⟩
   · intro J hj
     exact((mem_filter.mp hj).2:hFq N C i J=P) ▸ (hFo N C i J).cover
   intro r hr
   have hlo:value 215000<hE5 i N C P:=
    (show value 215000<value 900000 by norm_num[value,rat]).trans hr.1
   have ht:r≤hE5 i N C P-value 215000:=hr.2.2
   rw[hE5,if_neg hn] at hlo ht
   rcases lt_max_iff.mp hlo with u|u
   · exact(lt_irrefl _ u).elim
   rw[max_eq_right u.le] at ht
   linarith only[ht]
  have hw:poE P e:=by
   refine⟨b.view,?_,?_,(boundJ.trans (by norm_num))⟩
   · simp only[e,hEJ,nVa,h4y,ite_eq_right hn,b.agv]
     change hDJ P≤4*hDi.B*(1*(a7k P/2+hDJ P/(4*hDi.B)))
     rw[one_mul,mul_add,mul_div_cancel₀ _ (show 4*hDi.B≠0 by norm_num[hDi.B])]
     exact le_add_of_nonneg_left (mul_nonneg (by norm_num[hDi.B])
      (div_nonneg (hDI par) (by norm_num)))
   · simp only[e,hEJ,nVa,h4y,ite_eq_right hn,b.agv]
     change ggq P≤4*hDi.A*(1*(a7k P/2+ggq P/(4*hDi.A)))
     rw[one_mul,mul_add,mul_div_cancel₀ _ (show 4*hDi.A≠0 by norm_num[hDi.A])]
     exact le_add_of_nonneg_left (mul_nonneg (by norm_num[hDi.A])
      (div_nonneg (hDI par) (by norm_num)))
  apply cfp.curve (b.gbX hv hs hw _)
  simp only[e,hEJ,nVa,h4y,ite_eq_right hn,b.agv]
  exact poL P _ he par
end
section
open ahk.Geo ahk.Geo.baE a9c ahk.Dual
open scoped Classical
variable{g:a5j}{w:K}{t Γ Δ:Finset K}{h:ℕ}
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}
variable{N:Net Ω (Fin 5)}{G C M f k:ℕ}{E:ℚ}{D:Interval.gio E}
variable{L:aeP (value M)}{i j:Bin}{cut:K→Ideal R}{b:f8P}
theorem Regular.poH(q:Regular N C i j g w t Δ cut)
  (s:idp N G C E L f (bp0::kRQ) i j)
  (hp:P∈hFt N C i Δ cut)(hn:P≠ ⊥)
  (o:hEH b (nVa N C i D Δ cut P)):
  let y:=nVa N C i D Δ cut P
  y.N*f8Q.scale+586300000000*y.H+41700000000*y.J≤(fiber Δ (aSG N C i cut) P).card:=by
 let y:=nVa N C i D Δ cut P
 have ha:0≤ ∑A∈hGf (hGd Δ cut) (hFq N C i) P,hF9 N C i A:=by
  apply sum_nonneg
  intro A hA
  have hc:=q.kid (mem_filter.mp hA).1
  unfold hF9
  split
  · exact hG1 hc.2.2.1
  next hn=>
   have hd:=(hc.2.2.2.resolve_right (fun h=>hn h.1)).2.size
   have h₁:0≤hGL A:=gdM (l:=[T]) (by simpa[hEW] using hGD) hd.le
   have h₂:=ggN hd.le
   have h₃:=hGJ hd.le
   have h₄:0≤hG2 (hE5 i N C (hFq N C i A)):=by
    have h₅:=(hFo N C i A).low q.time hc.1 hc.2.2.1
    norm_num[hG2,hGU,value,rat] at h₅ ⊢
    linarith only[h₅]
   unfold hGV
   positivity
 have hb:0≤y.H:=by
  simp only[y,nVa,h4y,ite_eq_right hn]
  exact hHf.hF7 s.hFy.scale.aaS (q.hFr hp hn).1
 have hy:0<y.N:=(mul_nonneg (Dual.gcn _) hb).trans_lt o.2.2.1
 have hv:nYa E P=586300000000*y.H+41700000000*y.J:=by
  simp only[y,nVa,h4y,nYa,nX7,ite_eq_right hn]
 have hc:586300000000*y.H+41700000000*y.J≤ max 0 (nXT N C i E Δ cut P):=
  hv.ge.trans ((le_add_of_nonneg_right ha).trans (le_max_right ..))
 dsimp only
 rw[add_assoc]
 apply(add_le_add le_rfl hc).trans
 unfold y at hy
 unfold nVa h4y at hy ⊢
 simp only at hy ⊢
 unfold hGX at hy ⊢
 rw[max_eq_right ((lt_max_iff.mp hy).resolve_left (lt_irrefl _)).le]
 rw[div_mul_cancel₀ _ f8Q.Frame.gj8.ne',sub_add_cancel]
theorem Regular.oAC(q:Regular N C i j g w t Δ cut)
  (s:idp N G C E L f (bp0::kRQ) i j)(d:nXQ M D)
  (ha:gip.Agreement g w t h)(hs:nku h)(he:10751/1000≤E)
  (hp:P∈hFt N C i Δ cut)(hn:P≠ ⊥)
  (o:hEH b (nVa N C i D Δ cut P)):
  ((nVa N C i D Δ cut P).H≤1460∧(nVa N C i D Δ cut P).J≤1460) →
  gin g w t (fiber Δ (aSG N C i cut) P) h P (nVa N C i D Δ cut P):=by
 have p:=(q.hFr hp hn).1
 intro hl
 have h₀:=s.hFy.scale.aaS
 have h₁:=hDI p
 have hm:1≤akY (hGo P) E:=by unfold akY;split<;>first | exact le_rfl | linarith only[he]
 have h₂:0≤hDJ P:=by
  change 0≤hHf.I P
  exact div_nonneg (gdM ((hDS hDM hHf.gu).cons hDM) p.size.le) (by norm_num)
 have h₃:0≤ggq P:=by
  change 0≤ idy.I P
  exact div_nonneg (gdM ((hDS hDM idy.gu).cons hDM) p.size.le) (by norm_num)
 refine⟨p,q.hGZ,fun z hz=>q.sub (hGb.mp hz).1,ha,hs,?_,q.poH s hp hn o,?_,?_,?_,?_,?_,?_,
  hl.1,hl.2,o.2.2.1,o.2.2.2,?_⟩
 · exact(le_div_iff₀ f8Q.Frame.gj8).mp (hGY _ _)
 · simp only[nVa,h4y,ite_eq_right hn]
   exact le_mul_of_one_le_left h₁ hm
 · simp only[nVa,h4y,ite_eq_right hn]
   let u:=akY (hGo P) E
   change hDJ P≤4*hDi.B*(u*(a7k P/2+hDJ P/(4*hDi.B))-u*a7k P/2)
   apply(le_mul_of_one_le_left h₂ hm).trans_eq
   change u*hDJ P=_
   norm_num[hDi.B];ring
 · simp only[nVa,h4y,ite_eq_right hn]
   let u:=akY (hGo P) E
   change ggq P≤4*hDi.A*(u*(a7k P/2+ggq P/(4*hDi.A))-u*a7k P/2)
   apply(le_mul_of_one_le_left h₃ hm).trans_eq
   change u*ggq P=_
   norm_num[hDi.A];ring
 · simp only[nVa,h4y,ite_eq_right hn]
   intro ax
   have ht:10751/1000≤akY (hGo P) E:=by rw[akY,if_pos ax];exact he
   let u:=akY (hGo P) E
   refine⟨mul_le_mul_of_nonneg_right ht h₁,?_,?_⟩
   · change _≤4*hDi.B*(u*(a7k P/2+hDJ P/(4*hDi.B))-u*a7k P/2)
     apply(mul_le_mul_of_nonneg_right ht h₂).trans_eq
     change u*hDJ P=_
     norm_num[hDi.B];ring
   change _≤4*hDi.A*(u*(a7k P/2+ggq P/(4*hDi.A))-u*a7k P/2)
   apply(mul_le_mul_of_nonneg_right ht h₃).trans_eq
   change u*ggq P=_
   norm_num[hDi.A];ring
 · simp only[nVa,h4y,ite_eq_right hn]
   exact oA5 P _ h₀ p
 · simp only[nVa,h4y,ite_eq_right hn]
   exact poL P _ h₀ p
 intro no
 simp only[nVa,h4y,ite_eq_right hn,no]
 refine⟨(one_mul _).symm,?_,?_⟩
 · change hDJ P=4*hDi.B*(1*(a7k P/2+hDJ P/(4*hDi.B))-1*a7k P/2)
   norm_num[hDi.B];ring
 change ggq P=4*hDi.A*(1*(a7k P/2+ggq P/(4*hDi.A))-1*a7k P/2)
 norm_num[hDi.A];ring
end
end ahk.Certificate.a9e.Section
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy
open aOL.bpD
def nWP:bpA:=⟨(nVE 11744 909 4 256 20 0x96f9c96f9c96c42968dc9656b961ee95e6695ad2957339538994fd694c229486e944b8940f793d2a939509356a9317892d7a929709255a9213791d08918cd914859103190bd090763902ea8fe648f9d28f5348f0898ebd18e70d8e23c8dd5e8d8748d37e8ce7b8c96b8c44e8bf248b9ee8b4ab8af5b8a9fe8a49489f1e8999a8940988e6b888c08830887d42877708719086ba2865a885fa08598a8536884d38846fa840af83a55833ef82d7a826f882068819ca8131e80c648059d7fec77f7e37f0f17e9f07e2e27dbc47d49a7cd607c6177bec17b75b7afe67a8647a0d27993079181789c3781f577a177722976a2f7622575a0b751e1749a77415d73903730997281f71f95716fb70e51705976fccd6f3f36eb096e20f6d9026cfe46c6b66bd786b4286aac66a154697d068e3a6849367ad96710f6673165d42653406492c63f06634cd62a8162023615b160b2c600945f5e85eb295e0565d56f5ca745bf655b4415a90959dbc5925b586e457b5856fb7564005583354c5054057534475282151be450f90503244f6a24ea084dd564d08c4c3a84b6ac4a99649c6848f20481be47441466aa458f844b2b43d4242f3e4211e412e1404873f60f3e77a3d8c63c9f33bb033abf339cc338d7137dfd36e6935eb134ed733eda32eb831e7230e062fd742ecba2dbd82cace2b99a2a83b296b1284fb273152610324ebf23c49229a0216c3203af1f0631dcdd1c9191b5191a0d518c4e177801626714d00137451213210ac20f3ec0dca90c4ef0acb0093df07a6506025044ef0286c009a0 7 0x40c100060c18006101800610180060c18006101800610180061018006101800610180060c18006101800610180061018006101800610180061018006101800814200061018006101800610180081420008142000814200081420008142000814200081420008142000814200081420008182800a182800a182800a182800a182800a1c2800a182800c1c2800c1c2800a1c2800a1c2800c1c3000c203000c203000c203000e243800e243801028380102c480102c480123048012304801434500163c600183c6001a487001e50780225c900286ca80348cd804acd40095b6e80 2 0xa8a8a4a4545468a854000054a4a4a8a8a8a8a8a86868685454a4a4a4a8a8a8685454a4a8a8a86854a4a8a86854a4a8a854a4a86854a8a854a8a854a8a854a868a8a8a4a854a854a868a854a8a4a8a8a8a8a4a8a8a4a8a8a868a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8f8a8a8a8b8a8a8b8a8bca8a8a8bca8b8a8f8b8a8a8f8b8b8bcbcbcbcbcb8b8f8f8bcb8f8bcf8bcf8b8fcf8b8b8fcfcfcfcb8b8fcfc 34 0x3e6baadbcf9a9b5f27e68ec87ff99cf0c8fe6566266f98dc10a7e615e88df97ccfaa3e5cf2ac7f96a727a7e58333dbf956df233e532b4fef9423af83e4de2e0df92ca1b7be4860071f91628f6be42a794df8fee20ffe3cbd780f8e6db547e36a4f75f8ce20d03e3060da6f8b4bcd0fe29f3865f89ab8453e235f11af8801b01be1ca5534f864ebf4be15c7ee0f849314e3e0ec858ff82cf09e3e07a7e67f8102eecfe0067c99f7f2f0cefdf9091a6f7d53a747df18cd9cf7b70fb63de9f3f41f7987420fde23f43af7796afd7dda6f932f759f7597dd2859f2f73a1c0d3dca82179f719dbc13dc265a0ff6f938f2fdba30d5ef6d835f9bdb1e4478f6b6d508bda9807ebf69518347da105fcbf6730172fd98753bcf65092a0bd8fceafcf62dcd813d8712c6df60ab3c17d7e41e96f5e746f97d755c7b1f5c388adfd6c62daef59f7a527d6355637f57b1d48fd5a346b5f55672e47d5100458f5317c69fd47b8b26f50c2d56bd3e570e7f4e66f9bbd34d9e8df4c04477fd2b418fdf499ad1f3d218e4eff472aaba3d17c06f4f44b3e683d0dd8374f423693e7d03d5eb3f3fb2c49bcf9b9cd3f3d2888e3cef841d3f3a97f07bce535193f38010aabcdaccfd7f3563e63fcd04c044f32c0919bcc5b2665f30171ab7cbb005abf2d678f27cb03616ff2ab1fc17ca553cf1),⟨160,(mUE.affine 160 12 23 15 15 0 0x258b54c653e9832252f4cfe5c6b64b414095ea292aa3a252e5e4a10909388c925e0e24960648dbba2 0x2cec6590cb2171530d46590cb2196432c86590cb2196432c86b99 0x5dc05dc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008294698e49e08148dda171624f0376849e049e000000029c411941f4036b05dc09c40fa017701f401f400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008183460b121f305078c521d2a436098d955e2f0000),(mUE.affine 160 48 36 30 32 0 0xa647e99fb4ca12648b32057e79922b1fa988 0xf3e3af21afa574f2cac79f85b64c65 0x2e0306f23753b1f727b5d3741aebefdd10bf7fcf0916f56603d45af800d8ced1000000000139da2b0461159a096472cc10238ff9188c725c2287e8f82e0306eea470cc7290c293d37e6bbb146d54f4325d7bed924ec6062a4138230b34bf3ad529548e3f1eecf48d157ec2430d04910c056e434b051fdfd519af189813c8fe790eb839590a6e216c06ed7f650424e9c00219648d00ba1e81000ab8fe000000000fbdb94c1b90255c1cbe0eb01e80cf7c20d6136923b5cfcf2723085e2b0db04d2f785c2a3462819339c0711d3f933abc45d7ae9a4c8a9ce053a385fa5b26a9b2630eb84f6b56621573fb871c7d015740865d3306900f1a729a14ed9da470cc6d30eda3ec2c16720127888c612342e3171f4686171b8e25a5181ad1b414e62a9711f470150f4162660ccf21700a941dad089386f506cc4d53053c50e703e5b19302c0ffb801d27b1d0113c41600891a6e002e3e580000000000029f300031dc1c008db6c501151f3a01c4e5a4029f29e503a1cc1c04cbbc56061cfa92079366eb093121470af1e9dd0cd4b0b80eddb5a5110698f413528a7d15bd4a77184b18a91af595681dc1007c20ab3a0023b3320226d5b8ad2a170dc82d75116f30eda3be1216edae1050db240ea447510d1242250b98abbb0a39a3fa08f0eb1907bf910706a595c505a5193b04b8cbaa03e4ecdc03242d160278ac3d01e48a340164972800f6b32f00a02e070059981100284108000b18f9000000000003c646001ccb780047dfc10083f32c00d105bc012e077d019d1854021b086902a9f7a30347c61b03f583c604b330a0057eacc8065c3807074572ad083c7ca2094265d30a583e380b79c6040ca80d2c0de643830f2f19531084ae7d11e812f2135726d21216ed81),(mUE.d8m 24 151 0x57c3b45865b2595c755a51e65b46495c39875d2ba05e1c9b5f0c9f5ffb8b60e99661d6b062c30e63aead6499a9658410666dc96756f7683f8169279c6a0f156af63d6bdcbe6cc2c66da8446e8d406f71bd7055a671392e71f0a6721c5172ff1d73e15274c32775a45876853577656978454a79248d7a03617a61787ae1bd7bbfbf7c9d5b7d7a7f7e574a7f337b800f8180eb2281c63e82a125837bab8455cf852f9286092e86e25687bb258893b8896c0c8a43db8b1b898bf2fb8cca2e8da0ec8e77a48f4df690242a90fa3991cff992a59d937aff94506595257895fa6296cee997a38f98780b994c5a9a20899af45f9bc8469c9be19d6f8b9e42e69f16299fe97ea0bc82a18f73a2623fa334e6a40799a4da1aa5ac83a67edaa7510ca82338a8f51da9c709aa9904ab6a9eac3c58ad0ddaaddf79aeb0bfaf8238b0536db12484b1f588b2c6beb397aab46874b53948b609fab6da9bb7ab3bb87baeb94c24ba1c51baeca5bbbcf5bc8d34bd5d15be2d2dbefcecbfccefc09ce7c16c80c23c18c30bebc3db39c4aaf5c57a5cc64987c718b5c7e851c8b767c98660ca5558cb2444cbf345ccc1fbcd90dbce5f85cf2e44cffce3d0cb58d199f0d267efd33658d404cad4d30cd5a0e3d66f03d73d35d80addd8d8e6d9a6e5da749fdb4270dc9653 0x4001000170da7d462715ac06fc000cac00000080020002e1b4fa8c4e2b580df800196800000100040005c369f5189c56b01bf00032e00000020008000b66d3ea3138ad60382000662000000400100016cd87d462715ac0704000cc800000080020002d9b0f88c4e2b582e0800199800000100040005b361f1189c56b05c100033400000020008000b46c3e23138ad60b8600066e0000004001000168d87c462715ac170c000ce000000080020002d1acf88c4e2b582e180019d8000001000400059359f1189c56b05c300033c00000060006f80b26b3e23138ad60b89bd967c000000c000df4164d67c462715ac1713798cfc0000018001bf82c9acf68c4e2b584e26efda0800000300037f058359ed169c56b09c4dd9b4300000060007000b06a3da2d38ad6138dba7688000000c000e04160d47b45a715ac271b734d1c0000018001c182b9a8f68b4e2b584e36e39a40000003000383057351ed169c56b09c6dc134b00000060007080ae693da2d38ae61391b76698000000c000e18158d27a45a715cc27236d6d3c0000018001c382b1a4f48b4e2b986e46d7da80000003000388056349e9169c5730dc8da9b5300000060007100aa693d22d38ae61b95b486a8000000c000e28154d07a45a715cc372b67ad540000018001c582a9a0f48b4e2b986e56cc5ac000000300038c055341e9169c5730dccd9335900000060007180a8683ca2d38ae61b99b1b6b8000000c000e38150ce79452715cc4733620d780000018001c782999cf28a4e2b988e66c1db0000000300038f053339e5149c57311ccd82b6000000060007200a6673ca2938ae6239dafa6be800000c000e44150ce7945a715ec473b5e0d780000018001c882a1a0f48b4e2bd88e76b95ae5000003000392054341e9169c57b15d0d6db5b60000060007260a8683d22d3aaf62ba1ad06b4000000c000e50150d07a45a755ec574b58cd630000018001ca82a1a0f48b4eac18ce96aedabb000003000396054341e9189d58319d2d58b56200000600072c0a8683d2313ab0633a9aa76a9c00000c000e5c150d07a4627560c6753546d518000018001cb82a9a0f68c4f2c18cea6a75a9d000003000398055349ed189e58b1dd4d49b5260000060007320aa693da313cb163bada896a2400000c000e68154d27b46a7962c775b4fed3f8000018001cd82a9a4f68d4f2c58eeb69d5a7500000300039c055349ed1a9f58b21d8d3634d800000600073a0aa693da353eb2643b1a62698800000c000e74154d27c46a7d64c876b4b0d2c0000018001cf02b1a8f88d4fac992ed693da4f00000300039f056351f11c9f59325dad22b48a0000060007400ac6a3e2393eb364bb9a3c68f000000c000e84158d47c4728166c9773466d198000018001d102b1a8f88e502cd94ee68a9a2a0000030003a3056351f51ca059b29ded1034400000060007480ac6a3ea3940b3653bda17685c00000c000e90158d47d47a8168ca77b41cd070000018001d282b9acfa8f50ad196f06815a050000030003a6057359f51ea15a32de0cfe33f800000600074e0ae6b3ea3d42b465bc59f467d000000c000ea015cd67d47a856acb78b3d6cf58000018001d482b9acfc8f50ad598f167899e20000030003aa057359f920a25ab31e4cecb3b20000060007560ae6b3f24144b5663c99d1674400000c000eb415cd87e482896acd793390ce40000018001d782c1b0fc90512d99af367019c00000030003b0058361f920a25b335e6cdbb36e0000060007640b06c3f24146b666bcd9af66bc00000c000ed0160d87f4828d6cce7a334ecd38000018001db02c1b0fe9151add9cf4667d99f0000030003b7058361fd22a35bb39eaccbb32e0000060007720b06c3fa4546b7673d598e663800000c000eec160da7f48a916ecf7ab30ccc30000018001de82c9b4fe91522dd9ef665f997e0000030003be059369fd22a45c33deccbbb2ee0000060007800b26d4024948b8683d996f65bc00000c000f08164da804929170d07bb2cecb38000018001e182c9b50092522e1a0f7657d95f0000030003c505936a0124a55cb41f0cabb2ae00000600078c0b26e402494ab968be1950654000000c000f20164dc8049a9572d17c3290ca40000018001e482c9b9009352ae5a2f965059410000030003cb05a3720526a55d345f2c9cb27200000600079a0b46e40a4d4cba693e593264c800000c000f38168dc8149a9974d27d3256c958000018001e802d1b90293532e9a4fa648d9230000030003d105a3720528a65d34df6c8e32380000060007a40b46f40a514cbb69bed915645400000c000f50168de824a29d76d37db21cc870000018001ea82d1bd049453aeda6fc641d9070000030003d705b37a0928a75db51f8c8032000000060007b00b66f412514ebc6a3f18f963e400000c000f6416cde824aa9d78d47eb1e4c790000018001ed82d9bd0495542f1a8fd63ad8eb0000030003dc05b382092aa85e355fcc7231c80000060007ba0b67041a5550bd6abf98dd637400000c000f7816ce0834aaa17ad57f31acc6b0000018001f002d9c10695542f5acff63418d00000030003e105c3820d2ca95eb59fec64b1920000060007c40b87041a5952bd6b3fd8c3630c00000c000f8c170e0834b2a57cd6803178c5e0000018001f202e1c1069654af9af0062d98b60000030003e505c38a112ca95f35e02c57b15e0000060007cc0b8714225954be6bc058a962a400000c000f9c170e2844baa97ed880b144c510000018001f402e1c50897552fdb102627189c0000030003e905d38a112eaa5fb6204c4b312c0000060007d40ba714225d54bf6c40d890624000000c000fac174e2844baad80d981b112c448000018001f602e9c90a9755b01b303620d8830000030003ed05d3921530ab6036608c3eb0fa0000060007dc0ba7242a6156c06d41187761dc00000c000fbc174e4854c2ad80da82b0e2c388000018001f802e9c90a9855b05b50561ad86b0000030003f005e3921530ac60b6a0ac32b0ca0000060007e20bc724326158c16dc1985f617c00000c000fc8178e4864cab182db8330b2c2c8000018001f982f1cd0c9956309b70661518540000030003f305e39a1932ac613720ec27309c0000060007e80bc73432655ac26e41d848612000000c000fd4178e6864cab584dc843084c210000018001fa82f1cd0c9956b0db90860f583d0000030003f605f39a1d34ad61b7610c1bb06e0000060007ec0be7343a695ac36ec2583260c800000c000fdc17ce6874d2b986dd84b058c160000018001fc02f9d10e9a5730dbd0a60998260000030003f805f3a21d34ae6237a14c10b0420000060007f20be7443a695cc46f42981c607000000c000fe417ce8874dab988de85b02cc0b0000018001fc82f9d1109b57b11bf0b60458110000030003fa0603a22136af62b7e18c05b0160000060007f40c0744426d5ec56fc31806601800000c000fec180ea884dabd8ae0863002c008000018001fd8301d5109b57b15c10d5ff17fc0000030003fb0603aa2138b0633821abfb2fec0000060007f80c0754427160c6704397f15fc400000c000ff0180ea894e2c18ce1872fd8bf60000018001fe0301d5129c58319c30e5f9d7e70000030003fd0613aa2538b0633861ebf12fc40000060007fa0c27544a7162c77143d7dd5f7400000c000ff4184ec894eac58ee2882fb0bec0000018001ff0309d9129d58b1dc5105f4d7d30000030003fe0613b2253ab163b8a20be72f9c0000060007fc0c2764527562c871c457c95f2400000c000ff8184ec8a4eac990e388af88be20000018001ff0309d9149d59321c7125efd7bf0000030003ff0623b2293cb26439224bdd2f740000060007fe0c4764527964c9724497b65ed800008bffeffc188ee8a4f2c992e489af62bd88000117ff9ff8311dd149e59b25c9135eb17ac000022ffebff0623ba2d3cb364b9628bd3af4e000045ffc7fe0c47745a7966c972c517a35e8c00008bff6ffc188ee8b4facd94e58a2f3cbcf0000117fe9ff8311dd169f59b29cd155e657990000030004000633ba2d3eb36539a2abcaaf2a0000060008000c67845a7d68ca734557905e4000000c00100018cf08c4fad196e68b2f16bc58000018002000319e1189f5a32dcf165e1d7870000030004000633c23140b465b9e2ebc12f040000060008000c678462816acb73c5d77b5dec0000),(mUE.d8m 4 4 0xfedcba9876543210fedcba9876542210fedcba9776543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba987654321000 0x999999999999999988888888888888887777777777777777666666666666666655555555555555554444444444444444333333333333333322222222222222221111111111111111000000000000000000)⟩,⟨[mUv 0x1f2e210a0cda24893cd440058001,
mUv 0x200a65ecd4cbbd612753b00cc02e,
mUv 0x22d84be8549a620d1592641f406f,
mUv 0x7d650811591c764fa51051402160fc,
mUv 0x7e251a0678046f81140010ec224112,
mUv 0x7e252c0678046e27780010d0230118,
mUv 0x7e253e0678046cd8340010b0240120,
mUv 0x7e254e0678046b92fc001090250128,
mUv 0x80a56608dc146a577d035060286137,
mUv 0x85251c12e52c682c60f6901430014b,
mUv 0x31a4e4252f8c5e62888b0ee43e2195,
mUv 0x13c259a51d57c40787042470863c264,
mUv 0x137ead483047c032e08000090a4638f,
mUv 0x133ed6e5891939e93f4000090d62601,
mUv 0x136f00e693b6348a38c00009110c76b,
mUv 0x13ab34e6e8e72e4ad3800009149c929,
mUv 0x13d735ec957627e4f98000091868ad3,
mUv 0x1413740aa5e71f15bf8000091b3cca2,
mUv 0x143b9044b4559799710000091c2addf,
mUv 0x145799e0678013aee88000091c4ce26],(entry 1 0x0),0⟩,⟨[mUv 0x12002654067805b516f4001df4000000,
mUv 0x120027c691e125926210001df411403a,
mUv 0x127ceade1615fd3fefcc001df41e809b,
mUv 0x127d6b7619902d336114001df422c0ff,
mUv 0x1280abf210170d2500fc001df42a412f,
mUv 0x12856c441a00051b5700001df4314169,
mUv 0x136c2cbe1a46750ca82c001df4366196,
mUv 0x136b6d341a8534fdc484001df43be1c6,
mUv 0x136aedac1aca5ceeb374001df44001eb,
mUv 0x136a2dfa0e8e64e374f4001df443c200,
mUv 0x1368ee5a257e74da4b24001df452a22a,
mUv 0x13652eba308664c58fdc001df45b82a5,
mUv 0x135c6f741b8224ab3840001df460c2e6,
mUv 0x135b300218eb3c9fe19c001df464c307,
mUv 0x1359b0cc733694914cdc001df485433a,
mUv 0x1356b24a4888c459b95c001df496242d,
mUv 0x1356726c0ac19434acfc001df497e4b6,
mUv 0x1354f328804c542d3484001df4ae84cb,
mUv 0x1353f3f40b6ec3ebe71c001df4afa577,
mUv 0x1353349a7e5f43e39a18001df4d0c5a7,
mUv 0x135335460b569ba28608001df4d2668d,
mUv 0x1353356e7c981399aa00001df4e726a3,
mUv 0x13547674104b3b5b23f0001df4e86739,
mUv 0x1354b6a48afd834f3824001df50c2762,
mUv 0x1355b7b6889e6b043004001df51e2872,
mUv 0x1356f89863310abe0d54001df52928fc,
mUv 0x1357392c3c1e7a8a04c4001df5328952,
mUv 0x1357799400311a5f80f8001df53769ba,
mUv 0x1357b9b01e607256f01c001df5458a0d,
mUv 0x1357b6661f674a42e4d0001df54b0a39,
mUv 0x1357b6c8202dca323694001df54e2a5d,
mUv 0x1357f72c183ada1bb8dc001df551aa7a,
mUv 0x135838124eecf20af468001df558aa96],(mUE.d8m 2 4 0x3a43a9550000ffffe55554fffff9555553ffeaaaaa503ffaa40fea543fa8 0x888877777766666666666666666555555555555555555554444444444444444444444433333333333333333333332222222222222111111111110000000),0⟩,⟨[mUv 0x199a067804e35474000b9c000000,
mUv 0x7c9f8011ba948ce65c7187b01e809b,
mUv 0x30a0121af3ac83e0f86286dc25e0ff,
mUv 0x31215221e5947637b44d85c432c152,
mUv 0x3221f41b4af46511a438c47439c1a3,
mUv 0x13fa2c61978cc571c242a43444001df,
mUv 0x13ea49e5b01244a80f400426862e21e,
mUv 0x138e77671a06c1cf56c00000492c326,
mUv 0x1362a7e72f413e3bb84000004afa4a5,
mUv 0x133ad3074f36ba98814000004da65a7,
mUv 0x1366e9c825ed36e0b340000050886e0,
mUv 0x138f1147ce09b2aecf000000521c854,
mUv 0x13b3322803402ea12340000054ba923,
mUv 0x13d3080836f3aa6cca8000005612a71,
mUv 0x13e733686adda60ee68000005868b1c,
mUv 0x13ff5aa8a41c2185ea00000059f0c56,
mUv 0x14237da8ecda1cc72ac000005b90d2a,
mUv 0x14439707663497b48bc000005cf6de1,
mUv 0x1453a9a623561335078000005e46eb6],(mUE.d8m 4 1 0x2222111110000000ffffffffeeeeeeeeeedddddddddddcccccccccccbbbbbbbbbbbbaaaaaaaaaaaaaa99999999999999888888888888888777777777777777766666666666666555544443333322221110 0x3fffc000000000000000000000000000000000000),0⟩,⟨[mUv 0x1200241c067805bcb7e4001c68000000,
mUv 0x127ca6f613aea557117d8b18f41e809b,
mUv 0x127d274e17cbb54c74e40018b022c0ff,
mUv 0x1280680c17f3c53f72980018b02d212f,
mUv 0x136c289a18264d324b140018b032c177,
mUv 0x136ba924185ff52501300018b038c1a3,
mUv 0x136b29ae1897b5178b4c0018b03d61ce,
mUv 0x1369aa0821fe0509f0cc0018b04541f7,
mUv 0x1367ab1218e05cf78e900018b052a262,
mUv 0x1358ec00614d44e9e8980018b06742a5,
mUv 0x13436cf85ad1a4b7e0f40018b0854348,
mUv 0x13422f487d2fbc894e340018b0a4a463,
mUv 0x13407050883e1c4907780018b0cba532,
mUv 0x1342b21e8a4614027eec0018b0e48666,
mUv 0x134473c28b9fd3ba4f1c0018b10c2739,
mUv 0x134575388c50d370bc500018b121c872,
mUv 0x134776888c153325f9200018b1458923,
mUv 0x1348b2ec8a9612da48080018b159aa4e,
mUv 0x134ef50287601a8e363c0018b1684ad5,
mUv 0x134ff6d282497a423d300018b1868b5c,
mUv 0x1350f85a7a5689f6f4440018b1944c56,
mUv 0x1351f8ae067801ac45580018b1972cb9],(mUE.d8m 4 1 0x54444433333332222222111111111000000000ffffffffffeeeeeeeeeeeddddddddddddcccccccccccccbbbbbbbbbbbbbaaaaaaaaaa9999999999988877776665554443332221110 0xfffffffffc00000000000000000000000000),0⟩,[mUv 0x23d03821e4cd0a954d96ec080001,
mUv 0x24164b1084a79984001228128050,
mUv 0x8565362d2224724ad80012282e6104,
mUv 0x16a67e02e87c44b49b00012283fa1c1,
mUv 0x1426ad29016cc237e0400122871e28f,
mUv 0x13e6ec642b283c287ec0012289c447c,
mUv 0x1427154dcc41b84f8d0001228e28555,
mUv 0x146743aa1855af250c80012291a87b8,
mUv 0x14ef6d091c16a7e70b40012294a8929,
mUv 0x151f71ab1384a16285c00122964aa9a,
mUv 0x152b8ca631889a6ede80012297fab5c,
mUv 0x15439f860c3b9699ad80012298e6c32,
mUv 0x1543a3e0678012d0d480012298fec7f],⟨⟨112,(mUE.d8m 32 5 0x937f1d1acd0c3faa3a14e1d739e2ae66859210ac1e93d63afbbd8741112636904b1c6e95ad119fdc2d775a12c8ca26e77781afd9391acf7307cbc679dff1e8bcc08bf32fa77b178f9472ae998525004978eb8b756f4e066f68dc600a654772b862a39c1360e692806009af8b5f2de06e5ebe35535e05d9775d48692f5c85bee45bbdc15a5af048115a1d36f65948bb6b5875442557a2cf4556d15af55600e55e55316cb35462ef2753956af452c8de5751fd47925132a4eb5068f4ac4fa035224ed864a04e11817c4d4b8a104c867cba4bc257db4aff19d94a3cc11e497b4c1648bab93347fb06e8473c33ae467e3e0045c1245e4504e54944497f47438ef0e342d538a941623b1e40a030193fdf0ed83f1ed5b53e5f830f3da115483ce38ac73c26e1f63b6b19423ab02f1e39f621fd393cf05a388498b037cd19813716714e36609ea035aba00134f773fe3444192933918e1732dfd15f322ee19c317ebd6d30cf63723020d2522f7308b22ec6053f2e19c6a62d6e4b972cc392c72c199aeb2b7062bf2ac7e8fd2a202c6629792bbb28d2e5c2282d59422788850526e467d82641008c259e4df124fc4edf245b022b23ba66af231a7b4a227b3ed821dcb03d213eca53 0x1173148394a418c4210821084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421084210842108421),(mUE.affine 114 24 21 18 20 0 0x1dd4b94090aab07a4de2b2347d8 0x29d9322d10271009c402710 0xd23fe03f31355826696297860c827cf87b72880f5811487537b6478e514913ba842878717b9a096bd00000659584739c2dc001928409728010fc0000001614053380b76c11ba0192f91fd3f266782ce9a3359d39b764001c464504c88452cb8590ec5f52065954000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100001000010000100000)⟩,(entry 6 0x279658e38e18617df75d6db6596575d75555534d34d34513cd2c91c71c71c51451451451451451451451451451451451451430c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c1041041041041041)⟩,⟨⟨42,(entry 36 0xe251771a58a24b3cb37a492fe6d76c8fa44075e5b424a7395e7878715cdddfa6f394d58f6d2a048dd6b2de84eb676b2c13263e9b509f60a317ab55c1b7218857fba5e5a543658f2d4fa907a114b933b6854705bc188423bff9a13d679f4d238ae6b5d7342ab8a3f3051893d32ca87306228efbe9a425c99c1dc22e17c4d620365aea71dc5a185f1bace568619bde19ef180f8584e167fdb9861520e60a113ea4095a12d559ae211cf2978d10d7aa20d0ff9a798c0f2763bcc0e69b037a0db57e501),(mUE.d8m 4 19 0x99999999999999999999999999999999999999999998 0x9497106449f3253d9987ad54f50e5e8e43cf57799ccf29d5e4023c32277c80ee579d905baab8746cae6685c7eeb83a86ea04d8fada831b3a6a648e2c301d775dad16f56364a3e113572a464643e6c7e098e7529a5242f7465488893180f7cd192d42625833e10347d)⟩,(entry 9 0x4fa10f67910482412090482411f8fc7a3b1d8e46e351a8cc6631188bc5e2d158a44e25118843e1d0d85c260d0380c0603)⟩,⟨⟨69,(entry 36 0xd13f03b62bd38dfad6af6fce3e7a6279387e9da6e5a51985eabdab935ef43b88ea284ed28a24b3cb386471dcde83d264ce481d1b30757fdd6c1397df5bc7e37c198daef7a492fe6d78839611276c8fa4407518a93f3737260ab171d599cb67042206336eb7cf2d16d36257e86bbd539286a4c589c868e35de5667825ac706628944ab64d61b6fb638abd38a624646a8161082fc4c5fd0bc8b55e9f980035d746d27a5c4f1a0325b2fd19075a15e9d7e590162d9b57f21a97756e8330f855e3024a754e2dd43e53e74d02052f04085851fdc8cda510f90dea5025a9b7b4f3fad5e04e5ddfce04d7ffd0b34ca62713f4bcfc4efe4afd099c84962326be47d5198934654e1ff544e125d3b43790811741721a5a73f82cf70f3d10fd2423ac38cff73811b9f09351458b573175b2a572d71ccb6528ee4b3e023d369709),(mUE.affine 71 16 23 18 20 0 0x425c4975f682d512e5775dc8347d8 0x130b01cc68659019642db40 0xcb2006590000000000000000065900cb200a28204a7c005ff0000000d8a01b140289e03628043b20513c05ec606c50079da08764094ee0a278000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001210214204163061840819eb11b95a1cdaa1e1fa1eff11f78f1f27b1e0b51bbe417988a00000)⟩,(mUE.d8m 4 5 0x6c4e840c840eca86420ca86420eca86420eca86420eca86420eca862ea62c6e6c00c20 0x272946318c21083def7bdef7b9ce739ce6b5ad6b5ad6318c6318c5ad6b5ad6b5294a529294a50839cc628c40)⟩,⟨⟨44,(entry 37 0x1c4a2ee34aa6279387e4cefd33c4e3d0be6c8703a95f12776b3d19b3b6aa6316ed8bacae570b0ca6ba484e6368740229f1a6f1cf808d91d66ec9ebc4c30e09c38115a36fa28c99df8a75844abb1b521e8c60c0e8daa970130625548b222c6f17c8f144426e228950b0451844f4a1b6c2014e758c0f0d84a41871d2ee57c36219a26419e29c3b30c705818605fc85dfd02e29746081646cb0530ac35d7148534cbac1c286f0e05013a4b4313099df837484be1f3a942599135d812ac17ff6094b5a67c04a3056328250304cd01276fb03c),(mUE.d8m 4 19 0x9999999999999999999999999999999999999999999998 0x2525c45ee58842d0f4d21c29430ff85359089660c4ac0c607fb74fb28dedc63c80475f34e52fdbbb9b57b66662ec301d71432b6945154497ac1195f206cc3ba966d8ecc8ce16f6e29f624bfd0881b8f07a1a17a2c40049da076680c0de147242402840b2077a00e57c1b770347d)⟩,(mUE.d8m 4 5 0xee977775553333111fffddddbb9999775533311111111 0x138842108421084210842100000000000000000000000000000000000)⟩,⟨[mUv 0x1200241c067805bcb7e4001c68000000,
mUv 0x127ce8e61e2e8d4eb518001abc1fe09b,
mUv 0x127e29aa18914d3e564c001abc25e107,
mUv 0x12856a0218cfb530ba94001abc2ee152,
mUv 0x12852a86190e5d22f118001abc34618a,
mUv 0x136baade194cdd14f8f4001abc39c1b3,
mUv 0x136aeb88197cc506d360001abc3ee1df,
mUv 0x13696c1c235c6cf88c60001abc4c4200,
mUv 0x1365ec8423b154e5371c001abc560275,
mUv 0x1359adee717084d206e4001abc6cc2c2,
mUv 0x1355b01057c644977ec0001abc8e4372,
mUv 0x1344b0327147b469d7f8001abca4a484,
mUv 0x134571b0861fb42f3e6c001abcc9c532,
mUv 0x1347734a8697d3e95a18001abce0465d,
mUv 0x134874b885d7f3a28760001abd048712,
mUv 0x134ef60083d2035b6698001abd194844,
mUv 0x1350b72080b2ab1476f4001abd2b88e2,
mUv 0x1351f81a908c6ace6138001abd4e2978,
mUv 0x135335de8eaf427ecfd4001abd5daa83,
mUv 0x135437b290a64a2ea1a0001abd6d4afd,
mUv 0x1355388e2575d1cda4c0001abd7c2baf],(mUE.d8m 4 1 0x4433333333222222221111111100000000fffffffffeeeeeeeeeedddddddddddccccccccccccbbbbbbbbbbbaaaaaaaaa9999999999998888777766655544433322211110 0xffffffffc0000000000000000000000000),0⟩⟩
set_option maxHeartbeats 240000000 in
theorem nWS:d06 nWP bp5 nWM:=by
 constructor<;>decide+kernel
def nWN:bpA:=⟨(nVE 25491 903 20 32 20 0x829e882851817da806617f3f07e0d37cd237b8687a2a378bce773e975af0740e0725b67096d6ec016cd6f6adae68cbc66a9064724622715fc6f5d5175ac5c5823555697529794facb4ca7649871464a842f073f7743bdd73820e343f8303672c02a27a00230a31e3ab1929013c9a0e09007c3b00807 10 0x4f94450d3c4bd1a3f8db2c47e10c00200f6591c788270ad2edc6336d1f48ce717b86948b1a43c400 9 0x5bd70000303022140c06c3c1f10084421f0f0703215088300e000303020140c0683a1f0f880401e0e86c3015088300e000383022150c06c3a1e0f87c3e1e0e0682e140802c0c00018140a06030140a050201008030180c04020100402000303022150c8703c201088442200f0703215088300c000383024160c8743e201108842210f8703416088340e000383422160d0703e211088844200f8743216090300e000383424160d87840211188c4421100743416090340e000383424170d87840221188c4622100743416090340e000383424170d87440221108c4621100783417098340e000383424170d07842221188c4622100783417098340e000383426170d87840221188c4622108783617090340e000403826180e07c4223120904823108783617090340e000383826180d87c4423128944a241108038180a03810000403826180e07c4424128944a241108038180a0380e000403828190f08448251389c4c25118843a190a03c10000403c2a190f08848261389c4e26120843c1a0a0381000040382a1a0f0884827140a05026128883c1a0a03c1000040382a1a0f0884827140a05026128883c1a0a03c10000403c2a1a0f88c4c27148a854281308c401b0b0401200048402e1c108904e29158ac562913890421c0b8401200048442e1d10894502a160b0582b14094401c0b8401200048402e1c10898522b168b4582b14094441d0b8441200048442e1d1109c542d170bc5e2d1589c461d0b8401200050483220128a45a2f180c0602e158a0461d0c0441200050483420130a85c30190c86430170a84c200d0481400050483420130a85c30190c86430170a84c200d04814000504c3421138ac5e32198d06832180b450230e8501600058503823150bc66361c0e06e35198bc54240f0541600058543c26168c86a381d0ec76391b0c458260f8581800060584027170cc703b1e8f4783b1c0d05c281005c18000685c4229180d8743d201007e3e1d8d8622a108601a0006860462b198e47c412211086421f0e8662c118641a0007068482d1b0f08244239208e45210f46c2e128681c000787050311d1048c4a269349a4b239047432138701e000807454341f114964f29148a24f259187c361587c2000088805a3921928a2562c164b25629130863a1788424000988c643f2514cb45f3118cc6602d95096401989026000a89c6e452896cc669361b4d86932170a4461c0a02a000c0b07c4e2d99ce0763d1ecf677389a0ba50200b430000d8cc905a351dd0489472411e8b421ecdc5e258d43800100f0aa6c3fa3936a454aad56a64f24d06702d100440014934da8950ad58ad16cb71b8d6662f554923a94c58001d1b938c574c1e3f31 34 0x365fde9e4d97ab173765d39656d96e64447659d4a1ed95fc6d87655f4240d94f7af47651b3ad5d93dd2c4364d2334bd92b01a776484d54cd9172b5a764339b42d9026a6d363dee26fd8ecd38936386f4aed8d6774c3632c0e30d8bf636ab62ce6122d8a7a36cf626e181ad88f41307620b57c7d8764542361a64025d85cb721b613eed62d8429d71360d5788cd827fe1d36069f814d80cde78f5ffc803bd7f1435635f8d235fd7d53116f5f1bf243d7b8abbdf5ea8fc44d79bb6f9b5e344f87d77e563035dbdf91dd7608c86b5d460526d7425ce935ccc7eead723ca10f5c5170f0d704d689b5bd4e512d6e584b5b5b56e48dd6c5d6d235ad77811d6a5cefaf5a56a7d0d6856f2d359d47b84d664b949f5950fa7ed643af19358cc2baed622524b3584615a8d600a47a757bebeafd5dea72db57362cb7d5bc5bd9756ac656fd599c3e0756216e43d576e096755954c63d553b33ff550804c6d5303d13f54799c2dd50c7f3c353ea1726d4e87ad6753597a12d4c430f5752c7c926d49fa2a135235086dd47ad0d7751a13bcdd455bc8d7510c6708d43066aeb50768dbbd40ad01eb4fdfb2c7d3e4f187b4f477af3d3beb46e74eadcadfd39819b574e12a608d371223934d760fd3d349cecf74cd80b89d322204774c389c5dd2fa176af4b97c569d2d1b4fdf4af589b4d2a8f9bf34a51ec2cd27fe667f49acefafd2567bad349069706),⟨226,(mUE.affine 226 8 23 15 14 0 0x4cace994d59320a2a62f344c3a46982c492fd97b1e9326bb2c7171d4a2daa0c5a3308b223f15fc3a2b67ec55aec8a91b714db2a2925cc512a88a012f13ba1a26e3ac4ca648970a712990a24a18c4822088dbba2 0x42689089211242248449088f7c6422441490892112422484490892112422484490892112422484490892112422484490892112422524f 0xa08000d882bcd85e972733502810000000000000000000000000000001592053c10c0324086010c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008a0d5061e23a0bb239f110000),(mUE.affine 226 64 36 30 31 0 0x81f566d0d47c575b3e2fbbd5fc321e4b59cc 0x827673cce6ad8751b4e45883c4e579 0x2d433fead15765db8b08096ceaf5506587cfc7d2835078340cc329a65fe19849bf7a110e57bc7a140c62241a0774801e3aacc81cacd880116fada00000000011b9b000f374b704d74c201205aa5839a7f378a7f4f2a1cbe0c3e4b28e3f4be08f259d3da3ff4681c040a700b51985f0e6eb8326752803b1abf21f891b68a5b060da867fbeb478303b48415d6252202fdc2d56c757786597ed430f8657563bc728a2a00745dbc6ac7eaf46b95fb7235a6e4b0f1443a60e8769c4098cbbc2289594f85c23ecfd083a84dfc05c89e8f88bef80e0c62a8800f8f76f40eb0b44000000000fd780f0335d17305be1a728a5b142f12e70a7c230a47684258ade880bc4900ff891842083694443cbc9e090405a1137a9f4e2aa21c985e02e310d04cf5c1cf43fb6405279e48effd4f13d3b4b72bd939dc60d10b18d5223491d3ec8393ffceffa8b9197492f9e0c5a9284b655906269cc003a5c19d16edf3767e046769fe20efd63c0721c1f6bcc7d30902987da62f4325ae72ab9f1425a3c17ea46872f1c82bbcbacf1c8e5c9be105053346f7f65e0ec5b0abda2d8938f8880237654404009a96872f74c08cd7074216cf278c28313d1046654ae07a352520d1814bc163d4448253eb5983d6ab3206357d3e09cc04140efb933016122b201ebe40e027bc15c02d86d680293a1b00172b06000000000033cc9001f023b009333f6022182d006b035601339bd503446046088f8de0159b30c835607c3080ad1901312e3f82cb0c25067436f10ec6a97a217887bc4b57f1b8a8389e9175a297a3391bb78713bc348f7a712421b45276491642e49e073b49547ed822db985d061ec9f40d1435fd1be26f7d3b5264b67dee92890ace327a34397681cc6276c35521f0c628d59c0b5a7e1714dbe0d6263008d445ae1b507ea24120e50288219c28f902e1e97f8520919b0911ff460ff034781bb451e02fa96dc051285e4088a39fc0e1a4d5816d945c02471cea037fa0e805260c900754a520096459c00aa2b3800a49220004f9670000000000015958005a610801ca199006f0d2801632cf8041cfb600b3c35501daed8204bea7000bb0e4381c61ed2043d416209ed895c17051c7034e6458077ea9f210eb944025e6a69854304610ba366fe199f48f4382285487a61ed0109a796223f368984d96ba38a6f34151661c13e2fe3b358663ac5d0d98f4761ce61f843d49eb2881c22bf8e63139c),(mUE.d8m 24 151 0x5cb1b15d4bf65df3545e9a2f5f408a5fe65a608b9f61307361d4c26278a5631c1063bf0c64618e6503b165a5606646af66e79c67881b68282968c7e869673e6a063a6aa4d06b431f6be1126c7eb86d1bf66db8f86e559a6ef1fd6f8e0a7029b970c53071605571fb587296127330ac73cb2274657074ff8d75998b76336476cd107755fd77669177fff578995479326c79cb887a64657afd437b95ea7c2e6d7cc7047d5f667df7af7e8fd87f28207f65987fc01680580e80eff08187b3821f6b82b6f1834e4483e5b3847d0685143485ab4986425e86d94687703288071b889dc48934ae89cb458a61e58af8ae8b8f218c25828cbbae8d51e08de8008e7dde8f13a68fa942903ed490d44591699d91fed19293f89328fb93bdb294528194e743957be096106f96a4b997392897cd6498617398f5839989589a1d549ab1189b44f79bd8a19c6c7e9d00199d93a29e275f9ebac59f4e2b9fe1dda07534a1088fa19bd3a22f0da2c24da3558ea3e8b4a47be4a50f02a5a220a6354da6c857a75b66a7ee74a8817ca91478a9a733aa3a1daacd1cab6012abf2c7ac85b2ad1852adab37ae3e11aed0a8af6378aff613b088f9b11b85b1ae54b240d8b2d35fb3661bb3f899b48b28b51de0b5b04ab642d4b6d540b76801b7fa7cb88ce8b91f41b9b1a1ba4404bad665bb68c1bbfb33bc8d96bd1fe8bdb242be44a4bed6e5bf6923bffb7ec08dcec1200fc1b261c24478c2d673c368bbc3fb03c48d24c51f19c5b14cc64371c6d537c76757c7f984c88b44c91d7ec9af92ca4152cad35ccb650acbf725cc88dccd1ad0cdac80ce3e69ced005cf61fecff3a3d0851bd11714d1a8add23a0dd2cbe6d35d81d3eed7d480cfd5121ed5a37cd63545d6c6b8d75800d7e94ad87ac4d90c6dd99dabda2edfdac004db514cdbe280dc739cdd053bdd9653de2780deb888dfd6b2 0x100040006b3d2212ca45a319c90002c100000020008000d67a4425948b46339200058400000040010001a8f2884b29168c6724000b100000008002000351e51096522d18ce4800162800000100040006a3ca212ca45a31dc90002c500000020008000d47943a5948b463b9200058c00000040010001a8f2874b29168c772c000b200000008002000351e50e96522d18ee580016480000010004000693ca1d2aa45a31dcb0002cb00000020008000d27843a5548b463b9600059800000040010001a4f0874aa9168c772c000b380000008002000349e10e95522d18ee580016780000010004000683c21d2aa45a31dcb0002d100000020008000d07843a5548b463b9a0005a400000040010001a0f0864aa9168c7734000b500000008002000341dd0c95522d18ee680016a80000010004000683ba192aa45a31dcd0002d500000020008000d0774325548b463b9a0005ac000000400100019cee864aa9168c7734000b600000008002000339dd0c95522d190e680016c80000010004000673ba192aa45a321cf0002db00000020008000ce774325548b46439e0005b8000000400100019cec864aa9168c873c000b780000008002000331d90c95522d190e780016f80000010004000663b21528a45a321cf0002e100000020008000cc7642a5148b46439e0005c40000004001000198ec854a29168c873c000b900000008002000329d90a94522d190e880017280000010004000653aa1528a45a321d10002e700000020008000ca7542a5148b4643a20005d00000004001000194ea854a29168c8744000ba40000008002000329d50a94522d190e880017580000010004000643aa1528a45a321d10002ec00000060006bc0c8754225148b4643a1ae75dc000000c000d78190ea844a29168c874b5b2bbc0000018001af8321d1089451ad190e96b4578800000300035f0633a21128a35a325d2d64af200000060006c20c6744224d46b464ba5ac15e8000000c000d8418ce88449a8d6ac974b572bd40000018001b10319d1089351ad192e96ac57b80000030003620633a21126a35ab25d4d54af800000060006c80c47341a4d46b564ba9aa15f4000000c000d98188e68349a8d6ac9753534bec0000018001b30311cd069351ad592ea6a4d7e800000300036606239a0d26a35a325d4d492fe00000060006ce0c27341a4d46b464ba9a8a600000000c000d9c184e68349a8d6ac9753504c040000018001b48309c9069351ad592ea69ed8180000030003690613920d26a35ab25d6d39b0400000060006d40c0724124d46b564bada6c60c000000c000db0180e48249a8d6ac975b4c8c1c0000018001b60301c9049251ad592eb697584800000300036e06038a0924a35ab25d6d2b30c00000060006de0be714124946b5653ada4e61a000000c000dbc17ce2824928d6aca76348ec3c0000018001b882f9c5049251ad594ec690188000000300037105f38a0924a35ab29d8d1cb1200000060006e40bc7140a4946b5653b1a31626000000c000dc8178e0814928d6aca76345ec540000018001ba02f1c1029251ad594ec68a98b000000300037405e3820524a35ab29d8d11b1800000060006ea0ba7040a4946b5653b5a1c632000000c000ddc174e081492896aca76b42ac6c0000018001bb82e9c1029251ad594ed68398e000000300037805d37a0522a25ab29dad03b1f00000060006f40b86f4024544b5653b5a01642000000c000de8170de8048a896aca76b3f4c880000018001bd82e1bd0091512d594ee67cd92000000300037d05b3720122a25ab29dccf632700000060006fa0b66e4024544b565bb99e6650000000c000df816cdc8048a896acb7733beca80000018001c002d1b8fe91512d596ee676196800000300038205a371fd22a25ab2ddcce932e00000060007040b46d3fa4144b565bbd9cb660000000c000e0c164da7f482896acb77b38accc0000018001c282c9b4fe90512d596ef66f99a0000003000386059369fd20a25ab2ddecdc336000000600070c0b26d3fa4144b565bbd9b266c800000c000e20164da7f482896acb783356cd58000018001c482c9b4fe90512d598f066959a5000003000389059369fd22a25ab31e0ccfb33e0000060007140b26d3fa4544b5663c1999666400000c000e2c164da7f48a8d6ccc78b324cc90000018001c602c9b4fe9151ad998f1663198c00000300038c059369fd22a35b331e2cc3330c00000600071a0b46d4024546b666bc5980660000000c000e38168da8048a8d6ccd7932f4cbd0000018001c782d1b9009151ad99af265d197400000300039005a3720122a35bb35e4cb732dc0000060007200b46e4024948b766bc996865a000000c000e44168dc80492916ece79b2c4cb10000018001c902d1b90092522dd9cf3657195c00000300039305a3720124a45bb39e6cab32ac0000060007260b46e4024948b7673cd951654400000c000e50168dc80492916ece7a3296ca58000018001ca82d1b90292522e19cf4651594500000300039605b3720524a45c33de8c9fb27e00000600072e0b66f40a4d4ab867bd193964e400000c000e5c16cde8149a9570cf7ab268c9a0000018001cc02d9bd029352ae19ef564b992e00000300039905b37a0526a55c33deac9432500000060007340b66f40a4d4ab9683d5923648c00000c000e6c16cde8149a9572d07b323ac8e8000018001ce02d9bd029352ae5a0f6646191800000300039e05b37a0926a55cb41ecc89322400000600073e0b66f4124d4cb9683d990d643400000c000e8416cde824a29972d17bb20ec838000018001d182e1bd0494532e5a2f764099020000030003a505c3820928a65d345eec7e31f800000600074c0b870412514cba68bdd8f763dc00000c000ea0170e0824a29974d17c31e4c790000018001d502e1c10494532e9a2f863b18ec0000030003ab05c3820928a75d349f0c73b1ce00000600075a0b870412514eba693e18e2638800000c000ebc170e0834aa9d76d27cb1b8c6e0000018001d802e1c1069553aeda4f9635d8d70000030003b205c3820d2aa75db49f2c6931a40000060007680b87041a554ebb69be58cd633400000c000ed4170e0834aa9d76d37d3190c640000018001db82e9c50695542eda6fa630d8c30000030003b805d38a0d2aa85e34df4c5f317c0000060007740ba7141a5550bc69be98b962e400000c000eec174e2834aaa178d47db168c5a0000018001de82e9c50696542f1a8fb62bd8af0000030003be05d38a112ca85e351f6c5531540000060007800ba714225950bc6a3f18a5629400000c000f04174e2844b2a178d47e3140c500000018001e182e9c5089654af5aafc626d89b0000030003c405d38a112ca95eb55f8c4b312c00000600078c0ba724225952bd6abf5891624400000c000f1c178e4844b2a57ad57eb118c460000018001e402f1c9089754af5aafd62218880000030003ca05e392112ea95eb59fac41b1060000060007960bc7242a5d52be6b3f987e61f800000c000f30178e4854baa97cd67f30f2c3c8000018001e702f1c90a97552f9acfe61d58750000030003cf05e392152eaa5f359fcc3830e00000060007a00bc7242a5d54be6b3fd86c61b000000c000f48178e4854baa97cd77fb0cec338000018001e982f1c90a97552fdaeff61898620000030003d405e39a1530aa5fb5dfec2f30bc0000060007aa0be7342a6156bf6bc01859616400000c000f5817ce6854c2ad7ed78030aac2a8000018001ec02f9cd0c9855afdb10061418500000030003d905f39a1930ab5fb6202c2630980000060007b40be734326156c06c405847611c00000c000f6c17ce6864c2ad80d880b086c218000018001ee02f9cd0c9855b01b10160fd83f0000030003dd05f39a1932ab6036604c1d30740000060007bc0be734326558c06cc0983660d800000c000f7c17ce8864cab180d9813064c190000018001f002f9d10c9956305b30260b582d0000030003e105f3a21d32ac60b6606c14b0520000060007c40c07443a6558c16d40d825609400000c000f8c180e8874cab182da81b042c108000018001f20301d10e9956305b504607181c0000030003e50603a21d34ad60b6a08c0c30300000060007cc0c07443a695ac26d411814605000000c000f9c180e8874d2b584db823020c080000018001f40301d10e9a56b09b705603180c0000030003e90603a21d34ad6136e0ac0430100000060007d20c07543a695ac26dc15804601000000c000fa8180ea884d2b584db82b000c000000018001f58301d5109a5730db9065ff17fc0000030003ec0613aa2134ae61b720cbfc2ff00000060007d80c2754426d5cc36e4197f45fd000000c000fb4184ea884dab986dc83afe0bf80000018001f70309d5109b5730db9075fb17ec0000030003ef0613aa2136ae61b760ebf42fd00000060007de0c2754426d5cc46ec1d7e45f9000000c000fc0184ea884dabd88dd842fc0bf00000018001f88309d5129b57b11bb085f717dc0000030003f10613b22536af6237610bec2fb00000060007e40c27644a715ec46f4217d45f5000000c000fc8184ec894e2bd88de84afa0be80000018001f98311d9129c57b15bd095f357cd0000030003f40623b22538af62b7a12be4af920000060007e80c47644a7160c56f4297c55f1400000c000fd4188ec894e2c18adf852f82be08000018001fa8311d9129c58315bf0a5ef97be0000030003f60623b22938b062b7e14bdd2f740000060007ec0c4764527560c56fc2d7b65ed800000c000fdc188ee8a4eac18cdf85af66bd98000018001fb8311dd149d58319c10b5ebd7af0000030003f70623ba293ab16338218bd5af560000060007f00c4774527562c6704317a85ea000000c000fe018cee8a4eac58ce0862f48bd20000018001fc8319dd149d58b19c10c5e817a00000030003f90633ba293ab163b861abceaf3a0000060007f20c6774527962c770c357995e6400000c000fe818cee8b4f2c58ee186af2cbcb0000018001fd0319dd169e58b1dc30e5e497920000030003fa0633ba2d3cb263b8a1cbc7af1e0000060007f60c67845a7964c77143978b5e2c00000c000fec18cf08b4f2c990e2872f10bc40000018001fd8319e1169e59321c50f5e117840000030003fc0633c22d3cb26438a1ebc0af020000060007f80c67845a7964c871c3d77d5df400000c000ff0190f08b4fac990e387aef4bbd0000018001fe0321e1169f59b21c7105ddd7770000030003fd0643c2313eb364b8e20bb9aee60000060007fa0c8784627d66c971c417705dc000000c000ff4190f08c4facd92e488aedabb68000018001fe8321e5189f59b25c9115da57690000030003fe0643ca313eb364b9222bb32ecc0000060007fc0c8794627d66c9724457635d8c00000c000ff8190f28c502d194e4892ebebaf8000018001ff0321e518a05a329cb125d7175c0000030003fe0643ca3140b46539624bacaeb20000060007fc0ca7946a8168ca72c4d7555d5400000c000ffc194f28d502d194e589aea4ba90000018001ff8329e51aa05a329cb135d3d74f000022fffbff0653ca3540b465b9a26ba62e98000045fff7fe0ca7946a816acb734517495d2400008bffcffc194f48d502d596e68a2e8aba28000117ff5ff8329e91aa15ab2dcd145d09742000022ffebff0653d23542b565b9a2ab9fae7e000045ffc7fe0ca7a46a856acb73c5573c5cf000008bff6ffc194f48d50ad598e78aae72b9c8000117fe9ff8329e91ca15ab31cf155cd9736000022ffcbff0653d23942b66639e2cb992e640000060008000cc7a472856ccc73c5972f5cbc00000c001000198f48e50ad998e88b2e58b960000018002000331e91ca25b331d1175ca57290000030004000663d23944b666ba22eb932e4c0000060008000cc7b472896ccd7445d7205c800000),(mUE.d8m 4 4 0x10fedcba9876543210fedcba9876543210fedcba9866543210fedcba9776543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba987654321000 0xeeddddddddddddddddccccccccccccccccbbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaa999999999999999988888888888888887777777777777777666666666666666655555555555555554444444444444444333333333333333322222222222222221111111111111111000000000000000000)⟩,⟨[mUv 0x119e99a99b09bdd8b04000090d6252a,
mUv 0x11dee1070fc3b7c39c40000910a470b,
mUv 0x121aad08737f3284f2800009134a8b3,
mUv 0x12370accb35e2c6c05c000091702a67,
mUv 0x12b3592dd97ba458ae0000091aeec2e,
mUv 0x12d77fc7e3401bef2f8000091c38dac,
mUv 0x12d79325273b974e2b0000091de2e78,
⟨(both ⟨0,27173144,21928700⟩ ⟨456644,26716500,21472056⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8218,0,0,0,0,[]⟩,
⟨(both ⟨0,27256940,21585931⟩ ⟨650017,26606923,20935914⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8219,0,0,0,0,[]⟩,
⟨(both ⟨0,27325862,21311043⟩ ⟨804744,26521118,20506299⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8220,0,0,0,0,[]⟩,
⟨(both ⟨0,27382693,21089131⟩ ⟨929521,26453172,20159610⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8221,0,0,0,0,[]⟩,
⟨(both ⟨0,27430002,20907248⟩ ⟨1031623,26398379,19875625⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8222,0,0,0,0,[]⟩,
⟨(both ⟨0,27469885,20756533⟩ ⟨1116342,26353543,19640191⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8223,0,0,0,0,[]⟩,
⟨(both ⟨0,27503838,20630175⟩ ⟨1187498,26316340,19442677⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8224,0,0,0,0,[]⟩,
⟨(both ⟨0,27532783,20522910⟩ ⟨1247690,26285093,19275220⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8225,0,0,0,0,[]⟩,
⟨(both ⟨0,27557938,20431697⟩ ⟨1299277,26258661,19132420⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8226,0,0,0,0,[]⟩,
⟨(both ⟨0,27579754,20352929⟩ ⟨1343747,26236007,19009182⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8227,0,0,0,0,[]⟩,
⟨(both ⟨0,27598959,20284781⟩ ⟨1382480,26216479,18902301⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8228,0,0,0,0,[]⟩,
⟨(both ⟨0,27615795,20225039⟩ ⟨1416325,26199470,18808714⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8229,0,0,0,0,[]⟩,
⟨(both ⟨0,27630692,20172638⟩ ⟨1446084,26184608,18726554⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8230,0,0,0,0,[]⟩,
⟨(both ⟨0,27658711,20087242⟩ ⟨1498971,26159740,18588271⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8232,0,0,0,0,[]⟩,
⟨(both ⟨0,27632608,20017664⟩ ⟨1555825,26076783,18461839⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8234,0,0,0,0,[]⟩,
⟨(both ⟨0,27489103,20015679⟩ ⟨1631641,25857462,18384038⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8235,0,0,0,0,[]⟩,
⟨(both ⟨0,27146116,20012366⟩ ⟨1817184,25328932,18195182⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8236,0,0,0,0,[]⟩,
⟨(both ⟨0,26968098,19800379⟩ ⟨2075867,24892231,17724512⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8237,0,0,0,0,[]⟩,
⟨(both ⟨0,27085863,19336427⟩ ⟨2354678,24731185,16981749⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8238,0,0,0,0,[]⟩],(entry 1 0x0),0⟩,⟨[mUv 0x1201e65409b8cdb51738001df4002000,
mUv 0x120467324eb92db1c414001df407a002,
mUv 0x120668c44d35ed8a2664001df40cc03f,
mUv 0x12076ad446f12d616528001df4138070,
mUv 0x12082afa1196e53cdac8001df41f40ea,
mUv 0x120aec1235aef534035c001df42d6101,
mUv 0x121dec2c07535d19625c001df42ec173,
mUv 0x12476c4c49b955159514001df43d0182,
mUv 0x132f6d7280a42cf110c4001df45da1f0,
mUv 0x13332f50748b14b077b0001df472c2f8,
mUv 0x133670c84a03b4785ccc001df4908397,
mUv 0x1337b1b28cd834528d9c001df4a84492,
mUv 0x1339734a1842fc0a37f8001df4ac054b,
mUv 0x1339738a098903fe5a0c001df4ae6561,
mUv 0x133ab3a48b1b33f91098001df4d0057b,
mUv 0x133c7502785e43b18e50001df4e2e68c,
mUv 0x1346f61604eb5371e0f8001df4e42720,
mUv 0x1346f62883fd8b6de82c001df507a734,
mUv 0x1348b7364424f328a17c001df50f8847,
mUv 0x1349f7ac1921fb06f170001df512e881,
mUv 0x1349f2e8731312f6fe00001df521089e,
mUv 0x134b73200d211abc49b0001df5224909,
mUv 0x134b74e880d3dab28d1c001df5370921,
mUv 0x134cf53200cbea699884001df53849c1,
mUv 0x134cf6224b171a647580001df54b6a0e,
mUv 0x134df6fc4e038a3f6aa4001df5528a5f,
mUv 0x134eb7a8368cd213c9a4001df5586a9e],(mUE.d8m 4 1 0xaaaa99998888876666666665444444444332222221111111111110ffffffffffffeeeeeeeeeeeeeeedcccbbbbbbbbbbbbbbbbbaaaaaaaaa999999999999999988888888888888888887777777777765555555544330 0x7ffffffffffffe00000000000000000000000000000),0⟩,⟨[mUv 0x151964067804e62c94000bc8000000,
mUv 0x6920344db0f492862455082038a0f3,
mUv 0x111232285af446d693c09c52c68a1c9,
mUv 0x112252e720c142be854004054988354,
mUv 0x115e86885ef5bf39a04000004c8a4ca,
mUv 0x119ebbe8aa8dbb0f7a8000004e8664f,
mUv 0x11d2eb68e823b6b8f5800000517475e,
mUv 0x120ab429172a323c79800000541c8c8,
mUv 0x123eeb0933c0ad9fa480000055eca1d,
mUv 0x126b1c493bae28ea18c00000585eb00,
mUv 0x127f4b0a045fa427b84000005a40c35,
mUv 0x12a76fc911fe9ee6528000005bbcd2d,
mUv 0x12c39109ee051a128dc000005de2de6,
mUv 0x12eba3c6366e948f25c000005ea2efd,
⟨(both ⟨0,26215162,21848247⟩ ⟨900002,25315160,20948245⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8217,0,0,0,0,[]⟩],(entry 4 0xdddddcccccccccbbbbbbbbbbaaaaaaaaaaaaa99999999999999988888888888888888777777777777777777666666666666666666665555555555555555555555444444444444444444444444333333333333333333333332222222222222222222222222222222111111111111111111ee0),0⟩,⟨[mUv 0x1203e41c067805bcc784001c70000000,
mUv 0x123ce6ea20747d59eeb98b195820c09b,
mUv 0x125068465be19d4a13980018b03a410d,
mUv 0x1322a946860ce51d4b840018b06001de,
mUv 0x1325ebca8d28c4da86140018b08ee30a,
mUv 0x13286e2294fc2c93df800018b0ac0484,
mUv 0x132b70509548d448d9ac0018b0d38573,
mUv 0x132db23e9d2573fd58640018b0f6a6ad,
mUv 0x133034089bb443ad4e500018b11907f6,
mUv 0x13322ee89814d35d654c0018b130c8d7,
mUv 0x133331a29f027b0eccf00018b154c9b8,
mUv 0x133634009dbb2abe8fd00018b165cab0,
mUv 0x1337b6309eef8a6b42e00018b186ab3e,
mUv 0x133937fa92c3ba15bb280018b195cc52,
mUv 0x133ab8741d0519c348a00018b19accc8],(entry 4 0xeeddddddddcccccccccccbbbbbbbbbbbbaaaaaaaaaaaaa999999999999998888888888888888777777777777777777666666666666666666655555555555555555555544444444444444444444443333333333333333333333322222222222222221111110),0⟩,[mUv 0x11be88884760c5109180012286341dd,
mUv 0x1222b02b836d400d5ac001228a5035f,
mUv 0x1266fb085d6638aebc0001228d62581,
mUv 0x12b2d2c91dccb29cc840012290c2720,
mUv 0x12f731aff5e82c508040012294be8b8,
mUv 0x137b59a6935fa2972bc0012295f8a9a,
mUv 0x137f86cb66021e181c400122985cb1b,
mUv 0x13b79b26909a17cc6000012298fec34,
mUv 0x13bb9f21154e14324d0001229924c83,
⟨(both ⟨0,29443940,20927187⟩ ⟨252884,29191056,20674303⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8240,0,0,0,0,[]⟩,
⟨(both ⟨0,29350550,20884242⟩ ⟨292516,29058034,20591726⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8242,0,0,0,0,[]⟩,
⟨(both ⟨0,29248191,20873249⟩ ⟨331756,28916435,20541493⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8243,0,0,0,0,[]⟩,
⟨(both ⟨0,29070017,20858468⟩ ⟨407285,28662732,20451183⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8244,0,0,0,0,[]⟩,
⟨(both ⟨0,28728492,20830307⟩ ⟨554085,28174407,20276222⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8245,0,0,0,0,[]⟩,
⟨(both ⟨0,28072075,20778559⟩ ⟨846790,27225285,19931769⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8246,0,0,0,0,[]⟩,
⟨(both ⟨0,27535489,20493548⟩ ⟨1266993,26268496,19226555⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8247,0,0,0,0,[]⟩],⟨⟨47,(entry 36 0xfdf861021ef75258c2dc8d91d95cc6a39abbba3ea3ad1ab0a7f6229b342f4bd8baef5abd7d16f18087141bdef0663514aab5c195299152faee94b4ad49219b4396b52093d2cd7f453780d807c327ce952d2e4dc91b42ac29b8e727abf1fe02525a855f231313594215b48b091fec5c87a1ed6cf3791def75aa41d2fdf8181c924b5c619f67b84417d51976e169d899d0162732dcd15f7801ff15ab4327d1559a398c1529fe5a314f479e7e14b85236a1474351881426e91e613ce6d5d01368f4ff612f3efb7e126c33b7c11ce14d961114eed11103d47ffc),(entry 23 0x4b8bd9969ab32bfce654504ca14d992f13323716640c84c72ea98c3a73142f261e9a4c273b981da32fcfda5eb554bb6ed97297f2dc0825a5c0cb26e29604872b80565602c4aa30c95106329c8e252f584a4d99947dbec7eb36cddd3018e5992f7ae25b7d6cb0862159c852a30a052040c9e9a69309ca243d544422d87dee38e2ef1188f1027ac8437be20347d8)⟩,(entry 6 0x34d34d2cb2cb2492492471c71c51450c30c1041041073c6fb6ba6796385f75b65755344f)⟩,⟨⟨92,(mUE.d8m 32 4 0xae2e28350aba6af4ff738768c482b47a8457e86048c274881148f77cdd823eea96021c195501fd1819a8d631d21dce8e9201a3c54aaa1a530b85d352c8b6fac98e01354651e8f67e1d42bb64e88c96feba6024168cd44c1864dc30c13dd30d0a1b76b200fa204119dcab3da4c273bd3baaf803ed95d00c5582a775c9713916d462afc8f4554065dc4a00623b3f78334736a8156a2e5119cf2760dd7a21ae04b51c32656a17c8ab4e13817d8a0f5b4c880c204e9b08f8c61705e4053702e16634fff04acefd101be4faf2bcc7f8de56c1f6d2b12ff4cf9544f2d4cdfdf0e22806eef771b0ed147addeb3914f0e96512c1e8311699e7004319e5d28be1e4a7e4d0e3804206e25b97dde139daede01b0007defefc35dde5c4b8dccf4f08dc4519a0dbbb90d0db32b356daaa7ff0da22f565d99c1279d915d5f8d8903eadd80b4b69d786fafed7034c41d6803e0cd5fdcf39d57bfea6d4facb33d47a33c5d3fa3741d37ad490d2fc0a9dd27dd857d2003cadd1833362 0xc86666655554444333322222211111111111111111111111000000000000000000000000000000000000000000000),(mUE.affine 94 16 22 17 20 0 0xbad4ca4b2893d37e49337914b0e4347d8 0x2d4c34ff094701f4007d002710 0xa6fba28957000000669d182de29f1f3bb604d7a15f3e26e9137de448d3759a196a6fb70000008ca00f230157c0196401d4c01ec30203a01f4001e4601adb017700119400bb8005dc000000251c01ccf0148200ea6008ca0055f001f4000fa00000001770055f0094700fa0015f901c520251c007d0005dc003e8001f4000000007d000fa00177001f400271002ee0036b003e800465004e2007d0008ca007d0006d6005dc004e2003e8002ee001f4000fa0000000177002ee00465005dc00753008ca000001000010000100001000010000100001000010000100001000010000100001000010000100000)⟩,(mUE.d8m 8 1 0xc276583535353333333331312f2d2d2d2b292927252323211f1f1d1d1b171717151513131311111111110f0f0f0f0d0b0b0b09090707070707070705050505050505050505050303030303030303030303030303030303030303030301 0x1c0000000000000000000000)⟩,⟨⟨68,(entry 36 0xc57f07330a8b94908397848c7888c14cd14583610f51a7cc5954dd77dbdab01745f4e98a710b0a4ee6ddc2bc2d6bd092d8669d44d90c67e66787b66068581064343da2b634fd9345626eb59bb6190b0dab60b597f3c5fdd9de465f086db0d5e36075925d66aed9c5c99a93c55bcfb17755b083f9195a43208db5980ed63e58c14019558043aac757498821656913977655db81aba55281cc1f54771bb9353c84b940531bbd51952715ff2c51c933778512315e18507f183004fdd5c6144f3d6b7b44e9f677c44e03616374d69373284cd11be6f4c3a9886a4ba6020d64b13477c049f30016348d94b5b347c6074c946b8deeed45b1c142b44b0bf47543395c4b041ce63adc406ee77b83eab5d5ac3cfa5949c3af5e072f38ab8f25c362a33a2633807a2a730273596b2c5905ef427dfbdf2422cae6d68),(mUE.affine 70 24 22 18 21 0 0x32f277c88fc4347d8 0xe31e12112066d 0xbefd8450a6154b0064a881885003df2000000029480294801ef6038c603108822d701694e0ddf2095af85e33038c72213a6130898aba005f7da0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000506f8cc6f8b853a853583520993d33868b1219643ff37f78de5709059258c36349b08e6a3013ee99a21b7513ffe828992ffcd8894136ef8d0daba00000)⟩,(entry 9 0x1bed36530d7ab859ac15aaa5429546a14fa793a9c4da6932984ba592a9449a49229047a391a8c45a29128843a190a8441a0902803f9f8fa7c3d1e0ec74391c0da6a3398cbe5a2a1348a3a1606400)⟩,⟨⟨51,(entry 37 0xcae2e28354d89c8bcda367fd20ad14514efbb858db1f81c09f662cc1f4d3548bcf2d31036675d75dc48b93cb83355b1256d90ecd777d98261b8d3e892d8790c78154fcbbc949d1f1d98548d8e57a1216368d868f2d2f819c6dc5106cc32151be6816c3c6b1bca5386ec8a4ae3bee6b21f4461668f68f4682c701293e66330a171f3174b4d71d0aa7e4c1004e8f8739e246c6f7bb10fa2292807fb33efe43c7a149261cd30c88c0dd0dabd386a7cce020338820284190a8c6960c3718c7b05fae092082eff871821728d4b120b743488f851043cb9425b147f4612361c6d008f357674846f9e76b02350ae69611844d7c1),(mUE.d8m 4 19 0x9999999999999999999999999999999999999999999991655c448 0x4b8bd8e0f31315e237c444878842d0fe961e9a43ac3870a50d786187fc2c1d84e7707fa20c4ac0ed180a1afe361f5193d91b79008ed1f1cf41b86196d67cd37c9971ab0c075ced0b01614ca4272384965089a25022d9e49e38ea46b1dcca0697e142d518565d4a56793e9a26aa633af043a30636f0a1fc11da81ede8347d)⟩,(mUE.d8m 8 1 0xc2988811110f0f0f0f0f0f0f0f0d0d0d0d0d0d0b0b0b09090909090707070505050303030303010101010101011f1d1b19171513 0xe000000000000)⟩,⟨[mUv 0x1203e41c067805bcc784001c70000000,
mUv 0x1233698a373c2d50ff50001abc26009b,
mUv 0x124dea5c55b6ed35a1d8001abc3bc14c,
mUv 0x13276b34829f450b9648001abc5f01e8,
mUv 0x132b6d628f256cca6c74001abc8b8300,
mUv 0x132e6f868e614c827fac001abca7246b,
mUv 0x1330b16a9492dc3aa574001abccd2542,
mUv 0x1333332891ae43ef2abc001abce68678,
mUv 0x133674ae9745eba4c2ac001abd0c673c,
mUv 0x13386fb4917d3356d360001abd21086f,
mUv 0x1339722a9610930b48c0001abd41c912,
mUv 0x133c746094ec52bc8d80001abd562a1d,
mUv 0x133d362a7d65ca69dd34001abd630ac7,
mUv 0x1346f7de8fae8225bbf8001abd762b20,
mUv 0x1348381c067801d541d0001abd7c0be0],(entry 4 0xedddddddddccccccccbbbbbbbbbbbbaaaaaaaaaaaa999999999999988888888888888877777777777777776666666666666666665555555555555555555444444444444444444444333333333333333333333222222222222221111111110),0⟩⟩
set_option maxHeartbeats 240000000 in
theorem nWQ:d06 nWN bqz ndg:=by
 constructor<;>decide+kernel
def nWO:bpA:=⟨(nVE 15192 900 20 64 19 0x3ae7374deae7a71cae6b8c8c705bbde383b758b640a6b1d3d353da09c734a4e4f25c680185f5afd52ddc64b7a236729abd8ed586da692343e06749acc1a29317b1b9fa216a415b47ce0cedb15c26b3512463728b9019552ba6e5d45fc27ba90d5281627222cd2314c0366d806fc 10 0x138370740008c42174752289b2a4b32e4bc2ecb62b8a22447d19447098000c45e214a9320e13d906441154550e40cf2368bc2606c0e8001b4d24bd847461593e7fa92beb32cdb02a39d6337696633800 8 0xc0bcb7b1aaa39c948b81776c6155483b2d1f1000060b1013171a1b1d1e1e1e1d1c1917140f0b0600060a0f1216181b1c1d1d1d1c1b1816120f0a0600050a0e1215181a1c1d1c1c1b1a1816130f0b0600050a0e121518191a1b1b1b1a191614110e0a06000204050505050404040303030302020201010100050a0f1216191b1c1d1e1e1c1b1917130f0b0600060b1013171a1b1d1e1e1e1d1c1917140f0b0600060b1014181b1c1e1f1f1f1e1d1a1714100c0700070c1115181b1d1e1f1f1f1e1c1a1714100b0600060b1014181a1d1e1f1f1e1e1c1a1714100c0600060b1014171a1c1e1f1f1f1e1c1a1714100b0600060c1015181b1e1f2020201f1d1b1815110c0700070c1115191b1e1f212120201e1c1916110d0700070c1115191b1e1f2020201f1e1b1915110c0700070d11161a1c1f21212222201f1d1916120c0700070d12161b1e202123232221201d1a16120d0700070d12171b1e202223232322201e1b17130e0800070d12171b1e212324242423211f1c18130e0800080e13171c1f212325252423221f1b17130d0700070d13181c1f222425252524221f1c18130d0700070d13181c1f222425252524221f1c18130d0700080e14191d2123262727272524211d19140f0800080f151a1e2225272828282725221e1a150f0800080f151b1f232528292a2a282623201b160f08000910171c2124282a2c2c2b2a2725211d171109000911181d2226292a2c2d2d2b2926221c161009000911181e23272a2c2e2e2e2d2b28241f19120a000911181f24292d2f313131302d2a25201a120a000a121a20262a2e30323232302e2a26201a120a000a131a21272b2f3233343432302d28231d140b000b141c23292e333638383735322f2a241d150b000b151e252c3235383a3a3a3936312c261e160c000c1720282e34393b3d3d3d3c38342e2820160c000d18222a31373c3f414242403d38322b22180d000e1a252e353c414447474645413c362e241a0e000f1c28313a41464a4d4d4d4b47413a32271c0f00101e2b363e464c51545453514d473f362b1f11001222303c464e555a5d5e5d5a554e463c30221200142635434e586065696a6a67615a504538271500172b3d4d5b666f75797a797670685d50402e19001c34495c6d7a848b9193928e887e7161 34 0xc5336260b14bac36cc52902903148a8c53c51bb693314514bf4c50c8750314117a37c4fbe132713cc5812c4ea029531382ae31c4d714e3f13350829c4c33601312e3cdbbc4ae7cb13128f4f9bc498fafb31237ceafc482bf90f11dd8080c46bd6b2711809219c4544ac4b11212a03c43c24bc710bf69a2c4236c683105b6e3fc40a28a930ff551c6c3f05f9d30f8d2b59c3d616bf30f230fc5c3bb52fff0eb711dbc3a018dbf0e4942bbc3846c6a30dd9b20dc368516b30d686e36c34bcb52b0cf58479c32edd5170c810121c3118a5cf0c0aef96c2f3d53630b935a7cc2d5c06ef0b1a4bc4c2b74e6f30a9fccbec2988177f0a23e62ac2795ba8b09a6a043c259df00b092802cec23a0d63b08a81523c219e89a70826de36c1f97256707a4649ec1d8ac32f0720aea1c1b797b73069bc233c1963656f0615a503c1748975b058e5c7cc152926670505edcdc130526d3047c5de8c10dcabff03f1b18cc0eafc87f0365ed44c0c7e8e1b02d9156cc0a490df3024b2e37c080f587701bc3baac05d17d6b012c41a6c038f8c0f009b43e6c0149930700094604bfeffa076ff764b78bfcb1c202fee2579cbfa6004d2fe4d6dadbf80a75a6fdb790cbbf5b120cafd20c3fdbf3541226fc890a32bf0f35546fbf0663fbee8ef552fb56dae5bec26fd22fabc6057be9bab2cafa20a4b3be74922c6f9839902be4d257f6f8e53ff6be2565d02f8459c2ebdfd574daf7a4be5d),⟨241,(mUE.affine 241 12 23 15 17 0 0x4da6e995279b1d7df621596c0d9927b851ae975a9bacf6b4259d61e29ab6f3f554456a7545d48401a83aef4edbb69a831d2e9d9a5069f4873168bd359 0x88b9117222e470588b9117222e445c88b9117222e445c88b9117222e445c88b9117222e6fdc 0x400ac40ab408030556035541ffc12a70aa805fe43544000000000000000000000000000000000000000000000000000000018698000061a630d318698c34c61a630d318698c34c61a630d300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020ae10ae0882845702366120a093084ae0261e12f0da0000),(mUE.affine 241 16 36 29 28 0 0xada1bbe2591a0b06f17cc19000d6c34f7d0e5eea5e9fe5471f64d14b598043043a31dab43d07978d03757d35b532686f7be2e18fb60f2a5063f9726fa7ff58240625230205edb3ec 0x6f2f9ce29fd8ac10cd3526695b2bfab7272152305ece7b4f49934c8e4996b919589dbb7a244dbc751e384d70d52600c5e602723c0ce43 0xe97385cabafd7b77ed1534d9d5d02cd523c15131cd06453b7000000002165120c6bd421ea25e338957a859f9b8d82d9fdeb29d5dee9738519aacde3720b58a4fe07cf33e08691e183730e4e593044bb270000000013226507cc39313c2bc324e356b3b1326b561a3a17615e5f9aacdd64016e1d2ac595719b9f150d10df00493c8c0060b57000000003a320f0b02100163784f252e8c2379e9c84dc104a674b8cb843d4d24016e1bad10cbb99b405989553067c32480719d38469f50b165070c362b93e1633ded0663c7ed6c0417d740cc3c7ecd79200000009b3cb0fad10cae3833d6b29ab6091d6c953133caf20b4eabd05808d001c15360000000004d92002bb08506e26850d07ae81519dbb1f07f0c2ad1edb3833d612b8276a20445db16e22cb0ef5e8c08d48d9044b1da016a9850000000000b54b01d0932051cbdb09cdd620fe3dc817d5cad20d7ab52b82765228884919da7da121a6ab0bf243106da0da036ac2c013e6770000000005984101a0fc1045e611081ab940cd604612d43f31a2668d22888491c959e7156b1d80f2e9070a23f4005f64c5030b94400fdd1000000000001220011236503663a5066435a0a722320fa1020158ad781c959e5171ad46112121e0c2662707e699904b6c2c0230e3900a9f760010ff1000000000fef3002c9dbc053ebbe089090e0cbf5a911a91af171ad44130ce6e0e31e190a00d3a069bbb603f199b01f16f600ac3b90000000001fba300d86c9024c1570458b6a070f4f20a6fdf20e69674130ce6e10100e00be38860893f7905aa6180348c4901911f10094700000ebb1000000000bd3aa01e0701038b9eb05f1c3c08bde3c0c33fb110100d40da7a4c0a287cb07424ce04c217e02ebda5015999500824ed00000000016a9800b54c10197eb3032481c0517131075ea010a5024a0da7a3e0b7905008865e8060ab1d0405ff30267475011d8b4004ac910000000000a32b007a603016187a029daad041dca80636e2808a4f620b7904a09f33ad0768d3405446680385f4a021c7e5010803c00598420000000000c76e008fe7a014655d0251bfd03c3249057885d0782e2d09f33ab000000e10081ff20433c530d354641a769152d0797647083b76328c4884990a9aa4917ad768c5c07b849d3b37a4e76269ed9131250000000),(mUE.d8m 24 151 0x6432f9647f9d65145b65a8b1663cb666d05167639567f677688907691b4069ad1b6a3ea56acfdc6b60c76bf1546c81a86d11a36da14b6e30b16ebfcb6f4ea86fdd34706b7870f97c71873a7214bc72a1fe732ef873bbb474483174d47b75607975ec487677e6770338778e6278194b78a403792e7079b8c37a42d97acccd7b56887be00a7c69717cf2947d7b927e04627ec78f7f158a7f9dd580260c80ae0181361681be098245f282cdda83559983dd628464f984ecb0857431865ca386834c870abd87920d88196e88a0ba89281889af5a8a36938abdcb8b45078bcc358c53408cda748d61948de8a88e6fb78ef6bc8f7dea9004f4908bff9112e8919a039220ff92a804932efe93b615943d4694c44b954b4e95d26c96599f96e06d97679b97ee8a9875bf98fc9a9983e69a0af09a92419b19329ba02a9c27819cae799d35c89dbcd39e441b9ecb9c9f53059fda3da0618da0e906a17068a1f800a27f77a30732a38eaea41666a49e15a525cfa5ad77a634c7a6bc82a7441fa7cb81a8532ea8da98a9625da9ea06aa718caaf94dab80caac0894ac902aad17a1ad9f8cae271eaeaeb7af3689afbe42b045ddb0cd8bb1559bb1dd4bb26505b2ecdfb374a0b3fc5fb48435b50c03b593fdb61bcbb6a3c0b72b9eb7b39cb83b9bb8c395b94ba8b9d3b0ba5ba9bae3d1bb6b83bbf39cbc7bdabd03fabd8bd4be13ebbe9c3cbf241bbfac51c03497c0bc81c144b9c1ccb2c254f4c2dd12c36552c3ed67c475bcc4fdbac5863ec60e3fc6969bc71eb9c7a6b9c82f35c8b740c93f73c9c7f5ca4ffbcad821cb608ecbe8c5cc70ecccf8ffcd8126ce0987ce91cdcf19c9cfa1f8d02a2dd0b23ad13a73d1c305d24b0bd2d337d35b58d3e36dd46ba0d4f3c0d57bcbd603edd68c23d7143dd79c66d8246bd8ac19d93431d9bc4fda443edacc61db5483dbdc6ddc6484dcec29dd742bddfc1fde8438df0c3ddf93c0e01bcee0a3c0e12bcce1b349e23b12e2c326e34aa1e446b2e80fcd 0x20008000fa8a4b28d60be67baa00047e00000040010001f5149651ac17ccf7540008fc00000080020003ea292ca3582f99eeb800120800000100040007d4525946b05f33dd700024200000020008000fa8a4b28d60be67bae00048400000040010001f5129651ac17ccf75c00091000000080020003e2252ca3582f99eeb800122800000100040007c44a5944b05f33dd700024700000020008000f8894b28960be67bae00049000000040010001f11296512c17ccf75c00092000000080020003e2252aa2582f99eeb800125000000100040007c44a5544b05f341d900024b00000020008000f6884aa8960be683b200049a00000040010001ed1095512c17cd076400093800000080020003da212aa257af9a0ec800128000000100040007b4425544af5f341d900025000000020008000f6884aa895ebe683b20004a200000040010001e91095512bd7cd076400094c00000080020003d2212aa257af9a0ec80012a000000100040007a43a5144af5f341d900025600000020008000f4874a2895ebe683b60004ac00000040010001e90e94512bd7cd076c00095c00000080020003d21d28a157af9a0ed80012c800000100040007943a5142af5f341db00025a00000020008000f2874a2855ebe683b60004b800000040010001e50e9450abd7cd076c00097400000080020003ca1d28a157af9a0ed80012e80000010004000794325142af5f341db00025f00000020008000f2864a2855ebe683b60004c000000040010001e10c9350abd7cd077400098800000080020003c21926a157af9a0ee80013180000010004000784324d42af5f341dd00026500000020008000f08649a855ebe683ba0004cc00000040010001e10c9350abd7cd077400099800000080020003ba1526a157af9a0ee800134000000100040007742a4d42af5f341dd00026900000020008000ee8549a815ebe683ba0004d600000040010001dd0a93502bd7cd17740009b000000080020003ba1524a057af9a2ef800137000000100040007642a4940af5f345df00026f00000020008000ec84492815cbe68bbe0004e200000040010001d90892502b97cd177c0009cc00000080020003b21124a0572f9a2ef80013a00000010004000754224940ae5f345df00027600000020008000ea84492815cbe68bbe0004ee00000040010001d50692502b97cd177c0009e400000080020003aa0d22a0572f9a2ef80013d000000100040007541a453eae5f345df00027c00000020008000e88348a7d5cbe68bc20004fa00000040010001d106914fab97cd17840009f400000180019f03a20d229f572f9a2f067a93f800000300033e07441a453eae5f345e0cf128000000060006800e68248a7d5cbe68bc19db508000000c000d001cd04914fab97cd17833a8a140000018001a0839a09209f572f9a2f06735438000003000341073412413eae5f345e0ce328800000060006860e6824827d5cbe68bc19bf510000000c000d0c1cd04904fab97cd178b370a280000018001a2839205209f572f9a2f166c545800000300034707240a413cad5f345e2cd528f000000600068e0e481482795abe68bc59a3520000000c000d241c5028f4f2b57cd178b33aa480000018001a5038a051e9e56af9a2f1664549800000300034a0714023d3cad5f345e2cc7a9500000060006940e28047a795abe68bc598852c000000c000d301c5008f4f2b57cd178b304a600000018001a70382011e9e56af9a2f265ed4d00000030003500704023d3cad5f345e4cbaa9b00000060006a00e07f47a755abe693c996e53a000000c000d441c0fe8e4eab57cd27932d0a780000018001a88379fd1c9d56af9a2f2658551000000300035306f3fa393aad5f349e4cadaa300000060006aa0de7f472755abe693c995454a000000c000d541bcfc8e4eab57cd279329ca980000018001ab0371f91c9d56af9a4f3652154000000300035606e3f2353aac5f349e6ca0aaa00000060006b00dc7e46a7558be693cd93b556000000c000d681b8fc8d4eab17cd279b26aab40000018001ae0369f91a9d562f9a4f364bd57000000300035c06d3ea3538ac5eb49e6c94ab200000060006ba0da7d46a7158bd693cd922566000000c000d741b0fa8d4e2b17ad279b238ad40000018001af8361f5189c562f5a4f464595b000000300036106c3e23138ac5eb49e8c882ba00000060006c40d87c4627158bd693d190a576000000c000d881acf88c4e2b17ad27a3208af40000018001b20359f1189c562f5a4f463fd5f000000300036606b3e23136ac5eb49e8c7cac000000060006cc0d67b45a6d58bd693d18f3584000000c000d9c1a8f68b4dab17ad27ab1dab0c0000018001b48351ed169b55af5a4f5639d63800000300036b06a3da2d36ab5eb49eac712c800000060006d60d27b45a6d56bd693d58dc594000000c000db01a4f48b4daad7ad27ab1acb2c0000018001b70349e9149b55af5a4f563456780000030003700683d22936ab5eb49eac65ad000000060006e00d0794526956bd693d58c65a8000000c000dc41a0f28a4d2ad7ad37b3180b540000018001b98339e5149a55af5a4f662ed6c80000030003750673ca2534ab5eb4decc5aada00000060006ec0ce7944a6956bd69bd98b05b8000000c000dd819cf0894d2ad7ad37b3154b740000018001bc0331e1129a55af5a6f6629570800000300037a0663c22532aa5eb4decc502e400000060006f60ca774426554bd69bd989a5ce000000c000df4194ee884caa97ad37b312abac0000018001bf0321dd1099552f5a6f7624176000000300037e0643b22132aa5eb4deec45af000000060007000c8764426154bd69bdd8865e2000000c000e0818cec874c2a978d37bb100bd40000018001c18319d90e98552f5a6f761ed7b00000030003850623aa1d30a95e34deec3b2fa000000600070c0c4754326152bc69bdd8715fa000000c000e18184e8864c2a578d37c30d8c000000018001c38309d10c9754af1a6f8619d8200000030003880613a2192ea95e34df0c3130500000060007120c07342a5d52bc69be185d612000000c000e28180e6854baa578d37c30b0c280000018001c58301cd0a9754af1a6f8615185000000300038c06039a152ea95e34df2c27b09e00000600071a0c0734325d52bd69be584a612800000c000e38180e8864baa57ad47cb08ac228000018001c78301d10c9754af5a8f961018400000030003910603a2192eaa5eb51f2c1e30780000060007260c0744326154bd6a3e983760dc00000c000e54180e8864c2a97ad47d3064c190000018001cc0301d10c98552f5a8fa60b982e00000300039a0613a21930aa5f355f4c14b0520000060007380c2744326154be6abed824609000000c000e78184e8864c2a97cd57db040c100000018001d00309d10e98552f9aafb606d81b0000030003a20613a21d30ab5f355f6c0bb02e0000060007480c27443a6156be6abf1812604800000c000e98184ea874caad7cd67e301cc070000018001d40309d50e9955afdacfc60258090000030003aa0613aa1d32ab5fb59f8c02b00a0000060007580c27543a6556bf6b3f5801600400000c000eb8184ea874caad7ed67eaff8bfe0000018001d80309d50e9955afdaefd5fe17f80000030003b20623aa1d32ac5fb5dfabfa2fe80000060007680c47543a6558bf6bbf97ef5fbc00000c000ed8188ea884cab180d77f2fd6bf58000018001dc0311d5109a56301aefe5f9d7e70000030003ba0623aa2134ac6035dfcbf1afc60000060007760c4764426958c06c3fd7de5f7800000c000ef4188ec884d2b180d87fafb4bed0000018001df8311d9109a56301b0ff5f597d60000030003c10623b22134ad60361febe92fa40000060007840c476442695ac16c3fd7ce5f3800000c000f10188ec884d2b582d9802f94be50000018001e30311d9109a56b05b3005f197c60000030003c70623b22536ad60b6600be12f840000060007920c67644a6d5ac16cc017be5ef800000c000f2818cec894dab582d980af72bdc8000018001e60319d9129b56b09b3015ed97b60000030003cd0633ba2536ae6136a02bd92f6400000600079e0c67744a6d5cc26d4057ae5eb800000c000f4018cee894dab984da812f54bd50000018001e90319dd129b57309b5025e997a60000030003d30633ba2538ae6136a04bd12f440000060007aa0c67744a715cc26dc0979e5e7800000c000f5818cee8a4e2b986db81af34bcd0000018001eb8319dd149c57b0db7035e597960000030003d80643ba2938af61b6e06bc9af260000060007b40c877452715ec36dc1178f5e3c00000c000f6c190ee8a4e2bd86db822f16bc58000018001ee0321e1149c57b0db9045e1d7870000030003dd0643c22938af6237208bc22f080000060007be0c878452755ec46e4157805e0000000c000f80190f08a4eabd88dc82aef8bbe0000018001f08321e1149d58311b9055de57790000030003e20643c22d3ab0623760abbaaeea0000060007c60c87845a7560c46ec197715dc400000c000f90190f08b4eac188dd832edcbb70000018001f28321e1169d58315bb065da976a0000030003e60653c22d3ab062b760cbb3aece0000060007ce0ca7845a7560c56f41d7635d8c00000c000fa0194f28b4f2c18ade83aec0bb00000018001f48329e5169e58b15bd075d7175c0000030003ea0653ca2d3cb162b7a0ebacaeb20000060007d40ca794627962c66f4217555d5400000c000fac194f28c4f2c58cde842ea4ba90000018001f60329e5189e58b19bf085d3974e0000030003ed0653ca313cb16337e10ba5ae960000060007dc0ca794627962c66fc257475d1c00000c000fb8194f28c4f2c98cdf84ae88ba20000018001f78329e5189f59319bf095d057410000030003f00663ca313eb263b8212b9eae7a0000060007e20cc7a4627d64c77042973a5ce800000c000fc4198f48c4fac98ee0852e6eb9b8000018001f90331e91a9f5931dc10a5ccd7330000030003f30663d2353eb263b8214b982e600000060007e60cc7a46a7d64c770c2d72d5cb400000c000fd0198f48d4facd90e185ae52b948000018001fa0331e91aa059b21c30b5c997260000030003f50663d23540b36438616b91ae460000060007ea0cc7a46a8166c870c317205c8000000c000fd8198f48d502cd90e2862e3ab8e8000018001fb0331e91aa059b21c50c5c657190000030003f70673da3540b364b8a1ab8b2e2c0000060007ee0ce7b4728168c9714357135c4c00000c000fe019cf68e502d192e286ae20b880000018001fc0339ed1ca05a325c70d5c3570d0000030003f90673da3942b464b8e1cb852e140000060007f20ce7b4728568c971c397075c1c00000c000fe419cf68e50ad194e3872e06b818000018001fd0339ed1ca15a329c70e5c017000000030003fa0673da3942b46538e1eb7eadfa0000060007f40ce7b472856aca7243d6fa5be800000c000fec19cf68e50ad594e487adeeb7b8000018001fd8339f11ea15ab29c90f5bd16f40000030003fb0683e23d44b56539220b78ade20000060007f80d07c47a896acb724416ee5bb800000c000ff01a0f88f512d596e5882dd6b758000018001fe0341f11ea25ab2dcb105ba16e80000030003fd0683e23d44b665b9622b72adca0000060007fa0d07c47a896ccb72c456e25b8800000c000ff41a0f88f512d996e588adbeb6f8000018001fe8341f11ea25b331cd125b716dc0000030003fd0683e23d44b66639a24b6d2db40000060007fc0d07c4828d6ccc734496d75b5c00000c000ff81a0fa9051ad998e6892da8b6a0000018001ff0341f520a35bb31cd135b456d10000030003fe0693ea4146b76639e26b672d9c0000060007fc0d27d4828d6ecc73c4d6cb5b2c00000c000ffc1a4fa9051add9ae789ad90b640000018001ff8349f520a35bb35cf145b196c60000030003ff0693ea4146b766b9e28b61ad86000045fff7fe0d27d4828d6ecd73c516c05b0000008bffcffc1a4fa90522dd9ae88a2d7ab5e8000117ff9ff8349f522a45c335d1155ae96ba000022ffebff0693ea4548b8673a22ab5c2d70000045ffc7fe0d27d48a9170ce744556b55ad400008bff6ffc1a4fc91522e19ce88b2d64b590000117fedff8349f922a45c339d3165abd6af000022ffd3ff06a3f24548b8673a62cb56ad5a000045ff97fe0d47e48a9170ce74c596aa5aa800000c0010001a8fc91522e59ee98bad4eb538000018002000351f922a55cb3dd3175a956a500000300040006a3f2494ab967baa2eb502d400000060008000d67f4929974d075c6568d5a340000),(mUE.d8m 4 4 0xfedcba9876543210fedcba9876543210fedcba98765432100fedcba98765432210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba98765432110 0xfeeeeeeeeeeeeeeeeddddddddddddddddcccccccccccccccccbbbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaa99999999999999998888888888888888777777777777777766666666666666665555555555555555444444444444444433333333333333332222222222222222111111111111111100000000000000000)⟩,⟨[mUv 0xf4a7441dc1b40ca814090264a724f7,
mUv 0xf4de76752403f9f008000090d20555,
mUv 0xfb20b42c386bb19430000090e406dd,
mUv 0xfc249e62944b8ac94000009110c76f,
mUv 0x101a91c787ca342e5940000913828e8,
mUv 0x1062d5c7ca5d2ed247c00009160ca6f,
mUv 0x109311e7c4c729425840000918d8b5c,
mUv 0x10db31c38e4ba3d4bc0000091a34ca4,
mUv 0x110f61688850209c320000091bfcd77,
mUv 0x111378249c7d9b797bc000091dcee23,
mUv 0x11338b648bf0185d394000091e82ef8,
mUv 0x114b94225c2c15baad4000091ebcf4d,
⟨(both ⟨0,27380265,22955876⟩ ⟨443170,26937095,22512706⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8281,0,0,0,0,[]⟩,
⟨(both ⟨0,27444298,22585229⟩ ⟨625781,26818517,21959448⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8282,0,0,0,0,[]⟩,
⟨(both ⟨0,27499358,22282151⟩ ⟨775743,26723615,21506408⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8283,0,0,0,0,[]⟩,
⟨(both ⟨0,27547260,22028684⟩ ⟨901580,26645680,21127104⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8284,0,0,0,0,[]⟩,
⟨(both ⟨0,27589717,21812917⟩ ⟨1009433,26580284,20803484⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8285,0,0,0,0,[]⟩,
⟨(both ⟨0,27628284,21626105⟩ ⟨1104051,26524233,20522054⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8286,0,0,0,0,[]⟩,
⟨(both ⟨0,27663995,21460875⟩ ⟨1188934,26475061,20271941⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8287,0,0,0,0,[]⟩,
⟨(both ⟨0,27697481,21311441⟩ ⟨1266534,26430947,20044907⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8288,0,0,0,0,[]⟩,
⟨(both ⟨0,27729243,21173702⟩ ⟨1338624,26390619,19835078⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8289,0,0,0,0,[]⟩,
⟨(both ⟨0,27759304,21044290⟩ ⟨1406150,26353154,19638140⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8290,0,0,0,0,[]⟩,
⟨(both ⟨0,27788049,20921849⟩ ⟨1469987,26318062,19451862⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8291,0,0,0,0,[]⟩,
⟨(both ⟨0,27815616,20804834⟩ ⟨1530730,26284886,19274104⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8292,0,0,0,0,[]⟩,
⟨(both ⟨0,27842250,20692359⟩ ⟨1588932,26253318,19103427⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8293,0,0,0,0,[]⟩,
⟨(both ⟨0,27867972,20583347⟩ ⟨1644901,26223071,18938446⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8294,0,0,0,0,[]⟩,
⟨(both ⟨0,27891467,20482706⟩ ⟨1695981,26195486,18786725⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8295,0,0,0,0,[]⟩,
⟨(both ⟨0,27912095,20396689⟩ ⟨1740090,26172005,18656599⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8296,0,0,0,0,[]⟩,
⟨(both ⟨0,27929740,20322017⟩ ⟨1777902,26151838,18544115⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8297,0,0,0,0,[]⟩,
⟨(both ⟨0,27873812,20285671⟩ ⟨1838528,26035284,18447143⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8298,0,0,0,0,[]⟩,
⟨(both ⟨0,27602617,20297948⟩ ⟨2007358,25595259,18290590⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8299,0,0,0,0,[]⟩,
⟨(both ⟨0,27241974,20174496⟩ ⟨2327107,24914867,17847389⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8300,0,0,0,0,[]⟩],(entry 1 0x0),0⟩,⟨[mUv 0x122f25e222d56dc05e29df5e60050000,
mUv 0x1235a6c83d7055aa5ee0001df408a031,
mUv 0x1238684e4d3ee5850bd0001df40fc04e,
mUv 0x1240aa2a0e17d553c810001df4138097,
mUv 0x124c6a8043c24d4a6aa8001df42de0f0,
mUv 0x125e6baa1f2c0d289c28001df433a177,
mUv 0x13162c2c56c3f5196694001df44581ad,
mUv 0x1319ed885b71bcee2bd4001df45dc25f,
mUv 0x131c2ee059c97cc04e5c001df46ec2fc,
mUv 0x131eb01a577dec930988001df48f237c,
mUv 0x131ff1380585cc66017c001df490a482,
mUv 0x1320f15035040c62be30001df498e492,
mUv 0x1320f1f405725c46e82c001df49a84d1,
mUv 0x1321f20a37055c438fec001df4a4c4dd,
mUv 0x1322f2ae06296c26e604001df4a5c52a,
mUv 0x1323b2c439318c230118001df4af253a,
mUv 0x1324336207d39405e554001df4afc57d,
mUv 0x1324f37c3b9e24010048001df4c805a6,
mUv 0x1325b4120a7b33e3ccc4001df4c90642,
mUv 0x1326aafe5afec3dd8e0c001df4d52655,
mUv 0x1327eb8c1a17d3ae2720001df4db26b5,
mUv 0x13282bba0a0493a12a5c001df4dc06dd,
mUv 0x1328ed5c58ca739ab0b4001df4e886ef,
mUv 0x132b2f085e9ed36c3f90001df505475f,
mUv 0x132d308a5933bb3a6b60001df5112842,
mUv 0x132db0bc0d80130e23fc001df513088e,
mUv 0x132df14e1f7cdb047bc4001df517289f,
mUv 0x132df17e0c3e5af47d58001df518e8bd,
mUv 0x132ef2422da00aeb4384001df52008d4,
mUv 0x132f32a413e92ad0f7a0001df5218905,
mUv 0x132fb2d6117caac8d740001df523690e,
mUv 0x132fb306067802bc7800001df524c926,
mUv 0x133db368145c92b584c8001df528c92e,
mUv 0x133db3ca14d2eaa78388001df52b494d,
mUv 0x133ef45e24135a991a80001df5314974,
mUv 0x133ff4c217cc4a83cd44001df53829b7,
mUv 0x1340b4f4083a2a743af4001df54189ea,
mUv 0x1340b558165b4a6b8044001df5466a19,
mUv 0x1340f58a07eca25c3668001df549ca39,
mUv 0x1340f5bc07d97a53fdd8001df54aea54,
mUv 0x134175ee07c84a4ba7d4001df54c4a5f,
mUv 0x1341762007c14243331c001df54e4a6f,
mUv 0x134236520f25ca3e539c001df54f4a74,
mUv 0x1342368a0f487a34969c001df551aa88,
mUv 0x1342b6c20f6ce22aabd4001df5534a94,
mUv 0x1342b6e807bf52201034001df5546aa0,
mUv 0x1342b6fe0678021b82a8001df554aaa5],(mUE.d8m 2 4 0x4e4e53ea50e500ea40003ffffaaaa903ffffe5554fffe5554fffe5555550000003ffffffeaaaaaa955000003c 0xbbaaaa9999988888888877777777666666666666655555555555555555555554444444444444444444333333333333333322222222222222222222222222222222211111111111111111111111111111111111111111111000),0⟩,⟨[mUv 0x3ad794067804fe7038000ce0000000,
mUv 0x765d042777d4b2c4989089c42b60f0,
mUv 0xec9e3660dbd4a0dfd85ac8e453816f,
mUv 0xef613064047471c04821c59071a2a7,
mUv 0xf0640a43faec40d8680041f895a395,
mUv 0xf3e5e45c686c1fbc38000004ae04b8,
mUv 0xf6a87c5ed393f22050000004d14579,
mUv 0xf9e1666738f3c323d0000004ebe692,
mUv 0xfce45263434b8f90740000050fe769,
mUv 0x10067586c41735dc8c800000525c889,
mUv 0x102aa0a666bbb2702500000054ae946,
mUv 0x1056c946724faf2d7a80000055cca62,
mUv 0x107eef467747abdecb000000574caf6,
mUv 0x10a71266730aa8857b00000058eabad,
mUv 0x10cb328663cda5253d0000005a52c80,
mUv 0x10e74f664778a1c204c000005b88d30,
mUv 0x11076c671c241e63dd8000005cf2dc8,
mUv 0x111f8285f12c9a81c30000005e48e7f,
mUv 0x114396e63e271726ba4000005ef6f2c,
⟨(both ⟨0,26462271,22970806⟩ ⟨900002,25562269,22070804⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8280,0,0,0,0,[]⟩],(mUE.d8m 4 1 0x22222211111100000000ffffffffeeeeeeeeeddddddddddccccccccccccbbbbbbbbbbbbbaaaaaaaaaaaaa999999999999999888888888888888777777777777777776666666666666666655555555555555555544444444444444433333333333333333333333322222222222222222222222221111111111330 0xfffff00000000000000000000000000000000000000000000000000000006),0⟩,⟨[mUv 0x1232e384067805cad874001cdc000000,
mUv 0x125726a230468d6c8bd99199f82a209b,
mUv 0x1304a6f82864cd55ad318b18cc35a15b,
mUv 0x130627c05b69454222140018b05221b4,
mUv 0x1308699c5bb68d14ece40018b066229c,
mUv 0x130b2b5461d384e766000018b085e33f,
mUv 0x130d6d0461ef8cb694d40018b09ec464,
mUv 0x130fae926183f48578380018b0b4c4ff,
mUv 0x1311f00068409c545fe00018b0d145ae,
mUv 0x1314a642679fc41f94540018b0e4a692,
mUv 0x1316a8806666bbeacaf80018b1054737,
mUv 0x1318aa9c6464ebb64df00018b1160842,
mUv 0x131aacc26c0cbb828a340018b125c8b9,
mUv 0x131caec269d1734a6fb40018b1432946,
mUv 0x131e309866937313001c0018b1546a33,
mUv 0x131ef23e6223a2dca5180018b15feaac,
mUv 0x1320f3d464a65aa801340018b16d4b06,
mUv 0x1321f56865fe726e31900018b186cba6,
mUv 0x1323b6b25eeb1235fa140018b1924c53,
mUv 0x132477c85541ca0059140018b19b4ca0],(mUE.d8m 4 1 0x333332222221111111000000000fffffffffeeeeeeeeeddddddddddcccccccccccbbbbbbbbbbbaaaaaaaaaaaa99999999999998888888888888877777777777777666666666666666555555555555555544444444444444443333333333333333322222222111111111110 0x3ffffff80000000000000000000000000000000000000000000000),0⟩,[mUv 0xf9e4b64199d47adfc40012284501b0,
mUv 0xff67304c146c4eb92800122864c2a1,
mUv 0x10361f4a7785416a650001228a46377,
mUv 0x10b278696dbf3a5ccac001228dba5a4,
mUv 0x10fae5ce7e47b386b2c0012291f8745,
mUv 0x11a313e4dd312a146c0001229420952,
mUv 0x11b748a8469925acb300012295d0a74,
mUv 0x121f7a4b729c20380b400122985cb17,
mUv 0x123b8ba3d6239970b8c0012298e6c45,
mUv 0x124397e398f996f9ed8001229944c7f,
⟨(both ⟨0,29567686,21383521⟩ ⟨303501,29264185,21080020⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8302,0,0,0,0,[]⟩,
⟨(both ⟨0,29593464,21240592⟩ ⟨366590,29226874,20874002⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8303,0,0,0,0,[]⟩,
⟨(both ⟨0,29612121,21138417⟩ ⟨411697,29200424,20726720⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8304,0,0,0,0,[]⟩,
⟨(both ⟨0,29594557,21074173⟩ ⟨452805,29141752,20621368⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8305,0,0,0,0,[]⟩,
⟨(both ⟨0,29409793,21064984⟩ ⟨540100,28869693,20524884⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8306,0,0,0,0,[]⟩,
⟨(both ⟨0,29021134,21047651⟩ ⟨729173,28291961,20318478⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8307,0,0,0,0,[]⟩,
⟨(both ⟨0,28199572,21022993⟩ ⟨1158926,27040646,19864067⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8308,0,0,0,0,[]⟩],⟨⟨61,(entry 36 0xfe970d037f6a252fa3ef2909291e8204b4ccdb3aef6f8cfb116bd1c54ea0b34b78a9f4c2ab92454a49dd87b6349227416bf85c4773f57b511cdc670bf2f572667f416fe5cd9acfb454dcf86094d600f28346777b1d2402a315423ae5c5db9360e80c6731f37a10a2e27543202ae48cbd4280ff1d0825c31614123b62d2502204b5fda207a7d4001f31da6aa1e1f87a671d3b0a3f01c7df017b1be34bc7a1b67599071aefa24aa1a92c37021a4ebc5b91a22228611a0c0e21719faba6a0178160ba716614badb160076ccf15c5b60131582b42721536af0a514e004e8214841d218142781f9713c9a3db51369febdf1307cb02812a254f121238147d211c716019114cc8c2510c62534c103002d760f86c96ff0ec5d2da9),(mUE.d8m 4 19 0x5999999999999999999999999999999999999999993e0ead54a3606639cf528 0x134fda6910ccfb099a7f32b3a62f64c10a978512d35656c14a3be933f52371640c8472ea8c3a71392e1d61c24ca818c0fc615eb553b95e73824df155ae4c33cdb63f1ec090d73b42cc8d56846a78a945512798b4d5ca97ac1293da48b7482c88f2091d08a38243d42670370d9071a8d333c1c64658c1f6175b62cdc455d30a36813536244884362c7b388dc1c17ac62631c36190347d)⟩,(mUE.d8m 4 2 0x777755553331111ffdddbbb9997775533333311111fdb97531fdb97531fdb9 0x555555540000000000000ffffaaaa55)⟩,⟨⟨57,(entry 36 0xada1bbe25709fe3b6e6373f26f6608fcb4fc5fd31c5a35e3a421af5caecf8b45b301e9e859bd93d2f58569d5ee56fab271755a95284953245760a50c43766c4e85e05334c6694e28496c8ed4b46abafa63434e2d1e1403efc4b23d73e5fea3a48f998736e3ca87733de4c1dd30bd0523c2d980ce662a823638827d07e60d2531ef36d22af59791204e7abee1e12959591c20aa69d1a4bc8ef718b03c0bd17441b0ce15ffa5fef14dcb6e6013d65d0c612f8d2f4f123cd161b118ed31ae10fa58ce1107ba1969100fbe2d20fa93be8e0f52501c90eff14afe0eb918f8d0e759ebd90e34842530dfe822df0dca14e040d972ab9c0d6dd8bbc0d457f0d10d1e150950cff33d61),(mUE.d8m 4 19 0x5d929999999999999999999999999999999999999999999999999999998 0x134fda10423e06e7a120f3399e53abc80478b26f0c89e058bbe407779eee579da3e3af9a75570e9759cf41b973071ad8e0ea1bcf236daf6be12d418d9fa632bc462b96bff4973b42cc8d55e82a3e1137e3a4d99456d6824f4f3879c4e13456660bd8b2d51485e25b06454647f900e9271ab3e3085c588009fe911da4200b038c3062e00ad56129d81f208347d)⟩,(mUE.d8m 4 5 0x8a4db99775531fdb97531d9731ffdb751d95311ffddb9975555333311 0x3d8b58a5294a5294a5210842108418c631884210842084210840000000000000000000000)⟩,⟨⟨77,(mUE.d8m 32 4 0xc994cb9528a23f42364f06b08dbf08c619a46f8ebf01e92a78f731a5440e12e51e14f20df976f6acd62a20e5bf4f0945a8fcfab4932c85947ddc99ef6906d81b54a920314aa2a23240baf2a336eee1ad2d408f3623a99b901a2f567610ce901007885854fe597f68f542054cec4629cce362bd0eda959f2ed1ded02dc945bfabc0bdae4cb8502b95aff4b7f4a7b4e2ec9f83ed24976c76118f65fe21877a14da7fa25a8c77d97f7c702a23246889a60b610087c2598758ac521e18c54ac907d9438935da3c5a62fd353b7f542e2fbab22732d54e20490ef4196d17e612a54fd20beb570b05425d68fea952f5f1ad6b54e4ebf0bbd86b42dbcc250205c0192e3ab445a793a2f078569211331f81a5b80a6c6c1b4557f0a4de3f51042a231ec1ca03fe8568de8a4b15b454ae6b83ab356d4977882405edb3ec 0xa98776666555555555555555544444444444444444444444444444444433333333333333322222),(mUE.affine 79 16 22 18 20 0 0x342a7fd2cbb70acf1ad5704347d8 0x16472123a8445c15a5aa27a 0x596aa33e141b2920afc8035b60000000ea6061a80f90619064227c23037c3df364baf0596aa03fce000000048e0091c00daa01238016c601b5401fe202470028fe02d8c0321a036a803b3603fc4000000000000000000000000000000000000000000000000000000000000000000000000000000000000a012440247e036b8048f205b2c06d6607fa0091da0a4140b64e0c888096660644403222000000000b219cd3ef335c499799ff92b09abc13c08c1d1113dd509e1047dc2cdca83fa37e55e90700000)⟩,(mUE.d8m 4 5 0xe0a8ae4c60a62ea620eca86420eca86420eca86420eca86420eca86420ea62ea60a4c4ae0e8c60 0x3bcd6717bdad6ad6b4a52949ce739ce7394a5294a528c6318c63184210842107bdef7bdef739ce6b5ad6316b5252731040)⟩,⟨⟨44,(entry 37 0x15b4377c4a8364f06b03e1ab84329e48db0ce6eaef5c0616ec14b0a4346256da8583a47d912b44c7fc8c544524a0726c3a4e2f119ebf1a228136cd7733abbd12c81a8d03208cbf6d9cc00562485d7326616158f1126fcf1b07b0f9811a37609dbe3190257a440b55a56e20527a1af8c25a29760a114e30fda880256208c3bde110761c312f1360d5df0c9686602cf29430e9ed62417a2fe0320b77fbffc8595eaddf82bcd234d815892048b0a9a48c7904be6562bc24457aca611c5d4a5008cdad66d845b69999c225dd2a7610d95966a),(entry 23 0x269fb2c6926989f08312f6a624b4cc46f898842d30f4d261af0cc2e8e984e773075de608a14c050d97eccf2f95425e8e44bbbcf9741e92e0ea25b1f5cb41bd963a3d2bd83a56646caa09b94e9532922de50f9b49f82693a70f26c5664c8ce4976c192bcaf25217a49ba3c928a19235e1c2c815441ee206e8c50c9062165ff8250c68347d8)⟩,(mUE.d8m 4 5 0xae3333111fffffdddbb9999777555533311111fdb975 0x1ed642108421080000000000000000000000000000000000082108421)⟩,⟨[mUv 0x1232e384067805cad874001cdc000000,
mUv 0x125527c048bdfd65389c001abc2de09b,
mUv 0x130b3cc83e0b55414624001abc3b4177,
mUv 0x130e2a5a5d82c522fb40001abc56c1e5,
mUv 0x13106c005d3fe4f477c8001abc6a62c6,
mUv 0x13136d885c66ecc5d9a8001abc8c835c,
mUv 0x13156eec5b0474977b34001abc9ca46f,
mUv 0x1317f034609f2c69a0fc001abcaf24f6,
mUv 0x1319f1765ec65c38a5f0001abccc457e,
mUv 0x131ba84865025408635c001abcdde66b,
mUv 0x131e2a5062bc53d4a5f8001abcede6f8,
mUv 0x131fec325fa543a1b3f8001abd0be7a1,
mUv 0x1321ee1c6684ab700ddc001abd1a886a,
mUv 0x1323afe062d2fb3a75b0001abd28c8e7,
mUv 0x132571765de2db063ce0001abd41894d,
mUv 0x1326b312658ee2d41c24001abd514a19,
mUv 0x1327f47e5fb38a9d6684001abd5aea97,
mUv 0x1328b5f068f8d26927dc001abd650ae6,
mUv 0x132a373062090a2f3000001abd75ab39,
mUv 0x132b7768067801f72d3c001abd76abb5],(mUE.d8m 4 1 0x32222222111111100000000ffffffffeeeeeeeedddddddddccccccccccbbbbbbbbbbaaaaaaaaaaa999999999999888888888888777777777777766666666666665555555555555544444444444444433333333333333332222222222211111111111110 0x7fffff00000000000000000000000000000000000000000000),0⟩⟩
set_option maxHeartbeats 240000000 in
theorem nWR:d06 nWO brJ nWL:=by
 constructor<;>decide+kernel
end ahk.Certificate.a9e.a9c.aAy
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy
open aOL.bpD
def nWY:bpA:=⟨(nVE 11010 906 8 32 20 0x9371d9364892f84928929217591a2a912bd90b4d903c28fc088f41e8ec048e3ba8db408d2968c9bc8c0b08b7748ae078a46989a99890988866587c00871688669f85ba2850728450f8397882dad821ae8157a809117fc727ef9e7e2957d5557c7de7ba307ac4a79e2c78fd6781477727e7637a7543e744c57351172520714f4704886f3de6e2fa6d1d66c0726aece69ce368ab76784b66598652a263f6662be361819604075efab5db045c6135b0d459b475856b56f3f558c1541ef52ac95134c4fb784e34a4cac14b1d94989147ee9464de44a6c42f934144f3f89d3dc7a3bfe43a2d63854e36746348bd329ab30a0d2e9de2c9162a7b0285a5262ed23f7e21b4d1f6501d0771a9b4181f31591e12f17103b90d6d10a81907720043140095c 9 0xd8bc76401e8c43a00118f09852270fc4a0019158dc77391747000352fdf71c8ebe14200 8 0xbb00030406060604030003050606060503000305050606040300030406060505030002030202020101000000000000000000030406060505030003050606060503000305060606050300030506060605030003050606060503000305060606050300030506060605030003050606060503000304060606040300030406060604030003050607070503000305060606050300030506060605030004060707060503000305070706050300030506070705030003050606060503000406070706050300030506070705030003050606060503000305070706050300030506070706040003050707060503000305060707060400030507070705030004060707060503000305060707060400030507070705030004060707060503000305060606050300030506070706040003050707070604000305070707060400030507070706040003050707070604000305060707060400040607070605030004060808080604000406080808060400040607070605030004060808080604000406070706050300040608080806040004060808080604000406070707050300040608080806040004060808080604000406080808060400040608080806040005070909080704000406080808060400040608080806040005070909080704000407090909080500040608080806040005070909080704000508090909070400050809090907040005070909090705000407090a0a08050005080a0a090704000407090a0a0805000508090a0a08050005080a0a0a08050005080a0a0a08050005080a0a0a08050005080a0a0a08050005090b0b0b09060005090a0b0b08050005080b0b0b08050005090b0b0b09060006090b0c0b09050005090b0c0b09050005090b0c0b09050005090b0c0b090500060a0d0d0c0a0600060a0c0d0d0a0600070b0d0e0d0a0600060a0d0d0d0a0600070b0d0e0e0b0600070b0e0f0e0c0700070c0f0f0e0b0700070c0f0f0e0b0700070c0f100f0c0700070c0f100f0c0700080d1011100d0800080d1011110e0800080e1212110e0900080e1213120f0900080e1213120e08000910141514100a000a10151614110a000a11151615110a000a11151716120b000c14191a18130b000c15191b1a140c000d161b1d1b160d000e171d1f1d180e000f191f211f190f00101c2225231c1100111e26292720130014222b2d2b2315001728323633291800 34 0xf442eeb63d0f8060af438081dbd0c54ad4f42a07a6fd088f8eef41a065afd045aec9f4087742fcffcc0f6f3f59c89bcfaf0462f3e1a2227cf5d0d2cf3cca7c37cf07496df3b6c5957ceae0ec7f3a00eb9fce51a21bf38892c93cdf23c36f3705ec27cd900ce6f3577dae3cd2b3d10f33df90d3ccc3f024f323d9287cc5a4534f309254cbcbee57c2f2ede3f7fcb80405cf2d21afa7cb101514f2b5cf933ca9de9e4f2990684bca29d0f6f27bc4263c9b3daeaf25e0c72bc93c1704f23fe3147c8c2935af2214b6e3c8475cf5f20248a3bc7ca7ff2f1e2dda13c74c079bf1c30d20fc6cbfe7cf1a2d9afbc64a6e77f18245b2fc5c760d6f161536afc542de55f14004f67c4bcef33f11e5c567c4359b3bf0fc5b707c3ace9cef0da040ffc322e1ebf0b757e97c2978a39f094589bfc20ae90af07107b27c17d0466f04d66a5fc0ede20ef02976de7c05d8781f00539b37bfcbfa00efe0b06e3bf393e92efbbdc49fbea55a0cef96bbe3fbe10185cef713543bbd79263fef4b4321bbce08877ef24e6a8fbc464399eefe20f9bbbaa5c14eed6f32afbb0cd631eeaf5e4a7ba6db615ee87635d3b9ccffc4ee5f03603b92ab722ee363f487b886dff4ee0d1803fb7e17de4ede38e797b73a9480edb9a388fb692273aed8f580bfb5e8396ced64acd63b53cce59ed39a2b53b48ff2dced0e3d553b3e1988b),⟨160,(mUE.affine 160 12 23 15 15 0 0x258b54c653e9832252f4cfe5c6b64b414095ea292aa3a252e5e4a10909388c925e0e24960648dbba2 0x317ae590cb2171530d46590cb2196432c86590cb2196432c86b99 0x214d814d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008294698e49e08148dda171624f0376849e049e000000029c411941f4036b05dc09c40fa017701f401f400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008183460b121f305078c521d2a436098d955e2f0000),(mUE.d8m 32 4 0xf60ab470af4b6070656160931e1559eed9525d1296f803a456ddee0b18ee1766dd092b55a31dd65b6b098ce634c3be880028516ccd2746c99baecc6f6ba130cd3cfcb1d80fa2be21e38ee53bb8b649448f06a393667831123efeacce188d52baf31acec0cea0a1baab1b8f5288779d9866b7ccbe4c118d1545cc580b25a96040065313abe7bbaa26c9dae224acb4ab3b903ba6f774724bbe594e9b523eca7b9933c3f55224e2dbeb0b8fb6b3f2ce496dda9b15bac2ef2e97abca4abe9520b4a47ef813fa69422d80540560e33f35febe2ad846d416e4c98b03585708f02fbf77dd68e2f1cb0091a3b8f4aba6a743111695e8921e84e52ebb7430675c63cc5be753ba1c4d43f348e1347181f6253b273a164ae8ef079a676af92ef265eb044a19dd184ea0cf68e016c1f5fe79b4c0b9c0a7c092549af8b80e8e670b0c820dab2d75e418e369f0b3db5e2afc8252995287473776203c00179130f99689261ea34c1b6e2de710e8365d068cbcacfc5890fcf24cc341e8673396dea7e1fbd510ee55cb9ae904c24901dfb91c48d7b0107e24a727c1ab9e5cc3b095b5e3e18d2aa2ab84c26fb07c77fb327448155b6c391dda6445c4f35c6f1a9854b40ed64d14a1ae458eb33c3e24636436d2824f2f990ffd28791c612174c75e1a84a15613acea110ceb81ab06428807ffadbd5df9316177f2c8249aec76468de6367796e00cf77ed9f5867cd3f35467ce05514ac8273d60c25f7855bca8b26cb7050b8cb17263d0abf0bb37a67f01d0a11f577e9bd0ac50969300479165436d8c4775c6873aa741823a98187d4a7822786937687395c5fc6ed353b46a1c90d46574ad3560d988ed5c4e53d957cece2d535e27c14ef710d84a9dc93d465360df421288073b27b1b9 0xddddccccbbbbbaaaaa9999998888888887777777777666666666666555555555555555444444444444444444444333333333333333333333333333333322222222222222222222222222222222222222),(mUE.d8m 24 151 0x58571b593a505a2f2a5b22f75c15905d06fd5df7695ee6c45fd52860c27e61aefb629a6b638519646efd65581e6640bf6728a368101f68f70a69dd5c6ac33a6ba8926c8d706d71e46e55ef6f3982701c7c70ff2671e13b72978b72c2f073a46a74855b7565f776464f77261878058b78e46a79c2d87aa0dd7afe967b7e697c5b987d385b7e14a97ef09d7fcc1280a754818207825c978336a084107884e9d385c2de869b9d877414884c3c89241d89fbb28ad2f88ba9f88c80978d57248e2d6b8f03438fd8e490ae8e9183d09258dc932df69402b994d74e95abbc96800f9754309827f898fbda99cf8f9aa3259b76629c49c59d1ccc9deff89ec2c49f956aa0683ba13aaba20d0ea2df66a3b1a2a483b0a555c0a627aba6f98ca7cb53a89cc0a96e67aa3ff1ab1135abe286acb3a1ad84f6ae55dcaf2714aff7d7b0c899b1999eb26a36b33ad9b40b5eb4dbd5b5ac2db67c96b74cc5b81d08b8ed51b9bd76ba8d29bb5d3abc2d1ebcfd08bdccabbe9c7fbf6bf1c03b9fc10af3c1da90c2a9dcc3795dc44899c517a9c5e716c6b5f5c784f6c853c2c9229bc9f178cac076cb8f3ccc5de5cd2c67cdfae1cec948cf9767d065e2d1342cd20267d2d0b7d39e89d46cb8d53ab1d608c7d6d663d7a43ad871b0d93fb5da0d79dadabfdba87cdcfbfb 0x4001000178de7e472755ac1704000c7800000080020002f1bcfc8e4eab982e080018f800000100040005d371f91a9d57305c100032200000020008000ba6e3f2353aae60b820006460000004001000174dc7e46a755cc170c000c9000000080020002e9b8fc8d4eab982e1800193800000100040005c371f91a9d57305c300032800000020008000b86d3ea353aae613860006540000004001000170da7d46a755cc270c000cac00000080020002d9b4fa8d4eab984e2800197000000100040005b369f51a9d57309c500032f00000020008000b66c3ea353aae6138a000664000000400100016cd87d46a755cc2714000ccc0000018001bc02d1b0fa8d4eab984e36ec59a000000300037a05a361f11a9d57309c6dd2b3700000060006f60b46c3e2353aae61b8db98670000000c000dec164d67c462755cc371b718cec0000018001be82c9acf88c4eab986e46e019e000000300037e059359f1189d5730dc8dba33e00000060006fc0b06b3e2313aae61b91b68680000000c000dfc160d67c462755cc37236b8d080000018001c082c1acf88c4eab986e56d45a18000003000382057351ed189d5730dcada2b4600000060007080ae6a3da313aaf62395b3a68e000000c000e1415cd47b462755ec472b65cd280000018001c282b9a8f68c4eabd88e66c8da58000003000386056349ed189d57b11ccd8c34e00000060007100ac693da313aaf62399b0d69e000000c000e24154d27a45a755ec473b604d480000018001c482a9a4f48b4e2bd88e76be5aa800000300038b055341e9169c57b11ced7bb5500000060007180aa683d22d3aaf6239daec6ac000000c000e30150d07a45a715ec573b5c2d640000018001c682a1a0f48b4eabd8ae86b5dad000000300038e054341e9169d57b15d0d66359800000600071e0a8683d22d3aaf62ba1ac26b0800000c000e40150d07a4627560c574b56ed5b8000018001c882a1a0f48c4eac18ce96ab5aad000003000392055341ed189d58319d2d51b5460000060007240aa693da313cb0633a9a996a6400000c000e4c154d27b4627960c675352ad4a8000018001c982a9a4f68c4f2c58eea6a3da8f000003000394055349ed189e58b1dd4d42b50a00000600072a0aa693da353cb163bada7b69ec00000c000e58154d27b46a7962c775b4e2d388000018001cb82a9a4f68d4fac590ec699da67000003000398055349f11a9f59321d8d2f34bc0000060007320ac6a3e2353eb2643b1a54695000000c000e68158d47c46a7d64c876b496d258000018001cd02b1a8f88e4fac992ed6905a4100000300039b056351f11ca059b25dad1c34700000060007380ac6a3e23940b364bb9a2e68b800000c000e74158d47c4728166c977344ad128000018001cf02b1a8fa8e502cd94ee6871a1c00000300039f056351f51ca059b29ded09b4260000060007400ae6b3ea3d40b4653bda0a682800000c000e8415cd67d47a8568cb783402d008000018001d102b9acfa8f50ad196f067e19f80000030003a3057359f51ea15a32de0cf7b3de0000060007480ae6b3f23d42b565bc59e6679800000c000e9015cd67e47a856acc78b3bacee8000018001d282b9acfc90512d598f167559d50000030003a6057361f920a25ab31e4ce6339800000600074e0b06c3f24144b5663c99c3670c00000c000ea0160d87e482896ccd793376cdd8000018001d502c1b0fc90512d99af366cd9b30000030003ac058361fd20a35b335e6cd5335400000600075c0b06c3fa4546b666bd19a2668800000c000ec0160d87f48a8d6ece7a3334ccd0000018001d902c1b0fe9151add9cf466459910000030003b3058369fd22a35bb39eacc4b31200000600076a0b26d3fa4548b767bd5981660400000c000edc164da7f48a916ecf7ab2f2cbc8000018001dc82c9b50092522e19ef665c59710000030003bb05936a0124a45c33deccb4b2d20000060007780b26d4024948b8683d9962658800000c000ef8164da804929170d07bb2b4cad0000018001e002c9b9009252ae5a0f765499520000030003c10593720124a55cb41f0ca532940000060007860b46e4024d4ab968be1943650c00000c000f14168dc8149a9572d17c3276c9d8000018001e302d1b9029352ae5a2f964d19340000030003c805a3720526a65d349f2c9632580000060007940b46e40a4d4cba693e5925649400000c000f2c168dc8149a9974d27d323cc8f0000018001e682d1bd0294532e9a4fa64599160000030003ce05a37a0528a65db4df6c87b21e0000060007a00b66f412514ebb69bed908642000000c000f4416cde824a29d76d37db202c808000018001e982d9bd049453aeda8fc63e98fa0000030003d405b37a0928a75e351f8c79b1e60000060007ac0b66f412554ebc6a3f18ec63b000000c000f5c16ce0824aaa178d47eb1cac728000018001ec82d9c10695542f1aafd63798de0000030003da05b3820d2aa85e355fcc6bb1ae0000060007b60b87041a5550bd6abf98d1634400000c000f70170e0834aaa17ad57f3194c650000018001ef02e1c1069654af5acff630d8c30000030003df05c3820d2ca95eb59fec5eb17a0000060007c00b87041a5952be6b4018b662d800000c000f84170e2844b2a57cd7803160c580000018001f182e1c5089654af9af0062a58a90000030003e405c38a112caa5f35e02c51b1460000060007ca0ba714225d54bf6bc0589c627000000c000f98174e2844baa97ed880b12cc4b0000018001f382e9c50897552fdb10262418900000030003e805d38a112eaa5fb6204c44b1120000060007d20ba7242a5d56bf6cc0d883620c00000c000fa8174e4854baad80d981b0fac3e8000018001f582e9c90a9855b01b30361dd8770000030003ec05d3921530ab6036608c38b0e20000060007da0bc7242a6156c06d41186b61ac00000c000fb8178e4854c2ad82da82b0cac328000018001f782f1c90a9856305b505617d85f0000030003f005e3921930ac60b6e0ac2cb0b20000060007e00bc734326558c16dc19853614c00000c000fc4178e6864cab184db83309ac268000018001f902f1cd0c9956309b70761218480000030003f305e39a1932ad613720ec2130840000060007e60be73432655ac26e41d83c60f000000c000fd017ce6874cab584dc84306cc1b0000018001fa82f9cd0e9a56b0db90860c58310000030003f505f3a21d34ad61b7610c15b0560000060007ec0be7443a695cc36ec25826609800000c000fdc17ce8874d2b986dd84b040c100000018001fb82f9d10e9a57311bd0a606d81b0000030003f805f3a21d36ae6237a14c0ab02a0000060007f00c0744426d5cc46f429810604000000c000fe4180e8884dabd88df85b014c050000018001fc8301d1109b57b15bf0b60158050000030003fa0603aa2136af62b7e18c0030000000060007f40c0754426d5ec56fc317fa5fe800000c000fe8180ea884e2bd8ae0862feabfa8000018001fd8301d5109c58315c10d5fc17f00000030003fb0603aa2538b0633821abf5afd60000060007f80c27544a7160c6704397e65f9800000c000ff0184ea894e2c18ce1872fc2bf08000018001fe0309d9129c58319c30e5f6d7db0000030003fd0613b2253ab163b861ebeb2fac0000060007fa0c27644a7562c77143d7d15f4400000c000ff4184ec894eac58ee2882f98be60000018001fe8309d9149d58b1dc5105f1d7c70000030003fe0613b2293ab16438a20be12f840000060007fc0c4764527564c871c457be5ef800000c000ff8188ec8a4f2c990e388af72bdc8000018001ff0311dd149e59321c7125ed17b40000030003ff0623ba293cb264b9224bd7af5e0000060007fe0c4774527964c9724497aa5ea800008bffeffc188ee8b4f2cd92e489af4cbd30000117ffdff8311dd169e59b25c9135e857a1000022fff3ff0623ba2d3eb364b9628bce2f38000045ffd7fe0c67745a7d66ca72c517975e5c00008bff6ffc18cee8b4facd94e58a2f26bc98000117fe9ff8319e1169f5a329cd155e3978e000022ffcbff0633c22d3eb46539a2abc52f140000060008000c6784627d68cb734557855e1400000c00100018cf08c502d196e68b2f00bc00000018002000319e118a05a32dcf165df177c0000030004000633c23140b465b9e2ebbbaeee0000060008000c878462816acc73c5d7705dc00000),(mUE.d8m 4 4 0xfedcba9876543210fedcba9876542210fedcba9776543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba987654321000 0x999999999999999988888888888888887777777777777777666666666666666655555555555555554444444444444444333333333333333322222222222222221111111111111111000000000000000000)⟩,⟨[mUv 0x214449274cd7f59132d420082002,
mUv 0x21920bafa4b3e69d31132408c044,
mUv 0x7ce46269581caef0211a52f41d0047,
mUv 0x2d25081c702c7be33d11119c2160ea,
mUv 0x2da52c092d5c6f83450d90f0234114,
mUv 0x2e25460902ec6cd7e908d0ac254123,
mUv 0x2e655e0678046a57d0001064270138,
mUv 0x2ea56e08c49469279500d03c29a144,
mUv 0x2ee56429047466c634c90fd0398158,
mUv 0x137650c5079244ab5c45187f05f0212,
mUv 0x13267423f846c0def480902fc8de368,
mUv 0x12eec1250594bcf5738000090b544f7,
mUv 0x130ede461f0ab80861c000090e8a697,
mUv 0x137316269448322733400009121c86d,
mUv 0x13a6f046a4a3abe5db0000091586a16,
mUv 0x13cb2bc60660a5b82c80000917fab25,
mUv 0x13eb56e50ab92039ffc0000919aec79,
mUv 0x13fb8acafbe69bb391c000091c18d6e,
mUv 0x14239320678014ef19c000091c4ce26],(entry 1 0x0),0⟩,⟨[mUv 0x120026543f5e4db516f4001df4068000,
mUv 0x120029c240de8d7c08d8001df40e4049,
mUv 0x127caada0898a5410018001df4138098,
mUv 0x127d2b241983c5382404001df420e0f4,
mUv 0x1280abca19be6d29d508001df42a4116,
mUv 0x12856c4419ff1d1b5788001df4314169,
mUv 0x136c2cbe1a454d0ca96c001df4366196,
mUv 0x136b6d341a8294fdc6b4001df43be1c6,
mUv 0x136aadac1ac6c4eeb778001df44001eb,
mUv 0x1369ae32256274df7790001df44ea21e,
mUv 0x13672e8a091fcccc22b0001df452a28f,
mUv 0x1365ef2a25cb04c59b74001df459c2a5,
mUv 0x135970067a428cb125b0001df46fc2dc,
mUv 0x135532005f62cc71ed94001df492c38f,
mUv 0x135272be7d49c43fa904001df4a824a5,
mUv 0x134ff3ce1f632bfd99a0001df4ae8550,
mUv 0x134ff3ee0cc0e3edefcc001df4afa577,
mUv 0x134fb40a8c31f3e53484001df4d265a7,
mUv 0x135175668c0ebb9b522c001df4e866a3,
mUv 0x1353b6a057ad735032b4001df5048762,
mUv 0x1353f74a0e373322bae8001df508883c,
mUv 0x1353f77484c5f3171888001df5194854,
mUv 0x1355b86456d8d2ce84fc001df52468df,
mUv 0x1355b8f8322b829d0f00001df52ac92e,
mUv 0x1355f624915152872744001df549c95c,
mUv 0x1356f7205ce51a409890001df551aa4e,
mUv 0x1357377618ef220e7d1c001df5540a94,
mUv 0x1357380832e6c9fede28001df558aaa5],(mUE.d8m 4 1 0xbbba999888888877666665555555543333332222222222111111111110fffeeeeeeeeeeedddddddddccccccccccccbbbba9999888777666555444333220 0x7fffffffffffffe0000000000000000),0⟩,⟨[mUv 0x199a067804e35474000b9c000000,
mUv 0x2f60142c9a448cf8ec6307b425e09b,
mUv 0x30e1b821990c768b084e45d032c152,
mUv 0x5b21ec20802465806c35c4903be1a3,
mUv 0x13964346ca33c558d3c00432462e1eb,
mUv 0x131a76678060c1f497400000494a326,
mUv 0x12fea9c7ae223e2e38c000004b7c4b1,
mUv 0x1302d7a7f7dcba4ce30000004e045f7,
mUv 0x132ef0485a0db63c4840000050e4712,
mUv 0x136717a8c1da31f12d00000052b8883,
mUv 0x137eeba8dbeb2d65830000005562978,
mUv 0x13b319c7f8bda88b9e40000056d4acd,
mUv 0x13c34989220ba3e2cbc000005944baf,
mUv 0x13e76c8831c71eea480000005b20cb9,
mUv 0x13fb8ac844aa9a51610000005c28da4,
mUv 0x1423a42855599586334000005e10e26,
mUv 0x1427a9406780106a098000005e4cf26],(mUE.d8m 4 1 0xfffffeeeeeedddddddcccccccccbbbbbbbbbbbaaaaaaaaaaaaa99999999999998888888888888877777777777777766666666666666665555555555555555544444444444444444333332222211111110 0x20000000000000000000000000000000000000000),0⟩,⟨[mUv 0x1200241c067805bcb7e4001c68000000,
mUv 0x127ca6f613aea557117d8b18f41e809b,
mUv 0x127d274e17cb354c74e80018b022c0ff,
mUv 0x1285680c17f3253f73040018b02d212f,
mUv 0x128528c818256d324bfc0018b032c177,
mUv 0x136ba924185e352502bc0018b038c1a3,
mUv 0x136b29ae189405178e4c0018b03d61ce,
mUv 0x13696a3618b4f509f4200018b043c1f7,
mUv 0x1358ea8e4dd90cfc4a480018b05b822a,
mUv 0x13422c00736f4cd463cc0018b074e2e6,
mUv 0x133d6ed8846acc99a2b80018b09fa3c7,
mUv 0x133d6ff691655455da440018b0c9c512,
mUv 0x133fb1ec890c3c0aa9b00018b0e2465d,
mUv 0x1341b390981f0bc350880018b10c2724,
mUv 0x1342f52c9be15b738d580018b1246872,
mUv 0x1344769e8daa7b20bb000018b149c930,
mUv 0x1345f3228c951ad4264c0018b15aaa5d,
mUv 0x1347754a8e39ba86f9680018b16d4aed,
mUv 0x134df75c8866722d91ec0018b18cabaf,
mUv 0x134ef89a615471ddefec0018b1972c78],(mUE.d8m 4 1 0x3333222222111111111000000000fffffffffeeeeeeeeeeeddddddddddddccccccccccccbbbbbbbbbbbbbbaaaaaaaaaaaaaa99999999999998888888887776665554443332221110 0xfffffff00000000000000000000000000000),0⟩,[mUv 0x23d03821e4cd0a954d96ec080001,
mUv 0x24164b1084a79984001228128050,
mUv 0x2b65362d2224724ad80012282e6104,
mUv 0x2fa7e02e87c44b49b00012283fa1c1,
mUv 0x13ea9629a49742391a0001228772295,
mUv 0x13b704e8d32cbbc3104001228b02499,
mUv 0x13d318aa8464352993c001228ed0667,
mUv 0x144f4d6a7792ad9851000122923c852,
mUv 0x145f49e99762a62b520001229534982,
mUv 0x150b7e8b67689f8359c001229748ad3,
mUv 0x15139b4804b5187ecd40012298c8bc7,
mUv 0x1527a0c0678013800b80012298f2c79],⟨⟨97,(mUE.d8m 32 4 0x89e44ad1aaa06528f0b19f72681719ffee8086859ce5b3758e879acb96788bddc941670c1852ba1388a0af7012f3d4f5b50b4485688791ca2b3af0dffac7e33cd51ec4bab5fcad049e3e96c78c28feef7d957d3571eaecf56a874fa7660ef452636dc96f61b2798960ae970f5f7f83615ebb40b85e0486525d4836de5c86134e5bbdeee05aef990f5a1be14d59456320586f5e88579a629e56c66d7855f37d3255218fea5450a3c45380b6ea52b1c78851e3d3d15116d9f9504ad83c4f7fccd94eb5b6114dec922b4d245f744c5d1c3b4b96c6d14ad15d904a0cded2494948f548869a5e47c4d1724703ec9d4643ea4c4584c8f244c68704440922fa434c9b534290ee8e41d61b2e411c1fbb4062fabf3faaaac93ef32e693e3c84333d86aac03cd1a0ab3c1d64913b69f5143ab750d93a057685395464c538a41a4537f495b63745d5cb3697d93b353e251133e76f233293ad893142d6862ff4e0882ea9c2252d61721e2c1be75b2ad918ec2998fe05285b8e032720c06525e88cce24b2eb06237fd2f7224f38c9 0xfdba8765443322211111111111111111111111111111111111111111111111111111111111111111111111111111111111),(mUE.affine 99 16 23 18 19 0 0x1240da4e61a48a8dd71a17b22a6b64414ec8347d8 0xa410b8e54b11509c40271009c404e20 0xfa0000000000a748a9ab17c8c14b35d38d23b4009e5668bbd3b462ca15dbb17ac4074245a983be5800009de0ecbc70dea8899a602476000001df289eda2438e672c915412ba9d69324f5d4a31e8cef020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200004000080001000020000400008000100002000040000800010000200004000080000)⟩,(mUE.d8m 4 2 0x5333311ffddbb997755333111111ffdbb99777777777555555555555555555555555555555555555553311111111111111 0xaaa9555555555500000000000000000000000000000000000)⟩,⟨⟨46,(entry 36 0xdf60ab470888779d987903ba6f77594e9b5274dea70f7729402dcd705feed666e41240806c3673b576a3ec5270685913b2166846cf6d630ac85785fcb7a1485cc0f3db45889a289154b02bcc7500c370274be3aecf94743110cd432a9d00d3ed5483ef3a6f4fb35361b36923325ff4cdc2ebf725902b48f7ee7280619b5424fbea433222c21b3b1fc20e8a01d83343981b904673919db291e1183f2df3416d37a38b159009a00146e8668b1369de181127df4bf611a76d1ec10d709a41101904f8a0f6b0b8110ec199de40e261b45e0d96e7f85),(mUE.d8m 4 19 0x999999999999999999999999999999999999999999999998 0x9497106449f3253d9987ad54f50e5e8e43cf57799ccf29d5e4023c59378644ef901dcaf3b47c75a52e9759ce093924e70c32de791b59f35a2768d3eccc5d8e8f304b45d3b2b3235566828d134d5ca922dd1344a01ea3ba966e2b0ca0696f6e2959e498c07f900d8101620021dfc2eff0347d)⟩,(mUE.d8m 8 1 0x3e08f6f2373737373735353533333333333131312f2f2d2d2b2b292725252323211d1d1b1b191915110d0905030301 0x600000000000)⟩,⟨⟨75,(entry 36 0xdaf4b6070c56ddee0bb6b098ce6acd2746c9a3cfcb1d89e38ee53b98f06a39393efeacce8f31acec08cea0a1ba8ab1b8f52888779d98866b7ccbe84c118d15825a960408065313ab7e7bbaa267c9dae2247acb4ab3b7903ba6f7774724bbe7594e9b5273eca7b99724e2dbeb70b8fb6b36f2ce496d6da9b15ba6c2ef2e976abca4abe69520b4a467ef813fa669422d806540560e363f35febe62ad846d4616e4c98b6035857085f02fbf775dd68e2f15cb0091a35b8f4aba65a7431116595e8921e584e52ebb57430675c563cc5be7553ba1c4d543f348e15347181f65253b273a5164ae8ef5079a676a4f92ef2654eb044a194dd184ea04cf68e0164c1f5fe794b4c0b9c04a7c0925449af8b80e48e670b0c475e418e345e2afc82447377620430f9968941b6e2de73fc5890fc3dea7e1fb3c24901df39e5cc3b037448155b3458eb33c30ceb81ab2d3f3546728c4775c623b27b1b9),(mUE.affine 77 16 22 18 20 0 0x3fb735eb018f47999b88264347d8 0xc2a919b74659019642cdb5 0x174681d1810fdea08fe3021dc01965010ee008770000005d190ba321174b174640123c000000014d0029a003e70053400681007ce0091b00a6800bb500d0200e4f00f9c010e9012360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000062029b40530607c580a5a9a75fb4464ce169e18deeeac3f5718ef84de33f2bd9577a61500000)⟩,(mUE.d8m 4 5 0xc2a4ea62eca8640eca86420ca86420eca86420eca86420eca86420eca8642ea62e82c4aeec20 0x9ce528c631842108420f7bdef7bdee739ce739ad6b5ad6b58c6318c6316b5ad6b5ad4a5294a525294a10839cc520c40)⟩,⟨⟨41,(entry 37 0x37d82ad1c13c71dca768f42f9b21c0ea57c49dcd9ed766ccfbaa9f2f5c52f484d28bb2ef15d1e85d30427de5762573764f5e2618704e1c08ab52a09e44b89aa49a213c925e70ebb8799c4692ddb00c2f36095ff154e360a609a96bd34c46b7565e420b6933960f46300240730169508367c78c1419f7518560c705818605fc85dfd02e29746081646cb0530ac35d7148534cbac1c286f0e05013a4b4313099df837484be1f3a942599135d812ac17ff6094b5a67c04a3056328250304cd01276fb03c),(mUE.d8m 4 19 0x9999999999999999999999999999999999999999998 0x1292e22919c3fa5870a50c3fe139dc1d778228500a71f8c2bddfd79008ebe69c9273729169be4c9b897eb0ad16f546189c8e120b2213013ce1e6f638cb3f171df29f624bfd0881b8f07a1a17a2c40049da076680c0de147242402840b2077a00e57c1b770347d)⟩,(mUE.d8m 8 1 0x3e1a1715151515131313131111110f0f0f0d0d0d0b0b0b09090909070705050303030101010101010101 0x30000000000)⟩,⟨[mUv 0x1200241c067805bcb7e4001c68000000,
mUv 0x127ce8e61e2e8d4eb518001abc1fe09b,
mUv 0x127e29aa1890b53e5664001abc25e107,
mUv 0x12856a0218ceed30bb20001abc2ee152,
mUv 0x12852a86190d6d22f244001abc34618a,
mUv 0x136baade194aad14fad4001abc39c1b3,
mUv 0x136aab8819795506d6fc001abc3ee1df,
mUv 0x1368ec1a2350ccf89254001abc4c4200,
mUv 0x13592c8265be54e55b04001abc62e275,
mUv 0x13556f0a41299cb0e868001abc6fc326,
mUv 0x13422ff681255c8f0660001abc996390,
mUv 0x134270f68cc9244ca52c001abcb7c4dc,
mUv 0x134432b68f022c03a0d8001abcda65f7,
mUv 0x1346344a90b0abb8da58001abcfa86e0,
mUv 0x134775b6811a636c42a0001abd14880c,
mUv 0x134df6d88f33eb271a2c001abd2928b8,
mUv 0x134ff7f48e0c2ad9ab60001abd4ba95c,
mUv 0x135175848b921a8b95dc001abd5aaa71,
mUv 0x1352774a872f5a3d1b98001abd684aed,
mUv 0x1353787e5fe789ee4430001abd7c2b5c],(mUE.d8m 4 1 0x333332222221111111100000000fffffffffeeeeeeeeedddddddddddccccccccccccbbbbbbbbbbbbbaaaaaaaaaaaaa999999988888888888777766655544433322211110 0xffffffe000000000000000000000000000),0⟩⟩
set_option maxHeartbeats 240000000 in
theorem nW1:d06 nWY bp6 nWV:=by
 constructor<;>decide+kernel
def nWW:bpA:=⟨(nVE 12366 903 20 32 20 0x81553813be8035a7f1f57df9b7cc797b8e67a44d78eaf778037604a7478172da4712b06f6a06d9716bb1e69ba267af665915635f9611995ebee5c4ef59c94572d35479f51aea4ecb04bcd648b504580c422f63ebf63b2f1377c933a572fa782b7f52729122a041ddeb18dc1138c70ddd607ab2007ed 10 0x4e9404fd384a9163ecd82b87c108001fcf4581c286a68aaee2c372bcef3ccb70cb5e8b8919d3b400 9 0x5b56e000303022150c06c3a1f10080401f0f0703015088300e000303020140c0683a1f0f880401e0e86c3015088300e000302c20140b868381e0f8783c1d0e0682e14080300e000201c140c068381c0e0682c14090401c0c050200c0400028281c130b068381e0f880401f0f06c3215088300e000383422160d0703e211088844200f8743216090300e000303022150c8703c201088442200f8703216088300e000383424160d07840221188c4622100743417090340e000383422160d0703e211088844200f8743216090300e000383424160d87840211188c4421100743416090340e000403826170d87840221188c4622100783617090340e000383424170d87840221188c4622100783617090340e000403826170d87c4223120904823108783618098340e000383826180d87c4223120944a231107c3817098340e000403826180e07c44241289448231087c3818098340e000383426180e07c4424128944a241107c3818098340e000403828190e8844625130984c251188038190a0380e000403c28190f0844826138a05026120883c1a0a8381000040382a1a0f0884827140a05026128883c1a0a03c10000403c2a1b0f88c4c27148a452281288c3e1b0b03c1000048402c1b0f88c4e29150a8522813090401b0a83c1000048402c1b10090502a158ac542913894421c0b03c1000048442e1d10894502b160b45a2b14894421c0b8401200048402e1c11098542c170b85a2c14898421d0b844120004844301e1189c542c168b45a2c1509c461e0c044120005048321f128a4582e180c05e2d1589c441d0c04412000504c3621138b05e321a0d06833188b452240e0501600050483420130a85c30190c86430170a84c200d04814000504c3622140b462341b0d86c35190b852230e0501600060543a24150c068371c8e472371a0c056260f0541600060583e26168c86e3a1e0f0783a1c0cc5c271005818000605c4028178d4723c1f0fc7c3c1c8d45e281005c180006860442b190e078402110c86411f0e4662c118641c0007068482d1a8f082442311c8e45208f06a2e128681c000786c4e301c8fc8a482592c9648228fc72301386c1e000807852341e110924e28144a24e251107a341507420000887c5a3820928a0542b960ae552812886391688022000988c623d24148b25e30988c45f2d14c94401989026000a0986a4327960c066349acd6673116ca2461c09c2a000b8ac7a4d2d194dc743c1e4f0753799cb84f1f8b430000d8c88e59341d4fe86452311888409dcd45a240cc36000f8eca8693e23130a153aa550a44e241026f2c0fc440014130d888502d188d06bb69b2d364ae94e8f3914456001c9b134c373412392e 34 0x35db973c5d769972cf5d8f3d9fd75d52c6b5d5918c9d74ec01135d1b3ebfd73e804af5cd76a2bd72ce55b35c8e99a4d71a2276b5c417647d7065b3c35bf07a18d6f1aa2535b9c020cd6dc23ca75b4457bfd6c5d8bb35ae9b730d6aed6a0f5a8c5264d69728fa75a2c53ccd67ed99cf59c9dff9d665f10df596516cbd64c76c6b58fe145ad6327164b5894f19fd617e6ceb5829c4f8d5fcdc53b57bca294d5e156c17574d9cc3d5c55a76756dcc43ad5a8eb71b566a2848d58c0d5ef55f5d707d56ec3a13557fdd7dd551115b7550847c1d532f976f548f2110d5147eaab541473e8d4f5a37ff53984a1bd4d66a577531aacded4b6d56c3529ba4dbd496e6d87521b3a3cd476a097f519974b6d456048a351165b94d435147575091f5bfd413d2087500c49c5d3f23edc74f855de4d3d05c76f4efd380cd3ae2c4af4e73dde7d38bafbab4de954dcd368e81834d5da217d345d6a774cd0ca8bd3227c9df4c42d2f4d2fedb2474bb3bfdcd2daf357f4b2395a2d2b6c64a74a925877d2925502f4a000c63d26da07eb496cb549d248a9b1b48d856e6d2237186f4842f4d5d1fdf8e0f47ac9292d1d84012347150ff3d1b230817467c16edd18bc3c6b45e1aaf8d164fabcf4545cf74d13dd638b44a887a5d116570874409d6bbd0ee7df534369bfcdd0c64bc1b42c845ddd09dc12bf42256bd7d074deec341813493d04ba5b6740dba2d8),⟨227,(mUE.affine 227 8 23 15 14 0 0x4cace994d59320a2a62f344c3a46982c492fd97b1e9326bb2c7171d4a2daa0c5a3308b223f15fc3a2b67ec55aec8a91b714db2a2925cc512a88a012f13ba1a26e3ac4ca648970a712990a24a18c4822088dbba2 0x29049089211242248449088f7c6422441490892112422484490892112422484490892112422484490892112422484490892112422524f 0x7d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a08000d882bcd85e972733502810000000000000000000000000000001592053c10c0324086010c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008a0d5061e23a0bb239f110000),(mUE.affine 227 24 36 30 30 0 0xb181582d683fd865916987651c956e831cb147f59cb733cc877a4334088c6792d0dd7e822766dff0522a8ba01c 0x9413d125c7fe90a480ebc14d4bcc0427bf12dc785840817787ef44ac2f3c0f1ecca0337ebd4 0x2584f47c5b0bd57c367b445f9d114c3b5fc41fd4c8dc49e094f08d1481c0aa457a0000000002584f193521645e0851c85ff56c712aead55386065b0a2e14651bc09410454d7fa096f3d180fd1c5f00d540500000000016d562813ef74e0aa5d6a04953b171c078a2c9e9a5f2352402b1120173b55a65981a21235e7d1a8d124d485905d5ca42133177a33daa66b4c013a6823b86dd063656e30f4059d81c01140000000000a931ef42553b40f746d113a818f30e14ff29374c0440ddb89a138979348eb63be43e0ff6ad099621847b372c537f69405529978975728f824407b0cd08f58c2b3713ac8cc142d1c08ab6c56e92611042412c2e537e307c8b27c12bbf190269bb9403b0c2700189d08000000000a6994007dca7c0402b1201a9cc250a0f262038514ed12a5ba305fc85cc1dcaad1c9101ec3208de5046b27184159e9f54440fc530cfdfbb82621fb6069f3ad410f7bfe02649e30044d163004166700000000002d13f4036686001f8e9340e91a7305b1a57420d76c50b3dca083a8cd0f127718e05b18dd11b6e911c823793e1590f380472aead0e6a7cbc2d6beab08b5b34019c89b70476d6d00b9705901ade770033d23e0034a7140000000001c14d40234957014ab2040974e9703b7ff10158dfeb075b7c64267fd500c2caa743c066fe122b89385643cdc0f4bb154327f0d10a37d1c42060728062fa4a8123da42033769c408499fa0139e22c0240684002e8e54000000000156e30016668300e6023c0673a11029c0aa80f05ac6052ac8141b2d89308a339b02a743d70cdae19c3d2ec500b4325ac2515bb3078334e417cfe1c049379900d86e17025eb4c8063aba600e4e68001b86f40021cefc0000000000ceea801116c800a205b004b9b7901e553e80b09e0103c5da2c1401e62065497981f4cce209780d802d0c9630885d9dc1c1cf7c05aee0101214ff603795e1c0a2ceb801d0150804a8b8800b304e001446a000112e7400000000004108000b97c200766c180381dda01684138084825402ddcfb00efb53f04c61854178a6a807255af82217674024d866806a99390120c22002b17910059f8b000844750005e97000000000017d50c0135a24009c7ad003e131b017a5c140857a9c02caf7880e550e204790e3c15d95ea0688dffc1eb19e008edad742921c890bb875c00936187),(mUE.d8m 24 151 0x5d35785d4c165df3165e99895f3f7f5fe4ea6089e4612e5461d2576275d06318e663bb82645dba64ff8365a0d96641b666e23a67824f68220e68c16269605c69fefb6a9d3f6b3b1e6bd8b26c75ee6d12e16daf786e4bc36ee7c46f8369701ec170b9d571549571ef1572894b73235073bd267456c874f05b7589ab7622f476bc047754fe77dd3a77edc6788670791ef579b7697a4fba7ae7d17b7fec7c17dc7cafe07d47917ddf387e76c37f0e627fa5b47fe322803d0080d450816b8182029882999b83308483c76a845e0684f4c9858b508621b186b837874ea887e4ee887b3f89115e89a7a68a3d918ad3878b69b68bff838c95798d2b588dc1518e56fa8eec808f81f790174990ac7a91419291d696926b7f9300449394fc94296094bde695524795e6ad967aac970ee297a2f69836ab98ca95995e6899f1e79a859a9b18fc9bac969c3ff69cd3389d66b49df9f39e8d139f20849fb3a2a046b6a0d9b9a16d0ba20003a29302a325eda3b8e7a44bc1a4deb5a57194a6046ca69737a72a08a7bcd9a84f5ea8e21da974e3aa0793aa9a3fab2cc9abbf8fac5228ace48fad773dae0993ae9c41af2ea7afc141b053a3b0e64cb17896b20b3ab29d73b3301bb3c269b454adb4e6e0b57990b60bd1b69e11b7304cb7c2d9b8551bb8e74cb97984ba0bc0ba9dfcbb3013bbc260bc5480bce6aebd78e8be0b07be9d28bf2f6abfc185c05395c0e5bbc177f2c209a8c29bd2c32ddec3bfebc451f6c4e3b1c575d0c607e3c69997c72b81c7bd9fc84f2ac8e12fc972bfca04c5ca96c5cb2842cbba2ccc4bddccdda2cd6f4ece0109ce92a4cf241bcfb5ecd04767d0d937d16aa8d1fc0ed28dc1d31f09d3b069d4420ed4d36ad564d5d5f61ed687a0d718f9d7aa25d83b51d8cd0ed95e31d9ef4bda8057db1186dba2a2dc33a7dcc4c7dd5635dde74ede7843df0948e0272b 0x8002000361ed129752ad58ee480015b000000100040006c3da252ea55ab1dc90002b600000020008000d87b44a5d4ab563b9200056e00000040010001b0f6894ba956ac7724000ae40000008002000361ed129752ad58ee580015d000000100040006b3d2252ea55ab1dcb0002bc00000020008000d67a4425d4ab563b9600057a00000040010001acf4884b2956ac772c000afc0000008002000359e9109652ad58ee5800160000000100040006b3d2212ca55ab1dcb0002c200000020008000d47a442594ab563b9600058600000040010001a8f2884b2956ac7734000b140000008002000351e5109652ad590e6800163000000100040006a3ca212ca55ab21cd0002c600000020008000d479442594ab56439a00058e00000040010001a8f2884b2956ac8734000b240000008002000349e50e9652ad590e680016500000010004000693ca1d2ca55ab21cd0002cc00000020008000d27843a594ab56439e00059a00000040010001a4f0874b2956ac873c000b3c0000008002000349e10e9652ad590e780016800000010004000683c21d2ca55ab21cf0002d200000020008000d07843a594ab56439e0005a600000040010001a0f0874aa956ac873c000b540000008002000341dd0e9552ad590e780016b00000010004000673ba192aa55ab21d10002d800000020008000ce77432554ab5643a20005b2000000400100019cee864aa916ac8744000b6c0000008002000339dd0c95522d592e880016e00000010004000673ba192aa55ab25d10002dc00000020008000ce77432554ab564ba20005ba0000004001000198ec864aa916ac9744000b7c0000008002000331d90c95522d592e980017000000010004000663b2192aa45ab25d30002e200000020008000cc764325548b564ba60005c6000000c000d68194ec854aa916ac974b59cb940000018001ad0329d90a95522d592e96b1973000000300035c0653aa152aa45ab25d2d5f2e800000060006bc0c87542a5148b564ba5ab65d6000000c000d78190ea854a2916ac975355cbb00000018001af8321d50a94522d592ea6a9977000000300035f0643aa1528a45ab25d4d4f2ef00000060006c20c8744225148b564ba9a965e2000000c000d8418ce8844a2916ac975351cbc80000018001b10319d10894522d592ea6a217a00000030003620633a21128a45ab25d4d43af400000060006c80c6744225148b5653ada7f5ea000000c000d9018ce8844a2916aca75b4eebdc0000018001b30311d10894522d594eb69c17c000000300036606239a1128a45ab29d6d342fa00000060006ce0c47341a4d48b5653ada615fa000000c000da4188e68349a916aca75b4b2bf80000018001b48309cd0693522d594eb694980000000300036a06139a0d26a45ab29d8d2530100000060006d40c27241a4d48b5653b1a43606000000c000db0184e48349a916aca763478c100000018001b70301c90693522d594ec68d583000000300036e0603920d26a45ab29d8d16b0700000060006de0c0724124d46b5653b1a26614000000c000dbc180e48249a8d6aca763446c280000018001b882f9c5049351ad594ed687d86000000300037105f38a0926a35ab29dad0c30d00000060006e40be714124d46b565bb5a1161e000000c000dd017ce28249a8d6acb76b414c400000018001ba02f1c5049251ad596ed680d89000000300037505e3820924a35ab2ddacfe31500000060006ee0bc7040a4946b565bb99f562c000000c000ddc178e0814928d6acb7733dec600000018001bc02e9c1029251ad596ee67a18c800000300037a05d3820524a35ab2ddccf0b1d00000060006f40b86f40a4946b565bb99da640000000c000dec170de814928d6acb7733a8c840000018001be82e1bd009151ad596ef673591800000300037f05c37a0122a35ab2ddece3b2400000060006fe0b66e4024546b565bbd9c064e000000c000e0016cdc8048a8d6acb77b374ca40000018001c102d9b9009151ad596ef66cd95000000300038205a3720122a35ab2ddecd6b2d00000060007060b46e4024544b5663c19a765e000000c000e14168da7f48a896acc783340cc00000018001c302c9b4fe91512d598f0666999a000003000386059369fd22a25ab31e0cca33280000060007100b26d3fa4546b6663c198e663800000c000e24168da7f48a8d6ccc78b30ecc38000018001c482d1b5009151ad998f1660598100000300038a05a3720122a35b335e2cbdb2f60000060007160b46e4024546b666bc597565d400000c000e30168dc8048a8d6ccd7932decb78000018001c682d1b9009251add9af265a596900000300038d05a3720124a45bb35e4cb1b2c600000600071c0b46e4024948b766bc995d657400000c000e3c168dc80492916ece79b2aecab8000018001c802d1b90092522dd9cf3654595100000300039105a3720524a45bb39e6ca5b2960000060007220b66e40a4948b7673cd946651800000c000e4816cdc814929170ce7a3280ca00000018001c982d9bd0293522e19ef464e993a00000300039405b37a0526a55c33de8c9a326800000600072a0b66f40a4d4ab867bd192f64bc00000c000e5416cde8149a9570cf7ab252c948000018001cb02d9bd029352ae19ef5648d92300000300039705b37a0526a55cb41eac8f323c0000060007300b66f40a4d4ab9683d5918646000000c000e6416cde8249a9572d07b3224c890000018001cc82d9bd0493532e5a0f6643590d00000300039b05c37a0928a65cb41ecc83b20e00000600073a0b86f412514cb9683d9902640800000c000e78170e0824a29974d17bb1f8c7e0000018001d002e1c10494532e9a2f763dd8f70000030003a205c3820928a65d345eec7931e40000060007480b870412514cba68bdd8ec63b000000c000e94170e0824a29974d17c31cec738000018001d382e1c1049453ae9a4f863898e20000030003a905c3820d28a75d349f0c6e31b80000060007560b87041a554ebb693e18d7635c00000c000eb0170e0834aa9d76d27cb1a4c690000018001d702e1c1069553aeda4f963358cd0000030003b005d38a0d2aa75db4df2c63b18e0000060007620ba7141a554ebb69be58c2630800000c000ecc174e2834aaa176d37d317ac5e8000018001da82e9c50695542f1a6fa62e18b80000030003b605d38a0d2aa85e34df4c59b1660000060007700ba714225950bc69be98ae62b800000c000ee4174e2844b2a178d47db152c548000018001dd82e9c50896542f1a8fb62918a40000030003bc05d38a112ca85e351f6c4fb13e00000600077c0ba714225952bc6a3f189a626800000c000f00174e2844b2a57ad47e312ac4a8000018001e082f1c9089654af5aafc62418900000030003c205e392112ca95eb55f8c4631180000060007880bc724225952bd6abf5887621c00000c000f14178e4844baa57ad57eb104c410000018001e382f1c90a9754af5aafd61f587d0000030003c805e392152ea95f359fac3c30f00000060007940bc7242a5d54be6b3f987461d000000c000f2c178e4854baa97cd67f30dec378000018001e602f1c90a97552f9acfe61a986a0000030003ce05e392152eaa5f359fcc3330cc00000600079e0bc7342a5d54be6bbfd861618400000c000f4017ce6854c2a97ed77fb0bac2e8000018001e902f9cd0a98552fdaeff61618580000030003d305f39a1530ab5fb5dfec2a30a80000060007a80be734326156bf6bc0184f613c00000c000f5417ce6864c2ad7ed8803096c258000018001eb82f9cd0c9855afdb10061198460000030003d805f39a1930ab6036202c2130840000060007b20be734326156c06c40583d60f400000c000f6817ce6864caad80d880b072c1c8000018001ed82f9cd0c9956301b30160d18340000030003dc05f3a21932ac6036604c1830600000060007ba0c0744326558c06cc0982c60b000000c000f78180e8874cab182d9813050c140000018001ef8301d10e9956305b302608d8230000030003e00603a21d32ac60b6a06c0fb03e0000060007c20c07443a6558c16d40d81b606c00000c000f88180e8874cab182da81b02ec0b8000018001f18301d10e9a56b05b50460498120000030003e40603a21d34ad6136a08c07301c0000060007ca0c07443a695ac26dc1180a602800000c000f98180e8874d2b584db82300cc030000018001f38301d50e9a56b09b70560098020000030003e80603aa2134ad6136e0abff2ffc0000060007d20c275442695ac26dc157fa5fe800000c000fa8184ea884d2b984dc82afecbfb0000018001f50309d5109b5730db9065fc97f20000030003eb0613aa2136ae61b720cbf72fdc0000060007d80c2754426d5cc36e4197ea5fa800000c000fb4184ea884dab986dc83afccbf30000018001f68309d5109b5730dbb075f897e20000030003ee0613aa2136ae61b760ebef2fbc0000060007de0c27644a6d5ec46ec1d7da5f6800000c000fc0184ec894dabd88dd842facbeb0000018001f80309d9129c57b11bb085f497d20000030003f10623b22538af6237a10be72f9c0000060007e20c47644a715ec46f4217cb5f2c00000c000fc8188ec894e2bd88de84af8ebe38000018001f98311d9129c57b15bd095f0d7c30000030003f30623b22538b062b7a12bdfaf7e0000060007e80c47644a7160c56fc297bb5eec00000c000fd0188ec8a4e2c18adf852f70bdc0000018001fa8311d9149c58315bf0a5ed17b40000030003f50623ba293ab062b7e14bd82f600000060007ec0c4774527560c66fc2d7ad5eb400000c000fd8188ee8a4eac18ce085af52bd48000018001fb8319dd149d58b19c10b5e957a50000030003f70633ba293ab16338218bd12f440000060007f00c6774527562c67043179e5e7800000c000fe018cee8a4eac58ce0862f36bcd8000018001fc8319dd149d58b1dc30c5e5d7970000030003f90633ba2d3cb163b861abc9af260000060007f20c67745a7962c770c357905e4000000c000fe818cf08b4f2c98ee186af18bc60000018001fd0319e1169e5931dc30e5e257890000030003fa0633c22d3cb263b8a1cbc2af0a0000060007f60c67845a7964c8714397825e0800000c000fec18cf08b4f2c990e2872efcbbf0000018001fd8321e1169e59321c50f5ded77b0000030003fc0643c22d3eb26438a1ebbc2ef00000060007f80c8784627d66c871c3d7745dd000000c000ff0190f08c4facd90e387aee2bb88000018001fe0321e1189f59b25c7105db576d0000030003fd0643c2313eb364b8e20bb52ed40000060007fa0c8794627d66c971c417675d9c00000c000ff4190f28c4facd92e488aec6bb18000018001fe8321e5189f59b25c9115d817600000030003fe0643ca313eb364b9222baeaeba0000060007fc0c8794628168ca724457595d6400000c000ff8194f28c502d194e4892eacbab0000018001ff0329e51aa05a329cb125d4d7530000030003fe0653ca3540b46539624ba82ea00000060007fc0ca7946a8168ca72c4d74c5d3000000c000ffc194f28d502d194e589ae92ba48000018001ff8329e51aa05a32dcb135d19746000022fffbff0653d23540b565b9a26ba1ae86000045fff7fe0ca7a46a856acb7345173f5cfc00008bffcffc194f48d50ad596e68a2e78b9e0000117ff9ff8329e91aa15ab2dcd145ce5739000022ffebff0653d23542b565b9a2ab9b2e6c000045ffc7fe0ca7a472856acc73c557335ccc00008bff6ffc198f48e50ad598e78aae60b980000117fe9ff8331e91ca15b331cf155cb572d000022ffcbff0663d23942b66639e2cb94ae520000060008000cc7a472896ccc73c597265c9800000c001000198f68e512d998e88b2e46b918000018002000331ed1ca25b335d1165c817200000030004000663da3944b666ba22eb8eae3a0000060008000cc7b47a896ecd7445d7175c5c0000),(mUE.d8m 4 4 0x210fedcba9876543210fedcba9876543210fedcba9866543210fedcba9776543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba987654321000 0xeeeddddddddddddddddccccccccccccccccbbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaa999999999999999988888888888888887777777777777777666666666666666655555555555555554444444444444444333333333333333322222222222222221111111111111111000000000000000000)⟩,⟨[mUv 0x11369887dd9d3deef10000090d00532,
mUv 0x119ad4098fb838fa5a00000910ba6d7,
mUv 0x1206c1ec0253329aed40000914be8b8,
mUv 0x121f1a0c5bfc2abaedc000091828ac3,
mUv 0x127b3ca3e546a2cb2c0000091958c6c,
mUv 0x1287660716629f44e74000091b74d26,
mUv 0x12a7906aeafc9ab0bf8000091ddcddf,
mUv 0x12cf956067801485288000091de2ef1,
⟨(both ⟨0,27173144,21928700⟩ ⟨456644,26716500,21472056⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8218,0,0,0,0,[]⟩,
⟨(both ⟨0,27256940,21585931⟩ ⟨650017,26606923,20935914⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8219,0,0,0,0,[]⟩,
⟨(both ⟨0,27325862,21311043⟩ ⟨804744,26521118,20506299⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8220,0,0,0,0,[]⟩,
⟨(both ⟨0,27382693,21089131⟩ ⟨929521,26453172,20159610⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8221,0,0,0,0,[]⟩,
⟨(both ⟨0,27430002,20907248⟩ ⟨1031623,26398379,19875625⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8222,0,0,0,0,[]⟩,
⟨(both ⟨0,27469885,20756533⟩ ⟨1116342,26353543,19640191⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8223,0,0,0,0,[]⟩,
⟨(both ⟨0,27503838,20630175⟩ ⟨1187498,26316340,19442677⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8224,0,0,0,0,[]⟩,
⟨(both ⟨0,27532783,20522910⟩ ⟨1247690,26285093,19275220⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8225,0,0,0,0,[]⟩,
⟨(both ⟨0,27557938,20431697⟩ ⟨1299277,26258661,19132420⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8226,0,0,0,0,[]⟩,
⟨(both ⟨0,27579754,20352929⟩ ⟨1343747,26236007,19009182⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8227,0,0,0,0,[]⟩,
⟨(both ⟨0,27598959,20284781⟩ ⟨1382480,26216479,18902301⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8228,0,0,0,0,[]⟩,
⟨(both ⟨0,27615795,20225039⟩ ⟨1416325,26199470,18808714⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8229,0,0,0,0,[]⟩,
⟨(both ⟨0,27630692,20172638⟩ ⟨1446084,26184608,18726554⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8230,0,0,0,0,[]⟩,
⟨(both ⟨0,27658711,20087242⟩ ⟨1498971,26159740,18588271⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8232,0,0,0,0,[]⟩,
⟨(both ⟨0,27632608,20017664⟩ ⟨1555825,26076783,18461839⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8234,0,0,0,0,[]⟩,
⟨(both ⟨0,27489103,20015679⟩ ⟨1631641,25857462,18384038⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8235,0,0,0,0,[]⟩,
⟨(both ⟨0,27146116,20012366⟩ ⟨1817184,25328932,18195182⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8236,0,0,0,0,[]⟩,
⟨(both ⟨0,26968098,19800379⟩ ⟨2075867,24892231,17724512⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8237,0,0,0,0,[]⟩,
⟨(both ⟨0,27085863,19336427⟩ ⟨2354678,24731185,16981749⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8238,0,0,0,0,[]⟩],(entry 1 0x0),0⟩,⟨[mUv 0x120226504083c5b54eb4001df4068000,
mUv 0x120427c00d677d966e84001df4074035,
mUv 0x1204e8945085458fc9e4001df40b603c,
mUv 0x1206eb065a312d654e58001df41e606c,
mUv 0x122cab262123b537ef10001df423a0fa,
mUv 0x1231ebac09232d28937c001df4260125,
mUv 0x12426bd24916b523f2bc001df438a14c,
mUv 0x1252ad02053d94fea46c001df43921c8,
mUv 0x132d2d1c13e1bcfbe578001df43d01d2,
mUv 0x132ead4e869d44f59e74001df45da1e8,
mUv 0x13316f4683f724b1f474001df47902f8,
mUv 0x133470f432952471693c001df48ee3ce,
mUv 0x1334f1881218f45996a0001df492447c,
mUv 0x133631c28da0b44fd4d4001df4a9649b,
mUv 0x1339b34485d96c0b5180001df4cb254e,
mUv 0x133b74a08a929bc6aa94001df4dfa661,
mUv 0x1345f5e07596037f1c00001df4f6a709,
mUv 0x1346b6d68cfd43420db4001df512e7f6,
mUv 0x1348f7e0492f2af7b16c001df51d289e,
mUv 0x1349f85c0a7c92d14054001df51e48ed,
mUv 0x1349f4788bbca2c93334001df52f2903,
mUv 0x134bf57e47ef327dfed8001df543a986,
mUv 0x134cb5b407e8225540b0001df546ca32,
mUv 0x134cb6f666852a4d176c001df5528a50,
mUv 0x134df74418080a174880001df554aa9a,
mUv 0x134df7a022a69a0b23ac001df5586aa6],(mUE.d8m 4 1 0x99987777776555554444444444322222211111111111100000000000ffffffffffffffeeeeeeeeeeeeeedddddddddddddddddccbbbbbbaaaaaaaaaaaaaaaaaa99999999999999999998887666666666665444443330 0x7fffffffffffff80000000000000000000000000000),0⟩,⟨[mUv 0x269952067804e734a4000be0000000,
mUv 0x6b60144d02bc946e2c58c83038a0f3,
mUv 0x10f230a8973d46fc2e00a85646a81c9,
mUv 0x10fe52877ad242c60840040609ae35d,
mUv 0x113a88a873d5bf12ab0000004cb24e3,
mUv 0x1176be28c16bbadd404000004ed4661,
mUv 0x11b27c69027cb67a8bc0000051ae773,
mUv 0x11eab88935c331f00bc00000546c8e9,
mUv 0x121aefc958702d4323000000560ea50,
mUv 0x123b2169679ba879aa40000058a4b18,
mUv 0x12634cc95d93a39b6cc000005a5ac5a,
mUv 0x128771a92f231eafe94000005bccd66,
mUv 0x12a7930a1ac399cc534000005dfadf7,
mUv 0x12cfa30517bf1427b00000005ea8f22,
⟨(both ⟨0,26215162,21848247⟩ ⟨900002,25315160,20948245⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8217,0,0,0,0,[]⟩],(entry 4 0xdddddcccccccccbbbbbbbbbbaaaaaaaaaaaa9999999999999998888888888888888877777777777777777766666666666666666666555555555555555555555544444444444444444444444433333333333333333333333322222222222222222222222222222222111111111111111111ee0),0⟩,⟨[mUv 0x1202e418067805bd166c001c78000000,
mUv 0x123c66e42adc6d5b48418b196823a09b,
mUv 0x1258286255881545fc180018b03bc130,
mUv 0x1320e94e8c9ee51c83640018b06301e8,
mUv 0x1323ebee8e7e5cd65f140018b0924322,
mUv 0x1326ee488eddb48ef1040018b0ae649b,
mUv 0x1329b05e960e0c47083c0018b0d5a57b,
mUv 0x132c324c9e0a13fb25e00018b0fec6ba,
mUv 0x132e6c2a9cbb23aaa3c80018b11ae80a,
mUv 0x1330af0a9935635a2ba00018b13708e9,
mUv 0x133171b09addfb0ae2600018b15629c2,
mUv 0x1333342699cd62b71f080018b167cac7,
mUv 0x1336365aa1113265c94c0018b18a4b49,
mUv 0x1337b824955b1a0f11600018b1990c5a,
mUv 0x1338f864067801bb07380018b19accd6],(entry 4 0xeddddddddcccccccccccbbbbbbbbbbbaaaaaaaaaaaaaa9999999999999988888888888888887777777777777777776666666666666666666555555555555555555554444444444444444444444333333333333333333333333222222222222222111111110),0⟩,[mUv 0x11766f09238cc5353f80012286681dd,
mUv 0x11d2b3a9102cbfbe3f40012289ee377,
mUv 0x126af1a8016a39b658c001228d00555,
mUv 0x129ec528f0deb3bf5200012290786f0,
mUv 0x12eb1b2d0f082d63d7800122936e88e,
mUv 0x1333584b2af025156f80012295f8a54,
mUv 0x13837cc830391e312a8001229768b1b,
mUv 0x139f9c2a0d619957c48001229906bfd,
mUv 0x13a79f00678013e7a2c001229924c92,
⟨(both ⟨0,29443940,20927187⟩ ⟨252884,29191056,20674303⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8240,0,0,0,0,[]⟩,
⟨(both ⟨0,29350550,20884242⟩ ⟨292516,29058034,20591726⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8242,0,0,0,0,[]⟩,
⟨(both ⟨0,29248191,20873249⟩ ⟨331756,28916435,20541493⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8243,0,0,0,0,[]⟩,
⟨(both ⟨0,29070017,20858468⟩ ⟨407285,28662732,20451183⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8244,0,0,0,0,[]⟩,
⟨(both ⟨0,28728492,20830307⟩ ⟨554085,28174407,20276222⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8245,0,0,0,0,[]⟩,
⟨(both ⟨0,28072075,20778559⟩ ⟨846790,27225285,19931769⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8246,0,0,0,0,[]⟩,
⟨(both ⟨0,27535489,20493548⟩ ⟨1266993,26268496,19226555⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8247,0,0,0,0,[]⟩],⟨⟨47,(entry 37 0x815fa92633ce1b84729bf901343cceff6c8f65e1701660ab1fe01b153873019268c565c3ac3eb9fdd171bf8feba08c7840156e59ffb78fb289675a2e92517fbd2c847a7428a3bffce4861b3c8aff00c783f97685bffb2bf62aae0b8de13e751a69095dcc0db446c4b049c21a879430101bd668107c0b17ce43bffccdba1d27909830e399c36e067d9ee1102faa32edc169d899d00b13996e6857de007fc2b56864fa1559a398c0a94ff2d1853d1e79f82970a46d41474351880a13748f304f39b574026d1e9fec12f3efb7e093619dbe04738536582229dda22103d47ffc),(entry 23 0x4b8bd996e8d32c99265588cca3be9933f53240da64200cc755b98c8893142f261d61cc24ca9818c12fc6165ea1ccbb47c97249d2dc0825a6f94b2bc496132d2ba7665650e4aacd09523eb29e62e531c94a500a947dbec7eb36cddd3018e5992f7ae25b7d6cb0862159c852a30a052040c9e9a69309ca243d544422d87dee38e2ef1188f1027ac8437be20347d8)⟩,(mUE.d8m 4 2 0xfddddddbbb9977775555333311111531fdb97531fdb97531 0x3faaaa5555)⟩,⟨⟨91,(mUE.d8m 32 4 0x8a6c92a4286ce8f8366f5392cffd1913ba8e64cb9c55fcbe7f285a9b62f7edcd47b80d432d5ce471fb29293dcc0c4e8b9fbf812d620b639429699605e3112c26a138aae2580f387017679e5fd3187e7b9726a6f959dfcb371d23c25ee86faa33b4e5f46f8808c8b55c8ac3a23685403a11dcffeef1a9605cd52655ddb98d7d1aa105a0138b12ccea78e3dfe8684e951b591f21914c62f0ca408ecaca369c03d52e455b2b265e50401fc8fbb61a5f48b81528bfca10f5b50b0ce2c18b08ee7adb05d9d8a002d7578dffe65969fd064718fa369035f776aab5f570d056f3735bc2f17e1919ef90d624edab6243ebcd8e5be9f72ccde828115fe6601136e533ef3be40ad751e2e4bdb5e1c196e2e0a1578cdf83f4a2de69634add5198e1dc3c8af8db2a2f56daa2013bda1a7bf4d9939e46d90d66fbd887d4e1d802e6c7d77e9b80d6faf1e1d677e8c3d5f57f01d573b379d4f2850cd471f29cd3f1fb11d3729d53d2f3d84ed275aaeed1f81426d17b0fb6 0xc9766666665555544443333222222111111111111111111111000000000000000000000000000000000000000000),(mUE.d8m 4 19 0x99d599999999999999999999999999999999999999999999999999999999999999999999999999999999999999998 0x4b8bd8bcd0fda19edb6bd4397a390f3d5de6733ca7579008f164de058bbbcf76ddaebe69d423b9e837297ee2229be2ab6daf6be12d37c99d35326e2621d2bebc171432ca1c55e82a51993cc5a5c3f47de68869d03661ebf13a22c6e2b0d02118a492ed8258ce4a9111437c269ac4a2848e361103720ce63f2bc79758e9271bec63567c67260c6f917f4c2e14c58800a9ad144b426c1c49da08ed2113e021438401607b4a0ecd01c6183652067c20c5c0181bc2eff05b8d0b23815aac2a1d051c909eb01339c253b0480508b2810c8c205903e41077a00e57c1b770347d)⟩,(mUE.d8m 8 1 0xc49060543333333131312f2f2f2f2f2d2b2b292929272523232321211f1f1d1d1d1b1b191715151513131313130f0d0d0d0d0b0909070707070707070705050505050505050505050303030101010101010101010101010101010101 0xf0000000000000000000000)⟩,⟨⟨69,(entry 36 0xc8a6c92a4ad0debe35995d752098c2f820f4837f8d3da7ce85079478016f3167366f53927020cba8d6cffd19136afcd7ac1690889df0672256bd86549c3940637e63d8c61bf6e7ca60e4bb908600cb081f5f37914d95e656ef255d95f474d5cc965d155bff3b0ee5b381e24d5a73761ae59b0fef4958f173a855834193fc577933b7456c07f125560a724b15556c964b54a56261253f64e3f653497c007529edaa4f51f6592e1514ff79b850abb5ed850097225a4f69704074ecb2844d4e2ede2f94d945f02f4cfc10b9e4c65495d14bd05de824b3d815884aac1ab5e4a1c6dfd0498eae2b24877d44b14767381a0465cc898e455874c8a445992b1c4360884f141f4b2bd04094ae91a3f3f9ed843d897e0993be4f556b39eef5c4337b4c6a5e3544bf41c32ac9de5a2f68a93db2bb1b668d2788f757922b1f01a3),(mUE.affine 71 24 22 18 21 0 0x3251fac64da4347d8 0xdf5d121120024 0x181f84a6b4c3425b0efcc043574106cc041b300000001a4401a4405bf70556603e684290ec1974b0f31009f4e4628a43ab6b22142136674ae16c607cf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000886dfc46dfa2527b134ba6a01ba52ed0aae62162adeb71565dd9630140989db0c869d65f313390599ef72cf94b6746632886984a6ab600c50e74c00000)⟩,(mUE.d8m 4 5 0x4c88c280a40a62ea86420eca86420eca86420eca86420eca8640c840c60a2a04660400 0x39ace2f7b5ab5ad2949ce739ce7294a5294a518c6318c630842108420f7bdef7bdce739ad6b18b5a92839460)⟩,⟨⟨49,(entry 37 0x3229b24a9149609b9548dba0f36f44bf7d61ba13a6b48c10140240017c9b109d4baa3526801bb0adba88d1dcb6e1463af3c6892e5d68f6595aba87ec89f7ec1d3c487f6e831a13a67a79cf1a8c0e866d3e411fa313a136d89626eef69c9f7eb75fc47d836757206aecadc8ea8d27b786a5477ed43054f08081626ee2820a2bff9cf84b3bc2fca22fa197401068b041e87ba3b2dcc3aa3488421bfb4766d0d6ced3c5867e7cc18432791a9aa189d083860c0be388e05ea7dcb0c2ea2cc284170c6369e0b6623742051043cb9425b147f4612361c6d008f357674846f9e76b02350ae69611844d7c1),(entry 23 0x12e2f6645c98c50dbd88df131121e6210b4c3fa5987a6930e14a619b84c2e8e98535930896660d834c1142980a1b2fe3625f5194bd91b978b272ebe6a5cb984b7c5596be132cfd3258e8f4af87f95a7c12ab342542e04a5eb09474232855ca4f9a249d387936c772677464c3ec49745092c67325524e4a42f493e9a926aa6233af1843a328636f50a1fd811da901edea0347d8)⟩,(mUE.d8m 4 5 0x44a1fffffffffddddbbbb9999777555333311111111fdb9753 0x39ac04000000000000000000000000000000000000000000000000042108421)⟩,⟨[mUv 0x1202e418067805bd166c001c78000000,
mUv 0x123f28884e8b85520f9c001abc2ec09b,
mUv 0x125aea0e4333c52af7f4001abc3d0182,
mUv 0x1326eb3e899c750a5dac001abc6141f0,
mUv 0x1329ed8a906ef4c592e8001abc8ee318,
mUv 0x132cefae8fc57c7cef10001abca96484,
mUv 0x132f3190963ffc34576c001abcd00558,
mUv 0x1331b350938953e7f9e4001abce8668c,
mUv 0x13342d7099788b9c95f0001abd0f875e,
mUv 0x1336300e93f5a34d7c74001abd242888,
mUv 0x1338328699073b009b94001abd46c92a,
mUv 0x133a74d49f297ab05e90001abd59ca50,
mUv 0x133bf68a8138ca5b6fcc001abd65cad5,
mUv 0x1345f80c7f8cba14aae0001abd7c0b3e],(entry 4 0xddddddddccccccccbbbbbbbbbbbbaaaaaaaaaaaa99999999999998888888888888887777777777777777666666666666666666555555555555555555544444444444444444444433333333333333333333332222222222211111111111110),0⟩⟩
set_option maxHeartbeats 240000000 in
theorem nWZ:d06 nWW bqF nWT:=by
 constructor<;>decide+kernel
def nWX:bpA:=⟨(nVE 2635 898 32 128 19 0x39e68f3c0de4489c188373e16c796d4c07a08372dd5e32d2c0ee97660ed476d7599a7ee341966651948ad58902d0070ddbc9b694f62d2eafbd530ec9fe793277447f444fae806d3 11 0x3c0ec2b06f10c26c570bf19c36c730f01f03f8811042084087e8f61da3886a8c616a288468750b60fc1080004e12c3688d1543146e8f42104649493527e518a614e29a52ca293d2644948a1011d834c5b8980ee1481580006e1ac4d8c91e846c9f95f2fa65cd69c03a076cf21e83d2798ef1d33886c0cc97d2bc4e8888e41661f0208000f83c8b19cf46aa5578344724f6a0d45490f2ca6acf0a0943a87d079e935a56c76862f79bcb014e872c7f800 8 0xbe000a131b232a30353b3f4347494b4c4e4e4d4d4b4946433f3a363029221b130a000a121a21272d32373c404345474849494a494745423f3b37332d2720191109000911181f252b3035393d404244454645454443413f3c3935302b251f18110900060b1014171b1d1e202021201f1e1c1a1917161412110f0d0c0a0907050402000a131a22282f35393e414548494b4b4c4c4b4a4745423e3a342f29221b120a000a131b222930353a3f4246494a4c4d4d4d4c4b4846433e3a352f29221a120a000a131b232a30363b4044474a4c4d4e4e4f4e4c4a4744403b36302a231b130a000a131c242a31373c4144484b4d4e4f50504f4d4b4845403c37312b231b130a000a131c242b32383d42464a4d4f51525151504f4d4a47433e39332c251d140b000b151d262d343a4044494c4f515353545452514e4c48443f3a332d251d140b000b151e262e353b41464a4e5153555656565554514e4b46413c352e271e150b000b151e272f363d42484d50545758595959585654514d49433d372f271f150b000c161f2831383f454b4f5356595b5c5c5c5b595654504b454039312820160b000c17212a333b42484e53575a5d5f6060605f5d5a57534e48423b332a21170c000d18222c363e454b51575b5e616465656463625f5b56524c453d352d23180c000d19242e38414950565b5f636668696a6a696764605b56504941382f251a0e000d1a26313b444c535a6065696c6e6f70706f6d6a66615b554e463d33281c0f000f1d29353f49525960656a6f727576777775736f6b665f5850483f34291c0f00101e2c38444e5860686e74787c7e8080807e7c78746e6860584e44382c1e100011202e3b47525c656e757b808487898a8a8885817c766f675f554a3e30211100122333414f5b666f7880878c909395959594918c87817a71675c504234241300152738485764707b858d949a9fa2a4a5a5a3a09c968f877d7266584939271400162b3e5061707e8a959fa7aeb3b7bababab8b5b0aaa2998d81736453412d18001931475c6f81919facb7c0c8ced3d6d7d7d5d1cbc4bbb0a4968674604b341b00 34 0xc224abec7087ff70cc21a53b2b084fe437c20d11def0816d011c1fdee6eb07d73057c1ed556e7079244e5c1db850270748d5b7c1c8a671b06fb6de6c1b4d784706aa74d9c1a02eeab06563afac18abe9bb05ff00f9c174953cb05a4fc2dc15dbf0270548597cc1464649304e93f4bc12e33fd70487cee2c1158fe6f04242570c0fc60e0f03be5cc9c0e2ad03b03568bfac0c879c4f02ecc7bfc0adcc11f028122d9c092a862b0213ae58c07712caf01a479d7c05b0f077013393acc03ea088f00c10911c021ca7db004ce644c0048fd86ffd736a5bfe6f357aff6004cebfc8f78b2fee75aa6bfaa9ed82fe6d4175bf8beb7e2fdf1c1f4bf6cdf9aafd74e456bf4d7d2b6fcf6b05bbf2dc611efc772d52bf0dbc15efbf6622abeed60e6efb745575beccb61f6faf10d73beabbd44afa6c9012be8a77c9af9e6e2fdbe68e7106f9600b9abe470c6aaf8d80f12be24e91b6f84ef254be027e576f7c4ba1abddfcd46ef7396aecbdbcd705ef6ad0923bd999ca52f61f98ebbd761f2a2f5911e48bd525f916f5019d17bd2e5ecd2f4711910bd0a1dc72f3df95c9bce59d612f34d16b8bcc0de742f2b99f34bc9be1d2af2253276bc76a8472f18fd39dbc5132962f0f985acbc2b817d6f0624b8fbc0595b4eefca281abbdf6feeaef311e0abbb910d76ee973007bb927916aedfc60a6bb6ba262eed605f59bb447899aecc31305bb1cfc622ec247e42baf52e60eeb84a39bbacd1928eeae3c01b),⟨241,(mUE.affine 241 12 23 16 18 0 0x4dc62995279b1d7df621596c0d9927b851ae975a9bacf6b4259d61e29ab6f3f554456a7545d48401a83aef4edbb69a831d2e9d9a5069f4873168b0645 0x445c445c445c4705445c445c445c445c445c445c445c445c445c445c445c445c445c445c445c8281 0x2002b101568080302ab00d5503ff812a70554017f906a8800000000000000000000000000000000000000000000000000000000000c34c00000c34c30d30c34c30d30c34c30d30c34c30d30c34c30d3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043e261f12cba703e25536ba5d37db3047c4a62f4e8cb700000),(mUE.affine 241 32 36 29 29 0 0x8cce4a8ae67eacd37c5180e25644221f60ef3657b71a82d62f75612674cd0291fad1f3f7 0xd16a669c7665be96f19638818036f2fc4ce61212a6286fafa203815c5a 0xecee4e95e71f6da214f23cb96ff2839a839b0f9aaad8333005404fb3bc0000000027e0f20455bc844a052803fd2522309cf15a2551ba16fe6908ecee4dce997fca63becf9aa17196b1845cb672a690d2df7a4611f769546cb336a277116c8d7d305043d4d561294f8b03f90d5006ed410000000002b9da204b888e051b8f1c469b9fe36394c2268757699ede8410c26056a81058566d3e1b3dad5dc24632fbb52f94e1c31123c6f22a49febfab97d32ff92c2460e4d8428f3e80e2b5922bb73c83e6a4dbbdd3315b3aade8c690e065ad529fa9d3be01367ae0891988df451d4910000000104ef56481cc71f41ad21ca1b6050d190d90e944461e4efff0caa6e51dd6ebf28ac6f2c836c30f203ae2ba5e0141abb17a3a969827b3ad2ad43b6cd8741f848c1c94e6b38aa2019154e91410862b6b59294626a90f1b4c46d108a02af2a171060f5e05f5097020da97e0a8d5e502e7310009d14ec016461600000000061de200aa1a780c060940a7e90c081e86305d81d803e9faaa28c620d19aeaed0fbce36897995a859e8bc834795fd9e4bacd514d33429cd671533bc7e2166e88889a5a710417d43a1b772010b4acc9449122bc1cf6eba0b20db1841e9d3416dc53a0793cf6023a35b807fbfbc015507c00000000032b74006174e0074a572066e7b1051b5ed03aa3de428344921a574751096b120a3c5c4c6302eb83aaa7282260b1b13e4d2a8b6624f46778fbf243b3ae0fbd4cc46c3bcf82e0192e13479ac07f1b3e03372c021444e8d07bd34782d678240fc69ee0505b6b0182895805a9a6400d1714000000000209f5804b1d38053f482049acc70397768029f810c1c442de12702130bb4116872d4808457a27e293c01c1818f4c0df472307f8d47448767501a1c56f8b5d2ab44e0b46a21409350e01be305c2988425547fc0ec117b05a774c82192d1c0be2f2a03c23ab011e79c804769d40084af00000000001a51380380fb803c1ae003366ad02927b781da1fac144600e0d437d00864fa3852959e431efa941db03ca115ed018a0c3fa85c14afc3438acd000000381ce0fec1d8af5416b8b070f77f1709e783c8612070239e85bd21c23e09361a5ccafbb5c062bcbde36dee611e44f581095bb8e90adddb4e816d5aa6f749d6d578f6c3ddb9968b253837d8a39ddb04e84fbf75598571988467802ea5263c3b38e9b2da46a40b5640d3228f999100000000),(mUE.d8m 24 151 0x65e47d6673506705ec67982a682a1968bba0694cdf69ddbe6a6e466afe846b8e726c1e036cad386d3c356dcae26e59406ee7506f75147002a3708fe3711cd571a98f7235fe72c22f734e2a73d9d774654e74f083757b8176063b7690c9771b1677a51b782f0878b8af79423679cb7e7a548e7add697b66147bee907c76d67cfef27d86eb7e0ea47e962f7f1d897fa4c880659880b2ae81396f81c00882467482ccbd8352fb83d90f845f3084e555856b5a85f16486775486fd3e87e2868808ca888e92891442899a0c8a1fb98aa55b8b2afa8bb08f8c36238cbbae8d41398dc6da8e4c628ed1c98f57448fdcbe90624290e7b9916d2f91f27f92780e92fd8b9382f1940878948dfd9513599598c9961e6896a3f197295d97af0d9834b898ba27993fdf99c5729a4b349ad0c89b56839bdc3b9c61c89ce7cd9d6d779df3329e79219efef39f84a2a00a8ca0905fa11653a19c25a221e6a2a823a32e32a3b479a43a9fa4c10ba5474ca5cd75a653c3a6da1ca760c1a7e70fa86da2a8f490a97b30aa0225aa88dbab0fc7ab9684ac1d89aca456ad2b64adb233ae3908aec02faf4724afce15b0554fb0dc49b16350b1ea44b27159b2f8c4b37fdbb40709b48e2eb51564b59ca8b623d9b6ab2db73286b7b9deb84134b8c8a1b94fa7b9d71cba5e9fbae62dbb6da4bbf500bc7c7ebd041abd8bb3be1300be9ac8bf2261bfa9c5c0319dc0b918c140bdc1c889c25010c2d800c35f7fc3e763c46ef3c4f6e3c57e78c605f7c68df6c715b4c79d7bc82547c8acefc93497c9bcb3ca4451cacc0ecb5439cbdc05cc63bfcceb64cd7345cdfb61ce830acf0ae8cf92a2d01a61d0a223d12a10d1b1cdd23985d2c161d34932d3d0f5d458d5d4e0a2d56859d5f026d677d7d6ffc9d7876ad80f48d896ffd91eefd9a6b3da2e7adab5a8db3d6bdbc52adc4d16dcd4c5dd5c67dde3c4de6b7adef352df7b14e00250e08a14e111bae198d0e220a1e2a84de32f97e3b728e43ec5e53a5eea9751 0x20008001028e4d29966c168bb200044600000040010002051c9a532cd82d176400088c000000800200040a3534a659b05a2ec800112000000100040008146a654cb360b45d900022600000020008001028d4ca9966c168bb200044e00000040010002051a99532c982d176c0008a4000000800200040a3532a659305a2ed800114800000100040008046a654cb260b45db00022a00000020008001008d4ca9564c168bb60004580000004001000201189952ac982d276c0008b400000080020004023132a559305a4ed8001168000001000400080462654ab260b49db00022e00000020008001008c4ca9564c1693b60004600000004001000201189952ac982d276c0008c000000080020003fa3132a559305a4ee800118800000100040007f462614ab260b49dd00023300000020008000fe8c4c29564c1693ba00046800000040010001fd169852ac982d27740008d800000080020003fa2d30a559305a4ee80011b000000100040007f45a614ab260b49dd00023700000020008000fc8b4c29564c1693ba00047200000040010001f9169852ac982d27740008e800000080020003f22d30a459305a4ee80011e000000100040007e45a6148b260b49dd00023d00000020008000fc8b4c29164c1693be00047a00000040010001f51497522c982d277c0008fc00000080020003ea292ea459305a4ef800120000000100040007d4525d48b260b49df00024200000020008000fa8a4ba9164c1693be00048600000040010001f51497522c982d277c00091400000080020003ea292ea459305a4ef800122800000100040007c4525d48b260b49df00024600000020008000f8894b29162c0693be00049400000040010001f11296522c580d277c00092c00000080020003da252ca358b01a4f0800126800000100040007b44a5948b160349e100024d00000020008000f6894b28d62c0693c200049c00000040010001ed129651ac580d278400094000000080020003da212ca358b01a6f0800128800000100040007b4425946b16034de100025300000020008000f4884b28d62c069bc20004a800000040010001e9109551ac580d378400095800000080020003d2212aa358b01a6f080012b000000100040007a4425546b16034de300025700000020008000f4884aa8d62c069bc60004b200000040010001e90e9551ac580d378c00096800000080020003ca1d2aa358b01a6f180012e000000100040007943a5546b16034de300025d00000020008000f2874a28962c069bc60004c200000040010001e50e94512c580d378c00098400000080020003c21d28a258b01a6f180013100000010004000784325144b16034de300026400000020008000f0864a28962c069bc60004ca000000c000cdc1e10c94512c180d378b36699c00000180019c83c21928a258301a6f266b134000000300033907742a4d44b06034de4cd2a6c00000060006760ee8549a8960c069bc999e4da000000c000cec1dd0a93512c180d379332e9b400000180019e83ba1526a158301a6f2664137800000300033f07642a4d42b06034de4cc4a70000000600067e0ec8549a8560c069bc99824e4000000c000d001d90a9350ac180d37932f69cc0000018001a103aa1126a158301a6f365c13b80000030003420754224942b06034de6cb727800000060006880ea844928560c069bcd9674f4000000c000d101d5089250ac180d379b2c29ec0000018001a303aa1124a158301a6f365693d80000030003480754224942b06034de6ca9a7d00000060006900e8834928560c069bcd94d4fc000000c000d241d10692502bd80d379b28ca080000018001a483a20d24a057b01a6f3650141800000300034b07341a4540af6034de6c9ca85000000600069a0e68348a815ec069bd193350c000000c000d341cd0491502bd80d37a325aa200000018001a7839a0922a057b01a8f464994500000030003500734124540af60351e8c9028b00000060006a00e48248a815ec06a3d191a51a000000c000d481c90491502bd80d47a3228a380000018001aa039205209f57b01a8f4643549000000300035407140a413eaf60351e8c83a9300000060006ac0e2814827d5ec06a3d190152a000000c000d5c1c502904fabd80d47ab1f6a580000018001ab838201209f572fda8f563d54d0000003000359070402413eaf60351eac77a9a00000060006b60e0804827d5ec06a3d58e9536000000c000d741c1008f4fab97ed47ab1c6a7c0000018001ae8382011e9e572fda8f5637550000000300035e06f3fa3d3cae5fb51eac6baa200000060006bc0de7f47a795cc06a3d58d2546000000c000d801bcfe8f4f2b97ed47b3198a9c0000018001b10371fd1c9e572fda8f6631954000000300036306e3f2393cae5fb51ecc602ac00000060006c60dc7e472795cbf6a3d98bb55a000000c000d941b4fc8e4f2b97ed47b316aabc0000018001b38369f91c9e572fda8f662bd58000000300036806d3f2393aae5fb51ecc552b200000060006d00da7d46a755cbf6a3d98a4568000000c000da81b4fa8d4eab97ed47bb13ead40000018001b60361f51a9d56afda8f762655c800000300036d06c3ea353aad5fb51eec4a2ba00000060006da0d67c46a755abf6a3dd88e57c000000c000dbc1acf88d4eab57ed47bb112afc0000018001b88359f1189c56afda8f7621161800000300037206a3e23138ad5fb51eec3f2c400000060006e80d47b462715abf6a3dd87958c000000c000dd81a8f68c4e2b57ed57c30e8b1c0000018001bb8349ed189c56afda8f861b96580000030003770693da2d38ad5fb55f0c34acc00000060006f20d27a45a715abf6a3e18645a0000000c000dec1a4f48b4e2b57ed57c30beb440000018001be0341e9169b562fdaaf861696a800000300037e0683d22d36ac5fb55f0c2aad600000060006fe0ce794526d58bf6abe18505b6000000c000dfc198f08a4d2b17cd47c3096b840000018001c18331e1149a562f9a8f961197100000030003840653c22534ab5f351f2c20ae600000060007080ca7844a6958be6abe583c5ce000000c000e18194ee894d2ad7cd47cb06ebac0000018001c38329dd129a55af9aaf960c97600000030003880643ba2134ab5f355f2c16af000000060007120c6764426556be6a3e58285ea000000c000e2418cec884caad7cd57d3048bd80000018001c50311d90e9955af9aafa607d7d000000300038b0623aa1d32ab5f355f4c0d2fb00000060007180c27543a6154be6a3e9815605400000c000e38184ea874c2a97cd57d3022c088000018001c80309d50e98552f9aafa603180c0000030003930613aa1d32ab5f355f6c04301000000600072a0c27543a6556be6abed803600c00000c000e5c188ea874caad7cd57daffebff8000018001cd0311d50e9955af9aafb5fe97fa00000300039c0623aa1d32ab5fb59f6bfb2fec00000600073c0c47543a6556bf6b3f17f15fc400000c000e80188ea874caad7ed67e2fdabf68000018001d18311d5109955afdacfc5fa17e80000030003a50623b22132ac5fb59f8bf22fc800000600074e0c4764426958bf6b3f57e05f8000000c000ea4188ec884d2b17ed77eafb6bed8000018001d58311d9109a56301aefd5f5d7d70000030003ad0623b22134ac6035dfabe9afa600000600075e0c4764426958c06bbf97ce5f3800000c000ec418cec884d2b180d77f2f94be50000018001d98319d9109a56301b0fe5f197c60000030003b50633b22134ad60361fcbe12f8400000600076e0c67644a695ac06c3fd7be5ef800000c000ee418cec894dab582d87faf72bdc8000018001dd8319d9129b56b05b0ff5ed57b50000030003bd0633ba2536ad60b61febd8af6200000600077e0c67744a6d5ac16cc017ad5eb400000c000f0018cee894dab582d9802f52bd48000018001e10319dd129b56b05b3005e957a50000030003c40633ba2536ae6136600bd0af4200000600078c0c67744a6d5cc26cc0579d5e7400000c000f1c190ee894dab984da80af32bcc8000018001e48321dd149c57309b5015e557950000030003ca0643ba2938ae6136a02bc8af220000060007980c877452715cc26d40978d5e3400000c000f38190ee8a4e2b984da812f14bc50000018001e78321e1149c57b0db5025e197860000030003d10643c22938af61b6e04bc12f040000060007a40c878452715ec36dc0d77e5df800000c000f50190f08a4e2bd86db81aef4bbd0000018001ea8321e1149c57b0db7035dd97760000030003d60643c2293aaf61b6e06bb9aee60000060007b00c87845a755ec46e41176f5dbc00000c000f64194f08b4eabd88dc822ed6bb58000018001ed0329e1169d58311b9045da17680000030003dc0653c22d3ab06237208bb22ec80000060007ba0ca7845a7560c46e4157605d8000000c000f78194f28b4eac188dd82aebabae8000018001ef8329e5169d58311bb055d657590000030003e00653ca2d3cb062b760abaaaeaa0000060007c20ca7945a7960c56ec197525d4800000c000f88194f28b4f2c58add832e9cba70000018001f20329e5189e58b15bb065d2d74b0000030003e50653ca313cb162b7a0cba3ae8e0000060007cc0ca794627962c56f41d7445d1000000c000f9c198f28c4f2c58cde83ae80ba00000018001f40331e5189e58b19bd075cf573d0000030003e90663ca313cb16337a0eb9cae720000060007d20cc7a4627d62c66fc217365cd800000c000fa8198f48c4fac98cdf842e66b998000018001f58331e9189f59319bf085cbd72f0000030003ec0663d2313eb26337e10b962e580000060007da0cc7a46a7d64c76fc257285ca000000c000fb8198f48d4fac98ee084ae4ab928000018001f70331e91a9f5931dc1095c897220000030003ef0663d2353eb263b8212b8f2e3c0000060007e00cc7a46a7d64c77042971b5c6c00000c000fc419cf48d502cd8ee0852e30b8c0000018001f88339e91aa059b21c30a5c557150000030003f20673da3540b36438614b88ae220000060007e60ce7b46a8166c870c2d70e5c3800000c000fcc19cf68e502cd90e185ae16b858000018001fa0339ed1ca059b21c30b5c217080000030003f40673da3940b36438618b82ae0a0000060007ea0ce7b4728168c9714317015c0400000c000fd419cf68e50ad192e2862dfcb7f0000018001fb0339ed1ca15a325c50c5bed6fb0000030003f60673da3942b464b8a1ab7c2df00000060007ee0ce7b4728568c9714356f55bd400000c000fdc1a0f68e50ad192e386ade4b790000018001fc0341f11ca15a325c70d5bbd6ef0000030003f80683e23d42b46538e1cb762dd80000060007f20d07c47a856aca71c396e95ba400000c000fe41a0f88f50ad594e3872dccb730000018001fd0341f11ea25ab29c90e5b8d6e30000030003fa0683e23d44b5653921eb702dc00000060007f40d07c47a896aca7243d6dd5b7400000c000fec1a0f88f512d596e487adb4b6d0000018001fd8341f11ea25ab2dc90f5b5d6d70000030003fb0683e23d44b665b9620b6a2da80000060007f80d07c47a896ccb72c416d15b4400000c000ff01a4fa90512d996e5882d9cb670000018001fe0349f520a25b32dcb115b2d6cb0000030003fc0693ea4146b66639622b642d900000060007fa0d27d4828d6ccc72c456c55b1400000c000ff41a4fa9051ad998e688ad84b610000018001fe8349f520a35bb31cd125afd6bf0000030003fd0693ea4146b76639a24b5e2d780000060007fc0d27d4828d6ecc734496ba5ae800000c000ff81a4fa9051add98e6892d6eb5b8000018001ff0349f520a35bb35cf135ad16b40000030003fe0693ea4548b766b9e26b58ad620000060007fc0d27e48a916ecd73c4d6ae5ab800000c000ffc1a8fc91522dd9ae789ad56b558000018001ff8351f922a45c335cf145aa56a90000030003ff06a3f24548b866ba228b532d4c000045fff7fe0d47e48a9170ce744516a35a8c00008bffcffc1a8fc91522e19ce88aad40b500000117ff9ff8351f922a45c339d1155a7969e000022ffebff06a3f24548b8673a22ab4dad36000045ffc7fe0d47e48a9570ce74c556985a6000008bff8ffc1a8fc9252ae59ce98b2d2cb4b0000117fedff8351f924a55cb3dd3165a4d693000022ffd3ff06a3fa494ab967ba62cb482d20000045ff97fe0d47f4929572cf74c5968d5a3400000c0010001acfe9252ae59eea8bad16b458000018002000359fd24a55cb3dd5175a2168800000300040006b3fa494ab967baa2eb41ad060000060008000d88049a9d76d17646966959a40000),(mUE.d8m 4 4 0xfedcba9876543210fedcba9876543210fedcba98765432100fedcba98765432210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba98765432110 0xfeeeeeeeeeeeeeeeeddddddddddddddddcccccccccccccccccbbbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaa99999999999999998888888888888888777777777777777766666666666666665555555555555555444444444444444433333333333333332222222222222222111111111111111100000000000000000)⟩,⟨[mUv 0xef68be1c785bee027c000090c8c5ee,
mUv 0xf05e923ec18bdd0f94000090d7c65b,
mUv 0xf4a130412edbb43bc0000090ed66f6,
mUv 0xf864925544c384e41c00009114c814,
mUv 0xf969de9d32e34651280000914be8fc,
mUv 0x101edda782ae2dfe2c8000091680aac,
mUv 0x104b064401d02882c640000918b6bc7,
mUv 0x108339c75152a4d1ed0000091aeeca2,
mUv 0x10af61a693421f9b2ac000091c38dba,
mUv 0x10d38587c9349afa53c000091e82e7f,
mUv 0x10df92a2648c1606fd4000091ee6f58,
⟨(both ⟨0,27552326,23306495⟩ ⟨565426,26986900,22741069⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8310,0,0,0,0,[]⟩,
⟨(both ⟨0,27632775,22736935⟩ ⟨824118,26808657,21912817⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8311,0,0,0,0,[]⟩,
⟨(both ⟨0,27701549,22305186⟩ ⟨1024475,26677074,21280711⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8312,0,0,0,0,[]⟩,
⟨(both ⟨0,27763288,21966058⟩ ⟨1188124,26575164,20777934⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8313,0,0,0,0,[]⟩,
⟨(both ⟨0,27817727,21683865⟩ ⟨1325803,26491924,20358062⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8314,0,0,0,0,[]⟩,
⟨(both ⟨0,27865508,21441608⟩ ⟨1443614,26421894,19997994⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8315,0,0,0,0,[]⟩,
⟨(both ⟨0,27907624,21230311⟩ ⟨1545654,26361970,19684657⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8316,0,0,0,0,[]⟩,
⟨(both ⟨0,27944898,21044009⟩ ⟨1634830,26310068,19409179⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8317,0,0,0,0,[]⟩,
⟨(both ⟨0,27978410,20878888⟩ ⟨1713701,26264709,19165187⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8318,0,0,0,0,[]⟩,
⟨(both ⟨0,28008521,20730703⟩ ⟨1783930,26224591,18946773⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8319,0,0,0,0,[]⟩,
⟨(both ⟨0,28035881,20597161⟩ ⟨1847012,26188869,18750149⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8320,0,0,0,0,[]⟩,
⟨(both ⟨0,28060084,20477763⟩ ⟨1902712,26157372,18575051⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8321,0,0,0,0,[]⟩,
⟨(both ⟨0,27982397,20422729⟩ ⟨1991217,25991180,18431512⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8322,0,0,0,0,[]⟩,
⟨(both ⟨0,27595620,20451297⟩ ⟨2250191,25345429,18201106⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8323,0,0,0,0,[]⟩,
⟨(both ⟨0,27441938,20072199⟩ ⟨2594747,24847191,17477452⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8324,0,0,0,0,[]⟩],(entry 1 0x0),0⟩,⟨[mUv 0x1233a5bc0cf305c45eb5e69e74004000,
mUv 0x123465e8259275bfad0ddf5e58060003,
mUv 0x123666ac37a495ad0a34001df4088032,
mUv 0x123b27e22ddb5d8f987c001df40b6047,
mUv 0x123f68fc456e3d737358001df4138070,
mUv 0x124f6a5c376b5d4e6360001df42a20f0,
mUv 0x1258eb4409babd3468c4001df42b6155,
mUv 0x12626b6e12c82d2fb194001df430616f,
mUv 0x12652bb807ac5d270e60001df431e18c,
mUv 0x13106bd63d6b4d2372c8001df43da197,
mUv 0x13142cca486bbd064890001df45381f1,
mUv 0x13156de64fcc24e20d5c001df46202a7,
mUv 0x13182f0e4ca2fcb9eee8001df46f831a,
mUv 0x13197018506dec933f8c001df48f238d,
mUv 0x131c710c432cc46da0b4001df498e47c,
mUv 0x131c71dc071cc44b7810001df49a84d1,
mUv 0x131db1f447a9a44758c4001df4a744dd,
mUv 0x131eb2c6398fc4227ca8001df4afc543,
mUv 0x131fb36a05cd840426d0001df4b4c5a4,
mUv 0x1320696e4e49ec0055dc001df4cb65ae,
mUv 0x13222ab03f1b53d7be9c001df4d36662,
mUv 0x13232ae0087fd3b780f8001df4d526a1,
mUv 0x1323ec524c524bb1d31c001df4e166b5,
mUv 0x1325adcc5079ab89c8fc001df4ede71c,
mUv 0x13276f1c49ae6b5f4b9c001df50847a1,
mUv 0x1328b0704dca1b37f26c001df511284b,
mUv 0x1329f1041f4f930df78c001df5160898,
mUv 0x1329f138055b0afaa9d0001df51728b8,
mUv 0x132b31f82d5102f4edbc001df51dc8c7,
mUv 0x132b323a024bcad8c000001df52008fc,
mUv 0x132b728c13f44ad42924001df5218905,
mUv 0x132bf2f01451e2c69b0c001df524c91b,
mUv 0x132bf32206ce8ab8d17c001df525c929,
mUv 0x132c738614adf2b16fc0001df529a946,
mUv 0x132cb41e24c322a32354001df52f495a,
mUv 0x133c347e158ec28d1000001df537298a,
mUv 0x133cf514254caa7de2e8001df54329c1,
mUv 0x133d75761696826692bc001df549ca33,
mUv 0x133df5dc1714c2565bac001df54c4a57,
mUv 0x133eb60e07798a4621b4001df54e4a6f,
mUv 0x133f367217e05a3d0e74001df5514a7a,
mUv 0x133fb6a4065ea22b746c001df552ea94,
mUv 0x133fb6d8067802228104001df5546aa3],(mUE.d8m 4 2 0xa9887665544433222110ffeedccccbaaa9999999888888877777777666666665444444433333333321111111000000000feeeeeeeedddddddddddcccccccccccbbbbbbbbbbbbaaaaaaaaaaa999999999987776555555555440 0xaaaaaaaaaa5555555555555555555555555555555555555540000000000000000000000000000000000000000),0⟩,⟨[mUv 0x3c16fa067805065930000d0c000000,
mUv 0x781c701ffa6cbb505099ca2027a0f0,
mUv 0xe51d68491034acfa6c774994402151,
mUv 0xe71fb24d0eac89cd304a474860a21b,
mUv 0xe8a1fc5189ec647f601d046084e310,
mUv 0xeb244437237c3cbf2000419c98e42f,
mUv 0xeca5c04da7fc220b38000004ae04d4,
mUv 0xef5d064d938bfbcbcc000004cd6579,
mUv 0xf1dfa6530733d56b4c000004e16679,
mUv 0xf4622a52ab0bac0e4400000503071c,
mUv 0xf6e4c258c28382b4a400000517282a,
mUv 0xf967385818b355fc5c00000529a8c7,
mUv 0xfbe98656c9532952180000054ae95a,
mUv 0xfe6baa54a6bafcf4d80000055a2a62,
mUv 0x100add65b64d2d1662000000568aad7,
mUv 0x102afd258d2e2a1fda000000586cb53,
mUv 0x105319e553aa273672800000594ec53,
mUv 0x106f36c5d2d124640c8000005ae0cc3,
mUv 0x108750658f532145a78000005bbad85,
mUv 0x10a7668531359e3ca74000005cf2de5,
mUv 0x10bb7cc5ceac1b58e58000005e48e7f,
mUv 0x10db8f855ead1810878000005ee6f2c,
mUv 0x10df9340678014e5be8000005f04f82,
⟨(both ⟨0,26616583,23643721⟩ ⟨900002,25716581,22743719⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8309,0,0,0,0,[]⟩],(mUE.d8m 4 1 0x65555544444433333322222221111111100000000ffffffffffeeeeeeeeeedddddddddddcccccccccccbbbbbbbbbbbbaaaaaaaaaaaaa9999999999999888888888888887777777777777766666666666666655555555555544444444444444444443333333333333333333222222222222222222211111111770 0xffffffffff800000000000000000000000000000000000000000000000006),0⟩,⟨[mUv 0x12356350067805cfa9b8001cf4000000,
mUv 0x125c26922f9ab570e3c9971a242a209b,
mUv 0x126ca6ea0a94cd5a45359299642de15b,
mUv 0x12fee6f81d7f355634b18b18e035a177,
mUv 0x12ffe77e4b17954820bc0018b04be1b4,
mUv 0x1301e90a4f1a5d2317600018b05f8268,
mUv 0x13046a924d85bcfbe0b00018b06f8305,
mUv 0x13062bf851c3f4d558480018b092438d,
mUv 0x13082d58565e3cac7d6c0018b0a36499,
mUv 0x130a6eb45446c48119d40018b0b5c526,
mUv 0x130c6ff051770c5686c00018b0cf25c2,
mUv 0x130e65445613142d31ec0018b0df0680,
mUv 0x130fe72052977c01494c0018b0ede704,
mUv 0x1311e904576523d6e6d40018b10be7a1,
mUv 0x1313eac45315f3a9c8580018b118e86a,
mUv 0x13156c885836e37e932c0018b125c8d4,
mUv 0x13172e2452e6ab505cb40018b1382946,
mUv 0x1318afc458615b248c0c0018b14f4a0c,
mUv 0x1319f13651eaaaf57b040018b15a2a8a,
mUv 0x131b72ac57cb82c94b540018b163aad7,
mUv 0x131c73f24fc9629985880018b174cb28,
mUv 0x131db53a561aaa6d4d2c0018b186cbad,
mUv 0x131eb6845e2ba23d404c0018b1924c53,
mUv 0x131fb79c5460420817380018b19b4ca0],(mUE.d8m 4 1 0x7777766666655555544444443333333222222221111111100000000fffffffffeeeeeeeeeddddddddddccccccccccbbbbbbbbbbbaaaaaaaaaaa999999999999888888888888877777777777776666666666666555555555555554444444444444433333322111111111110 0x3fffffffffffff8000000000000000000000000000000000000000),0⟩,[mUv 0xf7a8566ebc1c389cac001228878314,
mUv 0x101228c6c2a9bee5a10001228ab44ab,
mUv 0x10525cc43512b9da75c001228d00609,
mUv 0x106eada90e9bb5d98080012290786f0,
mUv 0x111af56909102f49b6800122928e88e,
mUv 0x115f400c3ea128bb5600012295ae9c1,
mUv 0x11935cc4030ba0e4d50001229680b11,
mUv 0x11b781a849a61d6d6ac0012298aeba6,
mUv 0x11f394e56836987c6d4001229944c6c,
⟨(both ⟨0,29643610,21704725⟩ ⟨324376,29319234,21380349⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8325,0,0,0,0,[]⟩,
⟨(both ⟨0,29671470,21516700⟩ ⟨400738,29270732,21115962⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8326,0,0,0,0,[]⟩,
⟨(both ⟨0,29691304,21383831⟩ ⟨454434,29236870,20929397⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8327,0,0,0,0,[]⟩,
⟨(both ⟨0,29705491,21289639⟩ ⟨492432,29213059,20797207⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8328,0,0,0,0,[]⟩,
⟨(both ⟨0,29717718,21224662⟩ ⟨521509,29196209,20703153⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8329,0,0,0,0,[]⟩,
⟨(both ⟨0,29720062,21180918⟩ ⟨549282,29170780,20631636⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8330,0,0,0,0,[]⟩,
⟨(both ⟨0,29589586,21170898⟩ ⟨605329,28984257,20565569⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8331,0,0,0,0,[]⟩,
⟨(both ⟨0,29340149,21163895⟩ ⟨732302,28607847,20431593⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8332,0,0,0,0,[]⟩,
⟨(both ⟨0,28785063,21154738⟩ ⟨1029963,27755100,20124775⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8333,0,0,0,0,[]⟩,
⟨(both ⟨0,27925989,21028833⟩ ⟨1657493,26268496,19371340⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8334,0,0,0,0,[]⟩],⟨⟨48,(entry 36 0xf64809a08e08cf587bc8e9e514fb5c76ac14a5f8d9a7a95b344bc285f13bb01792f963336d11393ed61e18134158c692421505d8684448b623e504263849633c97c7f2c37ba4f04e3395f965230045a4f02ce8f6fb12a2e40fa127c39a815259bffc7123d7faed22263fb16d210cf7eaf1ff1c187c1f090e35e1e4be32fb1d97849521d077f20c1c9829cc01c2c1dd581bdd26d7d1b8f401ac1882cedcd1699c4e93160a0596115b32945b154be453a14db52a7f14625164b13dff1bc31352888e612b8bd45d1210b3dc11157aecd1108860b500f97b8c590e7a40727),(entry 23 0x26c1e0cd22199959d33042a65ba34cad8299429b324a9e64200cc72ea98bec5312f6a61af0cc1d77980a1b2fa8ca5e7abcbb47c9733432dfb1a5b1f5cb4910965c6b2c572e57fe94ae9d995aca32b14ea55b4a4aa7ee9537732a47d654418ca80de94f2f7689573cf31189d0878385dc86ce1e8d131298f20e2f2b6c581c78a1d7592211c1f43b6324cd8450590347d8)⟩,(entry 6 0x155534d34d14513cf3cd34b2cb2492491c71c51450c30c3041073c6fb6ba6796385f75b657)⟩,⟨⟨57,(entry 36 0xa7e885ac77f7a4dca961ee4894c5a66fca34524e7a3c94b8aa7b1244ee854703eaa4a26339716e47c3484f6ce52ff3d5f432bc4228cc27f5dc950248524fdf216be21e31eceb529f1c6ce90e21a62a4d1e189e52dfc1712c7bd315b5f459614939d0cb139fea7cd12c1c51b51205771631165605e010dd3000c10698c6c31007d68b80fb5fec010f675a4cc0f265a36a0ee775ce40eb4965d60e830da560e52ce4c00e2d19d420e0829d920de3f86ab0dc94cf3b0daf072300d9524b7c0d7ba38210d6ad7a7c0d5a3572a0d49bc4880d396b9220d2942bb60d194132a0d114efed0d09666930d01876060cf9b1d310cf1e5b030cea22e6d0ce2696630cdab91da0cd311cab),(mUE.affine 59 8 22 19 16 0 0xf92d174df299402a53e4152c832069da7117b78347d8 0xf387c445c10646a06f9217b624458244582710 0xaae6000000004e2075309c409c4075304e20000000055ee296afa76c91197ac63d630000a1d55ede1be700000b291652488ba1d48b8437cf0b2a05950000217b42f68b8153b8217e16540b2a00001be637cc53b2217e1be9165410bf0b2a05950000217b00010001000100010001000100010000)⟩,(mUE.d8m 4 5 0xac3fb951b731fdb751fdb9775531dbb99997777555555533333333311 0x3dab14842108318c621084210421084210842000000000000000000000000000000000000)⟩,⟨⟨65,(entry 36 0xa7e885ac7831de2e56717fa90d166b7013b05faa8e19a5aafbf0d256b9b96a3539f32a8f5142065064efe03b164d5aceed54bc44884c4a39f97df4939a179f483e7732f474858aa54656bde744569eae634481dfa73439e25302432ddfdff42becc8044250da12041e3919b241777b14c410c4183240a228e2e4038dc3853fd0b07f23f6994b823f0355e5f3e9e0507d3e396f2013dd60b28e3d73622833d11631ef3cb0850723c5050e683bf12cb843b92c38083b35593bd3ad898ee93a7cd79463a21c031939c7a7c1d3915a7c603866e8a0037bb15542371271dee366c7647335c98887f352964a47348bf99dc33a4ba54632c385bca31e7a0e0130cb114a02fb7bc3c42e6c090972d2d8c2b62b847fb3229baa6e4027a4fbec32557cfc4222bd5b8621fad1f3f7),(mUE.affine 67 24 22 17 20 0 0x26f941a91144347d8 0x6596c88b9aef6 0x9f81a56a312bacc11cd704bf6003cd000000408f0c57a14a65213ac2dcf33a63a4b3dd5c1806cf237dcc68ea699f80c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000316a9d290db3b7194dd5760395729d3850119764fa9c8db7e6fc6051d4233ddfb9e7d3fed669f2f93f0005e8c1bd8f79c0a1f9b7b160f7700000)⟩,(entry 9 0x3c1b0c85e2cd58a650a75329649a411c8c452210c8441205007f3f1f4f87b3d1e4f0773b1d4e873391c4e06f371b4d86b351a4ce6531984be5d2d964ac532813090431f0dc5e250c82800)⟩,⟨⟨41,(entry 37 0x29fa216b1d0dde923e879c71e0be3936889f11af8cb1292c6bd6998c5c19553c7a9f4c85df5343fdbc448bda987ed3eef2a4259c2df40884c963b607a59e7f06bf289a4b3d1925491afac8357463383b003431c1ac7cef0c0c2e496da058d92652428d27943712c94c21608b358ea40411ab3af81e9346dc50e77b61b606e3fe6ee834cfd74ba196d8d90a0c4cc1f7685fabeff2c27e7ae6a4127c8b19f08f7bcc9a846cf630cc232dbd1b81177d042708a7ba9c80445ea04fc21955b434106105856),(entry 23 0x1360f0641648c53c9d897b5311be26210b4c3ac39866e130a6b260ff44c13b3980a1b2fcfda5f0374bca759768f92e704a5bf634b5f09967e992c747a57c3fcad3e09559a12a170253090ca3c829434a927ea5e4eea5c9c27093540d2652a547dba58b2c8e1279222186883fa928783900dde441875882798c0347d8)⟩,(mUE.d8m 8 1 0xe0b6a0111111110f0f0f0f0d0d0b0b0b0b0909090707070505030303010101012523211f1d1b19171513 0x38000000000)⟩,⟨[mUv 0x12356350067805cfa9b8001cf4000000,
mUv 0x1256a78837d2756a4938001abc27a09b,
mUv 0x1269e8aa1ccaa54ec6bc001abc306151,
mUv 0x1306a9364951ed410464001abc3f618f,
mUv 0x13086a944cf2451cc3c8001abc58c201,
mUv 0x130aebee50f134f685d0001abc68c2ca,
mUv 0x130d2d44555abcce1fc8001abc84e353,
mUv 0x130fae94531dbca34a6c001abc98e42f,
mUv 0x1311afc6502d1c79602c001abca864d4,
mUv 0x1313f0da54770450c26c001abcc1454c,
mUv 0x131566a250d46c25ba90001abcd14616,
mUv 0x1317687455432bfc559c001abce08692,
mUv 0x13192a2050d0abd069ec001abcede70b,
mUv 0x131b2bd45570fba67cd8001abd0ac7a1,
mUv 0x131cad5c4ffd8379e2c0001abd16085f,
mUv 0x131deeec54ccdb4fbe74001abd2188b9,
mUv 0x131fb0504e2f7322c09c001abd2e891b,
mUv 0x1320f1b65327faf8c724001abd46697a,
mUv 0x132232ec4afd9acbc288001abd514a4e,
mUv 0x1323b4265019aaa272b4001abd5a2a97,
mUv 0x132475645661ba760a90001abd62cad7,
mUv 0x1325b68c5685a245c14c001abd6d4b1d,
mUv 0x1326f7462ca05210425c001abd76aba6],(mUE.d8m 4 1 0x6665555555444444333333322222211111110000000ffffffffeeeeeeeedddddddddcccccccccbbbbbbbbbbaaaaaaaaaa999999999998888888888877777777777766666666666665555555555555444444444444433333333333332222211111111110 0x7ffffffffff000000000000000000000000000000000000000),0⟩⟩
set_option maxHeartbeats 240000000 in
theorem nW0:d06 nWX brV nWU:=by
 constructor<;>decide+kernel
end ahk.Certificate.a9e.a9c.aAy
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy
open aOL.bpD
def nWH:bpA:=⟨(nVE 2561 910 48 96 20 0x9dd709b4cd983d394b8f90bd98c4788752481d867bd3d753c36e07d662b35d97c543b449fdf3ebfd32522246b2147dc00a2a 12 0x610bd11516a1bb2092532992dd31c35738e3c13f041c4444694894a44bb4ce4dd4e84ee4f14ef4e84dd4cd4b94a048346243b40f3de3a836d32d2e829f2501fb1a11410dc0710000da1ad27b3414014bc56f61c6c37627fb88c91699aa15a88af5b59bb5c08c52c94ccccfbd21d3cd4dd53d4ed3ed21cf7cc1c7dc2bbc9b57ad5a3f9968d88017116024d03751e3000 10 0xa2e8aa2687a12809f2779c66a98e5b946488fa3389a1a835ff7bde0741be6b19a61d735814d4e92644d003b0d9318b327c8b1d860124320680004c250d846158651cc802309828cad2d8be318cd34cd8370e038ce5398e6398e538ce0374d834ccd318bf2d8ad28c98234801cc65158470d82504c00050260dc48160671d48223c9b298b02e8c332cd2360dd384e53a0ea3aceb3b0eb3a4e6388dd360d232cc32e8b12a09d244841d868164490e02604c00050270e44a1686a1e4872509f2acb6300c9340d7378e43a4ec3bcf13ccf33ccf23c0ed3a0e437cd9348c9300b72b4a2254881e86b1704b0e82805400054290f04d1786e1f08b264a52c4bc314ce35cde394eb3c0f33d8f93e8fb3ecf93dcf43bceb398df360d031cbc2c4a62648c1f86e1784d0e828054000582a0f44f1807120490278ab2dcc2334d6378e63b4f33e0fc3fd014090240d02400fd3e4f43b8e737cd6334c32e4ad2809220c73188500f4290540005c2c100541987722097294b22fccb358e13a8f23e500415094350f441104410e42d09415003ecf43b0e3368cf30cb72a49a2287a1a0551082d05c0005c2e10c581ac7e23ca02bcbe32cd838cee3dd0041d0e44d1846d1e47d204811e471184510e421003e0ee390d8330be2c0a02407e1b0581102e060000643111c5d1c48525ca92e4c935ce53c8fd41d0f45d1d48d274ad2d4bd2f4bd2e4ad2848d1e45d1041cfd3c4e5360c92e8a9260851c85d12031068000683312c621dc8c280b3314d5390f23fd0b4551f4a1304dd3b4fd4251144511435053d4dd314a9224650e408f539cd831cb6290901ec641343507000070371446a208982b4c034ce53d90544d204b1364fd47539545655c5795e5795d569565454b50d394bd2445d093e8ea360c42c09b2146d1503a0780007c3d16474238a62f4d33a0fb4311d4b53b52153575665b9745e57c5f97f5fd7d5e5755bd68581555293e4c121444fe3acd7304aa2407616c3e080000884318880274b7344e9401154a53b5315c5a9776098b6519b685a56a1a86a1a668d9e6618f6197b5bd61549404b91a414ee358bb2808319445090000984b1b8902bcce3ad0647d37539635d98765da66cdbd71dcf755d9771de779dc761d3731c46e5ad67d905f96b55d414a50e3ccd62dc951cc4f0a4000b457200a6328ee43d2e531676099a6c1c575de77da0383e1887e258a2298a62688a1b84a097f5ef781ce6eda5635745613a46cf9358af2185c0bc000d468260c73cd1d5116a639af73dec81e1f8da4a9726c9e685a3694a629ba6e98a528ca0e779a65891630861fe785c26817c5592c404d22886e0e40010c83300fc4d169675cd7ea2693a73a5ab6b4eeec1719caf3ad1b50d5b59d6b57d4749cf72ec7708bc2d5ada949c248871ee6f186539123489012800 35 0x20936f03b41259d6158248309a104898cfda09044013c11e8c8718238e9b8704690ff2e08bfe1a4c1159f59b82265ddb30442b0cce0870c1f0c10b73fc28211807b50417f6e9a081968b2c1004ee4881fac753d03e9af7d207bb3f97c0f4584a481e27a85303b85cc920757334c40e7ab33081c8cba8f03845a3ce06eded0540da5b42781addf561034dec376067fecdcc0cc778268191d1dc5031548226060d97cb40be0be688174b9e8502da9913e05973fd0c0af223358156aa1e7029e02ac2051d2917409fc291f8137b224b025fa2f4a049f8d55408ff3f258117df559021f93a76041e9e26407fbc50080f73d3ef01ddeb192039a86b9406f20e4380d5d5fdf019abce2203136d0bc05e2649e80b3b282f01561a5de028972d6404cd099d8090dac590110130d601fcb647403b23808806d55edf00c8b4e2a016d528e4029224e380492a73300800c7ce00db60514016cec3a8024544c70035f8f5a004658a3c00410b687ffe9e5ceffea1a1bdffadb653bff0e00357fd804774ff9c75f51ff118e903fdd3f4387fb08bb62ff4d16885fe71f50c3fc930e277f8838db4fefc052f1fdcefc2abfb4b722b7f5f10584fea94aa71fd28b51d3f9fd42197f351656afe54ef225fc7f3006bf8a89db87f0a4ebfefdfefa555fbd27c163f74da2f37edebd432fda77382dfb22a79a3f5ec6dfe),⟨130,(mUE.affine 130 16 23 16 15 0 0x4b8bd98777b2f228bda8aecad45d94aebb2769764aeaec8dbba2 0x69787d006c557d007d007d007d007d0081f2 0xb75f2c11d2ca9ae32065047a56e402a6af0ab1900a1562156000093f5baa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001213ec4f68edf27a2630cedaa2a74f32b22d8beb66f76c3014e2a28000),(mUE.d8m 32 4 0x77e28c2122c4fb7fc22a90b565f55ddd0dd09d2eb984ee2668cc87c51b613ad1d1156cfa89af230545070e5102fd9151c366d2e88623eba04b118384121d92a4db2ed08aa62391a072e8c6314169e4f4118a885be3478424b682ed228f329df38b334d1e613fae0238a114ab11456666eb1be0f7c619d52ea22eadda7f55f55366e839455d7b66c73c9caaac1caacf04fd99fe4bdf67bd1ac2072b88a571a11189a119bf6e89690f54286f1d3a727c832165715908faedf5f12742eed9eda018c348b5b7ad2bc4789794ac6e827f2dd46dea38b759ca1db146220c9432ecb5a72023b93e0dc4f775fbcd4072ea396460d9052378c82f6dc3b7b84346a795048997cb01468850a9fa792a3e6f6a537edb5bc71b814d8514633f8b499d31d8ab3c2468f977173b245c0a514bcffda40033f136715ae5001fb5d9076af2cd481347c1bbb906b668bbdeab49cc13a05dd9b395a3d4cb8b1ddd4080c373807697c7626c98b90262c868455921856c4fa63060465119633d279032342555042b4957e52290690119fca839118e15900942911f011a1aeaf914b2ecf12e195fe9664e43e1bf717dda387318d2ce2340cb8081f4c452bf09bd409abbb647f520af6bfe13a8a875c7a202abfb9b7440ff950064ab8ea3e729885fd868823328787c1dd75b761dc529703511c96a619d5564a367cd5efa71325965a99253e730d04e79b73149206c8d40c3e8fa 0xeedddcccbbbbaaaa999998888888777777776666666666555555555555444444444444444443333333333333333333333333322222222222222222222222222222),(mUE.d8m 24 151 0x56c72c57cae958fd095a2d385b5baf5c885b5db36c5edd29600593612ce862532c63784b649c7265bfa366e1fb68034e6923996a430f6b619d6c7f406d9c2a6eb7fe6fd30670d2b070ed1272065e731eb6743633754cee7662da77781c788c7f7952c879a0507ab3517bc5b07cd7857de89c7ef92080090781184682270e8335348442f0855019865cb687690e8874c2897fd58a8aa48b95158c9f288da8b78eb2278fbb1c90c3ae91cc0492d41093dbd294e34e95ea9696f19397f81898fea69a04bf9b0ada9c10899d15ee9e1b409f205ca02545a129eba22e7ba332eaa436e9a53aeca63e92a7426da845d6a94908aa4c72ab4f67ac5241ad54fcae5794af59b6b05c18b15e51b2607bb36242b46418b565a9b6676cb768b5b869e0b96af1ba6c2fbb6d44bc6e16bd6ecebe6f53bf6f8dc06fecc1705cc27082c37068c47064c57064c66fe0c76f58c86f07c96e64ca6df8cb6ce5cc6c0bcd6ad9ce69bbcf6872d06717d16595d26435d3628ad460dcd55f19d65d2fd75b3cd858ccd956c3da547ddbe82b 0x1000400059359ed149a55afdbd00034200000020008000b26a3da2934ab5fb7a00068a0000004001000160d47b4526956bf6fc000d1800000080020002c1a8f48a4d2ad7edf8001a48000001000400058351e9149a55afdbf00034a00000020008000ae693d22934ab60382000698000000c000e1015cd27a4526956c0703830d3c0000018001c282b9a4f48a4d2b180e07021a80000003000387056349e9149a56301c2dfc35300000060007100ac683ca2934ac60385be96aa000000c000e24158d0794526958c070b7b2d580000018001c582a9a0f28a4d2b182e26f29ac800000300038b055341e5149a56305c4dddb5b00000060007180a8673ca2534ac60b89bac6bc000000c000e34150ce7944a6958c171b73ad7c0000018001c782a19cf0894d2b182e36e39b10000003000390053339e1129a56305c6dc036400000060007220a6663c22534ac61391b716ce000000c000e4814ccc7844a6958c27236c6da00000018001c9829198f0894d2b584e46d55b55000003000394052331e1129a56b09cada3b68e00000600072a0a4663c22536ad61b95b3a6ce800000c000e5814ccc784526d5ac3733658d960000018001cb82999cf28a4dab986e66c81b20000003000397053339e5149b5730dccd8fb63e0000060007300a6673ca2936ae6239db116c4400000c000e6414cce79452715cc473b608d820000018001cd02999cf28a4e2bd88e76bddaf700000300039b053339e5169c57b15d0d7535d40000060007380a6673d22d38af62ba1add6b7400000c000e74150d07a45a755ec574b5a0d680000018001cf02a1a0f48b4eac18ce96b11ac400000300039e054341e9169d58319d4d5db57600000600073e0a8683d2313ab0633a9ab76adc00000c000e80150d07a4627560c6753556d558000018001d082a1a0f48c4f2c18eeb6a79a9e0000030003a2054341ed189e58b1dd6d4935240000060007460aa693da313cb163bada866a1800000c000e90154d27b46a7962c87634f4d3d0000018001d282a9a4f68d4fac990ec69b9a6e0000030003a6055349ed1a9f59321dad31b4c600000600074e0aa693e2353eb264bb5a57695c00000c000ea0154d27c46a7d64c9773498d260000018001d482a9a8f88e4facd92ee6901a400000030003aa056351f11ca059b29ded1ab46a0000060007560ac6a3e23940b3653bda2a68a800000c000eb0158d47c4728168ca78343cd0f0000018001d682b1a8fa8e502d196f0684da130000030003ae056351f51ea15a32de0d04b41200000600075e0ac6b3ea3d42b465bc59fe67f800000c000ec415cd67d47a856acc78b3e6cf98000018001d982b9acfa8f50ad598f267a19e80000030003b5057359f91ea25ab31e4cef33bc00000600076e0ae6b3f24144b566bcd9d3674c00000c000ee415cd67e482896ccd79b392ce48000018001dd82b9b0fc90512d99af466fd9bf0000030003bd057361f920a35b339e8cdab36a00000600077e0b06c3f24146b7673d59aa66a800000c000f04160d87f48a8d6ece7ab342cd08000018001e182c1b0fe9151add9ef5665d9970000030003c5058361fd22a45bb3deccc6b31a00000600078c0b06d3fa4548b867bd9983660c00000c000f20160da7f48a9170d07bb2f4cbd0000018001e502c9b50092522e1a0f765c19700000030003cc05936a0124a45cb41f0cb3b2ce00000600079c0b26d402494ab968be195d657400000c000f3c164da804929572d17cb2a8caa0000018001e882c9b5009352ae5a2f9652d94b0000030003d30593720126a55d349f4ca132840000060007a80b26e40a4d4cba693e993964e400000c000f58168dc8149a9974d27db260c980000018001ec02d1b90293532e9a6fb649d9270000030003d905a3720528a65db4df8c8f323c0000060007b60b46e40a514ebb69bf1915645400000c000f70168de824a29d76d47e321ac868000018001ef02d1bd049453af1a8fd64119040000030003df05b37a0928a75e351fac7e31f80000060007c00b66f4125550bc6abf98f363cc00000c000f8816cde824aaa178d57f31d6c758000018001f182d9bd0495542f5aaff638d8e30000030003e405b3820d2aa85eb59fec6d31b40000060007cc0b67041a5552bd6b4018d2634800000c000f9c16ce0834b2a57cd7803194c650000018001f402e1c1069654af9af0163098c20000030003e905c3820d2ca95f35e02c5d31740000060007d40b8704225954be6c4098b362cc00000c000fac170e2844b2a97ed8813156c558000018001f682e1c50897552fdb103628d8a30000030003ee05c38a112eaa5fb6606c4db1360000060007de0b8714225d54c06cc11894625000000c000fc0174e2844baad80d9823118c460000018001f802e9c50a9855b01b50562158850000030003f105d3921530ab6036a0ac3eb0fa0000060007e40ba7242a6156c16d41987661d800000c000fcc174e4854c2b182db8330dec378000018001fa02e9c90a9856305b70761a18680000030003f505e3921932ac6136e0ec3030c00000060007ea0bc724326558c26e421859616400000c000fd8178e6864cab584dc8430a4c290000018001fb82f1cd0c9956b09b908612d84b0000030003f705e39a1932ad61b7612c2230880000060007f00bc73432695ac36ec2583e60f800000c000fe4178e6874d2b986de85306ec1b8000018001fc82f9cd0e9a57311bd0a60c18300000030003fa05f3a21d34ae6237a16c14b0520000060007f40be7443a695cc46fc2d823608c00000c000fec17ce8874dabd88df863038c0e0000018001fd82f9d1109b57b15bf0c60558150000030003fc05f3a22136af62b821ac07b01e0000060007f80c0744426d5ec570435808602000000c000ff0180e8884dac18ce0873004c010000018001fe8301d5109c58319c30e5ff17fc0000030003fd0603aa2138b0633861ebfaafea0000060007fa0c07544a7160c670c3d7ef5fbc00000c000ff8180ea894e2c18ee2882fd2bf48000018001ff0301d5129c58b1dc5105f8d7e30000030003fe0613aa253ab163b8a22beeafba0000060007fe0c27644a7562c871c457d75f5c00000c000ffc184ec894eac590e3892fa2be88000018001ff8309d9149d59321c7125f2d7cb000022fffbff0613b2293ab26439226be2af8a000045ffe7fe0c2764527964c97244d7bf5efc00008bff8ffc184ec8a4f2c992e58a2f72bdc8000117fedff8311dd149e59b25cb145ecd7b3000022ffcbff0623ba2d3cb3653962abd6af5a0000060008000c47745a7d66ca734557a75e9c00000c001000188ee8b4facd94e68b2f44bd10000018002000311dd169f5a329cd165e7179c0000030004000623ba2d3eb465b9e2ebcb2f2c0000060008000c6784627d68cb73c5d78e5e380000),(mUE.d8m 4 4 0x10fedcba9876543210fedcaa9876543110fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba987654321000 0x887777777777777777666666666666666655555555555555554444444444444444333333333333333322222222222222221111111111111111000000000000000000)⟩,⟨[mUv 0x1f9a23193cda1ba13c143805c001,
mUv 0x20761e2b4cca7a2536d3a4076030,
mUv 0x21301bc14cbd4cf931d36008a03c,
mUv 0x21e81eaba4b152ed2bd3140a6046,
mUv 0x22c22729e4a3e2592312a80f2054,
mUv 0x7d23f63b0d4c922b3915d2141f407b,
mUv 0x7d6508119d5c76756910d1482160fc,
mUv 0x7d651a0678046f81080010ec222111,
mUv 0x7e25340915fc6e27a50b50d423e117,
mUv 0x7e254e0678046b93b000109424e127,
mUv 0x7e255e0678046a587000106826c136,
mUv 0x7e256e08c95469269d009038296142,
mUv 0x80a56c117e646749f8f60fe0300155,
mUv 0x16c24da2260245da45c920ec03d0195,
mUv 0x159655445e4bc42f5004fc72c5d8228,
mUv 0x141280c309df4100d1c090358762342,
mUv 0x13dac5280e073e2226c000090b48496,
mUv 0x13bade0a5c26380e47400009102867b,
mUv 0x1403252614c6b056de800009128e8b3,
mUv 0x144315eb55282aa3da000009164aa4e,
mUv 0x145346a583c122721900000918e6be2,
mUv 0x146b816bbeb99d9e9a8000091b8ccc9,
mUv 0x1487938335ad9647a88000091bf0dea],(entry 1 0x0),0⟩,⟨[mUv 0x1200265463037db516f4001df4080000,
mUv 0x12002ade39f3dd59adb0001df4138079,
mUv 0x127d2b641df0cd36ae30001df42280f7,
mUv 0x127e2bfc125395250098001df42ae12f,
mUv 0x12856c6012798d1911b8001df4308172,
mUv 0x136c2cc41edac50d062c001df4378195,
mUv 0x136bed260dad7cfe42e4001df43941c1,
mUv 0x136b6d881f6a8cf47db4001df43f41db,
mUv 0x136a6e181fcac4e1bb70001df44c4219,
mUv 0x13696e760cb994d1c94c001df4514268,
mUv 0x1367eea62d5c24c84624001df45a229b,
mUv 0x13656fb83b60dcae4e8c001df46522e0,
mUv 0x135d30f680bcec8d8e60001df48dc342,
mUv 0x135a72101f33d44ef754001df492e46f,
mUv 0x135932e88c4af43b6348001df4aac4a9,
mUv 0x1357f466885873f0bb40001df4ce2566,
mUv 0x1356b5340333d3a502d8001df4d02680,
mUv 0x1355f5d684d8639eba98001df4e66691,
mUv 0x1356f68893c89b56439c001df50b4741,
mUv 0x1357f7ac0c785306ed54001df50d8861,
mUv 0x1357f7d892555af9fd14001df520a880,
mUv 0x135938d88c98b2a81f9c001df5370916,
mUv 0x1359b6ea8087e25c3de4001df54e89c1,
mUv 0x1359f82470ceaa184d5c001df558aa7c],(mUE.d8m 4 1 0x7777766665555554444444322222222111111110fffffffffeeeeeeeeeeddccccccccccbbbbbaaaa988877765554433222110 0x1fffffffffe000000000000000),0⟩,⟨[mUv 0x199a067804e35474000b9c000000,
mUv 0x7c9f8013d1548ce65c70c7b01ee09b,
mUv 0x7e2072175094820a646246b425e103,
mUv 0x8561381777d47561f05245bc308157,
mUv 0x16be1fe179fb4689c6c4084dc378195,
mUv 0x16aa2c017bcec5bba942f83ac3da1ca,
mUv 0x16963400678044ec7d40002b43f41fa,
mUv 0x1596462492e8c4a7cf40342785c0219,
mUv 0x14466de6740d42543f00000048142f1,
mUv 0x13fa9e677e22bf096ec000004a86431,
mUv 0x13cace483164bb32158000004d4e556,
mUv 0x13bafa48654db6f89dc0000050466bc,
mUv 0x13e71208b1673297f7c000005234848,
mUv 0x141336c8fc932e029b40000054f892c,
mUv 0x142719a94b162936e2c000005680a96,
mUv 0x1443436839d5a4272400000058e2b60,
mUv 0x146367a81b751f89998000005ac4c82,
mUv 0x14778667d8f29ad8e68000005bc2d74,
mUv 0x148f9f27580616156c4000005d64df8,
mUv 0x1493aae2c419913bf84000005e28ef1],(mUE.d8m 4 1 0x33222211111000000ffffffffeeeeeeeeeeddddddddddcccccccccccbbbbbbbbbbbbaaaaaaaaaaaaa999999999999988888888888877777777765554443332221110 0xffff80000000000000000000000000000),0⟩,⟨[mUv 0x1200241c067805bcb7e4001c68000000,
mUv 0x120026f616222d57117d8b18f41ee09b,
mUv 0x127e27a21bd0954a1ffc0018b025e103,
mUv 0x12806852113f6d3a0ee80018b02e4157,
mUv 0x128528c611591d2f39580018b032a184,
mUv 0x136be9381173fd24487c0018b03781aa,
mUv 0x136b69a81cc61d1944580018b03da1ca,
mUv 0x136aaa4e1d1715087ba40018b044c1fa,
mUv 0x1367eabc28df4cf77f900018b0556262,
mUv 0x135bab926dfd84e0a7b00018b06cc2c1,
mUv 0x1357ae5272df84a730f80018b0952375,
mUv 0x1347af5c793e6c6ae3d00018b0acc4b9,
mUv 0x134571e6913a242b4fdc0018b0d4e57c,
mUv 0x1347f2f691f10bdea6640018b0f5c6bc,
mUv 0x1348b49c91996b90b9f00018b11847ff,
mUv 0x134af6108f928b41ea880018b12f88db,
mUv 0x135177548b415af2f4d00018b152c9b8,
mUv 0x1351f8688488eaa4b9940018b1628aaa,
mUv 0x1352f692996b4a5894b80018b1820b23,
mUv 0x13543872942241ff22100018b1942c34,
mUv 0x1354f8da067801a32a100018b1982cc1],(mUE.d8m 4 1 0x433333222222211111110000000ffffffffeeeeeeeeeddddddddddcccccccccccbbbbbbbbbbaaaaaaaaaa999999999988887776665544332221110 0x3ffffff80000000000000000000000),0⟩,[mUv 0x23d03821e4cd0a954d96ec080001,
mUv 0x24164b1084a79984001228128050,
mUv 0x8565362d2224724ad80012282e6104,
mUv 0x16ae7e02e87c44b49b00012283fa1c1,
mUv 0x15aea585a905422d8f400122864c28f,
mUv 0x147ec526b00c3e29d40001228960377,
mUv 0x145af54bfb873953034001228d34514,
mUv 0x149f344d2daa3170fd400122914c70b,
mUv 0x14af3eac2db228deff40012294b0905,
mUv 0x154763e69f36a1301980012295e8a94,
mUv 0x155f8587c7881c841e0001229754b17,
mUv 0x156ba2ea435497f87080012298f2bc7],⟨⟨116,(mUE.d8m 32 4 0x9f8d59a9b7ccfa84f77c194d6a5d99f9125161bdcfc5f6ceb2174f8bbd387cf2ef0399f14b1c81acbfe3f71d4a02567eea075d459db0df185f8685b22bebc524023a1561dff1f112c4c74378adcd329b9c8f6aef8dbe99098203c92976f5028b6e5ec9ac68dc664f654778ed62a3a23c60e698a16009b5a95f2de6885ebd55d75e0521f25d47d3c55c8550d85bbd7a565af02d385a1d3cf959468ba5586de6e55796515956bfc90555ea4bf15515d82c54426bc8537004dc529ea18551ce3fe350fede1c503072f24f6090564e91ae344dc3cab24cf6e3fb4c2af83f4b6005b24a960a8b49cd05094904f36b483dd3f74777a4f646b264b645ee1189452aa9c344682bbf43a695da42e5e67642261bf7416734c740a92f533fec0a0b3f2fc3633e7459d43db9cbd83d0017ef3c473c9b3b8f38633ad809cf3a21af6c396c27cb38b7717e38038b1e37507343369e288a35eca995353bf507348c098533dce5ba332e88533280efff31d41b713128095e307cb87f2fd2278e2f28554b2e7f40762dd6e7d32d2f4a292c8866402be23ae42b3cc6e52a98091329f400412950ab4728ae08fd280c183e276ad7e926ca46de262a63ff258b2e3224eca45e244ec56d23b1904c231503e922791f3521dde124214344b6 0xfdba97654433222221111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111),(mUE.affine 118 16 23 18 18 0 0x8ab3d26253ec5f68b8d0bd91535b220a7642dc6c8347d8 0x364c2d15a22834271009c40271009c402710 0x92e02a300979017d4000003e821f6a2a94730576cfb0329eab1bd23cee6cba128e227b703be600000123a12e10f9fee3d3e6bac520247286048cc00000537450ca2cf1d16c4632f5f5d39776ec4cdcaa838f4a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040001000040001000040001000040001000040001000040001000040001000040000)⟩,(mUE.d8m 4 2 0xddbbbb9977755333111ffdddbbb9999775311fdddddbbbbbbbbbbbbbbbbbbbb999999999999977777777775555555553333333333111111111111 0x2aaaaaaaaa5555555550000000000000000000000000000000000000000)⟩,⟨⟨38,(entry 36 0xe77e28c21a121d92a48114566667a22eadda77d52d5dc757ba9aa3733948943710cbadd86ef4ca1d16cf0567d46afe54b79674dd5caf63dc4e4a55f1af4bbf5ac84645856d5d38975213c08154cd0d7d35475435b2141d793a1b3c85822d8377a61b0b32c6c9f6c2e725d3c42a31cf18526686a4c92309ec12d200a711891d5ee795e1afd4370d18dc8cabf16f4d828a153f34f5413b5947601252b12271111f5f4f0fef67a040ede183fc0def1b434),(mUE.d8m 4 19 0x9999999999999999999999999999999999999998 0x932fb12d75fab6bddfd7ad54f50e5e8e43cf57799ccf29d5e4023c59378162eef3dda3e3ad2974bace7049c7eeb81376e040d7261a34fb2e35626b4bce7568b7aacd050b80970fd1826a01ea3a22c67744b40d92ff41eab82e14c3b340347d)⟩,(mUE.d8m 4 5 0x24c6fffffffffdddddbbb9975531fddb973d531 0x41cc608421084210842108421084210842104210842100000)⟩,⟨⟨66,(entry 36 0xd65f55dddc68cc87c5b89af2305b02fd9151a8623eba0a121d92a49a62391a0972e8c63194169e4f49118a885b8e34784248b682ed2288f329df38613fae02838a114ab8114566667eb1be0f77c619d52e7a22eadda77f55f55375d7b66c773c9caaac71caacf046fd99fe4b6df67bd1a6c2072b886a571a111689a119bf66e89690f654286f1d63a727c83621657159608faedf55f12742ee5d9eda0185c348b5b75ad2bc47859794ac6e5827f2dd456dea38b7559ca1db1546220c94532ecb5a752023b93e50dc4f7754fbcd40724ea3964604d90523784c82f6dc34b7b843464a7950489497cb014648850a9fa4792a3e6f45bc71b8143f8b499d42468f97740a514bcf3f136715a3cd4813473ab49cc13380c3738034fa63060319fca8392da3873182950064ab240c3e8fa),(mUE.affine 68 16 23 18 20 0 0x46a9d979146ed64b656e16c8347d8 0xfa00236a87d001f402ccaa 0x7d0000000000000d8ac06c5600000010aa02154031fe042a80535206fb5074a608550095fa0a6a40b74e0c7f80d8a200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b24fb54225f5f5097c7b399a5db6d07cc2b1e185bef105f4caff2b59e1003bfaad7a72000000)⟩,(mUE.d8m 4 4 0xc60c840eca8640eca8640eca86420eca86420eca86420eca86420ea62ea4e6c00c0 0xfffeeeedddddddcccccccbbbbbbbbaaaaaaaa999999998888888877776665544310)⟩,⟨⟨52,(entry 37 0x1cefc51842a8623eba04ed9768452677e99e2728c199e858f42f9b21c53e3c6e6a18135c76efbcb054b976b3d19b3b8249d61759f7553e5ec13c8411c586535d2428bb2ef15d28c1772da8604c8f323c3616da81b552f3014c5d647bc0595882d182855f03841238c999f882da504603aee1e6711acdc01708c3826956c59587faba29226849b130ec43c188e0967798427922fec1f5af37ac0ed677c508710cb4fa035f49c23819e29c3b30c705818605fc85dfd02e29746081646cb0530ac35d7148534cbac1c286f0e05013a4b4313099df837484be1f3a942599135d812ac17ff6094b5a67c04a3056328250304cd01276fb03c),(mUE.d8m 4 19 0x999999999999999999999999999999999999999999999999999998 0x24cbec5afd8871b0fe961e9a43ac3870a50d78619b842e8e853590932a0ebbc1624818c100a71fb33be7c17ad54f164dd905b9c1270750da335a488326e260968b80555c82a91f54d5ca90f550e629f8263a70e6c564c79596f6e29f624bfd0881b8f07a1a17a2c40049da076680c0de147242402840b2077a00e57c1b770347d)⟩,(mUE.d8m 8 1 0x2e8e21717171717171717171715151515131313111111110f0f0f0f0d0d0d0d0b0b0b090909070705050303030101010101010101 0x10000000000000)⟩,⟨[mUv 0x1200241c067805bcb7e4001c68000000,
mUv 0x127ca8aa17fef54eb48c001abc1ee09b,
mUv 0x127d29721cc2d5406e54001abc25e103,
mUv 0x12806a1611b7ad2fa648001abc2e4157,
mUv 0x12852a8211d6ed245508001abc32a184,
mUv 0x136beaee11f75518e5b8001abc3781aa,
mUv 0x136bab581dce650d5dd4001abc3da1ca,
mUv 0x136a6bc01e2a7cfbd158001abc44c1fa,
mUv 0x13696ca62a9becea08dc001abc556262,
mUv 0x1365adea374954d1e090001abc6082c1,
mUv 0x135aeef282f804b3db6c001abc862319,
mUv 0x135770ca7e87846f2d28001abca3e46e,
mUv 0x135372647909c42c3d7c001abcc7c530,
mUv 0x134af33c83749bebaafc001abcde464e,
mUv 0x1350f4ac90d5bba533c8001abd046705,
mUv 0x1352b6128e5dc356e0f8001abd1b6848,
mUv 0x1354374c89ee2b08a050001abd2f88f1,
mUv 0x1354f8589d448abb95a8001abd52c9b8,
mUv 0x135636aa9a4412629f28001abd628aaa,
mUv 0x1356f87e94963208a7d8001abd76cb23],(mUE.d8m 4 1 0x333333222222211111110000000ffffffffeeeeeeeeedddddddddcccccccccbbbbbbbbbbaaaaaaaaaaa9999988887776665544332221110 0x7ffffff000000000000000000000),0⟩⟩
set_option maxHeartbeats 240000000 in
theorem nWK:d06 nWH bp4 nWE:=by
 constructor<;>decide+kernel
def nWF:bpA:=⟨(nVE 1534 904 8 64 20 0x83bf48365782fc4829078222281b14813de80c80804fb7fd567f5ae7edf87e6187de0d7d5d87cd777c4ea7bc327b34f7aa417a106797a078e0d7844e77a637704b7660675b93750f47462773b2c73002724aa7192470d6e7018a6f5766e9326dcbe6d0196c3436b63b6a90269b9768df86802767222663ea6557d646dc63805628f8619b560a3b5fa895ea9f5da7c5ca205b98b5a8b9597ad58663574df5631b5511753ed352c4f5198b506874f33c4dfaf4cbdb4b7c14a35f48eb5479bf4647e44eef43911422e340c643f5913de683c6e73af0d396d637e423654d34bf4332353180c2fd762e2702c6f52ab0328e93271a22542823620217831f84b1d86c1b7dd196911747f1519312dba108dc0e2d70bb83092a2067d403a650081e 8 0xe181e201e180e000f1a2123211b1000111e2528261e120014222b2e2c23150018293337342a19001e344246433721002a4a5e66625030005ba3d7f3f4d48a00 8 0xb49d846b52371c000304060605050300030505060604030003050506060403000204050505040300020405050504030002040505050403000305050606040300020302020201010000000000000000000204050505040300020405050504020003040606050503000305050606040300030506060605030003050506060403000204050505040200030406060505030003050606060503000304060605050300030506060605030003040606050503000305060606050300030406060505030002040505050402000305050606040300030406060505030003050606060503000305050606040300030406060505030003050606060503000305060606050300030506060605030003050606060503000304060606040300030406060604030003040606060403000304060606040300030506070705030003050606060503000305060606050300040607070605030003050707060503000305060707060400040607070605030003050607070503000305060606050300030506070705030004060707060503000305060707060400030607080806040004060808070603000406070707050300040607070705030004060707070503000406080807060300040608080806040003060708080604000406070707050300040608080806040004060707070503000406080808060400040608080806040004060808080604000406080808060400040608080806040004060808080604000406080808060400050709090807040004070809090705000406080808060400050809090907040005080909090704000508090909070400040709090908050005080a0a090704000407090a0a08050005080a0a0a08050005080a0a0a08050005080a0b0a08050005080b0b0a09050006090b0c0b09050006090b0c0b09050006090b0b0b09050005090b0c0b09060006090c0c0c090600060a0c0d0d0a0600060a0c0d0c0a0600060a0d0e0d0b0700070b0d0e0d0a0600060b0e0e0d0b0700060b0e0e0d0b0700070b0e0f0e0c0700070b0e0f0f0c0700070c0f100f0c0700080d1011100d0800080d1011110e0800080e1112110e0800090f1214130f0900090f1314130f09000910141615110a000a11151716120b000b12171817120b000c14191a19140c000d151b1c1b150d00 34 0xdb3ae05876cd85261db30454c36ca70037db22a9ff76c6c66a3db131e6f36c2b0e7cdb0211ef76be44156daefc48836b98cd3fdadc60c176b49418cdac8054af6af608c7dab2c985f6a9f75d1da9cbff5b6a45cb4eda85f7b0f69e94036da6e7d4bf698a02ccda565b73b69283aa1da3d9b5a368c40a01da244503f685d8efdda0a5f81767f4e433d9eff11ab678a2166d9d4ff703671d5bf1d9b98f94f66aea726d99da623f663e149cd9814750f65cbb467d96476f5f6557954fd947389eb64e1c4f3d9298f91b646a4ff1d90b7ed9363f14202d8ed0948f6376a612d8ce3184762fa8656d8aefa03f627cec5fd88f6518761fde128d86f74efb617d6d26d84f2b97360fb9854d82e8aff360786a3bd80d94fcf5ff3e9ffd7ec4b4d75f6e1e66d7caaf9775ee70de0d7a8c36c35e5ebe8ad7868849f5dd5363bd763ff9db5d4a7a84d7412ac375cbe90b5d71e0b07b5c317de5d6faa1a935ba346f2d6d6efd8f5b13f087d6b2f6bb35a837f1ed68eb769759f1f706d66a32f13595f5c60d6456a56358cbb328d6205e92b5836ff35d5fb1097757a14436d5d5814c7570a85bdd5afab27f56727426d5897732355d8e6f8d562e4c9b553de1c2d53bf4ceb54a167f9d514a81ab54037cf6d4ecff817536423fcd4c4fbd0352c36034d49c9dce7522134b0d473e63e3517da46fd44ad5dcb50d8b25bd4216d61750326149),⟨226,(mUE.affine 226 8 23 15 14 0 0x4cace994d59320a2a62f344c3a46982c492fd97b1e9326bb2c7171d4a2daa0c5a3308b223f15fc3a2b67ec55aec8a91b714db2a2925cc512a88a012f13ba1a26e3ac4ca648970a712990a24a18c4822088dbba2 0x32c89089211242248449088f7c6422441490892112422484490892112422484490892112422484490892112422484490892112422524f 0xa08000d882bcd85e972733502810000000000000000000000000000001592053c10c0324086010c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008a0d5061e23a0bb239f110000),(mUE.affine 226 16 36 30 29 0 0xca7ff5603a2a43c9bd87c18505073f44ea9e64d67769058229e9a24d830539844c811a193d7942ed237493dc3331ff0d4a22d7045ca9297bda56e2608071b722de8dd7a 0x208d2800979abaa5b2dbb214d169500f45cb1934935a80aa02b8c22f2769074e9f1d18bca9e4548eeab123553e03f304410dc9eb103361217 0xbecd2c1c5d73b758423b9e7ce148b23a761f88454d0c13224240000000021d4ed8565e67c67f02665e83df74a9402b35dfdd8e49edef17d9a5827519cdd2b08d918f043a404dbeb2b1677a33054732d00c87ece0000000012714a832025943d92aee38ead6d2d35953a0da36f966a98eaea339af9845e903d737e7982af5b892be83735169d511d48298542b6881258d2f00000000559cc064eb63391f568218e28dd747961bfe4a2fdfd308bd146c3d858ab4c83e90ba098862e9c9a2218ddf8a51e84825c16760000000455e95b395e1b0db466d2cd2bd2826785fc133ab7061a3e091ed87b0af27e93ed8ec0a72c52a32621af25e707e9ffd81d75f9c04b5a100000000002686900d4bdc012ab74212335820eba6b98aeccbdc7932cae4fd27d31e7c4a18b496da83f8f72814cd9cf061bb0c8178c23c03a12640000000003028300b3e1840ebd40a0e0d9ef0b65c17085d93785cc5f723cf893c16c394a8877ebd82f7e4320f7a7bc0499de08118ba5802fdfb80000000002e7520087b0980b570680a7b33d088ae68064994d844f392c2d8728f119c133068bde5824b179c0c08ec9038685900d94614022228c00000000018edb006569cc0878c5608260dd068fd5904d70e0435736ce23382640df6f5b052dbce41d1fdbe0978dab02d25b780ab6200016a98400000000002d530046d1bc06a3a9c0654588053367203d14e742a892d61bedeaf0b4b20e04366fd4178e68607d59a80257fb4808d1278016f20a0006cc70000000003e09a80556878053b55a043aaf8031ed780229aa541696415094b87b0378131c13a701c0681abf01ece728076fa040131f0c000000000197eb003b7cf40483c54043fc8a036b5388285df341c4890a12970e807baf9b82dd67ac10608140561dc70196384005fbf6c011902e000000000173a8002c7974039c9dc0383b0302d805b021d57bc17415a80f75f3006780a0826eed400d96a560495e6c01523bb00573fd8011902e0000000000ebaf801fba200314a4c02fbb7302610bc81bfdc8013678cc0cf013e0000006000c2e8001b0da401d51c201a462781401a980e8011c09d4a3206701ba841031cc280ea3e1800da00e412db085a75d84d4c9e60000000),(mUE.d8m 24 151 0x5c51e65cc8525d70605e17f15ebef15f6573600b7860b0f06155e861fa73629e8063422163e542648806652a5865cc3c666dc5670ed767af8b684fdc68efc9698f5f6a2e8b6acd6d6b6bee6c0a1f6ca7ec6d45806de2b56e7f8f6f1c2a6fb86770546d70f029718bc372272272c24e735d6473f8427492ff752d9575c80576624d76ebc876fc6477966978304d78c9fd79639479fd077a966f7b2f8a7bc8c87c61ce7cfab97d93b57e2c4f7ec50b7f02f07f5d9a7ff628808e8d8126c481bf0782571b82ef2e8386d7841eb184b685854e2985e59b867d3b87147387abc688432c88da928971bb8a08b68a9fd38b36958bcd328c63e48cfa448d908b8e26b08ebcb98f529d8fe86e907e259113b991a930923ea092d3f193691d93fe2894932b9527ce95bc9a96515796e5ba977a52980ec598a2e899373d99cb439a5f819af3749b87919c1b669caf7f9d43419dd7029e6af79efe919f923ea025d2a0b995a14d1ea1e0a3a2741da30786a39aefa42e4fa4c1b9a55510a5e84ea67bb0a70eeda7a22ea8356ca8c85ca95b85a9eeb2aa81dfab14bcaba7d8ac3afcaccdbfad60e4adf3e8ae86adaf19aeafac7db03f80b0d22db16539b1f7e4b28a95b31d9ab3b02cb442d1b4d5c0b56863b5fb0db68df4b72080b7b323b8459cb8d842b96ad2b9fd4aba9040bb22b7bbb525bc47a8bcda1bbd6c9bbdff23be918ebf23f9bfb61cc0487ac0daefc16d54c1ffc8c29223c32419c3b67ec448bec4db1ec56d2bc5ff75c691b0c723fcc7b5e2c84820c8d9eec96c36c9fe55ca9047cb225acbb437cc4658ccd811cd6a30cdfbe0ce8e1ccf1fb5cfb1d4d04372d0d50dd16728d1f8b5d28abcd31c2bd3adb3d43f82d4d136d562ccd5f410d685efd71775d7a8cfd83a5bd8cbb3d95d69d9eeb3da8024db1153dba2a2dc33dbdcc599dd56d3dde7edde791adf9795 0x100040006a3ca1d2aa459b19c70002c800000020008000d47943a5548b36338e00059200000040010001a4f0874aa9166c6724000b2c0000008002000349e10e95522cd8ce480016600000010004000693c21d2aa459b19c90002ce00000020008000d27843a5548b36339200059e00000040010001a4f0874aa9168c6724000b3c0000008002000349e10e95522d18ce480016800000010004000683c2192aa45a319c90002d200000020008000d0784325548b4633960005a600000040010001a0ee864aa9168c672c000b540000008002000341dd0c95522d18ce580016b00000010004000673ba192aa35a31dcb0002d800000020008000ce774325146b463b960005b2000000400100019cee864a28d68c772c000b6c0000008002000339dd0c9451ad18ee580016e00000010004000673ba1928a35a31dcd0002dc00000020008000ce774325146b463b9a0005ba0000004001000198ec854a28d68c7734000b7c0000008002000331d90a9451ad18ee680017000000010004000663b21528a35a31dcd0002e200000020008000cc7642a5146b463b9a0005c60000004001000198ec854a28d68c773c000b940000008002000329d90a9451ad18ee780017300000010004000653aa1528a35a31dcf0002e800000020008000ca7542a5146b463b9e0005d20000004001000190ea844a28d68c773c000bb00000008002000321d5089451ad190e780017600000010004000643aa1128a35a321cf0002ed00000020008000c8754224d46b4643a20005de0000004001000190e88449a8d68c8744000bc00000008002000321d1089351ad190e8800179000000300035f0633a21126a35a321d0d792f300000060006be0c6744224d46b4643a1aea5ea000000c000d8418ce88449a8d68c87435c4bd80000018001b08319cd069351ad190e86b697c000000300036206239a0d26a35a321d2d692fb00000060006c80c47341a4d46b4643a5aca5f8000000c000d90188e68349a8d68c874b584bf80000018001b28311cd069351ad190e96ae97f800000300036506139a0d24a35a321d2d5930100000060006ce0c27241a4946b4643a5aaa604000000c000da4184e4834928d68c8753544c0c0000018001b48309c9049251ad192ea6a6d8280000030003690613920924a35a325d4d4db0500000060006d40c0724124946b464ba9a9360c000000c000da8180e4824928d68c9753516c200000018001b60301c9049251ad192ea6a1184800000300036c06038a0924a25a325d4d3e30b00000060006da0c0714124944b464ba9a75618000000c000dbc17ce2824928968c975b4dac380000018001b782f9c50292512d192eb699988800000300037005f38a0524a25a325d6d2f31200000060006e00bc7040a4944b464bada57628000000c000dc8178e0814928968c975b4a0c540000018001ba02f1c10291512d192eb69218b800000300037405d3820522a25a325d8d20b1a00000060006ea0ba7040a4544b464bb1a3a636000000c000dd4174e08148a8968c976346ec6c0000018001bb82e9bd0291512d192ec68cd8e800000300037705d37a0122a25a329d8d1631e00000060006f00b86f4024544b4653b1a25640000000c000de8170de8048a8968ca76343cc8c0000018001bd02e1bd0091512d194ed685d92000000300037b05c3720122a25a329dad0832600000060006fa0b66e4024544b4653b5a0964e000000c000df416cdc7f4828968ca76b406ca80000018001bf02d9b8fe90512d194ed67f196000000300038005a371fd20a25a329dccfab2d00000060007000b46d3fa4144b4653b99ee660000000c000e04168da7f4828968ca7733d0cc80000018001c182c9b4fe90512d194ee6785998000003000384059369fd20a15a329dccedb3600000060007080b06c3f24142b4653b99d4675000000c000e18160d87e4828568ca77b39cce70000018001c382c1b0fc9050ad196ef671d9c7000003000387059361f920a25ab2ddece0b3820000060007120b26c3fa4144b565bbd9bb66ec00000c000e28164da7f482896acb783368cda0000018001c502c9b4fe90512d596f066b99ae00000300038b059369fd20a25ab31e0cd433500000060007180b26d3fa4544b5663c19a1668400000c000e34164da7f48a896acc78b336ccd8000018001c682c9b4fe9151ad998f1665599500000300038e059369fd22a35b331e2cc7b31e00000600071e0b26d3fa4546b666bc5989662400000c000e40164da7f48a8d6ccd793306cc18000018001c802d1b5009151ad99af265f597d00000300039105a36a0122a35b335e4cbbb2ee0000060007240b46e4024546b766bc997165c400000c000e4c168dc804928d6ecd79b2d6cb58000018001ca02d1b90092522dd9cf3659596500000300039405a3720124a45bb39e6cafb2be00000600072a0b46e4024948b7673cd959656400000c000e58168dc80492916ece7a32a6ca98000018001cb82d1b90092522e19cf4653594d00000300039705a3720524a45c33de8ca432900000060007300b46e40a4948b867bd1942650800000c000e6416cdc8149a9570cf7ab278c9e0000018001cd02d9bd029352ae19ef564dd93700000300039b05b37a0526a55c33deac98b2620000060007360b66f40a4d4ab867bd592b64ac00000c000e7416cde8149a9572d07b324cc930000018001cf02d9bd029352ae5a0f664819200000030003a005b37a0526a55cb41ecc8db2360000060007440b66f40a4d4ab9683d9915645400000c000e8c16cde8249a9972d07bb220c880000018001d282d9bd0494532e5a2f7642990a0000030003a705b37a0928a65d345eec82b20a0000060007500b66f412514cba68bdd8ff63fc00000c000ea8170e0824a29974d17c31f4c7d0000018001d602e1c10494532e9a2f863d58f50000030003ad05c3820928a65d349f0c77b1de00000600075e0b870412514eba693e18ea63a800000c000ec4170e0824a29d74d27cb1cac728000018001d902e1c1049453aeda4f963818e00000030003b405c3820d2aa75db49f2c6d31b400000600076a0b87041a554ebb69be58d5635400000c000edc170e0834aa9d76d37d31a0c680000018001dc02e1c1069553aeda6fa632d8cb0000030003ba05c3820d2aa85db4df4c63318c0000060007760ba7141a5550bc69be98c1630400000c000ef4174e2834aaa178d37db178c5e0000018001df02e9c50695542f1a8fb62dd8b70000030003c005d38a0d2ca85e351f6c5931640000060007820ba714225950bc6a3ed8ad62b400000c000f0c174e2844b2a178d47e3150c540000018001e202e9c50896542f5a8fc628d8a30000030003c605d38a112ca95eb55f8c4f313c00000600078e0ba714225952bd6abf5899626400000c000f20174e2844b2a57ad57eb12ac4a8000018001e502e9c9089654af5aafd62418900000030003cb05e392112ca95eb55fac45b1160000060007980bc724225d52be6b3f9886621800000c000f38178e4844baa57cd67f3104c410000018001e782f1c90a97552f9acfe61f587d0000030003d005e392152eaa5f359fcc3c30f00000060007a20bc7242a5d54be6b3fd87461d000000c000f4c178e4854baa97cd77fb0dec378000018001ea02f1c90a97552f9aeff61a986a0000030003d505e392152eaa5fb5dfec3330cc0000060007ac0bc7242a6154bf6bc01861618400000c000f5c178e6854c2ad7ed78030bac2e8000018001ec82f9cd0a9855afdb10061618580000030003da05f39a1930ab5fb6202c2a30a80000060007b60be734326156bf6c40584f613c00000c000f7017ce6864c2ad80d880b096c258000018001ee82f9cd0c9855b01b101611d8470000030003de05f39a1930ab6036604c2130840000060007be0be734326556c06cc0983e60f800000c000f8017ce6864cab180d9813074c1d0000018001f082f9cd0c9956301b30260d58350000030003e205f3a21932ac60b6606c18b0620000060007c60be744326558c16d40d82d60b400000c000f9017ce8874cab182da81b050c140000018001f28301d10e9956305b50460918240000030003e60603a21d32ac60b6a08c1030400000060007cc0c07443a655ac16d41181c607000000c000f9c180e8874d2b584db823030c0c0000018001f40301d10e9a56b09b70560518140000030003e90603a21d34ad6136e0ac07b01e0000060007d40c07443a695ac26dc1580b602c00000c000fac180e8874d2b584db82b00ec038000018001f58301d5109a56b09b906600d8030000030003ec0603aa2134ae61b720cbffaffe0000060007da0c075442695cc36e4197fb5fec00000c000fb8184ea884dab986dc83afeebfb8000018001f70309d5109b5730db9075fcd7f30000030003ef0613aa2136ae61b760ebf7afde0000060007e00c2754426d5cc36ec1d7eb5fac00000c000fc0184ea884dab988dd842fd0bf40000018001f88309d5109b57b11bb085f917e40000030003f20613aa2136af6237610bf02fc00000060007e40c27544a6d5ec46f4257dc5f7000000c000fcc184ec894e2bd88de84afb0bec0000018001f98309d9129c57b11bd095f517d40000030003f40613b22538af62b7a12be82fa00000060007e80c27644a715ec56f4297cd5f3400000c000fd4188ec894e2c18adf852f92be48000018001fa8311d9129c58315bf0a5f157c50000030003f60623b22538b062b7e14be12f840000060007ec0c47644a7160c56fc2d7be5ef800000c000fdc188ec8a4eac18cdf85af74bdd0000018001fb8311d9149d58319c10b5ed97b60000030003f80623ba293ab06338218bd9af660000060007f00c4774527562c6704317af5ebc00000c000fe0188ee8a4eac58ce0862f58bd60000018001fc8311dd149d58b19c10c5ea17a80000030003f90623ba293ab163b861abd22f480000060007f40c6774527562c770c357a15e8400000c000fe818cee8a4eac58ee186af3abce8000018001fd0319dd149e58b1dc30e5e6979a0000030003fb0633ba2d3cb263b861cbcb2f2c0000060007f60c67745a7964c7714397935e4c00000c000fec18cee8b4f2c990e2872f1ebc78000018001fe0319e1169e59321c50f5e3178c0000030003fc0633c22d3cb26438a1ebc42f100000060007f80c67845a7964c87143d7855e1400000c000ff018cf08b4f2c990e3882f02bc08000018001fe8319e1169f59321c7105df977e0000030003fd0643c22d3eb364b8e20bbdaef60000060007fa0c8784627d66c971c417775ddc00000c000ff4190f08c4facd92e388aee8bba0000018001fe8321e1189f59b25c9115dc17700000030003fe0643c2313eb364b9222bb6aeda0000060007fc0c8794627d66c97244576a5da800000c000ff8190f28c4facd94e4892eccbb30000018001ff0321e518a05a329c9125d8d7630000030003fe0643ca3140b46539624bb02ec00000060007fe0c8794628168ca72c4d75d5d7400000c000ffc190f28c502d194e589aeb2bac8000018001ff8321e51aa05a329cb135d59756000022fffbff0653ca3540b465b9626ba9aea6000045fff7fe0ca7946a8168cb734517505d4000008bffcffc194f28d502d596e68a2e98ba60000117ff5ff8329e51aa05ab2dcd145d25749000022ffebff0653d23542b565b9a2aba32e8c000045ffc7fe0ca7a46a856acb734557435d0c00008bff6ffc194f48d50ad596e78aae80ba00000117fe9ff8329e91aa15ab31cf155cf573d000022ffcbff0653d23942b56639e2cb9d2e740000060008000ca7a472856ccc73c597365cd800000c001000194f48e50ad998e88b2e66b998000018002000331e91ca15b331d1175cc17300000030004000663d23944b6663a22eb96ae5a0000060008000cc7a472896ccd7445d7275c9c0000),(mUE.d8m 4 4 0x10fedcba9876543210fedcba9876543210fedcba9866543210fedcba9776543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba987654321000 0xeeddddddddddddddddccccccccccccccccbbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaa999999999999999988888888888888887777777777777777666666666666666655555555555555554444444444444444333333333333333322222222222222221111111111111111000000000000000000)⟩,⟨[mUv 0x11769a0836e6bdd2fa4000090d00528,
mUv 0x11fad6c936b938bbe6c0000910a46cc,
mUv 0x120ac3ac3046b28b6180000914a88a6,
mUv 0x128f0e295ca82a6c8a4000091748ab7,
mUv 0x129f4d699dd723ad6c4000091a34c45,
mUv 0x12d37d28eaeb9cda164000091c18d8e,
mUv 0x12f794a41c5c9682094000091ddce7b,
mUv 0x131b9d80678012f8f98000091de2ef1,
⟨(both ⟨0,27173144,21928700⟩ ⟨456644,26716500,21472056⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8218,0,0,0,0,[]⟩,
⟨(both ⟨0,27256940,21585931⟩ ⟨650017,26606923,20935914⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8219,0,0,0,0,[]⟩,
⟨(both ⟨0,27325862,21311043⟩ ⟨804744,26521118,20506299⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8220,0,0,0,0,[]⟩,
⟨(both ⟨0,27382693,21089131⟩ ⟨929521,26453172,20159610⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8221,0,0,0,0,[]⟩,
⟨(both ⟨0,27430002,20907248⟩ ⟨1031623,26398379,19875625⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8222,0,0,0,0,[]⟩,
⟨(both ⟨0,27469885,20756533⟩ ⟨1116342,26353543,19640191⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8223,0,0,0,0,[]⟩,
⟨(both ⟨0,27503838,20630175⟩ ⟨1187498,26316340,19442677⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8224,0,0,0,0,[]⟩,
⟨(both ⟨0,27532783,20522910⟩ ⟨1247690,26285093,19275220⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8225,0,0,0,0,[]⟩,
⟨(both ⟨0,27557938,20431697⟩ ⟨1299277,26258661,19132420⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8226,0,0,0,0,[]⟩,
⟨(both ⟨0,27579754,20352929⟩ ⟨1343747,26236007,19009182⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8227,0,0,0,0,[]⟩,
⟨(both ⟨0,27598959,20284781⟩ ⟨1382480,26216479,18902301⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8228,0,0,0,0,[]⟩,
⟨(both ⟨0,27615795,20225039⟩ ⟨1416325,26199470,18808714⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8229,0,0,0,0,[]⟩,
⟨(both ⟨0,27630692,20172638⟩ ⟨1446084,26184608,18726554⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8230,0,0,0,0,[]⟩,
⟨(both ⟨0,27658711,20087242⟩ ⟨1498971,26159740,18588271⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8232,0,0,0,0,[]⟩,
⟨(both ⟨0,27632608,20017664⟩ ⟨1555825,26076783,18461839⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8234,0,0,0,0,[]⟩,
⟨(both ⟨0,27489103,20015679⟩ ⟨1631641,25857462,18384038⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8235,0,0,0,0,[]⟩,
⟨(both ⟨0,27146116,20012366⟩ ⟨1817184,25328932,18195182⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8236,0,0,0,0,[]⟩,
⟨(both ⟨0,26968098,19800379⟩ ⟨2075867,24892231,17724512⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8237,0,0,0,0,[]⟩,
⟨(both ⟨0,27085863,19336427⟩ ⟨2354678,24731185,16981749⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8238,0,0,0,0,[]⟩],(entry 1 0x0),0⟩,⟨[mUv 0x1200265409b915b516f4001df4002000,
mUv 0x120026764b3db5b1ddf4001df4076002,
mUv 0x1205281a0d72358da31c001df407e03c,
mUv 0x1205e9085bcb4d86a6b4001df40e8041,
mUv 0x12072ad83214bd568fe8001df413807c,
mUv 0x1207eafe1196e53c70c4001df41f40ea,
mUv 0x120b2bbe3ca7ed339c5c001df42ec101,
mUv 0x120bac460b6285177bf0001df4304177,
mUv 0x120dec6c14551d11a0f8001df433c18d,
mUv 0x1241acba083615083184001df435c1a5,
mUv 0x124aacdc2855d503e854001df43d01b7,
mUv 0x1330ed70757b34f157b8001df45b01ed,
mUv 0x1333af2408328cb6cab0001df45c22dc,
mUv 0x13356f3e83486cb310a8001df47702ed,
mUv 0x1337b0f887064470dc18001df49c63c8,
mUv 0x1339f2908195b42c537c001df4b504f2,
mUv 0x133cf3f283848bea2cd4001df4d2a5b8,
mUv 0x133db5361acfe3a60224001df4d7469c,
mUv 0x1346757c04625395a9a8001df4d9e6cc,
mUv 0x1346759066e57b91eae0001df4e866dc,
mUv 0x1348366a0af6bb5dfe74001df4ebc745,
mUv 0x1348f6867be50b56c510001df50b676a,
mUv 0x134ab7786d978b15c3c8001df5190863,
mUv 0x134cb82e60e342e00d94001df523c8cb,
mUv 0x134cb3be23ea92b0df2c001df527e921,
mUv 0x134cf3f208a0529bb290001df5294947,
mUv 0x134cf58a76d74293b844001df543a955,
mUv 0x134e35e41f9dfa590600001df549ca24,
mUv 0x134e76c44eadaa49fc60001df5508a50,
mUv 0x134f770218cb9a23eb1c001df5528a88,
mUv 0x134f778225f6921293fc001df5562a9e,
mUv 0x135077a8067801fb872c001df556eab7],(mUE.d8m 4 1 0xeeeedcccccbaaaaaaaa98887777776666666665555555555543333333333211100000000000000fffffffffffffffeeeeeeeeeeeeeeeeeddddddddddddddddddcbbbbbbbbbbbbbbbbbaaaaaa9888766666666655440 0x7ffffffffffffffffffe00000000000000000000000),0⟩,⟨[mUv 0xc1972067804e57a94000bc4000000,
mUv 0x63603e4a21749117f456080c36e0f3,
mUv 0x114a31081993c6db1c00e053465e1c5,
mUv 0x114265c66a9442e35980040a093633e,
mUv 0x11727f87d8f7bfba454000004b704a7,
mUv 0x11aab2a807603bd3c04000004dfa5cf,
mUv 0x11e2e02821da37cfb9c0000050c6709,
mUv 0x120e9e88a9a7b3b9e9400000529486f,
mUv 0x1246d4a8b3cf2f56f2400000553c955,
mUv 0x126f08a94f81aae88b40000056c8aa6,
mUv 0x1287336920e9266b568000005902b69,
mUv 0x12ab5b290da521aa7e0000005af6c95,
mUv 0x12cf7c48b38e1cdef90000005c24d95,
mUv 0x12e399e96c38982e31c000005e44e1f,
mUv 0x1307a4630acd92d3d68000005e9cf2b,
⟨(both ⟨0,26215162,21848247⟩ ⟨900002,25315160,20948245⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8217,0,0,0,0,[]⟩],(entry 4 0xeeeddddddddcccccccccbbbbbbbbbbbaaaaaaaaaaaaa9999999999999999888888888888888877777777777777777766666666666666666665555555555555555555554444444444444444444444433333333333333333333322222222222222222222222222222211111111111111111ff0),0⟩,⟨[mUv 0x1202a41c067805bcb7f4001c6c000000,
mUv 0x1233e754213a0d593cd18b194420c09b,
mUv 0x124b684656d5bd48efbc0018b039210d,
mUv 0x1323a93a79bce51e785c0018b05c21d2,
mUv 0x1326eb8484b30ce2041c0018b08422ed,
mUv 0x1329edc28acfbc9f9c7c0018b0a5642d,
mUv 0x132c2fd89158ec59d8440018b0cd2539,
mUv 0x132eb1c88f84ec1049980018b0e78678,
mUv 0x1330f37a959083c759fc0018b10f8743,
mUv 0x1332adbc9127a37abb500018b1254888,
mUv 0x1334b06e9666cb2fd9c80018b14b693f,
mUv 0x1336b2fa9cba8ae1aae80018b15eca68,
mUv 0x1338352693fe628f289c0018b1754b00,
mUv 0x1339b722996e22402ac40018b18eebb1,
mUv 0x133b387e723921ec17300018b19acc81],(entry 4 0xeeeeeedddddddddcccccccccccbbbbbbbbbbbbbaaaaaaaaaaaaa999999999999998888888888888888777777777777777776666666666666666666555555555555555555554444444444444444444443333333333333333333332222222222222221111110),0⟩,[mUv 0x11c2820615f7c51d6f40012285941d0,
mUv 0x12329e86ad25418a3b80012287a22f8,
mUv 0x1242d1a729d5bcfc8a4001228a9c496,
mUv 0x12c30368ecf7b7bbccc001228dec601,
mUv 0x1312e96a30de3106e0400122917076b,
mUv 0x13571be58cd3a98ddcc00122934a91e,
mUv 0x139b66ae3c5924999b8001229642a58,
mUv 0x13ab8de89b5d1b6a97800122988ab81,
mUv 0x13cfa003c5a81559d3c001229924c6c,
⟨(both ⟨0,29443940,20927187⟩ ⟨252884,29191056,20674303⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8240,0,0,0,0,[]⟩,
⟨(both ⟨0,29350550,20884242⟩ ⟨292516,29058034,20591726⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8242,0,0,0,0,[]⟩,
⟨(both ⟨0,29248191,20873249⟩ ⟨331756,28916435,20541493⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8243,0,0,0,0,[]⟩,
⟨(both ⟨0,29070017,20858468⟩ ⟨407285,28662732,20451183⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8244,0,0,0,0,[]⟩,
⟨(both ⟨0,28728492,20830307⟩ ⟨554085,28174407,20276222⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8245,0,0,0,0,[]⟩,
⟨(both ⟨0,28072075,20778559⟩ ⟨846790,27225285,19931769⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8246,0,0,0,0,[]⟩,
⟨(both ⟨0,27535489,20493548⟩ ⟨1266993,26268496,19226555⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8247,0,0,0,0,[]⟩],⟨⟨44,(entry 37 0x12eae59b4c7fb189007b5c4020d396b377b9509a321b56b41e7fe1d71c60541ae8c4ecae294560660c7e25d5c453590e292bef4791272c5c36d91bb0b19118fb3d0b8afa89c0559310e8a27dd7c8b712be737a288e20c6aa443d2079b6208f285570fb750fe3879f9bd1b83b6f736201d15486350e4925ae3067d9ee1102faa32edc169d899d00b13996e6857de007fc2b56864fa1559a398c0a94ff2d1853d1e79f82970a46d41474351880a13748f304f39b574026d1e9fec12f3efb7e093619dbe04738536582229dda22103d47ffc),(entry 23 0x25c5eccb7469956233271ae645aa4c77cc98c3a73125a6617474c114297e30b2f47225d7cd4b8d6c96d67d2d2442593714b04b495c9ef2b1eae556684a946694fcdb29ab9652ce74a4b28947dbec7eb36cddd3018e5992f7ae25b7d6cb0862159c852a30a052040c9e9a69309ca243d544422d87dee38e2ef1188f1027ac8437be20347d8)⟩,(mUE.d8m 4 2 0xfddbbb99977755553333111111531fdb97531fdb97531 0x3faaaa5555)⟩,⟨⟨98,(mUE.d8m 32 4 0xc88c7e03d348345a2e0bb2e8d809a5acc483a6948458d18248c355571149d08bdd8310bc9602e3ee5502bbd719a98ca5e342772ba1675dbe66222dcd23e3e9c3e901e6b6aa71c405733de21e3a850d4008a4bc64d68994d1aa813c097ef0ceb0589aac223310ffd611f1e073f480e122da29402ac03645ffa8f4a97e93fe671e82a7abd172be44736416df3757db75884c70097042e7c6e139e78f2e326e3c5e2b4de7752574683b1fd4527c1b4dc36916eb12b91381a40a102d518e0ced59b009c103fe06a7a09f03a087d70166d5a1ff36d252fd103f40faf2dfd8f8de7988f6d2d3acf4cfb77af2d4efecf0e249afeef79315ed149bfeebd6d8cfea9c64fee965335fe831370be7006360e5d2abfee4a804c4e38061d0e25bb77ee139fa66e01b1f58deff1b5edde5e3badd5a513cdccf6de3dc453868dbbbaf85db32d1f7daaa9e7fda2313e0d99c30e2d915f44ed8905cf0d80b6999d787191cd7036a4dd6805c05d5fded20d57c1c7bd4fae8f6d47a5176d3fa54e0d37af21dd2fc2819d27df5c1d2005a06d18350a9 0xc87666665555444433333222222111111111111111111111111100000000000000000000000000000000000000000000000),(mUE.affine 100 12 22 19 18 0 0x3a2378e2bee6af419616824f324b29dd5c6f159147264347d8 0x4b46d0cdf64b760bdfc0bc350e34413880138802710 0xd2c68f0e3000034b190001c3ff21633471a822a0ca35e254a486f41e2fc6a8a0d5140000000206a902b820f180437a12a5047ea1150038d20b1901632000002ff20b52020da051b007fe0155002aa00000071a038d01f120bfc02ff1c6a8c0f1840e3601c6c000007fd43fea17f7c7fd427f24bfbe08e301ffe071c018e20555011c6038e00aaa01c70038e000002382000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040001000040001000040001000040001000040001000040000)⟩,(mUE.d8m 8 1 0xc2865c523f3d3d3b3b39393737353535332f2f2f2d2d2b2b2927252121211f1f1d1d1d1b1b1b1b191717171717151513110f0d0d0d0d0b0b09090909090707070707070707070707070705050503030303030303030303030303030303030303030301 0x7800000000000000000000000)⟩,⟨⟨58,(entry 36 0xc7aa1ab27a83891e7295586295888abb89ff804727fc479e50e7bf7524da7b270adb98566d809a5ac6a767a4a3678dde8da65aef273f63dddd02d621931f096061023c95eb509ea25d13c20d25b7e079a459f2ec9d959318569958727117557b626a0f56fc510aa5644f0548558ff37f754dd5a8b5542d0379f537eee4b652d31aff85229789725181e514150dc7175950391dbb74f97d8e6a4ef880f8e4e5b6aedd4dbffdcd44c8efb4074b65025854a42571174926607394810eb8174701b43e645f8cba9744f598ca8437b7cf19420dcb77940abda6533f5510c233d9c7b1363bf61678a39fde602837c175017354ed6bee32b4a67d82f6e4df472bf53bfd327c1447d722de8dd7a),(entry 23 0x9717b322e4c62f344c3a46983e5a30225f5fb436be475d7add22f25715dde7cbb2c717537d2e82d85cbd6cb8ea5170b392df2505b9c5cb6f0756d5062d97fb5b0bd4b5cf656b0e42d4fb75a7b4cb4ae5568cc22d077359eac4b38d45668a02cbf2f595a3cb26c356447e2c64da588170b072595fc3a2bd452576060ae30395b3f62b31b955f70cab154d547902a46dc53fd30a6910d49beea8b9665051bc9d888d33ba325321446ddd10347d8)⟩,(entry 9 0x6fb4990c05d2d160ac54a9544a04f27134984b25124914823d1c8d4622d14894421d0c854220d0481401f8f87a3c1d8e872381b4d46732180b8572892884371506000)⟩,⟨⟨40,(entry 37 0x199118fc06aa54a560e466bbcae41de0207100ca3be91df55bac795ea483b30d84fa627e4e86c0aeed352ef276762948a13a0688f66ee2f03f18cebfe1bf7ee8ab0c8f20dd845aa80d3ba294b34ccd12f59b44208cd75c84441b9d5b681eee0a2b10ea8f961387045a3468360573c681a1dc2f8a0cb89ce5f063859a29030d62abce180bcae3b0bd7ae7d105d9d93ef82e650ef4416fe96b540b6fec1db051043cb9425b147f4612361c6d008f357674846f9e76b02350ae69611844d7c1),(entry 23 0x25c5ecc9017588df130eb0e617474c1fe8981da32fed265f2a84bcce69764172e52fe5b948cb4df2964dc52bff4a56b28caacd095069f2970fe51a97ca109093dcc527445a4db1dc99dd193149325e4ca4b546495e5792a44525217a4a085c939b8926aa6233af1843a328636f50a1fd811da901edea0347d8)⟩,(entry 9 0x1c2d3044220f0783c1a0d06834160b0482412070381c0a050280c06030180402010080402010087c3a1b0c85c2a13)⟩,⟨[mUv 0x1202a41c067805bcb7f4001c6c000000,
mUv 0x1228a9b03e27e550664c001abc29809b,
mUv 0x124beb28500d55317e30001abc3bc159,
mUv 0x13292b407c43c50a3170001abc5da1e8,
mUv 0x132ced548752b4cc3e7c001abc8422f8,
mUv 0x132f6f5c851af4883848001abca3042d,
mUv 0x1331f126898a2c450834001abcc8a524,
mUv 0x1334f2ce8e2dfbff3fec001abcdfa64f,
mUv 0x1336f45493285bb6b3cc001abd07a709,
mUv 0x1338eef48ce7636b0290001abd1ae847,
mUv 0x133ab16290784b21f76c001abd2f28e9,
mUv 0x133cf376855892d62e8c001abd4e8986,
mUv 0x133db52474f1fa8f24a4001abd5aaa84,
mUv 0x134736d68379824fcfcc001abd67cae5,
mUv 0x134838206cb8aa0779e8001abd7c0b49],(entry 4 0xeeeeeeeddddddddcccccccccbbbbbbbbbbaaaaaaaaaaaa99999999999998888888888888887777777777777777666666666666666665555555555555555554444444444444444444433333333333333333333222222222222211111111110),0⟩⟩
set_option maxHeartbeats 240000000 in
theorem nWI:d06 nWF bqt nde:=by
 constructor<;>decide+kernel
def nWG:bpA:=⟨(nVE 18961 901 12 192 19 0x76a67ed4cfd8433ababf4d4be85d3ce0cf9696721d3e2c57c28ef7f1def213dcb2bb62fb65c86be0ad6055a87c749afe8471cea51996132ac1e4523c68cf88d2f08e7dfff1bdb6376c36e402db497b418563212bbee562caa9a954dd6e907dd0a2a9e5c936c9e6178caa3f922231dd8a2e97c427684e6902d89f7803d20d768fee5949bbc23580d66fd2c5c417abe2d32556002a301d3396a4166435467cb54e4f419fc42e89c51d888c6a8e86716b8a20184239e8070d 9 0x403c26170d06834180a03c12000483c2a180d86c36180a83c1200050442c1a0e0743a1a0b0401200048442e1b0f07c3c1c0c048140005048301d10084401d0c84c16000584c341f1108c46200d85016000605438211209448210e0541800060583c24138a04e240f0581800070644227158b05828110641c00080704a2d188c8622d1307420000908056331c0e870331588024000a09060391f1007e3a1889028000c0ac7445261389a471e0b432000e8d490562f98cc259260e4400015134d27e4624920853915860002e2b1df26a759add619ebf93400 5 0x21d2b5b18a4988021d2a5ad6a418602190a5ad6a41c802192a5ad6a498802192a5ad6a49880219095ad4941860219095294941860198e95294a41880194c741ce620c400000000000000002190a5ad6a41c802192a5ad6a498801990a5ad6a49c8021d2a5ad8b49c802192a5ad6a498801990a5ad6a418602192a6316b49c8021d2b62d6a49c802192a5ad6a4988021d2b6318b49c8021d2b6318b49c802192a6316b49c8021d2b6318b49c8021d2b6318b49c8021d2b6318b49c8021d2b6318b49c802a14c6b5ac51c8021d2b6318b49c8021d2b6318b49c8021d2b6318b49c8021d4b6b5ab51c802a14c6b5ac51c8021d4c6b5ac520a02214c6b5ac520a02a16c739cc5a0a02a56d739cd520a02216d739cd5a0a02a14d739cd5a4a02a58d73ded5a0a02a16d7bded5a0a02a16d7bdcd5a4a02a16d7bded5a0a02a58e8420f6a8c0329af8420e624a02a58e7c20f6a8c02a58e7c20f6a8c0329af841ee624a0329d094a50728c0329d094a50728c0329d094a50728c032dd194e717ace0329d094a50728c032df19d292830e03b213ad6b3830e03b213b5ab38b4e03b634b5ad4830e03b654b5ef48b50043a56c63169390043e77c67369b900 34 0x319e31b7fc6741490319b9951ac66804a8319845b97c659b1f6b1947936bc649ba9671904ee9cc6386ed5b18bd66ccc62600e9b1871a1ccc61293bf31822173dc5fe414b717cf2243c5e91dbfb17790b0bc5d33959317200c68c5bca17c716c45763c5a5616ef1666159bc58d82d4b16056ae8c5750e08b15a2768cc55c0a5eb153d5411c5427e52b14d61bf4c5286fae7146ce422c50de3a631401c067c4f2deefb1394c2b5c4d765d371325fb6fc4bb7c3c712b57996c49f25c4312434affc48265bcf11cf7c6ec4653f397115a19bdc447b514b10e32df2c429c9f83106ac355c40b806030ff0e387c3ecdaa1b0f759791c3cddaecf0ef8e7f0c3ae835130e7adca5c38ed5c030dfb7d3ec36ed41030d7ad0e2c34e7ffe70cf8de56c32ddb3170c75ac0bc30ce73a70bf1401cc2eba59730b6ba05dc2ca17b3b0ae4d25bc2a83eeaf0a5cdb62c2861c88709d3c084c263b1c970949869bc240ffde308be324cc21e07e930831c80bc1facb02307a44c20c1d74a3570715c2a7c1b38684f06862f94c18f80e8f05f596b6c16b3a50b0563fbb8c146b3a2704d16223c121edbcb043dcd60c0fce975b03a940bbc0d7a79d30313bf64c0b228fb7027d4c6fc08c6e52701e5ead7c066785d7014d9d7ec04047d2b00b46730c019dd61f001a32d8bff326b66ff7eade5bfcc1b152fee1d67fbfa4bb2f6fe43af64bf7d07b22fda43b3ebf550145efd037ca5),⟨243,(mUE.affine 243 16 23 15 17 0 0x9a7ecb23e696259f2c07c79790094e1ad75a12ceafdfdd57343a9d51751874e9ec8dd35063a58f5748fbce8bd359 0x57e5117222e3d3288b9117222e445c88b9117222e445c88b9117222e6442 0x30d4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e91157e09d9c47a4203d0e540644c2afc11e9072a02afc0e540395000003fce5d1818698c34c61a630d318698c34c61a630d318698c34c61a630d318698000061a630d300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000507fc07fac5fbc3fd127e217edcdf547f9d47c827e0d5eecbf6967ae3080e0000),(mUE.affine 243 24 36 29 29 0 0xad166bd9784487365e6b9b760bb596290d8f4b9120fae405c90b79377624e853046bcc702a642985b25854a76c20778dfe8 0x53e1ac9b3588347048014b6651b7f26a3dba4f0889945f51ff726734508fbb1830681aba03757ce2 0x171c64180000000f42787ee3c5eab67ef2840f980bf05e5da59a235ef20bb2a6e63ac7717102653f0371ecbc063ebf60000000021d11283f08d8c445fd483b8fbe82dbf9e4207fed615d646fce19d6dd8d58f73d65f828b3c55837e84f0fdf15cf9568572386ca9677b2e5a2537e2dfc6b3cd1b114d8632e831ca4231df4b0923d9a28651812c2045d16093044282167a080440736000000000c804801bcf3041fd4bb61c772a91641d9a90043dc9bc7f50de2b9f2998c7cdcc4f83f41f2323b8e1665b96653a232eafa5f157983c49f869284b1015e23d66f81165c75c89997274551f6200000001281fd289c91c4653ab53aad18c82d877a4e6d55910574a3eda3fc8e3562f0a3d3318f9a537f3bb3970fee04952bbfa3ad8eec1684725084530982e810940f043220440e4b00fb11e401ff608000000000439df80b658200d42e4a0c126e9098dab10704492c4c4fc9431d68ff1f9712d937eea20bc1835e6fe776327585af9046f29068e9a502987c450feed2e85dd9db8214e66a0ac5e3c031c41780b744a401cd2060000000002e2fc00832b700955dfe088c21c06c722784e3d6d03540c7822d25db160a24e0da209948417ea64eb0b561d30fa60c08d3484de92f41eb3d610bdb02204588a70183c83007ea4b80238a60808a8f44011a4ac00000000016e89805ae5240684a060639fd304e551303968eb0278d8fc19cc4d4106862e0a284cfc627b2f63a61f4a15f27f88915f40c3b0b300176e5630909057834f6e3412aeb54061af3e01c4423806c42e401071440000000001336a804a73d8052658e04a680b03b1e6382ae84181d5299413647e80c4b552879873a0498bd5a2be4fdc10ed08c06fb3bc42d97846121090506eeabb029945480e839ce04d97e7016b9490052f37400f6d22000000000174730039457403e132003a613702cfc548214fe081698c4a0eeec3e09840fb05d95de038d98e021da1150d4753f8575f94023963320e2448d057a391820225fc0b496de03c8cf00120f1600483c5c00edf4000000000010ff180263e08030dd8202c9dba023963101a06adc11ed1720bc067607781f0049d44142c9dbce1a8ea74000000a82114c78219cbde19ce85f118954d0b37b1946d99c2a4120f7325dc84c15a985e8c3d042e6d7f26e3cc6933217388d124a63969f2d11c563680e2e77fbcd8f2db20d5a2bea7212cf2bcae5f3dbe9e2920000000),(mUE.d8m 24 151 0x639ae863c5b6645b4364f06a65852c66199a66ad9b67413f67d48e68678868fa2c698c716a1e666ab0026b41516bd2546c62fe6cf3666d83776e13466ea2c56f320a6fc103704fa870de1a716c3971fa237287c373153173a257742f3b74bbe575485675d49076607e76ec527777dc78032c788e5379192779a3e07a2e7c7ab8cb7b42f87bcce67c56b07ce0487d69b37df2e57e2db07e2db37e7bfd7f04d97f8dbc801681809f348127e081b0698238f482c15b8349be83d219845a6884e29d85cc0985f2f8867afa870304878b0e88130c889b008922d689aad48a32818aba7d8b42338bc9eb8c519f8cd9568d610a8de8c38e70448ef7f58f7fb7900758908f0c911692919e3f9225d092ad8b93353f93bcf594445994cc229553dd95db7496631396eae597726297fa3c9881b39909a29991349a18de9aa09c9b280e9bafe49c37af9cbf8c9d47419dcf269e56fe9edeb09f66ac9fee8ea07676a0fe8ba186b3a20ed6a29705a31f10a3a71da42f12a4b6bea53eb4a5c69aa64e98a6d638a75e41a7e628a86de8a8f5f1a97d99aa059baa8d64ab1567ab9d28ac254eacad0fad352fadbd14ae44ebaecd19af54fdafdce2b064c4b0ed0bb174f7b1fcf0b284f2b30cfab39504b41d62b4a567b52d7fb5b5a8b63dc2b6c5e5b74e0fb7d63db85e0eb8e655b96e96b9f6ccba7f13bb0768bb8f68bc17afbc9ffbbd2848bdb04fbe38b5bec134bf4940bfd1a3c05a16c0e22dc16ab6c1f2dbc27b4ac303dec38c01c4148cc49cc4c524eec5ad79c635a5c6be53c74675c7cf15c85747c8df7dc9682ac9f05fca78b6cb00ddcb899dcc11d4cc9a24cd225fcdab03ce3363cebb7bcf43c9cfcc1fd05450d0dd08d1653cd1ed9ad275c6d2fe18d3865ed40e98d496c0d51f05d5a733d62f78d6b7d2d7400ed7c829d85050d8d8b4d960bcd9e8fcda70a7daf8eadb80f8dc0935dc916bdd1998dda1b9de2961deb161df3984dfc190e0494ce0d15ae15982e1e18ae268fce2f12be3ed6ce7b778 0x80020003e2212aa257af59cea800125000000100040007c4425544af5eb39d500024a00000020008000f6884aa895ebd673aa00049600000040010001ed1095512bd7ace75400093400000080020003da212aa157af59cea800127000000100040007b4425544af5eb39d500024e00000020008000f6884aa855ebd673aa0004a000000040010001ed109450abd7acf75400094400000080020003d21d28a157af59eeb800129800000100040007a43a5142af5eb3dd700025400000020008000f4874a2855ebd67bae0004a800000040010001e90e9450abd7acf75c00095800000080020003d21d28a157af59eeb80012b800000100040007a43a5142ae5eb3dd700025900000020008000f2874a2855cbd67bae0004b400000040010001e50e9450abd7acf75c00096800000080020003ca1928a1572f59eec80012e00000010004000794325142ae5eb3dd900025d00000020008000f28649a855cbd67bb20004be00000040010001e50c9350ab97acf76400098000000080020003c21926a0572f59eec80013100000010004000784324d40ae5eb3dd900026200000020008000f08649a815cbd67bb20004c600000040010001e10c93502b97acf76400099400000080020003c21526a0572f59eec800133000000100040007742a4d40ae5eb3dd900026800000020008000ee8549a815cbd67bb60004d200000040010001dd0a92502b97acf76c0009ac00000080020003ba1524a0572f59eed800135800000100040007742a4940ae5eb3ddb00026c00000020008000ee85492815cbd67bb60004dc00000040010001d90892502b97ad076c0009bc00000080020003b21124a0572f5a0ed80013880000010004000764224940ae5eb41db00027200000020008000ec844927d5cbd683b60004e800000040010001d908924fab97ad07740009d000000080020003b211249f572f5a0ee80013a8000001000400075422453eae5eb41dd00027700000020008000ea8348a7d5cbd683ba0004f000000040010001d506914fab57ad07740009f000000080020003a20d229f56af5a0ee80013e800000100040007441a453ead5eb41dd00027d00000020008000e88348a7d5abd683ba0004fe00000040010001d106914fab57ad0774000a0000000080020003a209209f56af5a0ef8001410000001000400074412413ead5eb41df00028300000020008000e682482795abd683be00050a00000040010001cd04904f2b57ad077c000a18000000800200039a09209e56af5a0ef8001440000001000400073412413cad5eb41df00028800000020008000e682482795abd683be00051000000040010001cd04904f2b57ad077c000a240000018001a0839205209e56af5a0ef67d945800000300034107240a413cad5eb41decf728d00000060006860e48147a795abd683bd9e751c000000c000d0c1c9028f4f2b57ad07833c0a400000018001a20392051e9e56af5a0f067654880000030003440714023d3cad5eb41e0ce9293000000600068c0e28047a795abd683c19cb528000000c000d201c5008f4eab57ad0783388a580000018001a4038a011e9d562f5a0f066f54c000000300034a0704023d3aac5eb41e0cdb29900000060006940e0804727558bd68bc19af536000000c000d301c0fe8e4eab17ad1783352a700000018001a68381fd1c9d562f5a2f166754f800000300034d0703fa393aac5eb45e2ccda9f000000600069e0de7f4727558bd68bc5994546000000c000d3c1bcfe8e4eab17ad178b31ca900000018001a88379f91a9c562f5a2f1661d53000000300035206e3f23538ac5eb45e2cc0aa700000060006a40dc7e46a7158bd68bc597a552000000c000d501b8fc8d4e2b17ad178b2e8aa80000018001aa0371f91a9c562f5a2f265b555000000300035606d3ea3538ac5eb45e4cb3aae00000060006b00da7d46a7158bd68bc996055e000000c000d601b4fa8d4e2b17ad17932b4ac40000018001ac8369f5189c562f5a2f2655159000000300035b06c3ea3138ab5eb45e4ca6ab600000060006b60d87c4627156bd68bc994756e000000c000d741b0f88c4daad7ad1793282ae40000018001af0361f1189b55af5a2f364ed5d000000300035e06b3e22d36ab5eb45e6c9aabe00000060006c00d67c45a6d56bd68bcd92f57e000000c000d881acf88b4daad7ad179b252afc0000018001b10359ed169b55af5a2f3648d60800000300036306a3da2d36ab5eb45e6c8eac200000060006ca0d47b45a6d56bd68bcd91758c000000c000d9c1a8f68b4daad7ad17a3222b1c0000018001b38349e9149a55af1a2f4642d6580000030003680693d22934ab5e349e8c82acc00000060006d00d27a4526956bc693d18ff59c000000c000da81a4f48a4d2ad7ad27a31f2b3c0000018001b60341e5149a552f1a4f463d169800000300036d0683ca2934aa5e349e8c772d400000060006da0d0794526954bc693d18e85ac000000c000dbc19cf2894d2a978d27ab1c6b5c0000018001b88339e11299552f1a4f563756d80000030003720673c22532aa5e349eac6badc00000060006e80cc7844a6554bc693d58d25c0000000c000dd8198f0894caa978d27ab198b840000018001bb0329dd1099552f1a4f5631d7280000030003770653ba2132aa5e349eac60ae600000060006f20ca774426554bc693d58bc5d0000000c000de4194ee884caa978d27b316eba40000018001bd0321d91098552f1a4f662c576800000300037c0633b21d30a95e349ecc562f200000060006fc0c67643a6152bc693d98a75e6000000c000dfc18cea874c2a578d27b3142bdc0000018001c08319d50e9854af1a4f662717c00000030003820623aa192ea95e349ecc4bafc00000060007040c4754325d52bc693dd8925fa000000c000e10184e8864baa578d27bb11abfc0000018001c30309d10c9754af1a4f762218200000030003870613a2192ea95e349eec41b05000000600070e0c07342a5d50bc693dd87e612000000c000e2017ce6854b2a176d27bb0f0c3c0000018001c482f9cd0a96542eda4f761d187400000300038a05f39a152ca85e349f0c37b0de0000060007160be7342a5d50bc69be186a61a800000c000e3017ce6854baa578d37c30cac328000018001c682f9cd0a9754af1a6f8618186000000300038e06039a152ea95e34df0c2db0b600000600071e0c07342a5d52bc69be5856615800000c000e3c180e6854baa578d37cb0a4c290000018001c88301cd0a9754af5a8f9613584d00000300039406039a192ea95eb51f2c24309000000600072c0c0734325d52bd6a3e9843610c00000c000e60180e8864baa97ad47d307ec1f8000018001cd0301d10c98552f5a8fa60e983a00000300039c0603a21930aa5eb51f4c1ab06a00000600073c0c0744326154bd6abed83160c400000c000e80180e8864c2a97cd57db058c160000018001d18301d10c98552f9aafb60a18280000030003a50613a21930aa5f355f6c11b04600000600074e0c2744326154be6abf181f607c00000c000ea4184e8874c2ad7cd67e3034c0d0000018001d58309d10e9855af9acfc60598160000030003ac0613a21d32ab5fb59f8c08b02200000600075c0c27543a6556bf6b3f580d603400000c000ec0184ea874caad7ed67eb010c040000018001d90309d50e9955afdacfd60118040000030003b40613aa1d32ab5fb5dfac00300000000600076c0c27543a6556bf6bbf57fb5fec00000c000ee0184ea874cab17ed77f2feebfb8000018001dd0309d50e9956301aefe5fcd7f30000030003bb0623aa2132ac6035dfcbf7afde00000600077a0c4754426958c06bbf97ea5fa800000c000efc188ea884d2b180d87fafccbf30000018001e00311d5109a56301b0ff5f897e20000030003c20623b22134ac60361febef2fbc0000060007880c4764426958c06c3fd7da5f6800000c000f14188ec884d2b582d8802facbeb0000018001e38311d9109a56b05b3005f457d10000030003c90623b22134ad60b6600be6af9a0000060007940c4764426d5ac16cc017c95f2400000c000f30188ec894dab582d980af8abe28000018001e68311d9129b56b05b3015f057c10000030003cf0633b22536ad6136602bdeaf7a0000060007a00c67644a6d5cc26d4057b95ee400000c000f4418cec894dab984da812f6abda8000018001e98319dd129b57309b5025ec97b20000030003d40633ba2536ae6136a04bd72f5c0000060007aa0c67744a6d5cc26d4097aa5ea800000c000f5c18cee894e2b984db81af4cbd30000018001ec0319dd129c5730db7035e897a20000030003d90633ba2938ae61b6e06bcf2f3c0000060007b60c677452715ec36dc0d79a5e6800000c000f7018cee8a4e2bd86db822f2ebcb8000018001ee8319dd149c57b0db9045e4d7930000030003de0643ba2938af61b7208bc7af1e0000060007be0c877452715ec46e41178c5e3000000c000f80190f08a4e2bd88dc82af10bc40000018001f08321e1149d57b11b9055e117840000030003e20643c2293ab0623720abc02f000000060007c60c8784527560c46ec1977d5df400000c000f90190f08b4eac188dd832ef2bbc8000018001f28321e1169d58311bb065dd97760000030003e60643c22d3ab062b760cbb92ee40000060007ce0c87845a7560c56ec1d76f5dbc00000c000fa0190f08b4eac18ade83aed6bb58000018001f48321e1169d58315bd075d9d7670000030003ea0653c22d3cb162b7a0ebb22ec80000060007d60ca7945a7962c56f4217605d8000000c000fb0194f28b4f2c58cde842ebabae8000018001f60329e5169e58b19bf085d657590000030003ed0653ca313cb16337e10bab2eac0000060007dc0ca794627962c66fc257535d4c00000c000fbc194f28c4f2c58cdf84ae9eba78000018001f78329e5189e58b19bf095d3174c0000030003f00653ca313eb263b8212ba42e900000060007e20ca794627d64c7704297455d1400000c000fc4194f28c4fac98ee0852e84ba10000018001f90329e5189f5931dc10a5cf973e0000030003f30663d2313eb263b8214b9dae760000060007e60cc7a4627d64c77042d7385ce000000c000fd0198f48d4fac98ee185ae6ab9a8000018001fa0331e91a9f59b21c30b5cc57310000030003f50663d2353eb36438616b972e5c0000060007ec0cc7a46a8166c870c3172b5cac00000c000fd8198f48d502cd90e1862e50b940000018001fb8331e91aa059b21c50c5c917240000030003f70663d23540b36438a1ab90ae420000060007ee0cc7a46a8166c97143571e5c7800000c000fe0198f48d502d192e286ae36b8d8000018001fc0331ed1aa05a325c50d5c617180000030003f90673da3940b464b8e1cb8aae2a0000060007f20ce7b4728168c971c397115c4400000c000fe819cf68e50ad192e3872e1cb870000018001fd0339ed1ca15a325c70e5c2d70b0000030003fa0673da3942b46538e1eb842e100000060007f60ce7b4728568ca7243d7055c1400000c000fec19cf68e50ad594e487ae04b810000018001fd8339ed1ca15ab29c90f5bfd6ff0000030003fc0673da3942b56539220b7e2df80000060007f80ce7b472856aca724416f95be400000c000ff019cf88f50ad596e4882decb7b0000018001fe0339f11ea25ab2dcb105bcd6f30000030003fd0683e23d44b565b9622b782de00000060007fa0d07c47a896ccb72c456ed5bb400000c000ff41a0f88f512d996e588add4b750000018001fe8341f11ea25b32dcb125b9d6e70000030003fe0683e23d44b66639a24b722dc80000060007fc0d07c47a896ccc734496e15b8400000c000ff81a0f88f512d998e6892dbcb6f0000018001ff0341f11ea35b331cd135b716dc0000030003fe0683e24146b66639a26b6cadb20000060007fc0d07c4828d6ecc73c4d6d65b5800000c000ffc1a0fa9051add98e789ada6b698000018001ff8341f520a35bb35cf145b416d00000030003ff0693ea4146b766b9e28b66ad9a000045fff7fe0d27d4828d6ecd73c516ca5b2800008bffcffc1a4fa9051add9ae88a2d90b640000117ff5ff8349f520a35bb35d1155b156c5000022ffebff0693ea4148b866ba22ab612d84000045ffc7fe0d27d4829170ce744556bf5afc00008bff6ffc1a4fa91522e19ce88b2d7ab5e8000117fe9ff8349f522a45c339d3165ae96ba000022ffd3ff0693ea4548b8673a62cb5bad6e000045ff97fe0d27e48a9170ce74c596b45ad000000c0010001a4fc91522e19ce98bad64b590000018002000349f922a45c33dd3175abd6af00000300040006a3f2454ab967baa2eb552d540000060008000d47f4929574d075c656975a5c0000),(mUE.d8m 4 4 0x210fedcba9876543210fedcba9876543210fedcba987654310fedcba98765432210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210fedcba98765432110 0xfffeeeeeeeeeeeeeeeeddddddddddddddddcccccccccccccccbbbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaa99999999999999998888888888888888777777777777777766666666666666665555555555555555444444444444444433333333333333332222222222222222111111111111111100000000000000000)⟩,⟨[mUv 0xfbea1e3b8583d36ef0000090d5264b,
mUv 0xffa2ac58be83a73ec0000090fa86f6,
mUv 0x101270070b9eb66e41000009121285d,
mUv 0x1062a4847851b133d540000914a8978,
mUv 0x108aee68e14c2d2ea1c0000916b8aac,
mUv 0x10ef1c04b1a1a6b1f08000091906c32,
mUv 0x10fb634d37b722b5c90000091bfccd7,
mUv 0x116388a90f509b14d9c000091e52e23,
mUv 0x116792c2458595ee1ec000091ea6f41,
⟨(both ⟨0,27380265,22955876⟩ ⟨443170,26937095,22512706⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8281,0,0,0,0,[]⟩,
⟨(both ⟨0,27444298,22585229⟩ ⟨625781,26818517,21959448⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8282,0,0,0,0,[]⟩,
⟨(both ⟨0,27499358,22282151⟩ ⟨775743,26723615,21506408⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8283,0,0,0,0,[]⟩,
⟨(both ⟨0,27547260,22028684⟩ ⟨901580,26645680,21127104⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8284,0,0,0,0,[]⟩,
⟨(both ⟨0,27589717,21812917⟩ ⟨1009433,26580284,20803484⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8285,0,0,0,0,[]⟩,
⟨(both ⟨0,27628284,21626105⟩ ⟨1104051,26524233,20522054⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8286,0,0,0,0,[]⟩,
⟨(both ⟨0,27663995,21460875⟩ ⟨1188934,26475061,20271941⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8287,0,0,0,0,[]⟩,
⟨(both ⟨0,27697481,21311441⟩ ⟨1266534,26430947,20044907⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8288,0,0,0,0,[]⟩,
⟨(both ⟨0,27729243,21173702⟩ ⟨1338624,26390619,19835078⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8289,0,0,0,0,[]⟩,
⟨(both ⟨0,27759304,21044290⟩ ⟨1406150,26353154,19638140⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8290,0,0,0,0,[]⟩,
⟨(both ⟨0,27788049,20921849⟩ ⟨1469987,26318062,19451862⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8291,0,0,0,0,[]⟩,
⟨(both ⟨0,27815616,20804834⟩ ⟨1530730,26284886,19274104⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8292,0,0,0,0,[]⟩,
⟨(both ⟨0,27842250,20692359⟩ ⟨1588932,26253318,19103427⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8293,0,0,0,0,[]⟩,
⟨(both ⟨0,27867972,20583347⟩ ⟨1644901,26223071,18938446⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8294,0,0,0,0,[]⟩,
⟨(both ⟨0,27891467,20482706⟩ ⟨1695981,26195486,18786725⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8295,0,0,0,0,[]⟩,
⟨(both ⟨0,27912095,20396689⟩ ⟨1740090,26172005,18656599⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8296,0,0,0,0,[]⟩,
⟨(both ⟨0,27929740,20322017⟩ ⟨1777902,26151838,18544115⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8297,0,0,0,0,[]⟩,
⟨(both ⟨0,27873812,20285671⟩ ⟨1838528,26035284,18447143⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8298,0,0,0,0,[]⟩,
⟨(both ⟨0,27602617,20297948⟩ ⟨2007358,25595259,18290590⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8299,0,0,0,0,[]⟩,
⟨(both ⟨0,27241974,20174496⟩ ⟨2327107,24914867,17847389⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8300,0,0,0,0,[]⟩,
⟨(both ⟨0,27344215,19592701⟩ ⟨2642048,24702167,16950653⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8301,0,0,0,0,[]⟩],(entry 1 0x0),0⟩,⟨[mUv 0x1227a5f029beb5bedee5df5e50058000,
mUv 0x1239a714605bada35bac001df40b6034,
mUv 0x1242e96a44f51d6835c4001df41e0074,
mUv 0x124daaaa4a123d45cc54001df43060f6,
mUv 0x1260ebee12d93d20d134001df433a18f,
mUv 0x13186c3a068f65179570001df435a1a5,
mUv 0x1318ec5263b6bd14ce40001df45061b4,
mUv 0x131c6dde6a3564e30d30001df464a291,
mUv 0x131f2f646a619cadba20001df47fa331,
mUv 0x1321b0ca6a12d47814e4001df49a8427,
mUv 0x132532025d5e4c44ee50001df4a984d6,
mUv 0x132633106679d4153098001df4c80557,
mUv 0x13277422041323df18a4001df4c90646,
mUv 0x132874383e3d23dbdda4001df4d14655,
mUv 0x13292adc16894bbec99c001df4d3668d,
mUv 0x1329ecda6a7e93b1e9e0001df4e4a6a9,
mUv 0x132b2d0e09eeb37bfc90001df4e6e726,
mUv 0x132beee468798b757240001df503073d,
mUv 0x132d2f160a1a1b402ab0001df505481b,
mUv 0x132ef0945911ab38ebe0001df5112842,
mUv 0x132ef0c8067e8b093c9c001df5130896,
mUv 0x132f31581f70bb031810001df517289f,
mUv 0x132fb18e050b1aef892c001df518e8c5,
mUv 0x1330321a20670ae9e394001df51dc8d4,
mUv 0x133db24c0a7462d84dcc001df52008f2,
mUv 0x133e730e2f3372cfbea0001df524c905,
mUv 0x133ef4344e41eab49f20001df52f492e,
mUv 0x1340f4680fbe7a8dac34001df531497c,
mUv 0x1340f4ac006b727e7808001df53729b7,
mUv 0x134175f26699927a6188001df54c49c1,
mUv 0x1342f65418ad02428288001df54f4a6f,
mUv 0x1343769017fd5a37c140001df551aa7a,
mUv 0x134376ca0f67c229770c001df5534a94,
mUv 0x1343b7020f8de21f5984001df554aaa0],(entry 6 0x8607de79d75d75d75d71b69a69a69a6596596175d75955555134d34d34d34d245145145145145140f3cf3cf3cf3cf3cf38e34d34d34d34c2cb2cb2cb2cb2cb2cb28a28a28a28a28a2892492492492492492492482082082082082082082081c71c71c71c71c71c71c71c71861861861861861861861861441040c30c30c30c30c30c3082080),0⟩,⟨[mUv 0x3a97cc067804fb8b1c000cb4000000,
mUv 0xed3cc84c5974af95787989a43900f0,
mUv 0xf09f9a6bdde48b3d9c35476c6201cf,
mUv 0xf362ce680044567c4800432c92431a,
mUv 0xf625aa6adf9c236d64000004ae0499,
mUv 0xfa28ac704b0bee96d4000004d52579,
mUv 0xfde29475e323b6cb60000004fb86b5,
mUv 0x10125ee74835b7bcbf00000051a8800,
mUv 0x104293079407b4135e00000053828e7,
mUv 0x1072c547e6f8303d7740000055a2a0c,
mUv 0x10a2f207a1d6ac3494c00000574cad7,
mUv 0x10d71c07e6bf28474bc000005924bad,
mUv 0x10fb4328381ea42cee8000005b0aca0,
mUv 0x111363c7a9b11fd7c7c000005c18d96,
mUv 0x11378107e4419bbbed4000005e1ee1a,
mUv 0x1163982736349765fb0000005ef2f24,
⟨(both ⟨0,26462271,22970806⟩ ⟨900002,25562269,22070804⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8280,0,0,0,0,[]⟩],(mUE.d8m 4 1 0xfffffffeeeeeeeedddddddddcccccccccccbbbbbbbbbbbbaaaaaaaaaaaaaa999999999999999988888888888888887777777777777777766666666666666666665555555555555555555544444444444444444444433333333333333333333333322222222222222222222222222211111111111111111111000 0x6),0⟩,⟨[mUv 0x12316398067805c90558001cd0000000,
mUv 0x124b26a830e22d6af2c18d99f02a209b,
mUv 0x1307e6fe4d679d53ccfd8b18b43da15b,
mUv 0x1309689c6ee4f52dab100018b05dc1f3,
mUv 0x130c6ac471eb04f69a5c0018b079e2fc,
mUv 0x130f2cc86e06b4bdb7140018b09ca3fd,
mUv 0x1311ee8a76cf2486a4940018b0b844f6,
mUv 0x1314f0427926f44ad6d00018b0d6a5f1,
mUv 0x131727787b38b40d8e340018b0ede6c2,
mUv 0x1319ea1e7d1943ceda980018b11127a1,
mUv 0x131beca67eb4cb8ecd540018b124c898,
mUv 0x131e6f0c80169b4d73b80018b146692e,
mUv 0x131fb1488130bb0ae1980018b1590a4e,
mUv 0x1321f35c820672c715e80018b1672ad1,
mUv 0x13237544829cb28218d00018b1862b45,
mUv 0x132536fa82e69a3bcf080018b1940c36,
mUv 0x1326b7dc427fd9f346380018b19b4ca7],(mUE.d8m 4 1 0xffffffffeeeeeeeeeeddddddddddccccccccccccbbbbbbbbbbbbaaaaaaaaaaaaa9999999999999988888888888888877777777777777776666666666666666655555555555555555444444444444444444433333333333333333333222222222222222111111111110 0x3c0000000000000000000000000000000000000000000000000000),0⟩,[mUv 0xfde4a07906dc7c470c001228592199,
mUv 0x1036896516d4c33c0c400122871e2fd,
mUv 0x1092b74701263f6c4bc001228a50469,
mUv 0x10d659045595ba324c4001228cb6581,
mUv 0x113aaaa911ba361c530001228ff66b7,
mUv 0x116edec4f58c2f6b2500012291a8875,
mUv 0x119b2dcc60172af7a64001229510929,
mUv 0x121f5f895e11232e5a4001229672ac3,
mUv 0x12277dc704791d70000001229864b81,
mUv 0x125f8f047b3c1925bfc0012298f2c4e,
mUv 0x126b9a43a51e9681d78001229948c7f,
⟨(both ⟨0,29567686,21383521⟩ ⟨303501,29264185,21080020⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8302,0,0,0,0,[]⟩,
⟨(both ⟨0,29593464,21240592⟩ ⟨366590,29226874,20874002⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8303,0,0,0,0,[]⟩,
⟨(both ⟨0,29612121,21138417⟩ ⟨411697,29200424,20726720⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8304,0,0,0,0,[]⟩,
⟨(both ⟨0,29594557,21074173⟩ ⟨452805,29141752,20621368⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8305,0,0,0,0,[]⟩,
⟨(both ⟨0,29409793,21064984⟩ ⟨540100,28869693,20524884⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8306,0,0,0,0,[]⟩,
⟨(both ⟨0,29021134,21047651⟩ ⟨729173,28291961,20318478⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8307,0,0,0,0,[]⟩,
⟨(both ⟨0,28199572,21022993⟩ ⟨1158926,27040646,19864067⟩),(both ⟨0,0,0,0⟩ ⟨0,0,0,0⟩),8308,0,0,0,0,[]⟩],⟨⟨50,(entry 36 0xf723b6e52efdee4d21e28b63e79d69efe464cbe3d633dbdaa421d0b14bab580a31ca604697078ec598a3afabe07d787be907145a7a4565f1e2bff5ba2c54ee518e4da9e48c3f7b47416d83f823afbf0d5935b226eba30f7cc5ae2d01570b129dc15aa8272009de824e667dfb22ea1429c2145e998b1fe8d14c41ec63a23a1dd4bfb091d20e39db1a0ee3f0a178160ba716614badb160076ccf15c5b60131582b42721536af0a514e004e8214841d218142781f9713c9a3db51369febdf1307cb02812a254f121238147d211c716019114cc8c2510c62534c103002d760f86c96ff0ec5d2da9),(entry 23 0x99f613334fe665674cc5ec99821532f0a265a6accad8299477d3267ea646e2cc7f1f98dc11316a0262243cc29ac9818c12fbc525e7abcbaf9a971ad92dacfa5a5c0cb2bc4961cf12bc4b256b28cabde7954fdd2a519a5428402382433d427c703700d90771a8d3a33c1da646594c1f62175b6a2cdc4655d318a368013536624488c4362cc7b38c8dc1cc17ac7e2631d4361910347d8)⟩,(entry 6 0x114513cf3cf3cf34d34d34b2c92491c71451430c304107be77d73c6fb6ba6796385f75b657553)⟩,⟨⟨55,(entry 36 0xafb5793e370c1e0d0d64520bc236160f337b60414cb8a5ea69c5575d19630c05b98fa10a5a24c52eb58bc31f51575eb6f57560bd315e5383f247c5121170534ee02b8254cbe6f55649c0fd06e46fcf34fd446c189474146c1e123e6837be83b281f49237ad4a65f349570be731620c3402e2bcccca2b05e76812846e366e259c0c2c6230e4a74120a35fb5e1e5e84c8e1c652cbaa1a899efac18e877fa5175edbfcb160304be814e0fb0f913db5694712ee1d9cd1224d6d8711795661d10e6e38b01069d58f00ff3ce1cf0f8f1bc910f2f422050eddd98820e8fc7efb0e44d9c830e05b70a80dc8b98500d9612b830d64dae780d3502b650d0e25cae),(mUE.d8m 4 19 0x919299999999999999999999999999999999999999999999999999998 0x4cfb08387ef81b9e8483cce6794eaf2011e2c9bc32278162ef901dde7bb95e768f8ebe69d55c3a5d673d06e5cc1c7eeb86196f8aadc081b0bd352d46837acb8d58c1e302435d3b2b3bf958d9291f54e4709402916ee2093d3c93c709c0d02117e142bcae5042c931810dc61eab837d8c64b50b5e2144b423b483edd86ca40bbfc13d6020590347d)⟩,(mUE.d8m 8 1 0xe48a6a64434341413f3f3f3d3d3b3b3b3b3b3937353533312d29272523211f1d191715151311110f0f0d0d0b070705050503030303030101 0xf0000000000000)⟩,⟨⟨78,(mUE.d8m 32 4 0xfb5793e35594630afdf4f59b25f42f9f908832202bc86a58d7e35c8c95f596af5f64492d383d389e160f337bfa25f8f6e257f2f8cb1c303db46b96769e3eb6048897aec8736cf1436904b8365ebe7d715491c1604a80a3eb408e54e536b694872cfda29a235d1f7019d94ad0106cd504071aeddffde2856ff4c8eb6febc16085e2d35451d9ffd6c4d143b808c89bc846c0108711b79644feaf38b179a6e9fd339eb6e786969800d48e8d491b869c10187eb9b65576ec9b7e6f329fae678ef2be5ffc44f1587dc61f5114863949ba25924273f3e53b3fd14e341b9de92d0869a72607447c1f171e73183a1772116e0f96040e4d02f6ed3742ea0f0e1edd6b5204d10642bfbedfce19ad3493379c06b1fb8b4ebac675b582d860deb11247d095f72b2979830b8693bee57c9102baa13cbc89454cc84e4389ef0778dfe8 0xaa88776666655555555555555555544444444444444444444444444444444333333333333322222),(mUE.affine 80 16 22 18 20 0 0x35a280d4ee97135a9af79e4347d8 0x13f02123a8445c15a5aab98 0x4a76b519592dfaf1731908f3b034150000000681034130a60112b781ce392848333acd3f1174a76103fce000000048e0091c00daa01238016c601b5401fe202470028fe02d8c0321a036a803b3603fc4000000000000000000000000000000000000000000000000000000000000000000000000000000000000a012440247e036b8048f205b2c06d6607fa0091da0a4140b64e0c88809666064440322200000000011de853bd0959b8d77a1191439aae61c042dd159dde2b1e270dde2b1cd141a6a055dfe900000)⟩,(mUE.d8m 4 5 0x48eaae26e84ea62ea6420eca86420eca86420eca86420eca86420eca8642ea62e82c6e6c020ae80 0x7bbbd6718bdad6ad6b5a5294a52739ce739ce5294a5294a318c6318c61084210841ef7bdef7b9ce735ad6316b5292831040)⟩,⟨⟨52,(entry 37 0x15f6af27c69e2f7c7a54091e8e751f42f2d6d4f246d86737577ae030b9019ba4b5bb052c290d75b661fd6602de8e230748fb225712eee9caac49183a150c2429f0a545f6f8e114e3282867f1886b8e39db66cd49a8d03208cc1d22ee7e5819b792e27f68d0e6921d36409483676ec643b2e953a91abbe22d78c1d226f785819b44b028611d2cf12a2f9b97889d40352c4056c0a141e2aaaf3d0e406481d06c6e6631433dbc184c18edc10480c137902205df9473682ddfefff21678d3cad0b0b3e8280571c491382b1240916155b902570a9a48c7904be6562bc24457aca611c5d4a5008cdad66d845b69999c225dd2a7610d95966a),(mUE.d8m 4 19 0x9559999999999999999999999999999999999999999999e5451ed8 0x267d84b1c88b8ab1392e25ed4496988df11121e210b43fa5875870d786187fc29ac844b3062560768c029c7e7ecf9541ea1cbc0b175570e4939bbb9b57b666b10c43a574ecac2c9537729c8e12594224183fef27752cdec71a04230fb05c77caf2b94d4027d344c99494509214e235e02c81441ee06e8c0c906165fc250c0347d)⟩,(mUE.d8m 4 5 0x40855555533331111ffffddddbb999775553331111111131fdb97 0x1eee821084210842108421000000000000000000000000000000000000084108421)⟩,⟨[mUv 0x12316398067805c90558001cd0000000,
mUv 0x1255a7d4540a15633a20001abc30609b,
mUv 0x130da97c6630dd39e588001abc4be18f,
mUv 0x1311eb5a6d4e05073c88001abc64a268,
mUv 0x1314ed306f041cd0acd0001abc85e331,
mUv 0x1317aee2705a1c99030c001abc9fe464,
mUv 0x1319f0727148ec606a10001abcb8450a,
mUv 0x131c71e271c49c270bc4001abcd365f1,
mUv 0x131ea9a471c283ed144c001abce7a6a9,
mUv 0x13212be2713db3b2c690001abd096744,
mUv 0x13236e2e7b0783787134001abd1a8856,
mUv 0x132570547b10d338a6e4001abd2b48e7,
mUv 0x132772527a7c7af83b74001abd4ae974,
mUv 0x13287424793f9ab777b0001abd590a62,
mUv 0x132ab5c87717e2768110001abd63aad1,
mUv 0x132bb73c73b58235abdc001abd75ab28,
mUv 0x132cf776067801f49020001abd76abb5],(mUE.d8m 4 1 0xffffffffeeeeeeeeddddddddddccccccccccbbbbbbbbbbbaaaaaaaaaaaa9999999999998888888888888777777777777776666666666666665555555555555555444444444444444443333333333333333332222222222222222221111111111111110 0x40000000000000000000000000000000000000000000000000),0⟩⟩
set_option maxHeartbeats 240000000 in
theorem nWJ:d06 nWG brD nWD:=by
 constructor<;>decide+kernel
end ahk.Certificate.a9e.a9c.aAy
end
end
section
namespace ahk.Certificate.a9e.a9c.aAy
section
open Finset ahk.Dual
def fsB(a:Lot)(n:ℕ):=
 if a.steps<100 then squeeze a n
 else if 100*n≤(200-a.steps)*a.denom then af6 (a.weight*100000000*n) a.denom
 else a.agx
def reduced(f:ℕ→ℕ)(a:Lot):=
 if a.anp=0∧0<f a.stop then min a.agx (fsB a (f a.stop)) else a.agx
variable{ι:Type*}{I:Finset ι}{r:ι→Entry}{z:ι→ℚ}{a:Lot}{s:Scheme}
variable{n:ℕ}{f:ℕ→ℕ}
theorem d42(h:a.Full I r)(hd:0<a.denom)(ht:a.steps≤150)
  (hi:(∑i∈I,a.pay (r i))≤budget n):
  ∑i∈I,collect a (r i)≤budget (fsB a n):=by
 by_cases hs:a.steps<100
 · simpa only[fsB,collect,if_pos hs] using shrink h hd hi
 rw[fsB,if_neg hs]
 split
 case isFalse=>exact total h hd ht
 rename_i he
 have hm:100*budget n≤(100-(↑(a.steps-100:ℕ):ℚ))*budget a.denom:=by
  have hu:=Nat.cast_le (α:=ℚ) |>.mpr he
  have h₀:100≤a.steps:=by omega
  have h₁:a.steps≤200:=by omega
  unfold budget
  push_cast [Nat.cast_sub h₀,Nat.cast_sub h₁] at hu ⊢
  linarith only[hu]
 have bound: ∑i∈I,amv (↑(a.steps-100:ℕ)) (budget a.denom) (a.pay (r i))≤budget n:=by
  apply le_trans _ hi
  apply sum_le_sum
  intro i ii
  have hp:a.pay (r i)≤budget n:=(single_le_sum h.1 ii).trans hi
  rw[amv,if_neg (by linarith only[hm,hp])]
  split
  · exact le_rfl
  exact h.1 i ii
 simp only[collect,if_neg hs,←sum_div,←mul_sum]
 apply(div_le_iff₀ (by unfold budget;positivity:0<budget a.denom)).mpr
 apply le_trans (mul_le_mul_of_nonneg_left bound (Dual.gcn a.weight))
 have hq:=Nat.cast_le (α:=ℚ) |>.mpr (nXI (a.weight*100000000*n) a.denom hd)
 change value a.weight*budget n≤_
 unfold budget value rat
 push_cast at hq ⊢
 linarith only[hq]
def Trim(f:ℕ→ℕ)(a:Lot)(I:Finset ι)(r:ι→Entry):Prop:=
 a.anp=0→0<f a.stop→(∑i∈I,a.pay (r i))≤budget (f a.stop)
theorem nXO(h:a.Full I r)(hd:0<a.denom)(ht:a.steps≤150)(hr:Trim f a I r):
  ∑i∈I,collect a (r i)≤budget (reduced f a):=by
 unfold reduced
 split
 · rename_i hp
   rcases le_total a.agx (fsB a (f a.stop)) with hy|hy
   · rw[min_eq_left hy]
     exact total h hd ht
   rw[min_eq_right hy]
   exact d42 h hd ht (hr hp.1 hp.2)
 exact total h hd ht
theorem nXK{l:List Lot}
  (h:∀a∈l,a.Full I (fun v=>row (r v) (z v) a.anp))
  (ok:∀a∈l,0<a.denom∧a.steps≤150)
  (ht:∀a∈l,Trim f a I r):
  ∑i∈I,(l.map (fun a=>collect a (row (r i) (z i) a.anp))).sum ≤
   budget (l.map (reduced f)).sum:=by
 induction l with
 | nil=>simp[budget]
 | cons a l ih=>
  simp only[List.map_cons,List.sum_cons,sum_add_distrib]
  rw[show budget (reduced f a+(l.map (reduced f)).sum) =
   budget (reduced f a)+budget (l.map (reduced f)).sum by unfold budget;push_cast;ring]
  have ha:=ok a (by simp)
  apply add_le_add _ (ih (fun j hj=>h j (List.mem_cons_of_mem _ hj))
   (fun j hj=>ok j (List.mem_cons_of_mem _ hj)) (fun j hj=>ht j (List.mem_cons_of_mem _ hj)))
  apply nXO (h a (by simp)) ha.1 ha.2
  intro he hp
  have hh:=ht a (by simp) he hp
  simp only[he,row,show(0:ℕ)≠4 by decide,if_neg] at *
  exact hh
theorem ae1{upper n:ℕ}{x:ℚ}
  (hc:∀i∈I,(r i).N≤charge s (r i) (z i))
  (h₀:1≤value s.main)(hx:0≤x)
  (hq:(∑i∈I,(r i).Q)+x≤rat 200 upper)
  (hl:(∑i∈I,(s.fE9.map (fun a=>collect a (row (r i) (z i) a.anp))).sum)≤budget n):
  (∑i∈I,(r i).N)+x≤budget (s.main*upper*500000+n):=by
 have hu:=sum_le_sum hc
 unfold charge at hu
 rw[sum_add_distrib,←mul_sum] at hu
 have hh:=mul_le_mul_of_nonneg_left hq (show 0≤value s.main from Dual.gcn s.main)
 have he:=mul_le_mul_of_nonneg_right h₀ hx
 have hy:value s.main*rat 200 upper+budget n=budget (s.main*upper*500000+n):=by
  unfold budget value rat;push_cast;ring
 rw[←hy]
 linarith only[hu,hh,he,hl]
end
section
open Finset ahk.Dual f8Q nXA
structure a5l where
 range:nXA.Range
 root:ℕ→ℕ
 table:Rows
 aNg:ℕ→ℕ
 proof:nXD range 11168834 root table
/-- Each window pays the full price of its lots in both regimes. -/
def nXM(_:Bin):Option a5l:=none
def tax:Option a5l→ℕ→ℕ
 | some p=>p.aNg
 | none=>fun _=>0
def fits(c:nXA.Range)(i j:Bin):=
 0<c.n∧0<c.q∧215000<c.top∧c.top-215000≤c.first ∧
 i.stop≤c.top∧c.q≤ i.lo∧c.first≤ i.gap∧j.gap≤c.gap
instance (c:nXA.Range) (i j:Bin):Decidable (fits c i j):=by unfold fits;infer_instance
def ready(i j:Bin):Option a5l→Bool
 | none=>true
 | some p=>decide (fits p.range i j) && (nXL i).fE9.all
   (fun a=>if a.anp=0∧0<p.aNg a.stop then
     aNd p.table a.stop (p.aNg a.stop) else true)
def nXN(i:Bin):=(nXL i).main*i.hi*500000 +
 ((nXL i).fE9.map (reduced (tax (nXM i)))).sum
def nXJ(i j:Bin):=budget (nXN i)+wide (nU6 11168834 14875 i j)<26494/100
instance (i j:Bin):Decidable (nXJ i j):=by unfold nXJ;infer_instance
def biz(i j:Bin):=
 ready i j (nXM i) && decide (100000000≤(nXL i).main∧nXJ i j)
def nXG:=(bp0::kRQ).all fun i=>(bp0::kRQ).all fun j=>
 if i.lo=j.lo∨i.hi=j.lo then biz i j else true
theorem ok:nXG=true:=by decide+kernel
variable{i j:Bin}
theorem lookup(hi:i∈bp0::kRQ)(hj:j∈bp0::kRQ)
  (adj:i=j∨i.hi=j.lo):
  ready i j (nXM i)=true∧100000000≤(nXL i).main∧nXJ i j:=by
 have h:=List.all_eq_true.mp (List.all_eq_true.mp ok i hi) j hj
 have he:i.lo=j.lo∨i.hi=j.lo:=adj.imp (fun h=>congrArg Bin.lo h) id
 simpa only[ite_eq_left he,biz,Bool.and_eq_true,decide_eq_true_eq] using h
open baw baw.baA baw.avW abk.Geometry Module ahk.Geo
variable{N:Net Ω (Fin 5)}{G C:ℕ}{L:aeP (value 11168834)}
variable{ayn:Finset (Ideal R)}{r:Ideal R→Entry}{b:Ideal R→Bool}
variable{ajC:ℕ→ℕ→ Prop}
theorem shadow(reg:Register N C (14875/1000) i ayn b r)
  (sv:baH N G C (14875/1000) L)
  (loc:nXC N C L ajC (bp0::kRQ) i j)
  (src:nXB Interval.nUR N C L i ayn r)
  (t:nXF N C (value (j.gap+215100)) (304/100)):
  ∀a∈(nXL i).fE9,Trim (tax (nXM i)) a ayn r:=by
 have ha:=(lookup loc.row loc.aTj loc.aih).1
 cases he:nXM i with
 | none=>
  intro a _ _ h
  exact(Nat.lt_irrefl _ h).elim
 | some p=>
  rw[he] at ha
  simp only[ready,Bool.and_eq_true,decide_eq_true_eq] at ha
  have base:nXE N C L ayn (fun P=>(r P).g) (fun P=>(r P).t) (fun P=>(r P).N)
    (value i.gap) (value (i.stop-215000)) (rat 200 i.lo) (value (j.gap+215100)) Interval.nU3:=
   ⟨src.g,loc.lower,t,Interval.nUR.gv⟩
  have times:kBv ayn (fun P=>(r P).g) (fun P=>(r P).t) (value 215000) (value p.range.top):=
   ⟨src.g.nonneg,reg.time,fun P hp=>(reg.stop P hp).trans (Dual.val_le.mpr ha.1.2.2.2.2.1)⟩
  have valid:Valid p.range (value i.gap) (value (i.stop-215000)) (rat 200 i.lo) (value (j.gap+215100)):=by
   obtain⟨hn,hq,hl,he',ht,hlo,hg,hj⟩:=ha.1
   exact⟨hn,hq,hl,he',(hFO loc.valid).2.1,
    Dual.val_le.mpr (Nat.sub_le_sub_right ht _),(hKl (by decide:0<200)).mpr hlo,
    Dual.val_le.mpr hg,Dual.val_le.mpr (loc.gap.trans hj),Dual.val_le.mpr (Nat.add_le_add_right hj _)⟩
  intro a hm h₀ hp
  change 0<p.aNg a.stop at hp
  have h:=List.all_eq_true.mp ha.2 a hm
  simp only[h₀,hp,true_and,if_true] at h
  unfold Lot.pay
  simp only[h₀,coord]
  exact p.proof.moment sv valid base times h
end
section
open Finset f8Q ahk.Dual
variable{ι:Type}{I:Finset ι}{r:ι→Dual.Entry}{z:ι→ℚ}
theorem atw{i j:Bin}{card:ℕ}{x:ℚ}
  (hi:i∈bp0::kRQ)(hj:j∈bp0::kRQ)(hadj:i=j∨i.hi=j.lo)
  (hs:(nU6 11168834 14875 i j).safe (nU7 i))
  (hgrid:∀a∈(nXL i).fE9,a.Full I (fun v=>row (r v) (z v) a.anp))
  (hrow:∀a∈I, ∃x:Quote,gih x (r a) (z a)∧10000000000000000≤ score x (nXL i))
  (hx:0≤x)(hq:(∑a∈I,(r a).Q)+x≤rat 200 i.hi)
  (ajE:(card:ℚ)/scale≤(∑a∈I,(r a).N)+x+(nU6 11168834 14875 i j).aav ∨
   ((card:ℚ)/scale≤(∑a∈I,(r a).N)+x+wide (nU6 11168834 14875 i j)) ∧
   (∀b∈(nXL i).fE9,Trim (tax (nXM i)) b I r)):
  card<264940000000000000:=by
 have hv:=List.all_eq_true.mp nXH i hi
 change a7W (nXL i) i.hi (nU7 i)=true at hv
 simp only[a7W,Scheme.valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hv
 have ok:∀a∈(nXL i).fE9,0<a.denom∧a.steps≤150:=
  fun a ha=>⟨hv.1.2 a ha,hv.2 a ha⟩
 have hc:∀a∈I,(r a).N≤charge (nXL i) (r a) (z a):=by
  intro a ha
  obtain⟨x,u,h⟩:=hrow a ha
  exact cover u ok h
 obtain⟨_,au4,hw⟩:=lookup hi hj hadj
 have h₀:=(show(1:ℚ)≤value 100000000 by norm_num[value,rat]).trans (Dual.val_le.mpr au4)
 have hu (y:ℕ):=ae1 (n:=y) hc h₀ hx hq
 apply(Nat.cast_lt (α:=ℚ)).mp
 push_cast
 rcases ajE with he|⟨he,ht⟩
 · obtain⟨_,_,_,_,_,_,_,_,_,_,hb⟩:=hs
   have hr:(∑a∈I,(r a).N)+x≤budget (nU7 i):=by
    rw[←hv.1.1]
    exact hu _ (nmk hgrid ok)
   unfold budget at hr
   unfold f8Q.scale at he
   linarith only[hr,hb,he]
 have hr:(∑a∈I,(r a).N)+x≤budget (nXN i):=hu _ (nXK hgrid ok ht)
 unfold nXJ at hw
 unfold f8Q.scale at he
 linarith only[hr,he,hw]
end
end ahk.Certificate.a9e.a9c.aAy
end
section
section
section
noncomputable section
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo baw.nUE
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable{N:Net Ω (Fin 5)}{G C M d b₁:ℕ}{E z b t:ℚ}{rows:aeP (value M)}
variable{g:a5j}{w₀:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}{P:Ideal R}
variable{r:I→K}{B₁ V₁:Polynomial K}{a:ℕ}{F:R}
local notation "unitC" => baw.avW.factor
local notation "whole" => AlgHom.id Ω R
variable{τ:ℚ}{z₀:K}{J:Ideal R}
open f8Q a9c
variable{i j:Bin}{h e f k:ℕ}{L:aeP (value M)}
theorem nYj:nYe (bp0::kRQ) 11168834 14875=true:=by decide+kernel
structure nUI(N:Net Ω (Fin 5)) (C:ℕ) (L:aeP (value 11168834))
  (i:Bin)(Γ:Finset K)(cut:K→Ideal R) where
 kept:Finset K
 sub:kept⊆kR7 N C i Γ cut
 pick:Ideal R→Dual.Family
 active:Ideal R→Bool
 z:Ideal R→ℚ
 aDc:nVe (965/1000) N C i Γ cut (∑P∈hFt N C i kept cut,(h4y N C i (14875/1000) kept cut pick P).N)
 reg:Register N C (14875/1000) i (hFt N C i kept cut) active (h4y N C i (14875/1000) kept cut pick)
 src:nXB Interval.nUR N C L i (hFt N C i kept cut) (h4y N C i (14875/1000) kept cut pick)
 aSW:∀a∈(aAy.nXL i).fE9,nh2 (hFt N C i kept cut)
  (fun P=>aAy.row (h4y N C i (14875/1000) kept cut pick P) (z P) a.anp) a
 classified:∀P∈hFt N C i kept cut,aAy.igA (aAy.gaj i)
  (h4y N C i (14875/1000) kept cut pick P) (z P)
theorem nUI.bound{tab:aeP (value 11168834)}
  (r:nUI N C tab i Γ cut)(sel:Assignment N C (nUZ j) g w₀ Γ cut)
  (s:idp N G C (14875/1000) tab 5201012 (bp0::kRQ) i j)
  (hs:(nU6 11168834 14875 i j).safe (nU7 i))
  (u:baE.gip.Agreement g w₀ Γ h)(hh:nku h)(hn:264940000000000000=Γ.card):False:=by
 have ht:median<value i.stop:=lt_of_eq_of_lt
  (show median=mid by norm_num[median,mid,value,rat]) hs.2.2.1
 have keep:=sel.keep ht
 have reg:Regular N C i j g w₀ Γ r.kept cut:=
  ⟨sel,ht,r.sub.trans keep.sub,fun z hz=>keep.ok z (r.sub hz)⟩
 obtain⟨hx,hq⟩:=reg.nYi s
 rw[←reg.nYg _ r.pick] at hq
 apply hn.le.not_gt
 refine aAy.atw s.hFQ.row s.hFQ.aTj s.hFQ.aih hs ?_ (fun P hp=>aAy.nYk s.hFQ.row (r.classified P hp)) hx hq.le ?_
 · intro a ha
   obtain⟨n,w,ℓ,lo,hi,hg,hm,hc⟩:=r.aSW a ha
   exact Lot.nmn hg hm hc
 rcases sel.balance s hs nYj u hh hn r.aDc
  (by norm_num[Frame.nYh,nU6]) with h|⟨tag,h⟩
 · exact Or.inl h
 exact Or.inr ⟨h,aAy.shadow r.reg s.hFy s.hFQ r.src tag⟩
end ahk.Certificate.a9e.Section
end
noncomputable section
namespace baw.avW.Mixed.dQE
open baw.baA ahk ahk.Geo ahk.Geo.ahm.ahl
open ahk.Certificate.a9e ahk.Certificate.a9e.a9c
open ahk.Certificate.a9e.Section
open abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
def nUJ:Prop:=
 ∀{g w t h m},baE.gip.Agreement g w t h→264940000000000000=t.card →
  1145≤h→h≤1336→801≤ m→m≤h →
  dQA.nUA g w t h m→ahk.Geo.ahm.dRh.Uniform.dQA.nUB g w t h m →
  (∀C τ:ℕ,2*h+m≤C→ C≤τ→47226+h≤τ+2*m→ baw.Lift.dQC g w t h τ C) →
  ∀{N:Net Ω (Fin 5)} {tab:aeP (value 11168834)} {i j:Bin},
  idp N (3*h*14875) (3*h*1000) (14875/1000) tab 5201012 (bp0::kRQ) i j →
  (f8Q.nU6 11168834 14875 i j).safe (f8Q.nU7 i) →
  (∀z∈t,N.top (RingHom.ker (MvPolynomial.aeval (R:=Ω) (point g w z)))=0) →
  ∀cut,Assignment N (3*h*1000) (nUZ j) g w t cut→Nonempty (nUI N (3*h*1000) tab i t cut)
theorem j82(cfu:nUJ):¬ j8U:=by
 rintro ⟨g,w,t,h,m,u,hn,hl,ht,hs,hm,h5,h6,lift,N,tab,i,j,sel,safe,akt⟩
 obtain⟨cut,aTj⟩:=nYf (3*h*1000) (nUZ j) akt
 obtain⟨d4M⟩:=cfu u hn hl ht hs hm h5 h6 lift sel safe akt cut aTj
 exact d4M.bound aTj sel safe u ⟨by omega,by omega⟩ hn
end baw.avW.Mixed.dQE
end
end
section
namespace ahk.Certificate.a9e.a9c.aAy
def nYc(i:Bin):= ∃m,d06 m i (gaj i).core.ag9
private theorem nYd{i:Bin}{l:List Bin}(h:nYc i)(t:∀j∈l,nYc j):
  ∀j∈i::l,nYc j:=by
 intro j hj
 rcases List.mem_cons.mp hj with hj|hj
 · exact hj.symm ▸ h
 exact t j hj
theorem nUX:∀i∈bp0 :: kRQ,nYc i:=by
 exact
  nYd (i:=bp0) ⟨nVI,nVM⟩ <|
  nYd (i:=bp1) ⟨nVT,nVX⟩ <|
  nYd (i:=bp2) ⟨nWl,nWp⟩ <|
  nYd (i:=bp3) ⟨nWx,nWB⟩ <|
  nYd (i:=bp4) ⟨nWH,nWK⟩ <|
  nYd (i:=bp5) ⟨nWP,nWS⟩ <|
  nYd (i:=bp6) ⟨nWY,nW1⟩ <|
  nYd (i:=bp7) ⟨nW7,nXa⟩ <|
  nYd (i:=bp8) ⟨nXg,nXj⟩ <|
  nYd (i:=bp9) ⟨nXp,nXs⟩ <|
  nYd (i:=bpJ) ⟨nV3,nV6⟩ <|
  nYd (i:=bpP) ⟨nWb,nWe⟩ <|
  nYd (i:=bpV) ⟨nVJ,nVN⟩ <|
  nYd (i:=bqb) ⟨nVU,nVY⟩ <|
  nYd (i:=bqh) ⟨nWk,nWo⟩ <|
  nYd (i:=bqn) ⟨nWv,nWz⟩ <|
  nYd (i:=bqt) ⟨nWF,nWI⟩ <|
  nYd (i:=bqz) ⟨nWN,nWQ⟩ <|
  nYd (i:=bqF) ⟨nWW,nWZ⟩ <|
  nYd (i:=bqL) ⟨nW5,nW8⟩ <|
  nYd (i:=bqW) ⟨nXe,nXh⟩ <|
  nYd (i:=bq2) ⟨nXn,nXq⟩ <|
  nYd (i:=bq8) ⟨nV4,nV7⟩ <|
  nYd (i:=bxz) ⟨nWc,nWf⟩ <|
  nYd (i:=brf) ⟨nVK,nVO⟩ <|
  nYd (i:=brl) ⟨nVV,nVZ⟩ <|
  nYd (i:=brr) ⟨nWm,nWq⟩ <|
  nYd (i:=brx) ⟨nWw,nWA⟩ <|
  nYd (i:=brD) ⟨nWG,nWJ⟩ <|
  nYd (i:=brJ) ⟨nWO,nWR⟩ <|
  nYd (i:=brV) ⟨nWX,nW0⟩ <|
  nYd (i:=br2) ⟨nW6,nW9⟩ <|
  nYd (i:=br9) ⟨nXf,nXi⟩ <|
  nYd (i:=bsf) ⟨nXo,nXr⟩ <|
  nYd (i:=bsq) ⟨nV5,nV8⟩ <|
  nYd (i:=bsE) ⟨nWd,nWg⟩ <|
  nYd (i:=bsL) ⟨nVL,nVP⟩ <|
  nYd (i:=bsW) ⟨nVW,nV0⟩ <|
  nYd (i:=bs7) ⟨nWn,nWr⟩ <|
  nYd (i:=btj) ⟨nWy,nWC⟩ <|
  fun j hj=>by simp at hj
end ahk.Certificate.a9e.a9c.aAy
end
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy
open ahk.Dual
section
variable{p:af2}{w:Span}{e:Entry}{k l u cap top q:ℕ}{m:hHR}{x:Part}{v y:ℕ}
def f0B(a:bGG)(k l u upper:ℕ):bGG:=
 let fee:=if k=9 then 417619641 else 265*unit
 let sz:=max (aos unit fee) (aos a.q (upper*500000))
 let b:=max a.direct (u+times (l/2) sz)
 {a with direct:=b,h:=if k=9 then 0 else b,fee:=fee}
theorem m9n(f:Curve p w e k l u cap top q)(c:Component p w e)
  (ht:top=if k=9 then 417619641 else 265*unit):
  (f0B (p.direct w k l u cap top q) k l u p.hi).Covers e:=by
 let a:=p.direct w k l u cap top q
 let sz:=max (aos unit top) (aos q (p.hi*500000))
 have b:=f.covers c
 have hs:val unit*e.N≤e.N:=by norm_num[unit,val,rat]
 have hq:e.Q≤value (p.hi*500000):=c.pay.trans_eq (by unfold value rat;push_cast;ring)
 have hc:val sz*e.N≤1:=m9m (aCA c.points hs f.lLj)
  (aCA c.points f.child hq)
 have hd:val (max a.direct (u+times (l/2) sz))*e.N≤e.H:=by
  apply maximum c.points b.direct
  rw[val_add,add_mul]
  have hl:=mul_le_mul_of_nonneg_right (gcj (l/2) sz) c.points
  rw[mul_assoc] at hl
  have hv:=hl.trans (mul_le_mul_of_nonneg_left hc (gcn _))
  linarith only[hv,f.under,f.g,m63 l]
 unfold f0B
 dsimp only
 rw[←ht]
 refine⟨b.nonneg,b.hLi,b.child,b.base,?_,hd,b.reverse,b.jet,b.height,f.lLj,b.first,?_⟩
 · change val (if k=9 then 0 else max a.direct (u+times (l/2) sz))*e.N≤e.h
   split
   · simpa using c.left.2
   exact hd.trans_eq (f.front (by assumption)).1.symm
 change val (if k=9 then 0 else max a.direct (u+times (l/2) sz))*e.N≤val (if k=10 then w.h else if k=11 then w.J else w.H)
 split
 · simp only[val_zero,zero_mul]
   exact gcn _
 exact hd.trans (f.front (by assumption)).2
theorem nVu(hk:9≤k)(h:gaQ m.ag9 x k v y e)
  (c:Component m.ag9.law (m.ag9.aEe x) e):(m.agx x k v y).Covers e:=by
 by_cases hw:k≤11
 · have hx:¬k≤3:=by omega
   have hy:¬k<9:=by omega
   simp only[gaQ,if_neg hx,if_neg hy,gbT,if_pos hw] at h
   unfold hHR.agx
   simp only[if_pos (And.intro hk hw),avX.ticket,if_neg hx,if_neg hy,af2.nVs,if_pos hw]
   exact m9n h c rfl
 simp only[hHR.agx,if_neg (show ¬(9≤k∧k≤11) by omega)]
 exact h.covers c
def nVn(k:ℕ):=k=10∨12≤k
instance (k:ℕ):Decidable (nVn k):=by unfold nVn;infer_instance
def nVB(k:ℕ)(e:Entry):Entry:=
 {e with family:=if k=10 then .front else e.family}
theorem nVB.other(h:k≠10):nVB k e=e:=by
 simp[nVB,h]
private theorem nVr{a₀:bGG}(a:a₀.Covers e)(hh:e.h=e.H):
  (hHR.m8x 10 a₀).Covers (nVB 10 e):=by
 simp only[hHR.m8x,if_pos rfl]
 refine⟨a.nonneg,a.hLi,a.child,?_,a.left.trans_eq hh,a.direct,a.reverse,?_,
  a.height.trans_eq hh,a.fee,?_,a.second⟩
 · change value 0*e.N≤0
   simp[value,rat]
 · change value 0≤0
   exact val_zero.le
 change value 0*e.N≤_
 rw[show value 0=0 by norm_num[value,rat],zero_mul]
 exact gcn _
theorem mm3(hk:9≤k)(h:gaQ m.ag9 x k v y e)
  (c:Component m.ag9.law (m.ag9.aEe x) e):
  (hHR.m8x k (m.agx x k v y)).Covers (nVB k e):=by
 have a:=nVu (m:=m) hk h c
 by_cases he:k=10
 · subst k
   simp only[gaQ,if_neg (show ¬10≤3 by decide),if_neg (show ¬10<9 by decide)] at h
   have hh:e.h=e.H:=(h.front Dp).1
   exact nVr a hh
 rw[nVB.other he,hHR.m8x,if_neg he]
 exact a
theorem nVt(hk:9≤k)(h:gaQ m.ag9 x k v y e)
  (c:Component m.ag9.law (m.ag9.aEe x) e):
  gih (m.bid x k v y) (nVB k e) (if nVn k then e.G else 0):=by
 have a:=(nVu (m:=m) hk h c).gx6 c.pay
 have aa:=(mm3 (m:=m) hk h c).gx6 c.pay
 simp only[hHR.bid,if_neg (show ¬(3<k∧k<9) by omega),nVn]
 split
 · next hu=>
    have hb:value (m.agx x k v y).g*e.N≤e.g:=(nVu (m:=m) hk h c).base
    simp only[gaQ,if_neg (show ¬k≤3 by omega),if_neg (show ¬k<9 by omega)] at h
    exact hHS aa (hb.trans_eq (h.jet (by omega)).1) h.g
 next hu=>
  rw[nVB.other (show k≠10 by omega)]
  exact hHS a (by simp[value,rat]) (by simp[value,rat])
theorem nVp(hk:3<k)(hu:k<9)(h:gaQ m.ag9 x k v y e)
  (c:Component m.ag9.law (m.ag9.aEe x) e):
  gih (m.bid x k v y) e e.G:=by
 have a:=(h.covers c).gx6 c.pay
 simp only[hHR.bid,hHR.agx,if_pos (And.intro hk hu),if_neg (show ¬(9≤k∧k≤11) by omega)]
 simp only[gaQ,if_neg (not_le.mpr hk),if_pos hu] at h
 simp only[avX.ticket,if_neg (not_le.mpr hk),if_pos hu] at a ⊢
 exact hHS a (maximum c.points h.base ((c.share h.aDc _).trans h.degree)) h.degree
end
section
variable{c:nUC}{e:Entry}{k x:ℕ}
structure a6E(c:nUC):Prop where
 nVw:c.core.ag9.dQN=nVq
 flags:c.core.flags=nVv
 direct:c.core.hL6=false
 index:c.scripts.all (fun s=>decide (3<s.kind→s.kind<9→s.first=nVC s.kind))=true
private theorem nVo{i:Bin}{l:List Bin}
  (h:a6E (gaj i))(t:∀j∈l,a6E (gaj j)):
  ∀j∈i::l,a6E (gaj j):=by
 intro j hj
 rcases List.mem_cons.mp hj with hj|hj
 · exact hj.symm ▸ h
 exact t j hj
theorem nVz:∀i∈bp0 :: kRQ,a6E (gaj i):=by
 exact
  nVo (i:=bp0) ⟨rfl,rfl,rfl,by decide+kernel⟩ <|
  nVo (i:=bp1) ⟨rfl,rfl,rfl,by decide+kernel⟩ <|
  nVo (i:=bp2) ⟨rfl,rfl,rfl,by decide+kernel⟩ <|
  nVo (i:=bp3) ⟨rfl,rfl,rfl,by decide+kernel⟩ <|
  nVo (i:=bp4) ⟨rfl,rfl,rfl,by decide+kernel⟩ <|
  nVo (i:=bp5) ⟨rfl,rfl,rfl,by decide+kernel⟩ <|
  nVo (i:=bp6) ⟨rfl,rfl,rfl,by decide+kernel⟩ <|
  nVo (i:=bp7) ⟨rfl,rfl,rfl,by decide+kernel⟩ <|
  nVo (i:=bp8) ⟨rfl,rfl,rfl,by decide+kernel⟩ <|
  nVo (i:=bp9) ⟨rfl,rfl,rfl,by decide+kernel⟩ <|
  nVo (i:=bpJ) ⟨rfl,rfl,rfl,by decide+kernel⟩ <|
  nVo (i:=bpP) ⟨rfl,rfl,rfl,by decide+kernel⟩ <|
  nVo (i:=bpV) ⟨rfl,rfl,rfl,by decide+kernel⟩ <|
  nVo (i:=bqb) ⟨rfl,rfl,rfl,by decide+kernel⟩ <|
  nVo (i:=bqh) ⟨rfl,rfl,rfl,by decide+kernel⟩ <|
  nVo (i:=bqn) ⟨rfl,rfl,rfl,by decide+kernel⟩ <|
  nVo (i:=bqt) ⟨rfl,rfl,rfl,by decide+kernel⟩ <|
  nVo (i:=bqz) ⟨rfl,rfl,rfl,by decide+kernel⟩ <|
  nVo (i:=bqF) ⟨rfl,rfl,rfl,by decide+kernel⟩ <|
  nVo (i:=bqL) ⟨rfl,rfl,rfl,by decide+kernel⟩ <|
  nVo (i:=bqW) ⟨rfl,rfl,rfl,by decide+kernel⟩ <|
  nVo (i:=bq2) ⟨rfl,rfl,rfl,by decide+kernel⟩ <|
  nVo (i:=bq8) ⟨rfl,rfl,rfl,by decide+kernel⟩ <|
  nVo (i:=bxz) ⟨rfl,rfl,rfl,by decide+kernel⟩ <|
  nVo (i:=brf) ⟨rfl,rfl,rfl,by decide+kernel⟩ <|
  nVo (i:=brl) ⟨rfl,rfl,rfl,by decide+kernel⟩ <|
  nVo (i:=brr) ⟨rfl,rfl,rfl,by decide+kernel⟩ <|
  nVo (i:=brx) ⟨rfl,rfl,rfl,by decide+kernel⟩ <|
  nVo (i:=brD) ⟨rfl,rfl,rfl,by decide+kernel⟩ <|
  nVo (i:=brJ) ⟨rfl,rfl,rfl,by decide+kernel⟩ <|
  nVo (i:=brV) ⟨rfl,rfl,rfl,by decide+kernel⟩ <|
  nVo (i:=br2) ⟨rfl,rfl,rfl,by decide+kernel⟩ <|
  nVo (i:=br9) ⟨rfl,rfl,rfl,by decide+kernel⟩ <|
  nVo (i:=bsf) ⟨rfl,rfl,rfl,by decide+kernel⟩ <|
  nVo (i:=bsq) ⟨rfl,rfl,rfl,by decide+kernel⟩ <|
  nVo (i:=bsE) ⟨rfl,rfl,rfl,by decide+kernel⟩ <|
  nVo (i:=bsL) ⟨rfl,rfl,rfl,by decide+kernel⟩ <|
  nVo (i:=bsW) ⟨rfl,rfl,rfl,by decide+kernel⟩ <|
  nVo (i:=bs7) ⟨rfl,rfl,rfl,by decide+kernel⟩ <|
  nVo (i:=btj) ⟨rfl,rfl,rfl,by decide+kernel⟩ <|
  fun _ h=>by simp at h
theorem nU5{s:Script}{Q:ℕ→ Prop}(hs:s∈c.scripts)(hd:s.kind≤3)
  (pay:e.Q≤rat 200 c.core.ag9.law.hi)
  (h:nVm c.core.ag9 s e Q):aAy.igA c e 0:=by
 refine Or.inr ⟨s,hs,Q,⟨h.split,h.cap,?_,?_⟩,h.start⟩
 · intro p hp
   simp[hHR.aA8,avX.aA8,hd,not_lt.mpr hd]
 intro p v y hp hy
 have ok:=(h.gb4.dSc p v y hp hy).gx6 pay
 have he:¬ (9≤ s.kind∧s.kind≤11):=by omega
 have hh:¬ (s.kind=10∨12≤ s.kind):=by omega
 simp only[hHR.bid,hHR.agx,if_neg he,if_neg hh,
  if_neg (show ¬(3<s.kind∧s.kind<9) by omega)]
 exact hHS ok (by simp[value,rat]) (by simp[value,rat])
theorem minor(h:f8O c.ak5 e)(a:nUW c.ak5=true)
  (hk:k∈kinds)(hu:k≤3)(f:gaR c.ak5.ag9.law e k):igA c e 0:=by
 obtain⟨s,hs,rfl⟩:=nUU a hk
 obtain⟨h₀,ht,_⟩:=nUV a
 refine nU5 (Q:=fun _=>True) hs hu h.pay ⟨?_,?_,?_,?_,?_,?_⟩
 · exact⟨Nat.zero_le _,le_rfl,(congrArg val h₀).le.trans h.start,
    h.stop.trans (val_le.mpr ht),trivial,fun l=>by omega,fun l=>by omega⟩
 · intro i hi;omega
 · intro t _ ht;omega
 · intro t _ ht;omega
 · exact fun _ v=>h.component v
 intro t v y hw _
 simp only[gaQ,if_pos hu]
 exact(nVy h a).fixed (nVx a) hw f
theorem small(h:f8O c.ak5 e)(a:nUW c.ak5=true)
  (f:Small c.ak5.ag9.law.phase e):igA c e 0:=by
 cases f with
 | front hf he=>exact minor h (k:=1) a Dp Dp ⟨fun _=>he,by simp,by simp⟩
 | back hf he=>exact minor h (k:=2) a Dp Dp ⟨by simp,fun _=>he,by simp⟩
 | proper hf he=>exact minor h (k:=3) a Dp Dp ⟨by simp,by simp,fun _ _=>⟨hf,he⟩⟩
theorem curve{s:Script}{P:ℕ→ Prop}(hs:s∈c.scripts)(hk:9≤ s.kind)
  (f:nVm c.core.ag9 s e P):igA c (nVB s.kind e) (if nVn s.kind then e.G else 0):=by
 have old {x:Part} (hx:x.aMy c.core.ag9 s.kind P (nVB s.kind e)):
   x.aMy c.core.ag9 s.kind P e:=
  ⟨hx.order,hx.stop,hx.before,hx.after,hx.path,hx.aN9,hx.far⟩
 refine Or.inr ⟨s,hs,P,⟨f.split,fun x hx=>f.cap x (old hx),?_,?_⟩,
  ⟨f.start.order,f.start.stop,f.start.before,f.start.after,f.start.path,f.start.aN9,f.start.far⟩⟩
 · intro x hx
   simp[hHR.aA8,f.gb4.nVA (old hx),not_lt.mpr hk]
 exact fun x v y hx hl=>nVt (m:=c.core) hk (f.rate x v y (old hx) hl) (f.component x (old hx))
theorem gbX(h:f8O c.ak5 e)(a:nUW c.ak5=true)
  (u:Profile c.ak5.ag9.law e k):igA c (nVB k e) (if nVn k then e.G else 0):=by
 have hk:=u.first
 have hl:=u.last
 have hmem:k∈kinds:=by simp[kinds];omega
 obtain⟨s,hs,rfl⟩:=nUU a hmem
 obtain⟨h₀,ht,_⟩:=nUV a
 refine curve (e:=e) (P:=fun _=>True) hs hk ⟨?_,?_,?_,?_,?_,?_⟩
 · have hc:=(h.rows _ le_rfl (h.stop.trans (val_le.mpr ht))).2.2.2.2.2.1
   have hh:e.G≤val (2*(c.ak5.ag9.row c.ak5.ag9.n).C):=by
    rw[gcp];norm_num;linarith only[hc,h.low]
   exact⟨Nat.zero_le _,le_rfl,(congrArg val h₀).le.trans h.start,
    h.stop.trans (val_le.mpr ht),trivial,fun _=>u.minDegree,fun _=>hh⟩
 · intro i _ h';omega
 · exact fun _ v _=>u.cap (h.aEe v) h.low
 · intro t _ _ ht;omega
 · exact fun _ v=>h.component v
 exact fun _ _ _ hw he=>(nVy h a).direct (nVx a) u hw he
structure nVk(c:nUC) (e:Entry) (x:ℕ):Prop where
 arP:(nVv x).testBit 1=true→ ∀j≤c.core.ag9.n,
  e.t≤val (c.core.ag9.tick j)→e.J≤val (c.core.ag9.row j).J
 second:(nVv x).testBit 2=true→ ∀j≤c.core.ag9.n,
  e.t≤val (c.core.ag9.tick j)→e.H≤val (c.core.ag9.row j).J
 pair:(nVv x).testBit 3=true→c.core.hL6=true→val 900001<e.t
 floor:val (nVv x/16)≤e.t
def nVl(x i:ℕ):=Path nVq x i∧i<9920
theorem nVl.next{i:ℕ}(h:nVl x i)(hl:(nVq i).l≠0):
  nVl x (nVq i).l∨nVl x (nVq i).r:=by
 have branches:=(of_decide_eq_true (hJ9.mp nVD i h.2)).2 hl
 exact(h.1.split hl).imp (fun a=>⟨a,branches.1.1⟩) (fun a=>⟨a,branches.2.1⟩)
theorem axis(h:f8O c.ak5 e)(ha:nUW c.ak5=true)(cfg:a6E c)
  (hk:4≤k)(hu:k≤7)(gb4:Path nVq x (nVC k))
  (u:gaX c.core.ag9.law (nVq x) e)(alert:nVk c e x):
  igA c e e.G:=by
 have mem:k∈kinds:=by simp[kinds];omega
 obtain⟨s,hm,rfl⟩:=nUU ha mem
 have hf:s.first=nVC s.kind:=(of_decide_eq_true
  (List.all_eq_true.mp cfg.index s hm)) hk (by omega)
 obtain⟨h₀,ht,_,hc⟩:=nUV ha
 have beginPath:nVl x s.first:=by rw[hf];exact⟨gb4,by unfold nVC;split_ifs<;>decide⟩
 have hb (i:ℕ) (hi:nVl x i):
   (c.core.ag9.dQN i).ready∧gaX c.core.ag9.law (c.core.ag9.dQN i) e:=by
  obtain⟨hr,hv,_⟩:=child hi.1 hi.2
  rw[cfg.nVw]
  exact⟨hr,u.parent h.count hv⟩
 refine Or.inr ⟨s,hm,nVl x,⟨?_,?_,?_,?_⟩,?_⟩
 · intro i _ _ hi
   rw[cfg.nVw]
   exact hi.next
 · intro t _ ht;omega
 · intro t ht
   have hw:=h.aEe ht
   have he:=(hb _ ht.path).2
   have hp:=he.possible hw
   have sub:=(child ht.path.1 ht.path.2).2.2
   have hj (hf:(nVv t.tag).testBit 1=true):
     (c.core.ag9.dQN t.tag).J≤(c.core.ag9.aEe t).J:=
    val_le.mp (he.other.trans (alert.arP (sub.back hf) t.j ht.stop ht.after))
   have hh (hf:(nVv t.tag).testBit 2=true):
     (c.core.ag9.dQN t.tag).H≤(c.core.ag9.aEe t).J:=
    val_le.mp (he.height.trans (alert.second (sub.front hf) t.j ht.stop ht.after))
   have hp' (hf:(nVv t.tag).testBit 3=true) (ha:c.core.hL6=true):
     900001<(c.core.ag9.aEe t).time:=
    lt_of_not_ge fun h₀=>(alert.pair (sub.pair hf) ha).not_ge (hw.right.trans (val_le.mpr h₀))
   have hfloor:nVv t.tag/16≤(c.core.ag9.aEe t).time:=
    sub.floor.trans (val_le.mp (alert.floor.trans hw.right))
   simp only[hHR.aA8,avX.aA8,if_neg (show ¬s.kind≤3 by omega),if_pos (show s.kind<9 by omega),
    hp,Bool.not_true,cfg.flags,Bool.or_eq_false_iff,Bool.and_eq_false_imp,decide_eq_false_iff_not]
  <;>simp_all only[Bool.false_eq_true,not_false_eq_true,true_and,not_lt,not_le]
  <;>aesop
 · intro t v y hv hl
   refine nVp (m:=c.core) (by omega) (by omega) ?_ (h.component hv)
   have h₁:¬ s.kind≤3:=by omega
   have h₂:s.kind<9:=by omega
   simp only[gaQ,if_neg h₁,if_pos h₂]
   simp only[avX.a7W,if_neg h₁,if_pos h₂,decide_eq_true_eq] at hl
   have ok:cfr c.core.ag9.law (c.core.ag9.dQN t.tag) (c.core.ag9.aEe t).r (v%16) (v/16):=
    hl.imp (fun c=>c.1) (fun c=>c.2)
   obtain⟨hr,he⟩:=hb _ hv.path
   refine⟨?_,he.limit,he.degree,
    he.height,he.other,he.base,he.front,he.reverse,he.jet hr (h.aEe hv),he.gbk hr (h.aEe hv)⟩
   by_cases hz:(c.core.ag9.dQN t.tag).z=0
   · simp only[af2.ga8,if_pos hz]
     exact h.plain.local (w:=c.core.ag9.aEe t) hc h.count h.aDc hv.before (fun _=>val_zero.le)
   exact(he.aKV hz).pay hr.1 hr.2.1 hc h.count h.aDc hv.before ok
 exact⟨Nat.zero_le _,le_rfl,(congrArg val h₀).le.trans h.start,
   h.stop.trans (val_le.mpr ht),beginPath,fun l=>by omega,fun l=>by omega⟩
end
end ahk.Certificate.a9e.a9c.aAy
end
end
section
section
section
noncomputable section
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo baw.nUE
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable{N:Net Ω (Fin 5)}{G C M d b₁:ℕ}{E z b t:ℚ}{rows:aeP (value M)}
variable{g:a5j}{w₀:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}{P:Ideal R}
variable{r:I→K}{B₁ V₁:Polynomial K}{a:ℕ}{F:R}
local notation "unitC" => baw.avW.factor
local notation "whole" => AlgHom.id Ω R
variable{τ:ℚ}{z₀:K}{J:Ideal R}
open f8Q a9c
variable{i j:Bin}{h e f k:ℕ}{L:aeP (value M)}
structure nUG(N:Net Ω (Fin 5)) (C:ℕ) (L:aeP (value 11168834))
  (i:Bin)(Γ:Finset K)(cut:K→Ideal R) where
 kept:Finset K
 full:kept=kR7 N C i Γ cut
 pick:Ideal R→Dual.Family
 z:Ideal R→ℚ
 nUT:nUx Interval.nUR (hFt N C i kept cut) (h4y N C i (14875/1000) kept cut pick)
 agI:∀P∈hFt N C i kept cut,
  (h4y N C i (14875/1000) kept cut pick P).g≠0 →
   Weak.boa hEZ Interval.nUR.g P
 m0p:aAy.dPx L i (hFt N C i kept cut) (h4y N C i (14875/1000) kept cut pick) z
 nVj:∀P∈hFt N C i kept cut,z P≤2*(h4y N C i (14875/1000) kept cut pick P).H
 classified:∀P∈hFt N C i kept cut,aAy.igA (aAy.gaj i)
  (h4y N C i (14875/1000) kept cut pick P) (z P)
theorem nUG.report{tab:aeP (value 11168834)}
  (r:nUG N C tab i Γ cut)(sel:Assignment N C (nUZ j) g w₀ Γ cut)
  (s:idp N G C (14875/1000) tab 5201012 (bp0::kRQ) i j)
  (hs:(nU6 11168834 14875 i j).safe (nU7 i))
  (u:baE.gip.Agreement g w₀ Γ h)(hh:nku h)(hu:h≤1336)(hn:264940000000000000=Γ.card):
  Nonempty (nUI N C tab i Γ cut):=by
 have ht:median<value i.stop:=lt_of_eq_of_lt
  (show median=mid by norm_num[median,mid,value,rat]) hs.2.2.1
 have keep:=sel.keep ht
 have sub:=r.full.subset
 have q:Regular N C i j g w₀ Γ r.kept cut:=
  ⟨sel,ht,sub.trans keep.sub,fun z hz=>keep.ok z (sub hz)⟩
 have inv:=q.nU0 u hn hh (d:=76142) (.inl ⟨by omega,rfl⟩) Interval.nU3
  (by norm_num[Interval.nU3])
  (by norm_num[baE.gip.nVi,Dual.V,Interval.nU3,f8Q.scale])
  (14875/1000) r.pick
 have reg:=q.register (14875/1000) r.pick s.hFQ.gap
 have sg:hEZ.hHW Interval.nUR.g (hFt N C i r.kept cut) id
   (fun P=>(h4y N C i (14875/1000) r.kept cut r.pick P).g):=by
  apply Weak.nVc (ax:=hGo)
   (by norm_num[Interval.nUR,Interval.nU3,h4z]) rfl
   (by norm_num[Interval.nUR,Interval.nU3,Dual.V])
  intro P hp hw
  have hn:P≠ ⊥ := by
   intro he
   apply hw
   rw[Dual.Entry.g,(reg.idle P hp he).1]
   rfl
  refine⟨reg.parent P hp hn,?_,r.agI P hp hw⟩
  unfold Dual.Entry.g at hw ⊢
  split_ifs at hw ⊢
  · exact reg.jet P hp hn
  contradiction
 have src:=reg.sources s.hFy s.hFQ
  (show nUK Interval.nUR _ _ from ⟨inv,r.nUT.base,r.nUT.apx⟩) sg
  (hHf.lens.nVb (by norm_num[Interval.nUR,Interval.nU4]))
 have aKV:=q.nU9 s nU8 hs.2.1 r.pick
 have aDc:nVe (965/1000) N C i Γ cut (∑P∈hFt N C i r.kept cut,
   (h4y N C i (14875/1000) r.kept cut r.pick P).N):=by
  unfold nVe nU1
  rw[r.full] at aKV ⊢
  exact aKV
 obtain⟨m,st⟩:=aAy.nUX i s.hFQ.row
 refine⟨⟨r.kept,sub,r.pick,_,r.z,aDc,reg,src,?_,r.classified⟩⟩
 rw[←(aAy.nUO i s.hFQ.row).nVf]
 exact st.dHd s src reg r.m0p r.nVj
end ahk.Certificate.a9e.Section
end
noncomputable section
namespace baw.avW.Mixed.dQE
open baw.baA ahk ahk.Geo ahk.Geo.ahm.ahl
open ahk.Certificate.a9e ahk.Certificate.a9e.a9c
open ahk.Certificate.a9e.Section
open abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
def nUF:Prop:=
 ∀{g w t h m},baE.gip.Agreement g w t h→264940000000000000=t.card →
  1145≤h→h≤1336→801≤ m→m≤h →
  dQA.nUA g w t h m→ahk.Geo.ahm.dRh.Uniform.dQA.nUB g w t h m →
  (∀C τ:ℕ,2*h+m≤C→ C≤τ→47226+h≤τ+2*m→ baw.Lift.dQC g w t h τ C) →
  ∀{N:Net Ω (Fin 5)} {tab:aeP (value 11168834)} {i j:Bin},
  idp N (3*h*14875) (3*h*1000) (14875/1000) tab 5201012 (bp0::kRQ) i j →
  (f8Q.nU6 11168834 14875 i j).safe (f8Q.nU7 i) →
  (∀z∈t,N.top (RingHom.ker (MvPolynomial.aeval (R:=Ω) (point g w z)))=0) →
  ∀cut,Assignment N (3*h*1000) (nUZ j) g w t cut→Nonempty (nUG N (3*h*1000) tab i t cut)
theorem j85(alloc:nUF):nUJ:=by
 intro g w t h m u hn hl hu hs hm h5 h6 lift N tab i j s safe akt cut aTj
 obtain⟨r⟩:=alloc u hn hl hu hs hm h5 h6 lift s safe akt cut aTj
 exact r.report aTj s safe u ⟨(show 1097≤1145 by decide).trans hl,by omega⟩ hu hn
end baw.avW.Mixed.dQE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo a9c f8Q
open scoped Classical
variable{N:Net Ω (Fin 5)}{C G M k f e h:ℕ}{L:aeP (value M)}
variable{g:a5j}{w:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{i j:Bin}{A P:Ideal R}{E:ℚ}{D:Certificate.Interval.gio E}
open ahk.Dual
variable{b:f8P}{r:Entry}{v:Family}
open a9c.aAy ahk.Certificate.Interval
variable{c:nUC}
theorem hEG.nU5(h:hEG c.ak5 r)(a:aAy.nUW c.ak5=true)
  (side:val c.ak5.ag9.law.tax.s*r.Q≤r.H){kind:ℕ}
  (hk:kind=1∨kind=2)(h₁:kind=1→ r.N≤val 6000000*r.H)
  (h₂:kind=2→ r.N≤val 3030000*r.J):
  aAy.igA c r 0:=by
 have mem:kind∈kinds:=by rcases hk with rfl|rfl<;>decide
 have hu:kind≤3:=by omega
 obtain⟨s,hs,rfl⟩:=aAy.nUU a mem
 obtain⟨h₀,ht,_,hc⟩:=aAy.nUV a
 refine aAy.nU5 (c:=c) (Q:=fun _=>True) hs hu h.pay ⟨?_,?_,?_,?_,?_,?_⟩
 · exact⟨Nat.zero_le _,le_rfl,(congrArg Dual.val h₀).le.trans h.start,
    h.stop.trans (val_le.mpr ht),trivial,fun l=>by omega,fun l=>by omega⟩
 · intro i hi;omega
 · intro t _ ht;omega
 · intro t _ ht;omega
 · exact fun _ u=>⟨h.count,h.af6,u.after,h.pay,side,h.degree,h.height,h.other,h.abu⟩
 intro t v y hw _
 simp only[gaQ,if_pos hu]
 refine⟨h.plain.local (w:=c.ak5.ag9.aEe t) hc h.count h.aDc hw.before (fun _=>val_zero.le),
  ?_,fun hj=>gbu h.other (h₂ hj),?_⟩
 · intro hj
   exact gbu h.height ((h₁ hj).trans
    (mul_le_mul_of_nonneg_right (val_le.mpr (le_max_left ..)) h.height))
 intro hx hy;omega
def nUD(P:Ideal R)(r:Entry)(z:ℚ):=
 z≠0→ P≠ ⊥ ∧ z=r.G∧hEZ.h4A nU2 P∧nU2.f*z≤r.N ∧
  Weak.nUM hEZ nU2 P
structure nUL(c:nUC) (P:Ideal R) (r:Entry) (z:ℚ):Prop where
 grade:nUy nUR P r
 site:r.g≠0→ Weak.boa hEZ nUR.g P
 extra:nUD P r z
 bounded:z≤2*r.H
 gb4:aAy.igA c r z
def nUz(c:nUC)(P:Ideal R)(r:Entry):=
 ∃(v:Family) (z:ℚ),(P= ⊥ → v= .base)∧nUL c P (hEJ r v) z
theorem hEG.nUS(h:hEG c.ak5 r)(a:aAy.nUW c.ak5=true)
  (side:r.t<val c.stop→val c.core.ag9.law.tax.s*r.Q≤r.H)
  (handle:hEH c.ak5 r→nUz c P r):nUz c P r:=by
 let b:=c.ak5
 have base (hk:aAy.igA c (hEJ r .base) 0):nUz c P r:=by
  refine⟨.base,0,fun _=>rfl,?_,fun h=>(h rfl).elim,?_,?_,hk⟩
  · simp[nUy,hEJ,Entry.g,Entry.h,Family.gcl,Family.gcm]
  · exact fun h₀=>(h₀ rfl).elim
  exact mul_nonneg (by norm_num) h.height
 have free (hh:val b.free.q*r.N≤r.Q):nUz c P r:=by
  have hv:r.N≤Dual.val (265*Dual.unit):=by rw[gcq];norm_num;exact h.af6
  have hz:val 0*r.N=0:=by simp
  have hh':val 0*r.N≤val 0:=hz.le.trans val_zero.ge
  have ok:b.free.Covers (hEJ r .base):=
   ⟨h.count,h.stop,hh,hz.le,hz.le,hz.le.trans h.height,hz.le.trans h.other,
    val_zero.le,val_zero.le,hv,hh',hh'⟩
  apply base
  left
  exact hHS (ok.gx6 h.pay) (by simp[value,rat]) (by simp[value,rat])
 rcases le_or_gt (val b.free.q*r.N) r.Q with cost|cost
 · exact free cost
 rcases h.stop.eq_or_lt with he|he
 · let z:Span:=⟨b.stop,b.stop,0,0,0,0,0,0⟩
   obtain⟨_,_,hu,hc⟩:=aAy.nUV a
   have hv:=h.plain.local (w:=z) (q:=0) hc h.count h.aDc he.ge (fun _=>val_zero.le)
   rw[show z.r=b.stop-215000 from if_neg (not_le.mpr hu)] at hv
   refine free ?_
   simp only[f8P.free]
   exact hv
 have hm (v:Family):hEG c.ak5 (hEJ r v):=
  ⟨h.start,h.stop,h.count,h.af6,h.aDc,h.pay,h.degree,h.height,h.other,h.low,h.abu,h.plain⟩
 rcases le_or_gt r.N (val 6000000*r.H) with hf|hf
 · exact base ((hm .base).nU5 (c:=c) a (side he) (kind:=1) (.inl rfl)
    (fun _=>hf) (by intro;omega))
 rcases le_or_gt r.N (val 3030000*r.J) with hb|hb
 · exact base ((hm .base).nU5 (c:=c) a (side he) (kind:=2) (.inr rfl)
    (by intro;omega) (fun _=>hb))
 exact handle ⟨cost,he,hf,hb⟩
end ahk.Certificate.a9e.Section
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo baw.nUE
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable{N:Net Ω (Fin 5)}{G C M d b₁:ℕ}{E z b t:ℚ}{rows:aeP (value M)}
variable{g:a5j}{w₀:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}{P:Ideal R}
variable{r:I→K}{B₁ V₁:Polynomial K}{a:ℕ}{F:R}
local notation "unitC" => baw.avW.factor
local notation "whole" => AlgHom.id Ω R
variable{τ:ℚ}{z₀:K}{J:Ideal R}
open f8Q a9c
variable{i j:Bin}{h e f k:ℕ}{L:aeP (value M)}
open ahk.Certificate.Interval ahk.Dual
theorem nUN{ayn:Finset (Ideal R)}{active:Ideal R→Bool}{row:Ideal R→Entry}
  {weights:Ideal R→ℚ}{tab:aeP (value 11168834)}
  (s:idp N G C (14875/1000) tab 5201012 (bp0::kRQ) i j)
  (reg:Register N C (14875/1000) i ayn active row)
  (inv:Lens.ido nU3 ayn id (fun P=>(row P).N))
  (ok:∀P∈ayn,nUD P (row P) (weights P)):
  aAy.dPx tab i ayn row weights:=by
 have ss:=s.hFy
 have thin:=Lens.nUY
 have hy:hEZ.coeff*3≤nU2.Y:=by norm_num[hEZ,nU2]
 have hc:hEZ.Compatible nU2 (14875/1000):=by
  constructor<;>norm_num[hEZ,nU2,h4z,Dual.V]
 have hz:Lens.ido nU2 ayn id (fun P=>(row P).N):=inv
 have free:hEZ.hHW nU2 ayn id weights:=by
  apply Weak.nVd (ax:=active)
   (by norm_num[nU2,h4z]) rfl (by norm_num[nU2,Dual.V])
  intro P hp hw
  obtain⟨hn,he,_,_,site⟩:=ok P hp hw
  exact⟨reg.parent P hp hn,he.trans (reg.jet P hp hn),site⟩
 apply ss.nVh s.hFQ.lower (F:=nU2)
 apply hEZ.nVg (M:=id) (ax:=active) thin hy ss.weights ss.scale hc ss.inside _ _ _ _ _ hz
  free
 · intro P hp
   by_cases hw:weights P=0
   · exact hw.ge
   obtain⟨hn,he,_⟩:=ok P hp hw
   rw[he,reg.jet P hp hn]
   exact hEZ.nn ss.scale.aaS (reg.parent P hp hn)
 · intro P hp
   exact(Dual.gcn _).trans (reg.time P hp)
 · intro P hp
   by_cases hw:weights P=0
   · rw[hw,mul_zero]
     exact reg.afs P hp
   exact(ok P hp hw).2.2.2.1
 · exact fun _ _ _ _ _ _ h=>h
 intro P hp hw
 obtain⟨hn,he,hs,_⟩:=ok P hp hw
 exact⟨reg.parent P hp hn,he.trans (reg.jet P hp hn),hs,(reg.start P hp hn).1⟩
theorem nUQ{tab:aeP (value 11168834)}
  (sel:Assignment N C (nUZ j) g w₀ Γ cut)
  (s:idp N G C (14875/1000) tab 5201012 (bp0::kRQ) i j)
  (hs:(nU6 11168834 14875 i j).safe (nU7 i))
  (u:baE.gip.Agreement g w₀ Γ h)(hl:1145≤h)(hu:h≤1336)(hn:264940000000000000=Γ.card)
  (handle:∀P∈hFt N C i (kR7 N C i Γ cut) cut,P≠ ⊥ →
   let a:=nVa N C i nUR (kR7 N C i Γ cut) cut P
   hEH (aAy.gaj i).ak5 a→nUz (aAy.gaj i) P a):
  Nonempty (nUG N C tab i Γ cut):=by
 let keepers:=kR7 N C i Γ cut
 let b:=(aAy.gaj i).ak5
 let ayn:=hFt N C i keepers cut
 let r:=nVa N C i nUR keepers cut
 have ht:median<value i.stop:=lt_of_eq_of_lt
  (show median=mid by norm_num[median,mid,value,rat]) hs.2.2.1
 have keep:=sel.keep ht
 have q:Regular N C i j g w₀ Γ keepers cut:=⟨sel,ht,keep.sub,keep.ok⟩
 have pay:=aAy.service (g:=g) (w:=w₀) (t:=Γ) (h:=h) u hl hu s
 have tb:=aAy.nUP i s.hFQ.row
 have pe:=aAy.nUO i s.hFQ.row
 have stop:b.stop=i.stop:=pe.stop
 have dGy (P:Ideal R):∃v z,P∈ayn →
   nUL (aAy.gaj i) P (h4y N C i (14875/1000) keepers cut (fun _=>v) P) z:=by
  by_cases hp:P∈ayn
  · have meas:hEG b (r P):=q.kRi (D:=nUR) s hn stop pe.high hp pay
    have real:(r P).t<val b.stop→ P≠ ⊥ := by
     intro h he
     change hE5 i N C P<value b.stop at h
     rw[hE5,if_pos he,stop] at h
     exact(lt_irrefl _ h).elim
    have side:val b.ag9.law.tax.s≤hDi.V*(14875/1000):=tb.frame.2.2.1
    obtain⟨v,z,hv,hz⟩:=meas.nUS (c:=aAy.gaj i) (P:=P) tb.ok
     (fun h=>q.control (D:=nUR) s hp (real h) side)
     (fun o=>handle P hp (real o.2.1) o)
    refine⟨v,z,fun _=> ?_⟩
    have eq:h4y N C i (14875/1000) keepers cut (fun _=>v) P =
      hEJ (r P) v:=by
     by_cases he:P= ⊥
     · simp[hEJ,r,nVa,h4y,he,hv he]
     simp only[hEJ,r,nVa,h4y,ite_eq_right he]
    rw[eq]
    exact hz
  exact⟨.base,0,fun h=>(hp h).elim⟩
 choose pick weights spec using dGy
 have got (P) (hp:P∈ayn):nUL (aAy.gaj i) P
   (h4y N C i (14875/1000) keepers cut pick P) (weights P):=spec P hp
 have reg:=q.register (14875/1000) pick s.hFQ.gap
 have inv:=q.nU0 u hn ⟨(show 1097≤1145 by decide).trans hl,by omega⟩ (d:=76142) (.inl ⟨by omega,rfl⟩) nU3
  (by norm_num[nU3])
  (by norm_num[baE.gip.nVi,Dual.V,nU3,f8Q.scale])
  (14875/1000) pick
 exact⟨⟨keepers,rfl,pick,weights,⟨fun P hp=>(got P hp).grade.1,fun P hp=>(got P hp).grade.2⟩,
  fun P hp=>(got P hp).site,
  nUN s reg inv (fun P hp=>(got P hp).extra),
  fun P hp=>(got P hp).bounded,fun P hp=>(got P hp).gb4⟩⟩
end ahk.Certificate.a9e.Section
end
noncomputable section
namespace baw.avW.Mixed.dQE
open baw.baA ahk ahk.Geo ahk.Geo.ahm.ahl
open ahk.Certificate.a9e ahk.Certificate.a9e.a9c
open ahk.Certificate.a9e.Section
open abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
def nUH:Prop:=
 ∀{g w t h m},baE.gip.Agreement g w t h→264940000000000000=t.card →
  1145≤h→h≤1336→801≤ m→m≤h →
  dQA.nUA g w t h m→ahk.Geo.ahm.dRh.Uniform.dQA.nUB g w t h m →
  (∀C τ:ℕ,2*h+m≤C→ C≤τ→47226+h≤τ+2*m→ baw.Lift.dQC g w t h τ C) →
  ∀{N:Net Ω (Fin 5)} {tab:aeP (value 11168834)} {i j:Bin},
  idp N (3*h*14875) (3*h*1000) (14875/1000) tab 5201012 (bp0::kRQ) i j →
  (f8Q.nU6 11168834 14875 i j).safe (f8Q.nU7 i) →
  (∀z∈t,N.top (RingHom.ker (MvPolynomial.aeval (R:=Ω) (point g w z)))=0) →
  ∀cut,Assignment N (3*h*1000) (nUZ j) g w t cut→ ∀P∈hFt N (3*h*1000) i (kR7 N (3*h*1000) i t cut) cut,P≠ ⊥ →
   let a:=nVa N (3*h*1000) i ahk.Certificate.Interval.nUR (kR7 N (3*h*1000) i t cut) cut P
   hEH (aAy.gaj i).ak5 a→nUz (aAy.gaj i) P a
theorem j84(f:nUH):nUF:=by
 intro g w t h m u hn hl hu hs hm h5 h6 lift N tab i j s safe akt cut aTj
 exact nUQ aTj s safe u (by omega) hu hn (f u hn hl hu hs hm h5 h6 lift s safe akt cut aTj)
end baw.avW.Mixed.dQE
end
end
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE.gip
open MvPolynomial (degreeOf)
open scoped Classical
variable{N:Net Ω (Fin 5)}{C h:ℕ}{g:a5j}{w:K}
variable{Γ Δ:Finset K}{cut:K→Ideal R}{i j:Bin}{F:R}{Q:aeH}
private theorem igG(hy:Q.Y=hXd)(hg:Q.aaK≤1039/1000)
  (h₂:degreeOf 2 F≠0)(hs:hHf.lens.h4x F/Q.Y<Q.aaK):
  wt (fsQ slots) F≤1∧wt (fsP slots) F=2∧wt (fsT slots 1) F≤1:=by
 have h:=(div_lt_iff₀ Q.degree).mp (hs.trans_le hg)
 rw[hy] at h
 change 3/4*intrinsic F +
  (wt (fsT slots 1) F:ℚ)*88024/(4*((276799:ℕ)+1:ℚ))<1039/1000*hXd at h
 norm_num[hXd] at h
 have ht:=(mul_le_mul_of_nonneg_left
  (show(1:ℚ)≤degreeOf 2 F by exact_mod_cast Nat.pos_of_ne_zero h₂)
  (show(0:ℚ)≤h4z by norm_num[h4z])).trans (h4s F)
 unfold h4z at ht
 have hb:(0:ℚ)≤wt (fsT slots 1) F:=Nat.cast_nonneg _
 have hx:=Lens.h4t h₂ (show intrinsic F<109/100*h4z by
  unfold h4z
  linarith only[hb,h])
 refine⟨hx,le_antisymm ?_ ?_, ?_⟩
 · apply Finset.sup_le
   intro d hd
   have hu:=(Finset.le_sup (f:=fsQ slots) hd).trans hx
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
   refine le_trans ?_ (Finset.le_sup (f:=fsP slots) hd)
   change 2≤d 1+2*d 2
   omega
 · by_contra! hc
   have hf:(2:ℚ)≤wt (fsT slots 1) F:=by exact_mod_cast Nat.succ_le_of_lt hc
   linarith only[ht,hf,h]
private theorem igH(p:Agreement g w Γ h)(hu:h≤1336)
  (hm:¬ Fixed F)(hf:baF F)
  (hx:wt (fsQ slots) F≤1)(hy:wt (fsP slots) F=2)
  (hb:wt (fsT slots 1) F≤1)(hsub:Δ⊆Γ)
  (hz:∀z∈Δ,MvPolynomial.aeval (point g w z) F=0):
  Δ.card≤1002000000000000:=by
 obtain⟨r,U,V,F₀,a,hc,hw,hd⟩:=p
 have ha:=((ba9 slots).mp hf).2.2 0
 change wt (fsT slots 0) F≤3611999 at ha
 have he:0<wt (fsT slots 0) F+2130706433*wt (fsT slots 1) F:=by
  rw[fy9,fy9]
  change 0<degreeOf 3 F+2130706433*degreeOf 4 F
  unfold ahk.Geo.Fixed at hm
  omega
 have hg:∀z∈Δ,(g z).natDegree≤132407:=by
  intro z h
  have:=hc.degree z (hsub h)
  omega
 have hs:=ahk.Geo.fsR Δ r g w F (wt (fsT slots 0) F)
  (wt (fsT slots 1) F) le_rfl le_rfl (by omega) he hx hy hz
  (hc.inj.mono (show(Δ:Set K)⊆Γ from fun _ h=>hsub h))
  hg (fun z h=>by have:=hw z (hsub h);omega)
 omega
/-- Sponsors sharing a linear equation are charged once for the union of their labels. -/
theorem Regular.igF(q:Regular N C i j g w Γ Δ cut)
  (p:Agreement g w Γ h)(hu:h≤1336)
  (hy:Q.Y=hXd)(hg:Q.aaK≤1039/1000)
  (he:14≤Q.E)(hv:Q.V=Dual.V)
  (E:ℚ)(pick:Ideal R→Dual.Family)(weights:Ideal R→ℚ)
  (U:Finset (Ideal R))(hU:U⊆hFt N C i Δ cut)
  (cost:∀P∈U,303/10000*weights P≤(h4y N C i E Δ cut pick P).N):
  ∀F:R,Prime F→ ¬Fixed F→ baF F→degreeOf 2 F≠0 →
   Q.Y≤hHf.lens.h4x F →
   hHf.lens.h4x F/Q.Y<Q.aaK →
   hHf.lens.h4x F/Q.Y<hHf.lens.ahw Q →
   ∀I⊆U,(∀P∈I,F∈id P∧weights P≠0) →
   (∑P∈I,weights P)≤2*Q.E*Q.V*Q.Y^2:=by
 intro F _ hm hf h₂ _ hq _ I hI hi
 obtain⟨hx,ho,ht⟩:=igG hy hg h₂ hq
 let map₀:=aSG N C i cut
 let B:=I.biUnion (fiber Δ map₀)
 have hb:B⊆Γ:=by
  intro x hx
  obtain⟨_,_,he⟩:=mem_biUnion.mp hx
  exact q.sub (hGb.mp he).1
 have hz:∀x∈B,MvPolynomial.aeval (point g w x) F=0:=by
  intro x hx
  obtain⟨P,hP,he⟩:=mem_biUnion.mp hx
  exact q.hGZ (P:=P) x he F (hi P hP).1
 have hsize:=igH p hu hm hf hx ho ht hb hz
 have size:(∑P∈I,(h4y N C i E Δ cut pick P).N)≤(B.card:ℚ)/f8Q.scale:=by
  unfold B map₀
  rw[card_biUnion (h4p _ _ _),Nat.cast_sum,Finset.sum_div]
  exact sum_le_sum fun _ _=>hGY _ _
 have lower:(303/10000:ℚ)*(∑P∈I,weights P)≤(B.card:ℚ)/f8Q.scale:=by
  rw[Finset.mul_sum]
  exact le_trans (sum_le_sum fun P hp=>cost P (hI hp)) size
 have upper:(B.card:ℚ)≤1002000000000000:=by exact_mod_cast hsize
 rw[hv,hy]
 unfold Dual.V hXd
 unfold f8Q.scale at lower
 linarith only[he,lower,upper]
end ahk.Certificate.a9e.Section
end
noncomputable section
namespace ahk.Geo
open baw baw.baA abk.Geometry
open MvPolynomial (degreeOf)
open scoped Classical
variable{P:Ideal R}{F:R}{d:ℕ}
/-- The admissible plane widths leave a gap above the full threshold. -/
theorem baC.igC(q:baC P F d)(ha:h4z≤ intrinsic F):
  (1039:ℚ)/1000*h4z≤ intrinsic F:=by
 rw[q.hXe,h4z,Dual.V] at ha ⊢
 have hx:(bbi F:ℚ)≤bbh F:=by exact_mod_cast q.xy
 by_cases hy:2≤bbi F
 · have hu:(2:ℚ)≤bbi F:=by exact_mod_cast hy
   linarith only[hu,hx]
 rcases (show bbi F=0∨bbi F=1 by omega) with he | he
 · rw[he,Nat.cast_zero] at ha ⊢
   by_cases hn:bbh F≤10
   · have hv:(bbh F:ℚ)≤10:=by exact_mod_cast hn
     linarith only[ha,hv]
   have hv:(11:ℚ)≤bbh F:=by exact_mod_cast (show 11≤bbh F by omega)
   linarith only[hv]
 rw[he,Nat.cast_one] at ha ⊢
 by_cases hn:bbh F≤5
 · have hv:(bbh F:ℚ)≤5:=by exact_mod_cast hn
   linarith only[ha,hv]
 have hv:(6:ℚ)≤bbh F:=by exact_mod_cast (show 6≤bbh F by omega)
 linarith only[hv]
theorem igB(h:igA .full P)(hf:F≠0)
  (hmem:F∈P)(h₂:degreeOf 2 F=0):
  (1039:ℚ)/1000*hXd≤hHf.lens.h4x F:=by
 rcases h with he|⟨f,d,q,hq⟩
 · contradiction
 have h₀:=q.igC hq
 have hl:=h₀.trans (igE ((q.test F h₂).mp hmem) hf)
 have hh:=hHf.lens.rel F
 change 3/4*intrinsic F≤_ at hh
 have hc:hXd=3/4*h4z:=by norm_num[hXd,h4z]
 rw[hc]
 linarith only[hl,hh]
end ahk.Geo
end
noncomputable section
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE.gip
open MvPolynomial (degreeOf)
open scoped Classical
variable{N:Net Ω (Fin 5)}{C h:ℕ}{g:a5j}{w:K}
variable{Γ Δ:Finset K}{cut:K→Ideal R}{i j:Bin}{P:Ideal R}{Q:aeH}
theorem Regular.igD(q:Regular N C i j g w Γ Δ cut)
  (p:Agreement g w Γ h)(hu:h≤1336)
  (hy:Q.Y=hXd)(hg:Q.aaK≤1039/1000)
  (he:14≤Q.E)(hv:Q.V=Dual.V)
  (E:ℚ)(pick:Ideal R→Dual.Family)(weights:Ideal R→ℚ)
  (hp:P∈hFt N C i Δ cut)
  (cost:303/10000*weights P≤(h4y N C i E Δ cut pick P).N)
  (cls:ahk.Geo.igA .full P):
  hHf.lens.hHW Q {P} id weights:=by
 intro F prime hm hb hlo hq hc I hI hi
 by_cases h₂:degreeOf 2 F=0
 · rcases I.eq_empty_or_nonempty with h | ⟨A,ha⟩
   · rw[h,sum_empty]
     have h₁:=zero_lt_one.trans Q.agl
     have h₂:=Q.volume
     positivity
   have ha':A=P:=mem_singleton.mp (hI ha)
   subst A
   have lower:=igB cls prime.ne_zero (hi P ha).1 h₂
   exact(((div_lt_iff₀ Q.degree).mp (hq.trans_le hg)).not_ge (by rw[hy];exact lower)).elim
 exact q.igF p hu hy hg he hv E pick weights {P}
  (singleton_subset_iff.mpr hp) (by intro P' hp';rw[Finset.mem_singleton] at hp';subst P';exact cost)
  F prime hm hb h₂ hlo hq hc I hI hi
end ahk.Certificate.a9e.Section
end
end
section
section
section
section
noncomputable section
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo baw.nUE
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable{N:Net Ω (Fin 5)}{G C M d b₁:ℕ}{E z b t:ℚ}{rows:aeP (value M)}
variable{g:a5j}{w₀:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}{P:Ideal R}
variable{r:I→K}{B₁ V₁:Polynomial K}{a:ℕ}{F:R}
local notation "unitC" => baw.avW.factor
local notation "whole" => AlgHom.id Ω R
variable{τ:ℚ}{z₀:K}{J:Ideal R}
open f8Q a9c
variable{i j:Bin}{h e f k:ℕ}{L:aeP (value M)}
open ahk.Certificate.Interval ahk.Dual gin
variable{R₀:Entry}{v:Family}{c:aAy.nUC}
theorem oAR:oAk nUR:=⟨rfl,rfl⟩
theorem oAQ{m:aAy.bpA}{p:a9c.avX}
  (ok:aAy.d06 m i p)(hi:i.check=true):
  idq 11168834 i p nUR oAS m.gxn:=by
 have hz:oAy.Valid (oAu oAS.h) 100000000
   (idy.lens.ahw (oAu oAS.h)):=by
  have eq:oAu oAS.h= oAF:=rfl
  rw[eq]
  have hc:idy.lens.ahw oAF=109/100:=by
   norm_num[Lens.ahw,Projection.lens,h4z,oAF]
  rw[hc]
  exact oAI
 refine⟨rfl,rfl,rfl,rfl,rfl,rfl,
  nfv.oAo (mode:=3) (d:=2) hi rfl aOL.bpD.cubic oAS.gv ok.avN,
  nfv.oAo (mode:=5) (d:=3) hi rfl aOL.bpD.quartic oAS.hv ok.high,
  nfv.oAo (mode:=5) (d:=3) hi rfl aOL.bpD.quartic hz ok.reverse,
  nfv.oAo (mode:=3) (d:=2) hi rfl aOL.bpD.cubic nUR.gv ok.base,
  nfv.oAo (mode:=5) (d:=3) hi rfl aOL.bpD.quartic nUR.hv ok.front,?_⟩
 intro tab ayn w t hx source n hn
 exact ok.boundary hx source (Bool.and_eq_true_iff.mp (ahk.Certificate.hJ9.mp ok.fyq n (Nat.lt_succ_of_le hn))).1
theorem oAn(hv:m8z v P)(o:hEH c.ak5 R₀)
  (h:hEG c.ak5 R₀):nUy nUR P (hEJ R₀ v):=by
 have hf:=o.2.2.1
 norm_num[Dual.val,Dual.unit,rat] at hf
 obtain⟨hg,hh⟩:=hv.mWy oAR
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
theorem oAA(hv:m8z v P)(h:v.gcl=true):
  hEZ.h4A nU2 P∧Weak.nUM hEZ nU2 P:=by
 obtain⟨F,d,p,y⟩:=(hv.mWy oAR).1 h
 exact⟨⟨F,d,p,le_trans (show nU2.Y≤nUR.g.Y by norm_num[nU2,nUR,nU3]) y⟩,
  Weak.nUM.oAH ⟨F,d,p,le_trans (show nU2.aaK*nU2.Y≤nUR.g.Y by
   norm_num[nU2,nUR,nU3]) y⟩⟩
theorem oAv(hv:m8z v P)
  (hg:v= .weak→ Weak.boa hEZ nUR.g P)
  (hr:(hEJ R₀ v).g≠0):Weak.boa hEZ nUR.g P:=by
 have h:v.gcl=true:=by
  by_contra hn
  exact hr (by simp[hEJ,Entry.g,hn])
 cases v with
 | full=>
  change ahk.Geo.igA .full P at hv
  rcases hv with h|⟨F,d,p,hy⟩
  · contradiction
  exact Weak.boa.oAH ⟨F,d,p,le_trans (show nUR.g.aaK*nUR.g.Y≤h4z by
   norm_num[nUR,nU3,h4z]) hy⟩
 | weak=>exact hg rfl
 | _=>contradiction
theorem oAw(hp:P≠ ⊥)(o:hEH c.ak5 R₀)
  (h:hEG c.ak5 R₀)(ha:nUy nUR P (hEJ R₀ v))
  (hg:(hEJ R₀ v).g≠0→ Weak.boa hEZ nUR.g P){z:ℚ}
  (values:z≠0→z=R₀.G∧hEZ.h4A nU2 P∧Weak.nUM hEZ nU2 P)
  (u:aAy.igA c (hEJ R₀ v) z):nUz c P R₀:=by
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
theorem n8S(hp:P≠ ⊥)(o:hEH c.ak5 R₀)
  (h:hEG c.ak5 R₀)(hv:m8z v P)
  (hg:v= .weak→ Weak.boa hEZ nUR.g P){z:ℚ}
  (values:z≠0→z=R₀.G∧hEZ.h4A nU2 P∧Weak.nUM hEZ nU2 P)
  (u:aAy.igA c (hEJ R₀ v) z):nUz c P R₀:=
 oAw hp o h (oAn hv o h) (oAv hv hg) values u
def oAJ(c:aAy.nUC):f8P:=
 {c.ak5 with ag9:={c.core.ag9 with dQN:=fun x=>{c.core.ag9.dQN x with fee:=0}}}
theorem oAG(hp:P≠ ⊥)(o:hEH c.ak5 R₀)
  (h:hEG c.ak5 R₀)(hv:m8z v P)(ok:aAy.nUW c.ak5=true)
  (obs:f8O c.ak5 (hEJ R₀ v))
  (it:cfp (oAJ c) (hEJ R₀ v)):
  nUz c P R₀:=by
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
  exact n8S hp o h hv (fun he=>(hn he).elim) (fun h=>(h rfl).elim) (aAy.small obs ok hs)
 | @curve k hk=>
  have gb4:=aAy.gbX obs ok hk
  by_cases he:k=10
  · subst k
    have hv':v= .weak:=hk.kind.trans (show face 10= .weak from rfl)
    subst v
    have hg:nUy nUR P (hEJ R₀ .front):=by
     exact⟨fun h=>(h rfl).elim,(oAn hv o h).2⟩
    change aAy.igA c (hEJ R₀ .front) R₀.G at gb4
    exact oAw hp o h hg (fun h=>(h rfl).elim)
     (fun _=>⟨rfl,oAA hv rfl⟩) gb4
  rw[aAy.nVB.other he] at gb4
  have hn:v≠ .weak:=by
   have hk':v=face k:=hk.kind
   rw[hk']
   simp[face,he]
   split_ifs<;>simp
  apply n8S hp o h hv (fun h=>(hn h).elim) _ gb4
  intro hz
  split at hz
  · next hu=>
     rw[if_pos hu]
     refine⟨rfl,oAA hv ?_⟩
     change (hEJ R₀ v).family.gcl=true
     rw[hk.kind]
     unfold aAy.nVn at hu
     unfold face
     split_ifs<;>first | rfl | omega
  contradiction
 | axis hk hu path charge=>
   have hn:R₀.N≤Dual.val 0:=charge.limit
   have hp:=(mul_nonneg (Dual.gcn _) h.height).trans_lt o.2.2.1
   exact(hp.not_ge (hn.trans val_zero.le)).elim
end ahk.Certificate.a9e.Section
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo baw.nUE
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable{N:Net Ω (Fin 5)}{G C M d b₁:ℕ}{E z b t:ℚ}{rows:aeP (value M)}
variable{g:a5j}{w₀:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}{P:Ideal R}
variable{r:I→K}{B₁ V₁:Polynomial K}{a:ℕ}{F:R}
local notation "unitC" => baw.avW.factor
local notation "whole" => AlgHom.id Ω R
variable{τ:ℚ}{z₀:K}{J:Ideal R}
open f8Q a9c
variable{i j:Bin}{h e f k:ℕ}{L:aeP (value M)}
open ahk.Certificate.Interval ahk.Dual
open gin
theorem n9S{c:aAy.nUC}{v:Family}{u:Entry}
  (meas:hEG c.ak5 u)(side:val c.core.ag9.law.tax.s*u.Q≤u.H)
  (bio:n8q c.ak5 P u)(hv:n8v v P):
  f8O c.ak5 (hEJ u v):=
 ⟨meas.start,meas.stop,meas.count,meas.af6,meas.aDc,meas.pay,side,meas.degree,
  meas.height,meas.other,meas.low,meas.abu,meas.plain,bio v hv.1 hv.2⟩
theorem oAK{tab:aeP (value 11168834)}
  (s:idp N G C (14875/1000) tab 5201012 (bp0::kRQ) i j)
  (q:Regular N C i j g w₀ Γ Δ cut)(u:baE.gip.Agreement g w₀ Γ h)
  (hl:1145≤h)(hu:h≤1336)(hn:264940000000000000=Γ.card)
  (hp:P∈hFt N C i Δ cut)(hne:P≠ ⊥)(axis:hGo P=false)
  (o:hEH (aAy.gaj i).ak5 (nVa N C i nUR Δ cut P))
  (meas:hEG (aAy.gaj i).ak5 (nVa N C i nUR Δ cut P))
  (akE:gin g w₀ Γ (fiber Δ (aSG N C i cut) P) h P (nVa N C i nUR Δ cut P))
  (bio:n8q (aAy.gaj i).ak5 P (nVa N C i nUR Δ cut P)):
  nUz (aAy.gaj i) P (nVa N C i nUR Δ cut P):=by
 let ak5:=oAJ (aAy.gaj i)
 have aFk:=aAy.nUP i s.hFQ.row
 have dSc:=aAy.oaG i s.hFQ.row
 have arY:=aFk.oaM hl hu
 obtain⟨v,hv,hb,cert⟩:=akE.oAL (b:=ak5) axis hn (n9W dSc.2 o bio) dSc.1 arY
 have pay:=aAy.service (g:=g) (w:=w₀) (t:=Γ) (h:=h) u hl hu s
 have aKV:oAm g w₀ Γ N C i j (14875/1000) ak5:=⟨pay.lines,pay.face⟩
 have hi:=(aAy.nUO i s.hFQ.row).high.symm.trans_le aFk.upper
 have it:=q.oAM (p:=ak5) (D:=nUR) (v:=v) s hp hne
  (hEk.frame aFk.frame) arY u hi (by decide) aKV nU8 akE.right cert
 have ctr:=q.control (D:=nUR) s hp hne aFk.frame.2.2.1
 exact oAG hne o meas hv aFk.ok (n9S meas ctr bio ⟨hv,hb⟩) it
end ahk.Certificate.a9e.Section
end
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy
open ahk.Dual
def nUE(i:Bin):Prop:=
 let b:=(gaj i).core.ag9
 (b.row b.n).C≤1200*unit∧(b.row (oAx (gaj i).ak5)).G≤668*unit
private theorem added{i:Bin}{l:List Bin}
  (h:nUE i)(t:∀j∈l,nUE j):∀j∈i::l,nUE j:=by
 intro j hj
 rcases List.mem_cons.mp hj with hj|hj
 · exact hj.symm ▸ h
 exact t j hj
theorem last:∀i∈bp0 :: kRQ,nUE i:=by
 exact
  added (i:=bp0) (by unfold nUE;dsimp only;decide+kernel) <|
  added (i:=bp1) (by unfold nUE;dsimp only;decide+kernel) <|
  added (i:=bp2) (by unfold nUE;dsimp only;decide+kernel) <|
  added (i:=bp3) (by unfold nUE;dsimp only;decide+kernel) <|
  added (i:=bp4) (by unfold nUE;dsimp only;decide+kernel) <|
  added (i:=bp5) (by unfold nUE;dsimp only;decide+kernel) <|
  added (i:=bp6) (by unfold nUE;dsimp only;decide+kernel) <|
  added (i:=bp7) (by unfold nUE;dsimp only;decide+kernel) <|
  added (i:=bp8) (by unfold nUE;dsimp only;decide+kernel) <|
  added (i:=bp9) (by unfold nUE;dsimp only;decide+kernel) <|
  added (i:=bpJ) (by unfold nUE;dsimp only;decide+kernel) <|
  added (i:=bpP) (by unfold nUE;dsimp only;decide+kernel) <|
  added (i:=bpV) (by unfold nUE;dsimp only;decide+kernel) <|
  added (i:=bqb) (by unfold nUE;dsimp only;decide+kernel) <|
  added (i:=bqh) (by unfold nUE;dsimp only;decide+kernel) <|
  added (i:=bqn) (by unfold nUE;dsimp only;decide+kernel) <|
  added (i:=bqt) (by unfold nUE;dsimp only;decide+kernel) <|
  added (i:=bqz) (by unfold nUE;dsimp only;decide+kernel) <|
  added (i:=bqF) (by unfold nUE;dsimp only;decide+kernel) <|
  added (i:=bqL) (by unfold nUE;dsimp only;decide+kernel) <|
  added (i:=bqW) (by unfold nUE;dsimp only;decide+kernel) <|
  added (i:=bq2) (by unfold nUE;dsimp only;decide+kernel) <|
  added (i:=bq8) (by unfold nUE;dsimp only;decide+kernel) <|
  added (i:=bxz) (by unfold nUE;dsimp only;decide+kernel) <|
  added (i:=brf) (by unfold nUE;dsimp only;decide+kernel) <|
  added (i:=brl) (by unfold nUE;dsimp only;decide+kernel) <|
  added (i:=brr) (by unfold nUE;dsimp only;decide+kernel) <|
  added (i:=brx) (by unfold nUE;dsimp only;decide+kernel) <|
  added (i:=brD) (by unfold nUE;dsimp only;decide+kernel) <|
  added (i:=brJ) (by unfold nUE;dsimp only;decide+kernel) <|
  added (i:=brV) (by unfold nUE;dsimp only;decide+kernel) <|
  added (i:=br2) (by unfold nUE;dsimp only;decide+kernel) <|
  added (i:=br9) (by unfold nUE;dsimp only;decide+kernel) <|
  added (i:=bsf) (by unfold nUE;dsimp only;decide+kernel) <|
  added (i:=bsq) (by unfold nUE;dsimp only;decide+kernel) <|
  added (i:=bsE) (by unfold nUE;dsimp only;decide+kernel) <|
  added (i:=bsL) (by unfold nUE;dsimp only;decide+kernel) <|
  added (i:=bsW) (by unfold nUE;dsimp only;decide+kernel) <|
  added (i:=bs7) (by unfold nUE;dsimp only;decide+kernel) <|
  added (i:=btj) (by unfold nUE;dsimp only;decide+kernel) <|
  fun _ h=>by simp at h
end ahk.Certificate.a9e.a9c.aAy
namespace baw.avW.Mixed.dQE
open baw.baA ahk ahk.Geo ahk.Geo.ahm.ahl
open ahk.Certificate.a9e ahk.Certificate.a9e.a9c
open ahk.Certificate.a9e.Section
open abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
open ahk.Certificate.a9e.Section.gin
def n8B:Prop:=
 ∀{g w t h m},baE.gip.Agreement g w t h→264940000000000000=t.card →
  1145≤h→h≤1336→801≤ m→m≤h →
  dQA.nUA g w t h m→ahk.Geo.ahm.dRh.Uniform.dQA.nUB g w t h m →
  (∀C τ:ℕ,2*h+m≤C→ C≤τ→47226+h≤τ+2*m→ baw.Lift.dQC g w t h τ C) →
  ∀{N:Net Ω (Fin 5)} {tab:aeP (value 11168834)} {i j:Bin},
  idp N (3*h*14875) (3*h*1000) (14875/1000) tab 5201012 (bp0::kRQ) i j →
  (f8Q.nU6 11168834 14875 i j).safe (f8Q.nU7 i) →
  (∀z∈t,N.top (RingHom.ker (MvPolynomial.aeval (R:=Ω) (point g w z)))=0) →
  ∀cut,Assignment N (3*h*1000) (nUZ j) g w t cut→ ∀P∈hFt N (3*h*1000) i (kR7 N (3*h*1000) i t cut) cut,P≠ ⊥ →
   let a:=nVa N (3*h*1000) i ahk.Certificate.Interval.nUR (kR7 N (3*h*1000) i t cut) cut P
   hEH (aAy.gaj i).ak5 a→hGo P=true →
   hEG (aAy.gaj i).ak5 a →
   gin g w t (fiber (kR7 N (3*h*1000) i t cut) (aSG N (3*h*1000) i cut) P) h P a →
   n8q (aAy.gaj i).ak5 P a→nUz (aAy.gaj i) P a
open ahk.Certificate.Interval
theorem j81(f:n8B):nUH:=by
 intro g w t h m u hn hl hu hs hm h5 h6 lift N tab i j s safe akt cut aTj P hp hne r o
 let C:=3*h*1000
 let Δ:=kR7 N C i t cut
 let pick:=choose N C i nUR Δ cut
 have ht:median<value i.stop:=lt_of_eq_of_lt
  (show median=f8Q.mid by norm_num[median,f8Q.mid,value,ahk.Certificate.rat]) safe.2.2.1
 have keep:=aTj.keep ht
 have q:Regular N C i j g w t Δ cut:=⟨aTj,ht,keep.sub,keep.ok⟩
 have ready:=aAy.nUO i s.hFQ.row
 have reg:=q.register (14875/1000) pick s.hFQ.gap
 have inv:=q.nU0 u hn ⟨by omega,by omega⟩ (d:=76142) (.inl ⟨by omega,rfl⟩) nU3
  (by norm_num[nU3])
  (by norm_num[baE.gip.nVi,ahk.Dual.V,nU3,f8Q.scale])
  (14875/1000) pick
 have pay:=aAy.service (g:=g) (w:=w) (t:=t) (h:=h) u (by omega) hu s
 have meas:hEG (aAy.gaj i).ak5 r:=q.kRi (D:=nUR) s hn ready.stop ready.high hp pay
 obtain⟨d,ok⟩:=aAy.nUX i s.hFQ.row
 have tc:=oAQ ok s.hFQ.valid
 have coins:=aAy.oAz s.hFy s.hFQ ok.hE4
 have bio:n8q (aAy.gaj i).ak5 P r:=by
  intro v hv hb
  have sH:v= .full→hHf.lens.hHW oAS.h {P} id
    (fun J=>(h4y N C i (14875/1000) Δ cut pick J).H):=by
   intro heq
   have hhigh:=o.2.2.1
   norm_num[Dual.val,Dual.unit,ahk.Certificate.rat] at hhigh
   apply q.igD u (by omega) rfl (by norm_num[oAS,oAE])
    (by norm_num[oAS,oAE]) oAS.hc.volume (14875/1000) pick _ hp
   · change 303/10000*r.H≤r.N
     linarith only[hhigh,meas.height]
   · subst v
     exact hv
  exact reg.tick hp hne s tc coins inv oAR rfl rfl ⟨hv,hb⟩ o meas.low
   (fun _=>hEZ.nVb (by norm_num[oAS,oAD])) sH
   (fun _=> .inr (fun n hn=>of_decide_eq_true
    (Bool.and_eq_true_iff.mp (ahk.Certificate.hJ9.mp ok.fyq n (Nat.lt_succ_of_le hn))).2))
   (fun _=>hHf.lens.nVb (by norm_num[nUR,nU4]))
 have lastCap:r.H≤1460∧r.J≤1460:=by
  have ht':=o.2.1.le.trans (ahk.Dual.val_le.mpr (aAy.oaG i s.hFQ.row).2.1)
  obtain⟨hc,_⟩:=aAy.last i s.hFQ.row
  have v:=bio .base trivial (by simp) _ le_rfl ht'
  have lim:=(ahk.Dual.val_le.mpr hc).trans
   (show ahk.Dual.val (1200*ahk.Dual.unit)≤1460 by
    norm_num[ahk.Dual.val,ahk.Dual.unit,ahk.Certificate.rat])
  exact⟨v.2.2.2.2.2.1.trans lim,v.2.2.2.2.2.2.trans lim⟩
 have akE:=q.oAC s nU8 u ⟨by omega,by omega⟩ (by norm_num) hp hne o lastCap
 cases he:hGo P with
 | false=>exact oAK s q u (by omega) hu hn hp hne he o meas akE bio
 | true=>exact f u hn hl hu hs hm h5 h6 lift s safe akt cut aTj P hp hne o he meas akE bio
end baw.avW.Mixed.dQE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE ahk.Geo.Flow a9c ahk.Dual
open scoped Classical
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}{E:ℚ}
structure n8C(r:Entry) (P:Ideal R) (E:ℚ):Prop where
 par:Parent P true
 size:10751/1000≤E
 degree:r.G=E*a7k P
 front:E*hDJ P=4*hDi.B*(r.H-r.G/2)
 back:E*ggq P=4*hDi.A*(r.J-r.G/2)
 left:r.H≤1200
 right:r.J≤1200
 wide:14875/1000≤E
 full:ahk.Geo.igA .full P→ r.G≤668
 first:ahk.Geo.igA .front P→ r.H≤640
 second:ahk.Geo.igA .back P→ r.J≤640
namespace n8C
variable(a:n8C r P E)
include a
theorem bound(hv:dim (ggH P)=3)(p:baC P F d)(hy:1≤bbi F):
  oAj P F∧bbf F≤11000∧bbg F≤2000∧a7k P≤185:=by
 have ha:=oAB p.pos (p.h5y a.par.prime a.par.size hv)
 have hb:=oAB p.pos (p.aRU a.par.prime a.par.size hv)
 have hi:0≤hDJ P:=by linarith only[hb,Nat.cast_nonneg (α:=ℚ) (bbg F)]
 have hj:0≤ggq P:=by linarith only[ha,Nat.cast_nonneg (α:=ℚ) (bbf F)]
 have hg:=p.one_le a.par.size hy
 have h₀:0≤a7k P:=by linarith only[hg]
 have hd:=a.degree
 have h₁:=a.front
 have h₂:=a.back
 norm_num[hDi.A,hDi.B] at h₁ h₂
 have hl:a7k P≤185∧hDJ P≤1270∧ggq P≤16480:=by
  have he:=a.wide
  have hs:=mul_le_mul_of_nonneg_right he h₀
  have ht:=mul_le_mul_of_nonneg_right he hi
  have hu:=mul_le_mul_of_nonneg_right he hj
  constructor
  · linarith only[ht,h₁,a.left,hd,hs,hi]
  constructor
  · linarith only[ht,h₁,a.left,hd,hs,h₀]
  linarith only[hu,h₂,a.right,hd,hs,h₀]
 have hm:(bbf F:ℚ)≤11000∧(bbf F:ℚ)*a7k P≤11800*93:=by
  by_cases h:500≤bbf F
  · have hx:(bbf F:ℚ)≤11000∧a7k P≤93:=by
     have he:=a.wide
     have hs:=mul_le_mul_of_nonneg_right he h₀
     have hu:=mul_le_mul_of_nonneg_right he hj
     have wt:=p.h5y a.par.prime a.par.size hv
     have pos:(1:ℚ)≤d:=by exact_mod_cast p.pos
     have raw:=le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℚ) (bbf F)) pos
     norm_num[θ] at wt
     constructor<;>linarith only[hu,h₂,a.second (p.back h),hd,hs,hg,hj,wt,raw]
    exact⟨hx.1,(mul_le_mul hx.1 hx.2 h₀ (by norm_num)).trans (by norm_num)⟩
  have hz:(bbf F:ℚ)≤500:=by exact_mod_cast (show bbf F≤500 by omega)
  exact⟨hz.trans (by norm_num),(mul_le_mul hz hl.1 h₀ (by norm_num)).trans (by norm_num)⟩
 refine⟨⟨hg,hl.1.trans (by norm_num),hi,hj,hl.2.1,hl.2.2,hm.1.trans (by norm_num),hm.2,hb⟩,
  by exact_mod_cast hm.1,?_,hl.1⟩
 by_cases h:18≤bbg F
 · have hs:=mul_le_mul_of_nonneg_right a.size h₀
   have ht:=mul_le_mul_of_nonneg_right a.size hi
   have hf:=a.first (p.front hy (.inl ⟨hy.trans p.xy,h⟩))
   have hu:(bbg F:ℚ)≤2000:=by linarith only[hb,hf,h₁,ht,hd,hs,h₀]
   exact_mod_cast hu
 omega
end n8C
end ahk.Certificate.a9e.Section
end
noncomputable section
namespace ahk.Geo
open baw baw.baA abk.Geometry ahk.Height ahk.Dual Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical Pointwise
variable{a b v u k i y n x:ℚ}
structure oAl(v i y:ℚ):Prop where
 one:1≤v
 front:0≤ i
 au4:119/16*v≤y
 agx:i≤17/20*(y-119/16*v)
theorem oAl.low(q:oAl v i y):7≤y:=
 by linarith only[q.one,q.au4]
theorem oAl.prod(q:oAl v i y):v*i≤29/1000*y^2:=by
 have hv:0≤v:=by linarith only[q.one]
 linarith only[mul_le_mul_of_nonneg_left q.agx hv,sq_nonneg (y-119/8*v),sq_nonneg y]
theorem oAO(q:oAl v i y)(hx:y≤x)
  (h:n*aae.scale≤u*v*aae.p*(k*i+b*v)+3500000000000)
  (h₁:u*(k*i+b*v)≤(380+167*v)*i):
  n≤val 157*(x+38)^2*y:=by
 have hv:0≤v:=by linarith only[q.one]
 have hy:0≤y:=by linarith only[q.low]
 have ht:380+167*v≤45/2*(x+38)-470:=by linarith only[q.au4,hx,hv]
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
 norm_num[val,Certificate.rat,unit,aae.p,aae.scale] at h ⊢
 linarith only[h,hp,h₂,h₄,h₅,show(49:ℚ)≤y^2 by nlinarith only[q.low]]
theorem oAl.medium(q:oAl v i y)(hb:b≤183/100*i)
  (h:n*aae.scale≤34*v*aae.p*(2/θ*i+b*v)+3500000000000)(hx:y≤x):
  n≤val 157*(x+38)^2*y:=by
 apply oAO q hx h
 have hv:0≤v:=by linarith only[q.one]
 rw[θ]
 linarith only[q.front,mul_le_mul_of_nonneg_right q.one q.front,mul_le_mul_of_nonneg_right hb hv,mul_nonneg hv q.front]
theorem oAl.aaS(q:oAl v i y)(hb:b≤183/100*i)
  (h:n*aae.scale≤34*v*aae.p*((v+1)/θ*i+b*v)+3500000000000)(hx:y≤x):
  n≤val 157*(x+38)^2*y:=by
 apply oAO q hx h
 have hv:0≤v:=by linarith only[q.one]
 rw[θ]
 linarith only[q.front,mul_le_mul_of_nonneg_right hb hv,mul_nonneg hv q.front]
theorem oAP(hv:1≤v)(ha:v≤87):
  hDc (v/Plane.a θ) (34*v):=by
 rw[show v/Plane.a θ=1/Plane.a θ*v by ring]
 apply oAq hv ha<;>norm_num[Plane.a,θ,a5d,max_def,min_def]
end ahk.Geo
end
noncomputable section
namespace ahk.Certificate.a9e.Section.n8C
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE ahk.Geo.Flow a9c ahk.Dual
open scoped Classical
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}{E:ℚ}
variable{g:a5j}{w:K}{t Γ:Finset K}{h:ℕ}{φ:Phase}
theorem proper(a:n8C r P E)(hv:dim (ggH P)=3)(p:baC P F d)
  (hy:1≤bbi F)(hx:bbi F=1→4≤bbh F)(hn:ggn P F)
  (pk:gc8 g w t h)(tc:gdb φ h)(pr:φ.L≤72936)
  (sub:Γ⊆t)(hon:On g w P Γ)(cnt:r.N*aae.scale≤Γ.card)
  (high:val 6000000*r.H<r.N):
  (r.N≤val 8400*(r.H+35)*r.H) ∨
  ((ahk.Geo.igA .full P∨ahk.Geo.igA .front P) ∧
   ∀x≥r.H,r.N≤val 157*(x+38)^2*r.H):=by
 obtain⟨b,_,_,ht⟩:=a.bound hv p hy
 have hf:=a.front
 norm_num[hDi.B] at hf
 have hg:=a.degree
 have h₀:0≤a7k P:=by linarith only[b.one]
 have h₁:=mul_le_mul_of_nonneg_right a.size h₀
 have h₂:=mul_le_mul_of_nonneg_right a.size b.front
 have hm:10751/2000*a7k P≤r.H:=by linarith only[hf,hg,h₁,h₂,b.front]
 have he:hDJ P≤1171/1000*(r.H-10751/2000*a7k P):=by
  linarith only[hf,hg,h₁,h₂,b.front]
 have room' (h:14875/1000≤E):oAl (a7k P) (hDJ P) r.H:=by
  have hs:=mul_le_mul_of_nonneg_right h h₀
  have hu:=mul_le_mul_of_nonneg_right h b.front
  refine⟨b.one,b.front,?_,?_⟩<;>linarith only[hf,hg,hs,hu,h₀,b.front]
 have rd:=oAt a.par p hy (by by_cases hf:bbi F=1<;>[exact .inr (hx hf);omega])
 by_cases h:2≤bbi F∨6≤bbh F
 · have hc:=p.full (h.imp_right fun u=>Or.inl ⟨hy,u⟩)
   have hv':a7k P≤46:=by
    linarith only[mul_le_mul_of_nonneg_right a.wide h₀,a.full hc,hg]
   have hfc:=p.hJt a.par.size
   have hy':=(Dual.slope.gdq (by exact_mod_cast p.xy)).trans hfc
   have hx':θ*(bbh F:ℚ)≤a7k P+1:=by
    unfold Plane.fee at hfc
    linarith only[hfc,mul_nonneg (sub_nonneg.mpr Dual.slope.lt.le) (Nat.cast_nonneg (α:=ℚ) (bbi F))]
   have hk:(a7k P+1)/θ≤90∨(a7k P+1)/θ≤144∧20≤a7k P∧a7k P≤46:=by
    rw[θ]
    rcases le_total (a7k P) 20 with ht|ht
    · left;linarith
    exact Or.inr ⟨by linarith only[hv'],ht,hv'⟩
   have hs:=cnt.trans (ba5 a.par pk tc pr sub hon p hy hn b rd (oAr b.one (hv'.trans (by norm_num))) hx' (add_le_add hy' le_rfl) hk)
   exact .inr ⟨.inl hc,fun _ h=>(room' a.wide).aaS b.hDW hs h⟩
 have hx':θ*(bbh F:ℚ)≤2:=by
  unfold θ
  linarith only[show(bbh F:ℚ)≤5 by exact_mod_cast (show bbh F≤5 by omega)]
 have hy':(bbi F:ℚ)+1≤2:=by rw[show bbi F=1 by omega];norm_num
 have hk:2/θ≤90:=by norm_num[θ]
 by_cases hb:bbg F≤18
 · exact .inl (oAp b.one hm he (by exact_mod_cast hb)
    (cnt.trans (ba5 a.par pk tc pr sub hon p hy hn b rd (oAs b.one ht) hx' hy' (Or.inl hk))))
 have hc:=p.front hy (.inl ⟨hy.trans p.xy,by omega⟩)
 have hv':a7k P≤87:=by
  have li:(18:ℚ)≤bbg F:=by exact_mod_cast (show 18≤bbg F by omega)
  linarith only[a.first hc,mul_le_mul_of_nonneg_right a.wide h₀,
   mul_le_mul_of_nonneg_right a.wide b.front,hg,hf,b.hDW,li]
 have hs:=cnt.trans (ba5 a.par pk tc pr sub hon p hy hn b rd (oAP b.one hv') hx' hy' (Or.inl hk))
 exact .inr ⟨.inr hc,fun _ h=>(room' a.wide).medium b.hDW hs h⟩
end ahk.Certificate.a9e.Section.n8C
end
noncomputable section
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE ahk.Geo.Flow a9c ahk.Dual ahk.Geo.ahm
open scoped Classical
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}{E:ℚ}{b:f8P}
variable{g:a5j}{w:K}{t Γ:Finset K}{h:ℕ}{H:Raw}
theorem n8C.n9Q(a:n8C r P E)(hv:dim (ggH P)=3)(p:baC P F d):
  n9P E (bbh F) (bbi F)≤r.G ∧
  Port.height E (bbh F) (bbi F) (bbg F) hDi.B≤r.H ∧
  Port.height E (bbh F) (bbi F) (bbf F) hDi.A≤r.J:=by
 have he:0≤E:=by linarith only[a.size]
 have hg:n9P E (bbh F) (bbi F)≤r.G:=
  (mul_le_mul_of_nonneg_left (p.hJt a.par.size) he).trans a.degree.ge
 have h₁:2*Plane.a θ*(bbg F:ℚ)≤hDJ P:=by
  rw[show 2*Plane.a θ=2*θ-θ^2 by unfold Plane.a;ring]
  exact(mul_le_mul_of_nonneg_left
   (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast p.pos:(1:ℚ)≤d))
   (by norm_num[θ])).trans (p.aRU a.par.prime a.par.size hv)
 have h₂:2*Plane.a θ*(bbf F:ℚ)≤ggq P:=by
  rw[show 2*Plane.a θ=2*θ-θ^2 by unfold Plane.a;ring]
  exact(mul_le_mul_of_nonneg_left
   (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast p.pos:(1:ℚ)≤d))
   (by norm_num[θ])).trans (p.h5y a.par.prime a.par.size hv)
 refine⟨hg,?_,?_⟩
 · have hh:=(mul_le_mul_of_nonneg_left h₁ he).trans a.front.le
   norm_num[Port.height,hDi.B] at hh ⊢
   linarith only[hg,hh]
 have hh:=(mul_le_mul_of_nonneg_left h₂ he).trans a.back.le
 norm_num[Port.height,hDi.A] at hh ⊢
 linarith only[hg,hh]
end ahk.Certificate.a9e.Section
end
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Dual
open scoped Classical
variable{M G C f h height:ℕ}{N:Net Ω (Fin 5)}{L:aeP (value M)}
variable{laneNo:ℕ}{i j:Bin}{p:f8P}{base:Scheme}
variable{P:Ideal R}{F:R}{d:ℕ}{E:ℚ}{g:a5j}{w:K}{t:Finset K}
variable{e:Entry}{c:Children N C i j}{a:Bounds}
theorem Batch.oao(u:Batch c g w t E e)(s:idp N G C E L f (bp0::kRQ) i j)
  (frame:hEk.Frame p.ag9.law.phase E)(arY:gdb p.ag9.law.phase h)
  (pk:gc8 g w t h)(ht:i.hi≤8420)(hM:5411000≤M)
  (srv:oAm g w t N C i j E p)
  (hc:hFE.dZu p.ag9.law.tax)(he:0≤e.N)
  (aCG:∀J∈u.nodes,P≤J)(pl:baC P F d)(hy:1≤bbi F)
  (hq:Plane.fee θ (bbh F) (bbi F)/θ+1≤a.tick)
  (hx:val a.z*e.N≤hDi.B*Plane.fee θ (bbh F) (bbi F)):
  p.ag9.law.gaP a e:=by
 apply u.hFH srv he
 intro J hj hd r hr m hm hm' z hz
 have π:=u.oAN s frame arY pk ht hM hj hd hr.1
 have hvalid:=c.valid J (u.some hj)
 rw[hd] at hvalid
 have hp:hEX J:=(hvalid.resolve_left (by simp)).2
 have ga9:=hEk.hFM (p:=p) s c (u.some hj) hd hp ht hM hr.1 (u.time J hj) pk arY frame
  (u.subset J hj) (u.afe J hj)
 have h₀:=π.hHo pl.prime (aCG J hj pl.mem) pl.free hy
 let B:=hF6 J π.size.le (u.fibre J).card
 have hq':=hFE.ag9 (z:=min e.N B.N) h₀ frame ga9 hr (by exact_mod_cast pl.xy)
  (by exact_mod_cast hy) (hF5 (hHn π.prime π.size π.dGM true).le)
  (hHm π.prime π.size π.dGM true) rfl hq (min_le_right _ _) (le_min he B.afs)
  ((mul_le_mul_of_nonneg_left (min_le_left _ _) (gcn a.z)).trans hx) hc hm hm' hz
 unfold hEk.Card.q at hq'
 unfold Children.afs Children.ajE Children.pay
 rw[hd,if_pos rfl,u.time J hj]
 change _≤(e.t-value 215000)*((hFY J+hDi.B*hFx J)/hEk.norm E)
 rw[←mul_div_assoc]
 exact hq'
namespace aAy
private theorem more{i:Bin}{l:List Bin}
  (h:hFE.Pass 0 (gaj i).ak5)(t:∀j∈l,hFE.Pass 0 (gaj j).ak5):
  ∀j∈i::l,hFE.Pass 0 (gaj j).ak5:=by
 intro j hj
 rcases List.mem_cons.mp hj with hj|hj
 · exact hj.symm ▸ h
 exact t j hj
set_option maxHeartbeats 36000000 in
theorem awu:∀i∈bp0 :: kRQ,hFE.Pass 0 (gaj i).ak5:=by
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
  more (i:=bpJ) Kq <|
  more (i:=bpP) Kq <|
  more (i:=bpV) Kq <|
  more (i:=bqb) Kq <|
  more (i:=bqh) Kq <|
  more (i:=bqn) Kq <|
  more (i:=bqt) Kq <|
  more (i:=bqz) Kq <|
  more (i:=bqF) Kq <|
  more (i:=bqL) Kq <|
  more (i:=bqW) Kq <|
  more (i:=bq2) Kq <|
  more (i:=bq8) Kq <|
  more (i:=bxz) Kq <|
  more (i:=brf) Kq <|
  more (i:=brl) Kq <|
  more (i:=brr) Kq <|
  more (i:=brx) Kq <|
  more (i:=brD) Kq <|
  more (i:=brJ) Kq <|
  more (i:=brV) Kq <|
  more (i:=br2) Kq <|
  more (i:=br9) Kq <|
  more (i:=bsf) Kq <|
  more (i:=bsq) Kq <|
  more (i:=bsE) Kq <|
  more (i:=bsL) Kq <|
  more (i:=bsW) Kq <|
  more (i:=bs7) Kq <|
  more (i:=btj) Kq <|
  fun _ h=>by simp at h
end aAy
end ahk.Certificate.a9e.a9c
end
end
end
end
end
section
set_option backward.isDefEq.respectTransparency false
namespace ahk.Certificate.aOL.bpD
open Tangent aeH Finset
abbrev khO:=ℕ→Option hJ4.aai
variable{R P:ℕ→ℕ}
def Card.nfw(c:Card)(O:khO)(m:Env)(M:ℕ)(R P A:ℕ→ℕ):Bool:=
 if c.o≤N then c.cert m M R P A else
 match O (c.o-(N+1)) with
 | none=>false
 | some o=>decide (m.d=2∧M= o.M∧o.group m.s m.δ m.v ∧
   nfB (c.ate false) o.p∧nfB (c.ate true) o.p)
private theorem nfy(r:Bool→Ray)(z:ℕ)(h:z≤(r true).z)
  (a:Ray→ℕ)(c:ℕ)(h₀:(r false).z+a (r false)≤c)
  (h₁:(r true).z+a (r true)≤c):
  z+aas r z a≤c:=by
 let d:=max 1 ((r true).z-(r false).z)
 let u:=z-(r false).z
 have hu:u≤d:=by unfold u d;omega
 have hd:0<d:=by unfold d;omega
 have vz:z≤aas r z Ray.z:=by
  unfold aas
  dsimp only
  by_cases hn:z≤(r false).z
  · rw[Nat.sub_eq_zero_of_le hn,Nat.sub_zero,Nat.zero_mul,add_zero,Nat.mul_div_cancel_left _ (by omega)]
    exact hn
  rw[max_eq_right (by omega)]
  apply(Nat.le_div_iff_mul_le (by omega)).mpr
  have hz:(r false).z≤z:=by omega
  rw[show(r true).z-(r false).z-(z-(r false).z)=(r true).z-z by omega]
  rw[Nat.mul_sub,Nat.sub_mul,Nat.sub_mul]
  have hv:=Nat.mul_le_mul_left z h
  have hv':=Nat.mul_le_mul_right (r true).z hz
  have he:=Nat.mul_le_mul_right (r false).z h
  rw[Nat.mul_comm (r false).z (r true).z] at hv' ⊢
  omega
 apply le_trans (Nat.add_le_add_right vz _)
 apply Nat.le_of_mul_le_mul_right _ hd
 rw[Nat.add_mul]
 calc
  _≤((d-u)*(r false).z+u*(r true).z)+((d-u)*a (r false)+u*a (r true)):=
   Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
  _=(d-u)*((r false).z+a (r false))+u*((r true).z+a (r true)):=by ring
  _≤(d-u)*c+u*c:=Nat.add_le_add (Nat.mul_le_mul_left _ h₀) (Nat.mul_le_mul_left _ h₁)
  _=c*d:=by rw[←Nat.add_mul,Nat.sub_add_cancel hu,Nat.mul_comm]
def nft.nfC(c:nft)(O:khO)(m:Env)(M:ℕ)(R P A:ℕ→ℕ):=
 List.all c (fun y=>y.nfw O m M R P A)
theorem nft.nfA{O:khO}{c:nft}{m:Env}{M i z w:ℕ}{C:nfu}{A:ℕ→ℕ}
  (hc:c.nfC O m M R P A=true)(h:c.m2j C z w i=true):
  ∃y:Card,y.nfw O m M R P A=true∧z≤(y.ate true).z ∧
   C.check S w (aas y.ate z Ray.a) (aas y.ate z Ray.T)=true:=by
 unfold nft.m2j at h
 split at h
 · rename_i y hy
   simp only[Card.charge,Bool.and_eq_true,decide_eq_true_eq] at h
   exact⟨y,List.all_eq_true.mp hc _ (List.mem_of_getElem? hy),h⟩
 contradiction
variable{M mode idx w₀ z₀:ℕ}{F:aeH}{cut:ℚ}{m:Env}{C:nfu}
variable{L:aeP (val M)}{ι:Type}{I:Finset ι}{w t n:ι→ℚ}{A:ℕ→ℕ}
theorem hEd{O:khO}{c:nft}
  (h:F.kC6 cut mode L I w t n (val T₀) (val m.s) (val m.δ) (val B) (rat 200 m.v))
  (hd:m.d=if mode=3 then 2 else 3)
  (hs:0< m.s)(hc:0< m.δ)(hδ:m.δ≤ m.s)
  (hr:Roots N S (m.d+1) R P)(hx:hJ7 L N S A)
  (hC:C.Valid F S cut)(ok:c.nfC O m M R P A=true)
  (hit:c.m2j C z₀ w₀ idx=true):kC4 I w t (val w₀) (val z₀):=by
 obtain⟨y,cert,hz,charge⟩:=nft.nfA ok hit
 have rate:=nfu.check.sound sn hC charge
 unfold Card.nfw at cert
 split at cert
 · rename_i hy
   have ok':nft.ok [y] m M R P A=true:=by
    simp only[nft.ok,List.all_cons,List.all_nil,Bool.and_true,Card.accept,hy,if_true]
    exact cert
   have hit':nft.m2j [y] C z₀ w₀ 0=true:=by
    change y.charge C z₀ w₀=true
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true hz,charge⟩
   exact pay h hd hs hc hδ hr hx hC ok' hit'
 split at cert
 · exact False.elim (Bool.false_ne_true cert)
 rename_i o ho
 obtain⟨h2,hM,hgroup,hf,ht⟩:=of_decide_eq_true cert
 have hm:mode=3:=by split at hd<;>omega
 subst M
 rw[hm] at h
 exact o.pay (W:=w₀) (a:=aas y.ate z₀ Ray.a) (T:=aas y.ate z₀ Ray.T)
  hgroup h rate (hz.trans ht.1)
  (nfy y.ate z₀ hz Ray.a _ hf.2.1 ht.2.1)
  (nfy y.ate z₀ hz Ray.T _ hf.2.2 ht.2.2)
end ahk.Certificate.aOL.bpD
namespace ahk.Certificate.a9e.a9c
open baw baw.baA baw.avW abk.Geometry Finset Module
open ahk.Geo ahk.Dual
open Interval aOL.bpD
def nfv.nfz(v:nfv)(O:khO)(i:Bin)(M d:ℕ)(u:Span→ℕ)(factor:ℕ)
  (C:nfu)(R P xx:ℕ→ℕ)(p:avX):=
 v.mTK.nfC O (config i d) M R P (idt i xx) &&
 hJ8 (p.n+1) fun j=>
  if u (p.row j)<factor*(p.row j).C then
   v.mTK.m2j C (p.tick j+1) (u (p.row j)) (v.tick j)
  else true
theorem nfv.nfx{O:khO}{M d h:ℕ}{i:Bin}{p:avX}
  {v:nfv}{rt pt xx:ℕ→ℕ}{u:Span→ℕ}
  {F:aeH}{cut:ℚ}{cfg:nfu}{mode:ℕ}
  (hi:i.check=true)(hD:d=if mode=3 then 2 else 3)
  (hR:Roots 8192 100000000 (d+1) rt pt)
  (hC:cfg.Valid F 100000000 cut)(dLS:v.nfz O i M d u h cfg rt pt xx p=true):
  idl M i p F cut mode u h xx:=by
 intro L I w t N hx H j hj hcap
 simp only[nfv.nfz,Bool.and_eq_true] at dLS
 obtain⟨hc,hx₀⟩:=dLS
 have hit:=hJ9.mp hx₀ j (Nat.lt_succ_of_le hj)
 rw[ite_eq_left hcap] at hit
 obtain⟨hs,hδ,hδs⟩:=nfD hi
 exact aOL.bpD.hEd (m:=config i d) H hD hs hδ hδs hR hx hC hc hit
end ahk.Certificate.a9e.a9c
end
section
set_option backward.isDefEq.respectTransparency false
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.kSa
open ahk.Geo ahk.Dual ahk.Certificate.Interval
variable[iρ:bpB]
def e:ℕ:= ![14018,14235,15045] iρ.pick
def E:ℚ:=(e:ℚ)/1000
theorem range:14≤E∧E≤16:=by
 rcases iρ with ⟨i⟩
 fin_cases i<;>norm_num[E,e]
theorem aaS:1<E:=lt_of_lt_of_le (by norm_num) range.1
def mg:aeH:=
 ⟨3,E,Dual.V,oaO,E*Dual.V,11,1270500968659183/1000000000000000000,3/100,
  Or.inl rfl,aaS,Dual.hHe,
  by rcases iρ with ⟨i⟩;fin_cases i<;>norm_num[E,e,Dual.V,oaO,h4z,hXd,hXb.weak,hXb.unit,hEb,bpB.b,bpB.tail],
  by have he:=aaS;have hv:=Dual.hHe;positivity,
  by norm_num,1061/1000⟩
def dg:nfu:=
 ![⟨1000000000000000000000,3825375753476676173915,1894024731614067860983,2039517490226302294919,24400564,9648896370757257,22587668,5981749139843208,1076816715317253034261,172184066510369805544,287746919243678655821,1061⟩,
  ⟨1000000000000000000000,3825375753476676173915,1923344418214171493872,2068667003647807420874,24425357,9658700496253621,22587668,5981749139843208,1075557234605213449188,174849492564924681262,301317898655435517713,1061⟩,
  ⟨1000000000000000000000,3825375753476676173915,2032786566352807174239,2177520390941828688959,24511979,9692954120185897,22587668,5981749139843208,1071199715201139195444,184798778759346106749,355737043899929887269,1061⟩] iρ.pick
theorem okg:dg.Valid mg 100000000 (hEZ.ahw mg):=by
 rcases iρ with ⟨i⟩
 fin_cases i<;>constructor<;>norm_num[mg,dg,Lens.ahw,hEZ,Projection.lens,rat,E,e,Dual.V,oaO,h4z,hXd,hXb.weak,hXb.unit,hEb,bpB.b,bpB.tail]
def mh:aeH:=
 ⟨4,E,Dual.V,(hXb.weak hEb.m),E*Dual.V*4/3,11,1270500968659183/1000000000000000000,303/10000,
  Or.inr rfl,aaS,Dual.hHe,
  by rcases iρ with ⟨i⟩;fin_cases i<;>norm_num[E,e,Dual.V,oaO,h4z,hXd,hXb.weak,hXb.unit,hEb,bpB.b,bpB.tail],
  by have he:=aaS;have hv:=Dual.hHe;positivity,
  by norm_num,1000/1000⟩
def dh:nfu:=
 ![⟨1000000000000000000000,2933116010429471532635,1894024731614067860983,2039517490226302294919,31823264,7398314375345060,30116891,4486311854882406,1076816715317253034261,229578755347159740726,675313635188684780804,1000⟩,
  ⟨1000000000000000000000,2937828083614910091621,1923344418214171493872,2068667003647807420874,31804505,7417729237011584,30116891,4486311854882406,1075557234605213449188,233132656753232908349,707163385183273675600,1000⟩,
  ⟨1000000000000000000000,2948902604886833495128,2032786566352807174239,2177520390941828688959,31797432,7472096728821135,30116891,4486311854882406,1071199715201139195444,246398371679128142332,834879750993601495608,1000⟩] iρ.pick
theorem okh:dh.Valid mh 100000000 (hHf.lens.ahw mh):=by
 rcases iρ with ⟨i⟩
 fin_cases i<;>constructor<;>norm_num[mh,dh,Lens.ahw,hEZ,Projection.lens,rat,E,e,Dual.V,oaO,h4z,hXd,hXb.weak,hXb.unit,hEb,bpB.b,bpB.tail]
def mG:aeH:=
 ⟨3,E,Dual.V,h4z,E*Dual.V,11,1270500968659183/1000000000000000000,3/100,
  Or.inl rfl,aaS,Dual.hHe,
  by rcases iρ with ⟨i⟩;fin_cases i<;>norm_num[E,e,Dual.V,oaO,h4z,hXd,hXb.weak,hXb.unit,hEb,bpB.b,bpB.tail],
  by have he:=aaS;have hv:=Dual.hHe;positivity,
  by norm_num,1000/1000⟩
def dG:nfu:=
 ![⟨1000000000000000000000,4061646363971945367294,1894024731614067860983,2039517490226302294919,22981155,10244851064633398,22587668,5981749139843208,1076816715317253034261,172184066510369805544,287746919243678655821,1000⟩,
  ⟨1000000000000000000000,4061646363971945367294,1923344418214171493872,2068667003647807420874,23004506,10255260732399510,22587668,5981749139843208,1075557234605213449188,174849492564924681262,301317898655435517713,1000⟩,
  ⟨1000000000000000000000,4061646363971945367294,2032786566352807174239,2177520390941828688959,23086089,10291629998077775,22587668,5981749139843208,1071199715201139195444,184798778759346106749,355737043899929887269,1000⟩] iρ.pick
theorem okG:dG.Valid mG 100000000 (hEZ.ahw mG):=by
 rcases iρ with ⟨i⟩
 fin_cases i<;>constructor<;>norm_num[mG,dG,Lens.ahw,hEZ,Projection.lens,rat,E,e,Dual.V,oaO,h4z,hXd,hXb.weak,hXb.unit,hEb,bpB.b,bpB.tail]
def mH:aeH:=
 ⟨4,E,Dual.V,hXd,E*Dual.V*4/3,11,1270500968659183/1000000000000000000,303/10000,
  Or.inr rfl,aaS,Dual.hHe,
  by rcases iρ with ⟨i⟩;fin_cases i<;>norm_num[E,e,Dual.V,oaO,h4z,hXd,hXb.weak,hXb.unit,hEb,bpB.b,bpB.tail],
  by have he:=aaS;have hv:=Dual.hHe;positivity,
  by norm_num,1026/1000⟩
def dH:nfu:=
 ![⟨1000000000000000000000,3046234772978959025470,1894024731614067860983,2039517490226302294919,30641540,7683638298475049,30116891,4486311854882406,1076816715317253034261,229578755347159740726,675313635188684780804,1026⟩,
  ⟨1000000000000000000000,3046234772978959025470,1923344418214171493872,2068667003647807420874,30672675,7691445549299633,30116891,4486311854882406,1075557234605213449188,233132656753232908349,707163385183273675600,1026⟩,
  ⟨1000000000000000000000,3046234772978959025470,2032786566352807174239,2177520390941828688959,30781452,7718722498558332,30116891,4486311854882406,1071199715201139195444,246398371679128142332,834879750993601495608,1026⟩] iρ.pick
theorem okH:dH.Valid mH 100000000 (hHf.lens.ahw mH):=by
 rcases iρ with ⟨i⟩
 fin_cases i<;>constructor<;>norm_num[mH,dH,Lens.ahw,hEZ,Projection.lens,rat,E,e,Dual.V,oaO,h4z,hXd,hXb.weak,hXb.unit,hEb,bpB.b,bpB.tail]
def mZ:aeH:=vbT mg
def dZ:nfu:=
 ![⟨1000000000000000000000,3426500000000000000000,1894024731614067860983,2039517490226302294919,27241011,8642796301605545,22587668,5981749139843208,1076816715317253034261,172184066510369805544,287746919243678655821,1111⟩,
  ⟨1000000000000000000000,3426500000000000000000,1923344418214171493872,2068667003647807420874,27268691,8651578141136671,22587668,5981749139843208,1075557234605213449188,174849492564924681262,301317898655435517713,1111⟩,
  ⟨1000000000000000000000,3426500000000000000000,2032786566352807174239,2177520390941828688959,27365396,8682260105463252,22587668,5981749139843208,1071199715201139195444,184798778759346106749,355737043899929887269,1111⟩] iρ.pick
theorem okZ:dZ.Valid mZ 100000000 (hEZ.ahw mZ):=by
 rcases iρ with ⟨i⟩
 fin_cases i<;>constructor<;>norm_num[mZ,dZ,Lens.ahw,hEZ,Projection.lens,rat,E,e,Dual.V,oaO,h4z,hXd,hXb.weak,hXb.unit,hEb,bpB.b,bpB.tail,vbT,mg]
def mJ:aeH:=oAu mH
def dJ:nfu:=nh6 dH
def asH:gio E where
 g:=mg
 h:=mh
 gl:=dg
 hl:=dh
 gc:=by
  rcases iρ with ⟨i⟩
  fin_cases i<;>constructor<;>norm_num[mg,hEZ,E,e,Dual.V,oaO,h4z,hXd,hXb.weak,hXb.unit,hEb,bpB.b,bpB.tail]
 hc:=by
  rcases iρ with ⟨i⟩
  fin_cases i<;>constructor<;>norm_num[mh,Projection.lens,E,e,Dual.V,oaO,h4z,hXd,hXb.weak,hXb.unit,hEb,bpB.b,bpB.tail]
 gm:=by norm_num[hEZ,mg,oaO,h4z]
 hm:=by
  rcases iρ with ⟨i⟩
  fin_cases i<;>norm_num[Projection.lens,mh,E,e,Dual.V,oaO,h4z,hXd,hXb.weak,hXb.unit,hEb,bpB.b,bpB.tail]
 aEO:=rfl
 aas:=rfl
 gv:=okg
 hv:=okh
def avN:gio E where
 g:=mG
 h:=mH
 gl:=dG
 hl:=dH
 gc:=by
  rcases iρ with ⟨i⟩
  fin_cases i<;>constructor<;>norm_num[mG,hEZ,E,e,Dual.V,oaO,h4z,hXd,hXb.weak,hXb.unit,hEb,bpB.b,bpB.tail]
 hc:=by
  rcases iρ with ⟨i⟩
  fin_cases i<;>constructor<;>norm_num[mH,Projection.lens,E,e,Dual.V,oaO,h4z,hXd,hXb.weak,hXb.unit,hEb,bpB.b,bpB.tail]
 gm:=by norm_num[hEZ,mG,oaO,h4z]
 hm:=by
  rcases iρ with ⟨i⟩
  fin_cases i<;>norm_num[Projection.lens,mH,E,e,Dual.V,oaO,h4z,hXd,hXb.weak,hXb.unit,hEb,bpB.b,bpB.tail]
 aEO:=rfl
 aas:=rfl
 gv:=okG
 hv:=okH
theorem aLB:vbg asH avN:=
 ⟨⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
theorem aFk:Section.kRb asH avN:=by
 refine⟨aLB,le_rfl,?_,?_,le_rfl,range.1,le_rfl,?_⟩
 · norm_num[asH,mh]
 · norm_num[avN,mG]
 norm_num[asH,mg,baE.gip.nVi,Dual.V,f8Q.scale]
theorem nib:dZ.Valid (vbT asH.g) 100000000
  (kRc.ahw (vbT asH.g)):=okZ
end ahk.Certificate.a9e.a9c.kSa
end
end
section
noncomputable section
variable[iρ:bpB]
namespace ahk.Certificate.a9e.a9c.aAy
open ahk.Geo ahk.aeH Finset ahk.Certificate.Data Interval
open baw baw.baA baw.avW abk.Geometry
open aOL.bpD (nft khO r3 r4 p3 p4 u4 v4 nh7)
open kSa
def aCO.kR3(a:aCO)(i:Bin)(xx:ℕ→ℕ):=
 hJ8 a.n fun j=>
  nh7 dg i.gap 11168834 (a.z j) (a.w j) (a.token j) r4 p4 (idt i xx) u4 v4
structure bpC(O:khO) (m:bpA) (i:Bin) (p:avX):Prop where
 hE4:m.hE4 i=true
 outer:m.outer.kR3 i m.gxn=true
 fyq:m.outer.fyq p=true
 base:m.g.nfz O i 11168834 2 Span.g 2 dg r3 p3 m.gxn p=true
 front:m.h.nfz O i 11168834 3 Span.h 1 dh r4 p4 m.gxn p=true
 avN:m.G.nfz O i 11168834 2 Span.G 2 dG r3 p3 m.gxn p=true
 high:m.H.nfz O i 11168834 3 Span.H 1 dH r4 p4 m.gxn p=true
 m0p:m.z.nfC O (config i 2) 11168834 r3 p3 (idt i m.gxn)=true
 ajC:m.ahA p=true
 g:m.base.goal i m.outer 2 m.g.mTK dg=true
 h:m.front.goal i m.outer 1 m.h.mTK dh=true
 side:m.side.goal i m.outer 1 [] dg=true
 z:m.m0p.goal i m.outer 2 m.z dZ=true
 reverse:m.J.nfz O i 11168834 3 Span.J 1 dJ r4 p4 m.gxn p=true
variable{O:khO}
variable{G C k:ℕ}{E:ℚ}{L:aeP (value 11168834)}{i j:Bin}
variable{F:aeH}{mode d factor:ℕ}{rt pt:ℕ→ℕ}{cut:ℚ}{cfg:nfu}
variable{ι:Type}{I:Finset ι}{w t N' u:ι→ℚ}{m:bpA}{a:nh5}{c:nft}{p:avX}
variable{W z h:ℕ}
theorem kSe{N:Net Ω (Fin 5)}{cost:ℕ→ℕ→ Prop}{l:List Bin}
  (sv:hEY N G C E L)(loc:nh3 N C L cost l i j)
  (hc:m.hE4 i=true):hJ7 L 8192 100000000 (idt i m.gxn):=by
 have hq:hJ6 L (value 215000) (value i.gap) (value (i.stop-215000))
   (value 170000) (rat 200 i.lo):=
  fun a ha hr hz=>nhZ.row loc.lower sv.left sv.right a ha hr hz
 obtain⟨hs,hδ,hδs⟩:=nfD loc.valid
 unfold bpA.hE4 at hc
 unfold idt
 by_cases hlo:i.lo=0
 · rw[ite_eq_left hlo] at hc ⊢
   have ha:11168834≤100000000:=by decide
   apply hJ7.free (by decide) (by decide)
   exact(Dual.val_le.mpr ha).trans (by norm_num[Dual.val,Dual.unit,rat])
 simp only[hlo,if_false] at hc ⊢
 have hp:=Nat.pos_of_ne_zero hlo
 have hj:=sv.nh8 loc.lower (hKp (by decide) hp)
 have hx:=hJz.hKa.pay hs hδ hδs hp hc hq le_rfl hj
 exact aOL.bpD.nig hx.valid
  (hJz.hKa.width hs hδ hδs hp hc hq le_rfl hj)
def nh4(L:aeP (value 11168834))(i:Bin)(I:Finset ι)(w t:ι→ℚ):=
 kBq L (value 215000) (value i.gap) (kSa.E*Dual.V) I w t
theorem bpC.boundary(ok:bpC O m i p)
  (hx:hJ7 L 8192 100000000 (idt i m.gxn))
  (hc:nh4 L i I w t)(hs:m.outer.has z W 1 h=true):
  kC4 I w t (value W) (value z):=by
 obtain⟨hl,hz,hw⟩:=of_decide_eq_true hs
 rw[one_mul] at hw
 unfold nh4 at hc
 have pay:=aOL.bpD.nic (F:=mg) hc aOL.bpD.average hx okg
  (hJ9.mp ok.outer h hl)
 exact pay.mono (Dual.val_le.mpr hw) (Dual.val_le.mpr hz)
theorem bpC.wide(ok:bpC O m i p)
  (hx:hJ7 L 8192 100000000 (idt i m.gxn))
  (hc:nh4 L i I u t)(hf:0<factor)
  (hn:∀x∈I,0≤w x)(hu:∀x∈I,w x≤factor*u x)
  (hs:m.outer.has z W factor h=true):
  kC4 I w t (value W) (value z):=by
 obtain⟨hl,hz,hw⟩:=of_decide_eq_true hs
 have hf':0<(factor:ℚ):=by exact_mod_cast hf
 apply nif hf hw
 refine ok.boundary hx (nie hc (fun x tx=>div_nonneg (hn x tx) hf'.le)
  (fun x tx=>(div_le_iff₀ hf').mpr (by rw[mul_comm];exact hu x tx))) (h:=h) ?_
 exact decide_eq_true ⟨hl,hz,by simp⟩
theorem nh9(H:F.kC6 cut mode L I w t N' (value 215000) (value i.gap)
  (value (i.stop-215000)) (value 170000) (rat 200 i.lo))
  (hd:d=if mode=3 then 2 else 3)
  (hR:Roots 8192 100000000 (d+1) rt pt)
  (hX:hJ7 L 8192 100000000 (idt i m.gxn))
  (hi:i.check=true)(hC:cfg.Valid F 100000000 cut)
  (dLS:c.nfC O (config i d) 11168834 rt pt (idt i m.gxn)=true):
  nhY c cfg I w t:=by
 obtain⟨hs,hδ,hδs⟩:=nfD hi
 intro z W h hit
 exact aOL.bpD.hEd (m:=config i d) H hd hs hδ hδs hR hX hC dLS hit
theorem bpC.ranges(ok:bpC O m i p)
  (hx:hJ7 L 8192 100000000 (idt i m.gxn))
  (hc:nh4 L i I u t)(hf:0<factor)
  (hn:∀x∈I,0≤w x)(hu:∀x∈I,w x≤factor*u x)
  (cap:(∑x∈I,u x)≤1532)
  (nia:nhY c cfg I w t)(go:a.goal i m.outer factor c cfg=true):
  a.ranges.dcu 100000000 215000 i.stop I w t:=by
 apply Rows.ready (by decide) go
 intro j hj hg
 dsimp only at hg
 split at hg
 · rename_i big
   intro J sub _ hw
   have ub:(∑x∈J,w x)≤factor*1532:=by
    apply le_trans (sum_le_sum fun x tx=>hu x (sub tx))
    rw[←mul_sum]
    exact mul_le_mul_of_nonneg_left
     ((sum_le_sum_of_subset_of_nonneg sub (fun x tx _=>hc.nonneg x tx)).trans cap)
     (Nat.cast_nonneg _)
   have lt:=nid (by decide:0<100000000) big
   have eq:rat 100000000 (factor*153200000000)=(factor:ℚ)*1532:=by
    norm_num[rat];ring
   exact(lt.not_ge ((hw.trans ub).trans eq.ge)).elim
 split at hg
 · exact ok.wide hx hc hf hn hu hg
 exact nia hg
theorem bpC.kSh(ok:bpC O m i p)(hi:i.check=true):
  idq 11168834 i p asH kSa.avN m.gxn:=by
 obtain⟨_,_,_,yg,yh,fg,fh,ha,hl⟩:=kSa.aLB
 refine⟨yg,yh,fg,fh,ha,hl,
  nfv.nfx (mode:=3) (d:=2) hi rfl aOL.bpD.cubic kSa.avN.gv ok.avN,
  nfv.nfx (mode:=5) (d:=3) hi rfl aOL.bpD.quartic kSa.avN.hv ok.high,
  nfv.nfx (mode:=5) (d:=3) hi rfl aOL.bpD.quartic
   (nh6.valid kSa.avN.hv) ok.reverse,
  nfv.nfx (mode:=3) (d:=2) hi rfl aOL.bpD.cubic asH.gv ok.base,
  nfv.nfx (mode:=5) (d:=3) hi rfl aOL.bpD.quartic asH.hv ok.front,?_⟩
 intro tab ayn w t hx source n hn
 exact ok.boundary hx source (Bool.and_eq_true_iff.mp
  (ahk.Certificate.hJ9.mp ok.fyq n (Nat.lt_succ_of_le hn))).1
section
variable{N:Net Ω (Fin 5)}{f:ℕ}{ls:List Bin}
variable{ayn:Finset (Ideal R)}{r:Ideal R→Dual.Entry}{b:Ideal R→Bool}
variable{z:Ideal R→ℚ}
theorem bpC.dHd(ok:bpC O m i p)
  (s:hD7 N G C kSa.E L f ls i j)
  (src:nh1 asH N C L i ayn r)(reg:kRT N C kSa.E i ayn b r)
  (m0p:nh0 asH L i ayn r z)(hz:∀P∈ayn,z P≤2*(r P).H)
  (base:(∑P∈ayn,(r P).H)≤1532)(capJ:(∑P∈ayn,(r P).J)≤1532)
  (a:Lot)(ha:a∈p.rate.fE9):
  nh2 ayn (fun P=>row (r P) (z P) a.anp) a:=by
 have hx:=kSe s.hFy s.hFQ ok.hE4
 have hg:∀P∈ayn,(r P).g≤2*(r P).H:=by
   intro P hp
   have h₀:0≤(r P).H:=src.B.nonneg P hp
   unfold Dual.Entry.g
   split
   · rename_i h
     by_cases he:P= ⊥
     · rw[(reg.idle P hp he).1] at h
       contradiction
     have hhalf:=(reg.hGm hp he (lt_trans (by norm_num) kSa.aaS)).2.1
     linarith only[hhalf]
   exact mul_nonneg (by norm_num) h₀
 have hh:∀P∈ayn,(r P).h≤(r P).H:=by
  intro P hp
  unfold Dual.Entry.h
  split
  · exact le_rfl
  exact src.B.nonneg P hp
 have cg:nhY m.g.mTK dg ayn (fun P=>(r P).g) (fun P=>(r P).t):=nh9 src.jet rfl aOL.bpD.cubic hx s.hFQ.valid asH.gv
  (Bool.and_eq_true_iff.mp ok.base).1
 have ch:nhY m.h.mTK dh ayn (fun P=>(r P).h) (fun P=>(r P).t):=nh9 src.plane rfl aOL.bpD.quartic hx s.hFQ.valid asH.hv
  (Bool.and_eq_true_iff.mp ok.front).1
 have cz:nhY m.z dZ ayn z (fun P=>(r P).t):=nh9 m0p rfl aOL.bpD.cubic hx s.hFQ.valid nib ok.m0p
 have rg:=ok.ranges hx src.B (by decide:0<2) src.jet.nonneg
  (by simpa only[Nat.cast_ofNat] using hg) base cg ok.g
 have rh:=ok.ranges hx src.B (by decide:0<1) src.plane.nonneg
  (by simpa only[Nat.cast_one,one_mul] using hh) base ch ok.h
 have rz:=ok.ranges hx src.B (by decide:0<2) m0p.nonneg
  (by simpa only[Nat.cast_ofNat] using hz) base cz ok.z
 have rb:=ok.ranges hx src.B (by decide:0<1) src.B.nonneg
  (by simp) base (c:=[]) (cfg:=dg) (by intro _ _ _ h;simp[aOL.bpD.nft.m2j] at h) ok.side
 have rj:=ok.ranges hx src.J (by decide:0<1) src.J.nonneg
  (by simp) capJ (c:=[]) (cfg:=dg) (by intro _ _ _ h;simp[aOL.bpD.nft.m2j] at h) ok.side
 obtain⟨hs,good⟩:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok.ajC a ha)
 have lim:a.anp≤4:=of_decide_eq_true hs
 let u:=(m.choose a.anp).ranges
 refine⟨u.last,fun j=>value (u.w j),fun j=>value (u.z j),
  value 215000,value i.stop,?_,⟨?_,reg.time,reg.stop⟩,Lot.cost good⟩
 · unfold u
   match he:a.anp with
   | 0=>exact rg
   | 1=>exact rh
   | 2=>exact rb
   | 3=>exact rj
   | 4=>exact rz
   | _+5=>omega
 match he:a.anp with
 | 0=>exact src.jet.nonneg
 | 1=>exact src.plane.nonneg
 | 2=>exact src.B.nonneg
 | 3=>exact src.J.nonneg
 | 4=>exact m0p.nonneg
 | _+5=>omega
end
end ahk.Certificate.a9e.a9c.aAy
end
end
section
noncomputable section
namespace a6D.puU
open Finset MvPolynomial
open scoped Classical Polynomial
variable{k E I ι:Type} [Field k][Field E][Algebra k E]
variable{n:ℕ}
local notation "Bi" => MvPolynomial (Fin 2)
local notation "atSeed" => MvPolynomial.eval
theorem pu9{a b:ℕ}(hab:a+11*b≤58):max 1 a*max 1 b≤80:=by
 have:b≤5:=by omega
 interval_cases b<;>norm_num<;>omega
variable[Fintype I]
theorem pu5(f:ι→ Polynomial k)(aSW word:I→k)
  (hg:Function.Injective aSW){z w:ι}
  (hd:(f z).natDegree≤136864)(hd':(f w).natDegree≤136864)
  (hn:f z≠f w):
  (univ.filter (fun i=>(f z).eval (aSW i)=word i ∧
   (f w).eval (aSW i)=word i)).card≤136864:=by
 let S:=univ.filter fun i=>(f z).eval (aSW i)=word i∧(f w).eval (aSW i)=word i
 have hs:(S.image aSW).val⊆(f z-f w).roots:=by
  intro x hx
  obtain⟨i,hi,rfl⟩:=mem_image.mp (show x∈S.image aSW from hx)
  obtain⟨_,h₀,h₁⟩:=mem_filter.mp hi
  rw[Polynomial.mem_roots (sub_ne_zero.mpr hn),Polynomial.IsRoot.def,
   Polynomial.eval_sub,h₀,h₁,sub_self]
 change S.card≤_
 rw[←card_image_of_injective _ hg]
 exact(Polynomial.card_le_degree_of_subset_roots hs).trans
  ((Polynomial.natDegree_sub_le _ _).trans (max_le hd hd'))
theorem pvd(t:Finset ι)(u:ι→Fin 2→k)
  (f:ι→ Polynomial k)(aSW word:I→k)
  (D:Bi k)(A:Fin 136865→Bi k)
  (hinj:Function.Injective aSW)(hc:Fintype.card I=262144)
  (hU:Set.InjOn (fun z=>u z 0) (↑t:Set ι))
  (hf:Set.InjOn f (↑t:Set ι))
  (hd:∀z∈t,(f z).natDegree≤136864)
  (hh:∀z∈t,178180≤(univ.filter fun i=>(f z).eval (aSW i)=word i).card)
  (a b:ℕ)(hab:a+11*b≤58)
  (hD:∀i,D.degreeOf i≤136865 * ![a,b] i)
  (hA:∀v i,(A v).degreeOf i≤136865 * ![a,b] i)
  (hne:∀z∈t,atSeed (u z) D≠0)
  (hsum:∀z∈t, ∀x:k, ∑v:Fin 136865,atSeed (u z) (A v)*x^v.val =
    (f z).eval x*atSeed (u z) D):
  400*t.card≤7442*136865*136865*80:=by
 let H:=fun i=>(∑v:Fin 136865,A v*C (aSW i^v.val))-D*C (word i)
 have hdeg (i:I) (j:Fin 2):degreeOf j (H i)≤136865*max 1 (![a,b] j):=by
  apply le_trans _ (Nat.mul_le_mul_left 136865 (le_max_right 1 _))
  apply(degreeOf_sub_le j _ _).trans
  refine max_le ((degreeOf_sum_le _ _ _).trans (Finset.sup_le ?_))
   ((degreeOf_mul_C_le _ _ _).trans (hD _))
  exact fun v _=>(degreeOf_mul_C_le _ _ _).trans (hA v _)
 have he (z) (hz:z∈t) (i:I):
   atSeed (u z) (H i)=0↔(f z).eval (aSW i)=word i:=by
  simp only[H,map_sub,map_sum,map_mul,eval_C,hsum z hz,sub_eq_zero]
  rw[mul_comm (atSeed (u z) D),mul_left_inj' (hne z hz)]
 have hbase:=aaa.puV t u H (A:=136865*max 1 a) (B:=136865*max 1 b)
  (by have:=le_max_left 1 a;omega) (by have:=le_max_left 1 b;omega)
  hc hU (fun i=>⟨hdeg i 0,hdeg i 1⟩)
  (by
   intro z hz w hw hzw
   have hwz:f z≠f w:=fun h=>hzw (hf hz hw h)
   simpa only[he z hz,he w hw] using pu5 f aSW word hinj (hd z hz) (hd w hw) hwz)
  (fun z hz=>by simpa only[he z hz] using hh z hz)
 refine hbase.trans ?_
 calc
  _=7442*136865*136865*(max 1 a*max 1 b):=by ring
  _≤_:=Nat.mul_le_mul_left _ (pu9 hab)
theorem pu0[Infinite k][CharP k 2130706433]
  (aSW word:I→k)(hinj:Function.Injective aSW)(hc:Fintype.card I=262144)
  (T:Finset ι)(u:ι→Fin 2→k)(f:ι→ Polynomial k)
  (hU:Set.InjOn (fun z=>u z 0) (↑T:Set ι))
  (hf:Set.InjOn f (↑T:Set ι))
  (hd:∀z∈T,(f z).natDegree≤136864)
  (hh:∀z∈T,178180≤(univ.filter fun i=>(f z).eval (aSW i)=word i).card)
  (j:Polynomial k →ₐ[k] E)(hj:Function.Injective j)
  (P Q R S:Bi E)(a b:ℕ)(hab:a+11*b≤58)
  (hp:degreeOf 0 P≤a∧degreeOf 1 P≤b)
  (hq:degreeOf 0 Q≤a∧degreeOf 1 Q≤b)
  (hr:degreeOf 0 R≤a∧degreeOf 1 R≤b)
  (hs:degreeOf 0 S≤a∧degreeOf 1 S≤b)
  (hn:∀z∈T,atSeed (algebraMap k E ∘ u z) R≠0)
  (hl:∀z∈T,op j (atSeed (algebraMap k E ∘ u z) P)
    (atSeed (algebraMap k E ∘ u z) Q) (atSeed (algebraMap k E ∘ u z) R)
    (f z)= -atSeed (algebraMap k E ∘ u z) S):
  T.card≤1299000000000000:=by
 let law:=fun z=>op j (atSeed (algebraMap k E ∘ u z) P)
  (atSeed (algebraMap k E ∘ u z) Q) (atSeed (algebraMap k E ∘ u z) R)
 let W:=fun z=>Polynomial.degreeLT k 136865⊓LinearMap.ker (law z)
 have hdeg (z) (_:z∈T) (p) (hp:p∈W z):p.natDegree≤136864:=by
  have ha:=Polynomial.mem_degreeLT.mp hp.1
  by_cases h:p=0
  · simp[h]
  exact Nat.le_of_lt_succ ((Polynomial.natDegree_lt_iff_degree_lt h).mpr ha)
 have hfin (z) (hz:z∈T):Module.finrank k (W z)≤2:=by
  exact puT.finrank_le_two j.toRingHom hj (by decide:136864<2130706433)
   (u:=atSeed (algebraMap k E ∘ u z) P) (v:=atSeed (algebraMap k E ∘ u z) Q)
   (Or.inr (Or.inr (hn z hz))) (W z) (hdeg z hz)
   (fun p hp=>LinearMap.mem_ker.mp hp.2)
 let akt:=fun z=>univ.filter fun i=>(f z).eval (aSW i)=word i
 obtain⟨i,l,s,sub,cnt,hhl,hu⟩:=a6D.pve aSW hinj hc T akt hh W hfin hdeg
 let c:=fun w:Bool=>if w then aSW i else aSW l
 let r:=fun w:Bool=>if w then word i else word l
 have di (F:Bi E) (h:degreeOf 0 F≤a∧degreeOf 1 F≤b):
   ∀v,degreeOf v F≤ ![a,b] v:=by
  intro v
  fin_cases v
  · exact h.1
  · exact h.2
 obtain⟨D,A,hD,hA,hne,hsum⟩:=pva (n:=136865) s u j P Q R S c r f ![a,b]
  (di _ hp) (di _ hq) (di _ hr) (di _ hs)
  (fun z hz=>Polynomial.mem_degreeLT.mpr
   (Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_of_le (hd _ (sub hz))))))
  law (fun _ _=>rfl) (fun z hz=>hl z (sub hz))
  (by
   intro z hz w
   cases w
   · exact(mem_filter.mp (hhl z hz).2).2
   · exact(mem_filter.mp (hhl z hz).1).2)
  (fun z hz p hp hv hm=>
   hu z hz p ⟨hp,LinearMap.mem_ker.mpr hv⟩ (hm true) (hm false))
 have hsp:=pvd s u f aSW word D A hinj hc
  (fun _ hz _ hw=>hU (sub hz) (sub hw))
  (fun _ hz _ hw=>hf (sub hz) (sub hw))
  (fun _ hz=>hd _ (sub hz)) (fun _ hz=>hh _ (sub hz))
  a b hab hD hA hne hsum
 omega
theorem puW[Infinite k][CharP k 2130706433]
  (aSW word:I→k)(hinj:Function.Injective aSW)(hc:Fintype.card I=262144)
  (T:Finset ι)(u:ι→Fin 2→k)(f:ι→ Polynomial k)
  (hU:Set.InjOn (fun z=>u z 0) (↑T:Set ι))
  (hFrob:∀z∈T,u z 1=(u z 0)^2130706433)
  (hf:Set.InjOn f (↑T:Set ι))
  (hd:∀z∈T,(f z).natDegree≤136864)
  (hh:∀z∈T,178180≤(univ.filter fun i=>(f z).eval (aSW i)=word i).card)
  (j:Polynomial k →ₐ[k] E)(hj:Function.Injective j)
  (F:MvPolynomial (Fin 5) E)
  (hx:∀m∈F.support,m 0+m 1+m 2≤1)
  (hab:degreeOf 3 F+11*degreeOf 4 F≤58)
  (hw:∃m∈F.support,1< m 1+2*m 2)
  (hv:∀z∈T,MvPolynomial.eval
   ![j (f z),j (Polynomial.derivative (f z)),j (Polynomial.hasseDeriv 2 (f z)),
    algebraMap k E (u z 0),algebraMap k E (u z 1)] F=0):
  T.card≤1300000000000000:=by
 obtain⟨P,Q,R,S,hp,hq,hr,hs,hn,he⟩:=a6D.Decode.linearize F hx le_rfl le_rfl hw
 let e:=fun z=>algebraMap k E ∘ u z
 have he₀:Set.InjOn (fun z=>e z 0) (↑T:Set ι):=
  fun _ hz _ hw eq=>hU hz hw ((algebraMap k E).injective eq)
 have he₁ (z) (hz:z∈T):e z 1=(e z 0)^2130706433:=by
  simp only[e,Function.comp_apply,hFrob z hz,map_pow]
 have bad:=a6D.Decode.pvc T e he₀ he₁ R hn hr.1 hr.2 (by omega)
 let U:=T.filter fun z=>atSeed (e z) R≠0
 have sub:U⊆T:=filter_subset _ _
 have good:=pu0 aSW word hinj hc U u f
  (fun _ hz _ hw=>hU (sub hz) (sub hw))
  (fun _ hz _ hw=>hf (sub hz) (sub hw))
  (fun _ hz=>hd _ (sub hz)) (fun _ hz=>hh _ (sub hz))
  j hj P Q R S _ _ hab hp hq hr hs (fun _ hz=>(mem_filter.mp hz).2) (by
   intro z hz
   have hg: ![algebraMap k E (u z 0),algebraMap k E (u z 1)]=algebraMap k E ∘ u z:=by
    funext i
    fin_cases i<;>rfl
   have hvz:=hv z (sub hz)
   rw[he] at hvz
   let v:= ![algebraMap k E (u z 0),algebraMap k E (u z 1)]
   change op j (atSeed v P) (atSeed v Q) (atSeed v R) (f z)+atSeed v S=0 at hvz
   dsimp only[v] at hvz
   rw[hg] at hvz
   exact eq_neg_of_add_eq_zero_left hvz)
 have heq:(T.filter fun z=>atSeed (e z) R=0).card+U.card=T.card:=
  card_filter_add_card_filter_not (s:=T) (fun z=>atSeed (e z) R=0)
 omega
end a6D.puU
end
noncomputable section
namespace ahk.Geo
open ahk.Certificate.a9e
open baw baw.baA baw.avW abk.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open ahk.Dual (A B)
variable{axis:Bool}{d:ℕ}
variable{E z s r b a x:ℚ}
variable{μ:ℚ}{rows:aeP μ}
variable{k l:ℕ}
local notation "unitC" => baw.avW.factor
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
namespace f2k
variable{u v α β m:ℕ}
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open dZX.dZY (dZ1)
variable{g:a5j}{w₀:K}{Γ:Finset K}{h:ℕ}{U₁:Submodule a6C.L dZ1}
variable{w a₀ b₀:ℕ}
variable{D:ℕ}{t:ℚ}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}
variable{V₀:Finset K}
open a6J.a6M (σ)
open MvPolynomial (eval aeval degreeOf_le_iff)
open a6C (a7X)
open dRo.dTh (bdH)
variable{Δ:Finset K}{z₀:K}
open Slope Flow
open a6I (Law jetDegree a6y)
theorem pu1(hn:F≠0)(hs:pqN F)
  (hy₀:wt (fsP slots) F≤1)
  (hz:∀z∈Δ,aeval (point g w₀ z) F=0):
  ∃G:Law,G≠0∧jetDegree G≤wt (fsQ slots) F ∧
   degreeOf 1 G≤wt (fsP slots) F∧degreeOf 2 G≤wt (fsT slots 0) F ∧
   degreeOf 3 G≤wt (fsT slots 1) F∧a6y g Δ G:=by
 obtain⟨H,l⟩:=h5o hn
 have hd (i:Fin 5):degreeOf i (bb4 H)≤degreeOf i F:=
  degreeOf_le_iff.mpr fun m hm=>degreeOf_le_iff.mp le_rfl m (l.small hm)
 have hv:degreeOf 1 F≤wt (fsP slots) F:=by
  apply degreeOf_le_iff.mpr
  intro m hm
  exact(Nat.le_add_right _ (2*m 2)).trans (Finset.le_sup (f:=fsP slots) hm)
 have hw:degreeOf 2 H=0:=by
  rw[←bca]
  apply Nat.eq_zero_of_le_zero
  apply(hd 2).trans
  apply degreeOf_le_iff.mpr
  intro m hm
  have he:m 1+2*m 2≤1:=(Finset.le_sup (f:=fsP slots) hm).trans hy₀
  omega
 obtain⟨G,hG⟩:=pu6 hw
 have hg:G≠0:=by
  intro hh
  exact l.ne (by rw[←hG,hh,map_zero])
 refine⟨offset (pu2 w₀) G,(map_ne_zero_iff _ (translate (pu2 w₀)).injective).mpr hg,
  ?_,?_,?_,?_,?_⟩
 · change ghP.jetDegree (offset (pu2 w₀) G)≤_
   rw[pu4,←puZ,hG]
   exact Finset.sup_mono l.small
 · rw[pu3,←puY,hG]
   exact(hd 1).trans hv
 · rw[pu3,←puY,hG,fy9]
   exact hd 3
 · rw[pu3,←puY,hG,fy9]
   exact hd 4
 intro z hz'
 change eval (ghP.point g z) (offset (pu2 w₀) G)=0
 apply puX.injective
 rw[←a7s,hG,h5A,l.zeros _ _ _ (hz z hz'),map_zero,map_zero]
end f2k
end ahk.Geo
end
noncomputable section
namespace ahk.Geo.f2k
open ahk.Certificate.a9e
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open MvPolynomial (degreeOf aeval)
open scoped Classical
private theorem pu7{k T E:Type} [Field k][Field T][Field E]
  (b:Polynomial k →+* T)(c:T →+* E)(x:k)(p:ℕ)(f:Polynomial k):
  ![c (b f),c (b (Polynomial.derivative f)),c (b (Polynomial.hasseDeriv 2 f)),
   c (b (Polynomial.C x)),c (b (Polynomial.C (x^p)))] =
   fun i=>c (![b f,b (Polynomial.derivative f),b (Polynomial.hasseDeriv 2 f),
    b (Polynomial.C x),b (Polynomial.C x)^p] i):=by
 funext i
 fin_cases i
 · rfl
 · rfl
 · rfl
 · rfl
 · change c (b (Polynomial.C (x^p)))=c (b (Polynomial.C x)^p)
   rw[map_pow,map_pow]
set_option maxRecDepth 120000 in
open a6C (L a7X) in
theorem pvb{g J:a5j}{w:K}{Γ Δ:Finset K}{r:I→K}
  {B V:Polynomial K}{a:ℕ}{F:R}
  (u:a6I.Input r g Γ B V J a w)(hs:Δ⊆Γ)
  (ht:pqN F)(hy:1<wt (fsP slots) F)
  (hz:∀z∈Δ,aeval (point g w z) F=0):
  Δ.card≤1300000000000000:=by
 have hxy:=ht.second hy
 have bounded:degreeOf 3 F+11*degreeOf 4 F≤58:=by
  have h₂:=hxy.2
  rw[fy9,fy9] at h₂
  exact h₂
 have support:∀m∈F.support,m 0+m 1+m 2≤1:=
  fun m hm=>(Finset.le_sup (f:=fsQ slots) hm).trans hxy.1
 have witness:∃m∈F.support,1< m 1+2*m 2:=by
  by_contra! h
  exact hy.not_ge (Finset.sup_le (f:=fsP slots) h)
 let aSW:I→ L:=fun i=>algebraMap K L (P1.node i)
 let word:I→ L:=fun i=>algebraMap K L (r i)
 let f:=fun z=>a7X (g z)
 let seed:K→Fin 2→ L:=fun z=>
  ![algebraMap K L (z-w),(algebraMap K L (z-w))^bb9]
 have hseed:Set.InjOn (fun z=>seed z 0) (↑Δ:Set K):=by
  intro z hz y hy he
  exact sub_left_inj.mp ((algebraMap K L).injective he)
 have hinj:Set.InjOn f (↑Δ:Set K):=fun z hz y hy he=>
  u.inj (hs hz) (hs hy)
   (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective he)
 have deg (z) (hz:z∈Δ):(f z).natDegree≤136864:=by
  rw[show f z=a7X (g z) from rfl,a7X,Polynomial.natDegree_map]
  exact(u.nuT (hs hz)).trans (by decide)
 have akt (z) (hz:z∈Δ):
   178180≤(univ.filter (fun i=>(f z).eval (aSW i)=word i)).card:=by
  refine le_trans (le_trans (by decide) (u.akt z (hs hz))) (card_le_card ?_)
  intro i hi
  have hi':=(mem_filter.mp hi).2
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  dsimp only[f,a7X,aSW,word]
  rw[Polynomial.eval_map_apply,hi']
 let j₀:=algebraMap (Polynomial L) dVZ
 let j₁:=algebraMap dVZ Ω
 let v:=(j₁.comp j₀).comp Polynomial.C
 letI:Algebra L Ω:=v.toAlgebra
 let j:Polynomial L →ₐ[L] Ω:={ j₁.comp j₀ with commutes':=fun x=>rfl }
 have ij:Function.Injective j:=
  j₁.injective.comp (IsFractionRing.injective (Polynomial L) dVZ)
 letI:CharP L 2130706433:=charP_of_injective_ringHom (algebraMap K L).injective K1.p
 refine a6D.puU.puW aSW word
  ((algebraMap K L).injective.comp P1.node.injective)
  (Fintype.card_fin _) Δ seed f hseed (fun _ _=>rfl) hinj deg akt j ij F
  support bounded witness ?_
 intro z h
 have h₀:=hz z h
 rw[MvPolynomial.aeval_eq_eval] at h₀
 have he: ![j (f z),j (Polynomial.derivative (f z)),j (Polynomial.hasseDeriv 2 (f z)),
    algebraMap L Ω (seed z 0),algebraMap L Ω (seed z 1)]=point g w z:=by
  exact pu7 j₀ j₁ (algebraMap K L (z-w)) bb9 (f z)
 rw[he]
 exact h₀
end ahk.Geo.f2k
end
end
section
noncomputable section
namespace ahk.Geo.f2k
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open MvPolynomial (degreeOf aeval)
open scoped Classical
open ahk.Certificate.a9e
def pq5(F:R):ℚ:=
 444/100*owe slots F+44/10000*wt (fsT slots 0) F+51/1000*wt (fsT slots 1) F
theorem pq6(F:R):0≤pq5 F:=
 add_nonneg (add_nonneg (mul_nonneg (by norm_num) (pvx _ _)) (by positivity)) (by positivity)
theorem pq4{g J:a5j}{w:K}{Γ Δ:Finset K}{r:I→K}
  {B V:Polynomial K}{a:ℕ}{F:R}
  (u:a6I.Input r g Γ B V J a w)(hs:Δ⊆Γ)(hn:F≠0)
  (ht:pqN F)(hz:∀z∈Δ,aeval (point g w z) F=0)
  (hnf:Δ.Nonempty→ ¬ Fixed F):
  (Δ.card:ℚ)≤600000000000000*pq5 F:=by
 have hx0:=Nat.cast_nonneg (α:=ℚ) (wt (fsQ slots) F)
 have hy0:=Nat.cast_nonneg (α:=ℚ) (wt (fsP slots) F)
 have ha0:=Nat.cast_nonneg (α:=ℚ) (wt (fsT slots 0) F)
 have hb0:=Nat.cast_nonneg (α:=ℚ) (wt (fsT slots 1) F)
 rw[pq5,owe,pvw]
 have hindex:wt (fsP slots) F≤2*wt (fsQ slots) F:=by
  apply Finset.sup_le
  intro e he
  have hle:fsQ slots e≤wt (fsQ slots) F:=Finset.le_sup (f:=fsQ slots) he
  refine le_trans ?_ (Nat.mul_le_mul_left 2 hle)
  unfold fsP fsQ
  omega
 by_cases hy₀:wt (fsP slots) F≤1
 case neg=>
  have hx:(1:ℚ)≤wt (fsQ slots) F:=by exact_mod_cast (show 1≤wt (fsQ slots) F by omega)
  have hy:(2:ℚ)≤wt (fsP slots) F:=by exact_mod_cast (show 2≤wt (fsP slots) F by omega)
  have hm:=pvb u hs ht (lt_of_not_ge hy₀) hz
  have hn':(Δ.card:ℚ)≤1300000000000000:=by exact_mod_cast hm
  linarith only[hx,hy,ha0,hb0,hn']
 obtain⟨q,hq,hx,hy,ha,hb,hc⟩:=pu1 hn ht hy₀ hz
 have hu:=ha.trans ht.a
 by_cases h₀:wt (fsP slots) F=0
 · have hv:=hb.trans ht.b
   have hv₀:degreeOf 1 q=0:=Nat.eq_zero_of_le_zero (hy.trans h₀.le)
   have hu₀:=(a6I.h5p q).trans (hx.trans ht.x)
   by_cases h₁:wt (fsT slots 1) F=0
   · have hE:a6I.a8L q≤35000:=by unfold a6I.a8L a6J.a6M.p;omega
     have h₂:=u.h5F hs hq hu₀ hv₀ (hu.trans_lt Dp) hE Dp Dp hc
     have hm:(Δ.card:ℚ)≤2300000:=by exact_mod_cast (show Δ.card≤2300000 by omega)
     by_cases hne:Δ.Nonempty
     · have h₃:(1:ℚ)≤wt (fsT slots 0) F:=by
        have ha':1≤wt (fsT slots 0) F:=by
         by_contra! h
         rw[fy9] at h h₁
         exact hnf hne ⟨Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h),h₁⟩
        exact_mod_cast ha'
       linarith only[hm,hx0,hy0,h₃,hb0]
     rw[Finset.not_nonempty_iff_eq_empty.mp hne,card_empty,Nat.cast_zero]
     positivity
   have hE:a6I.a8L q≤80000000000:=by unfold a6I.a8L a6J.a6M.p;omega
   have h₂:=u.h5F hs hq hu₀ hv₀ (hu.trans_lt Dp) hE Dp Dp hc
   have hm:(Δ.card:ℚ)≤5100000000000:=by exact_mod_cast (show Δ.card≤5100000000000 by omega)
   have hb':(1:ℚ)≤wt (fsT slots 1) F:=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h₁
   linarith only[hm,hx0,hy0,ha0,hb']
 have hx':(1:ℚ)≤wt (fsQ slots) F:=by exact_mod_cast (show 1≤wt (fsQ slots) F by omega)
 have hy':(1:ℚ)≤wt (fsP slots) F:=by exact_mod_cast (show 1≤wt (fsP slots) F by omega)
 suffices Δ.card≤617000000000000 by
  have hm:(Δ.card:ℚ)≤617000000000000:=by exact_mod_cast this
  linarith only[hm,hx',hy',ha0,hb0]
 by_cases h3:wt (fsQ slots) F≤3
 · have hv:=hb.trans (ht.b₁ (Nat.pos_of_ne_zero h₀))
   refine(u.h5w hs (E:=63921230000) Dp hq
    (hu.trans_lt Dp) (hx.trans h3) (hy.trans hy₀) ?_ hc).trans Dp
   unfold a6I.a8L a6J.a6M.p
   omega
 obtain⟨hx₁,hb₁,ha₁,_⟩:=(ht.rate (Nat.pos_of_ne_zero h₀)).resolve_left h3
 have pk:baE.gip.Agreement g w Γ (B.natDegree-a):=
  ⟨r,B,V,J,a,u.toChord,u.akt,by have:=u.lower;omega⟩
 have ha':=ha.trans ha₁
 have hb':=Nat.eq_zero_of_le_zero (hb.trans hb₁.le)
 have hw:=(a6I.h5p q).trans (hx.trans hx₁)
 by_cases hl:degreeOf 1 q=0
 · exact(baE.gip.pvv.scalar u hs hq hw hl ha' (hb'.le.trans Dp) hc).trans Dp
 exact(baE.gip.pvv.active u pk (by have:=u.upper;omega) hs hw
  (by omega) ha' hb' hc).trans Dp
end ahk.Geo.f2k
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.f2k f8Q
open scoped Classical
variable{N:Net Ω (Fin 5)}{G C M:ℕ}{E z:ℚ}{rows:aeP (value M)}
variable{g J:a5j}{w:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}
variable{r:I→K}{B₁ V₁:Polynomial K}{a:ℕ}{F:R}
local notation "unitC" => baw.avW.factor
variable[iρ:bpB]
theorem pq8(y:ℚ)(hp:60/100≤y)
  (b:pqM N (z*unitC C) G C)
  (u:a6I.Input r g Γ B₁ V₁ J a w)(sel:Assignment N C z g w Γ cut)
  (hs:Δ⊆Γ)(hc:∀v∈Δ,cut v∈A₀)
  (hr:ahk.Geo.f2k.Roots A₀ φ)(he:∀P∈A₀,f2k.lGN N (z*unitC C) P)
  (hm:∀P∈A₀, ¬ Fixed (φ P)):
  (Δ.card:ℚ)/f8Q.scale≤y*pq5 (∏P∈A₀,φ P):=by
 have hnf:Δ.Nonempty→ ¬ Fixed (∏P∈A₀,φ P):=by
  rintro ⟨v,hv⟩ hfix
  obtain⟨W,hW⟩:=Finset.dvd_prod_of_mem φ (hc v hv)
  have hne:=hr.pq7
  rw[hW] at hne
  have hf:=(hr.prime (cut v) (hc v hv)).ne_zero
  have hw:=right_ne_zero_of_mul hne
  unfold ahk.Geo.Fixed at hfix
  rw[hW,MvPolynomial.degreeOf_mul_eq hf hw,MvPolynomial.degreeOf_mul_eq hf hw] at hfix
  exact hm _ (hc v hv) ⟨by omega,by omega⟩
 have h:=pq4 u hs hr.pq7 (pqU hr he b hm) (sel.product hs hc hr) hnf
 apply(div_le_iff₀ (show 0<f8Q.scale by norm_num[f8Q.scale])).mpr
 unfold f8Q.scale
 linarith only[h,mul_le_mul_of_nonneg_right hp (pq6 (∏P∈A₀,φ P))]
end ahk.Certificate.a9e.Section
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.Section
variable[iρ:bpB]
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.f2k
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable{N:Net Ω (Fin 5)}{G C M d b₁:ℕ}{E z b t:ℚ}{rows:aeP (value M)}
variable{g J:a5j}{w:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}{P:Ideal R}
variable{r:I→K}{B₁ V₁:Polynomial K}{a:ℕ}{F:R}
local notation "unitC" => baw.avW.factor
local notation "whole" => AlgHom.id Ω R
def pqG:ℚ:=20*f8Q.Frame.ps2*f8Q.Frame.ps4*f8Q.V
def psI(b₁:ℕ)(E:ℚ)(P:Ideal R)(d:ℕ):=
 ps3 P d/(pqG*E^(5-d-b₁))
theorem psL:0<pqG:=by
 rcases iρ with ⟨i⟩
 fin_cases i<;>norm_num[bpB.b,bpB.tail,pqG,f8Q.Frame.ps2,f8Q.Frame.ps4,f8Q.V]
theorem pun(he:0<E):0≤psI b₁ E P d:=
 div_nonneg (pwA ..) (mul_pos psL (pow_pos he _)).le
theorem pwE:(fzb 5 baw.avW.baD.hHK:ℚ)=pqG*88024^5:=by
 rcases iρ with ⟨i⟩
 fin_cases i<;>norm_num[bpB.b,bpB.tail,fzb,Nat.factorial,Fin.prod_univ_two,pqG,f8Q.Frame.ps2,f8Q.Frame.ps4,f8Q.V,baw.avW.baD.hHK]
theorem puo(hs:kCp G C E)(hd:d+b₁≤5):
  psI b₁ E P d*(fzb 5 baw.avW.baD.hHK:ℚ)/(unitC C)^(5-d)*puv b₁ G C d =
   deg P ptF:=by
 rw[psI,ps3,puv,pwE,baw.avW.factor]
 push_cast
 rw[hs.ratio,mul_pow,mul_pow]
 have hc:=hs.pos
 have he:=hs.aaS
 have hm:=psL
 have he₁:(C:ℚ)^(5-d)=C^b₁*C^(5-d-b₁):=
  by rw[←pow_add,show b₁+(5-d-b₁)=5-d by omega]
 have he₂:(88024:ℚ)^5=88024^d*88024^(5-d):=
  by rw[←pow_add,show d+(5-d)=5 by omega]
 rw[he₁,he₂]
 field_simp
def pum(E:ℚ)(P:Ideal R):=psI (psD P) E P 4
theorem puc.pul(h:puc N C z P)(ss:hEY N G C E rows)(hd:dim P=4)
  (hb:z≤b)(a:ℚ):
  boa N whole ptF (unitC C) (fzb 5 baw.avW.baD.hHK) 5 P b (pum E P) 4 (fun _=>a):=by
 have hv:4+psD P≤5:=by unfold psD;split<;>decide
 have hp:Nonempty (pud N whole P 5 (puv (psD P) G C 4)):=by
  unfold psD
  split
  · obtain⟨Q,_⟩:=ss.weights.pwG (π:=whole) (pwJ ..) h.prime (by assumption) hd
     (n:=5) (r:=0) rfl rfl
    simp only[puv,show 5-4-1=0 from rfl,pow_zero,pow_one,mul_one]
    exact⟨Q⟩
  letI:=h.prime.comap whole
  refine pwD (u:=univ) (pwJ ..) h.prime ss.weights.valid
   (pwM _ _) (fun i _=>ss.weights.high i)
   (by change dim P≤_;simp[hd]) (r:=0) rfl (Fintype.card_fin _) ?_
  change pwF N.w univ*G^((univ:Finset (Fin 5)).card-dim P)≤_
  simp[pwF,hd,puv]
 refine⟨hd,pun ss.scale.aaS,⟨_,hp,(puo ss.scale hv).le⟩,?_,?_⟩
 · have ht:=h.small
   rw[hd,puh] at ht
   exact ht.trans hb
 intro J hj hJ hu
 have:=hHz hj hJ h.prime.ne_top
 omega
theorem pwI(hf:F≠0)(hd:dim (Ideal.span {F})=4):
  pq5 F≤ps3 (Ideal.span {F}) 4/pqG:=by
 have hs:dWq ptF (baw.baA.aDf slots F) F:=
  fyD slots (D:=88024) (m:=14448) (by decide) _ hf
 have he:baA.agx slots ptF 4 F=deg (Ideal.span {F}) ptF:=by
  unfold baA.agx deg mixed
  rw[hd,hs.symbol (n:=4) (pwH slots Ω baw.avW.baD.hHK) (hFj ..)
   (fyP ..) (by rw[pwB];decide)]
 have hu:=pwO (E:=slots) baw.avW.baD.hHK hf
 rw[baA.normalized,pwE,he,pwN] at hu
 have hn:=pvx (wt (fsQ slots) F) (wt (fsP slots) F)
 rcases iρ with ⟨i⟩
 fin_cases i<;>norm_num[bpB.b,bpB.tail,pq5,ps3,owe,baw.avW.baD.hHK,pqG,f8Q.Frame.ps2,f8Q.Frame.ps4,f8Q.V] at hu ⊢
 all_goals linarith only[hu,hn,Nat.cast_nonneg (α:=ℚ) (wt (fsT slots 0) F),
   Nat.cast_nonneg (α:=ℚ) (wt (fsT slots 1) F)]
theorem pwK(hs:ahk.Geo.f2k.Roots A₀ φ):
  pq5 (∏P∈A₀,φ P)= ∑P∈A₀,pq5 (φ P):=by
 induction A₀ using Finset.induction_on with
 | empty=>
  simp[pq5,owe,pvw,wt,MvPolynomial.support_one,fsQ,fsP,fsT]
 | @insert a s ha ih=>
  have hr:=hs.sub (subset_insert a s)
  have hn:=(hs.prime a (mem_insert_self _ _)).ne_zero
  rw[prod_insert ha,sum_insert ha,←ih hr]
  simp only[pq5,owe,pvw,wt,
   bcA _ (bcs slots) hn hr.pq7,
   bcA _ (bcr slots) hn hr.pq7,
   bcA _ (fy8 slots 0) hn hr.pq7,
   bcA _ (fy8 slots 1) hn hr.pq7,Nat.cast_add]
  ring
theorem pwC(hs:ahk.Geo.f2k.Roots A₀ φ)(he:∀P∈A₀,f2k.lGN N t P)
  (th:pqM N t G C)(hh:0<E)(hr:E≤20)
  (r:ℚ)(h0:0≤r)(h1:r≤1)
  (hn:1/20<r→ ∀P∈A₀, ¬ Fixed (φ P)):
  r*pq5 (∏P∈A₀,φ P)≤ ∑P∈A₀,pum E P:=by
 rw[pwK hs,mul_sum]
 refine sum_le_sum fun P hP=> ?_
 have hsp:=hs.span P hP
 have hdim:=(he P hP).2.1
 have hl:pq5 (φ P)≤ps3 P 4/pqG:=by
  rw[hsp] at hdim
  have hi:=pwI (hs.prime P hP).ne_zero hdim
  rwa[←hsp] at hi
 have hg:0≤pq5 (φ P):=pq6 _
 rw[pum,psI,psD]
 split
 · simp only[show 5-4-1=0 from rfl,pow_zero,mul_one]
   simpa only[one_mul] using (mul_le_mul_of_nonneg_right h1 hg).trans (by simpa only[one_mul] using hl:1*pq5 (φ P)≤_)
 rename_i hL
 have hr':r≤1/20:=by
  by_contra! h
  have hm:=hn h P hP
  have hu:=pqP (he P hP) th hsp
  have hv (i:Fin 5) (hd:degreeOf i (φ P)≠0):pderiv i (φ P)∉P:=by
   have hi:=pwL hu hd
   intro hq
   have hdv:φ P∣pderiv i (φ P):=by
    apply Ideal.mem_span_singleton.mp
    rwa[←hsp]
   exact(kfc hi).not_ge (MvPolynomial.totalDegree_le_of_dvd_of_isDomain hdv hi)
  apply hL
  have hz:φ P∈P:=by
   have hi:φ P∈Ideal.span ({φ P}:Set R):=Ideal.subset_span (Set.mem_singleton _)
   rwa[←hsp] at hi
  refine⟨φ P,hz,?_⟩
  by_cases h₃:degreeOf 3 (φ P)=0
  · exact .inr (hv 4 (fun h₄=>hm ⟨h₃,h₄⟩))
  exact .inl (hv 3 h₃)
 rw[show 5-4-0=1 from rfl,pow_one,←div_div]
 apply(le_div_iff₀ hh).mpr
 have hlt:=mul_le_mul hr' hr hh.le (by norm_num)
 linarith only[hl,hg,mul_le_mul_of_nonneg_right hlt hg]
end ahk.Certificate.a9e.Section
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.f8Q.Frame
variable[iρ:bpB](d:Frame)
def puF:=Section.pqG*d.slope^3/(last*start*mid*d.cut)/scale
def puD:=Section.pqG*d.slope^2*710000000/(d.cut-last)/scale
def pqH:=max d.puF (2*d.puD)
def pqF:=d.pqH*(d.mass-d.gate)/d.mass
def pqJ:=max (d.coeff*Section.pqG*d.slope/scale/(d.gate-d.stop))
  ((95/100-d.pqF)*(d.mass-d.stop)/(d.mass-d.gate))
def pqL:=d.pqJ*(d.mass-d.gate)/(d.mass-d.stop)
def pqI:=d.pqF+d.pqL
def pt9:=Section.pqG*d.slope^3*d.aax start/((mid-start)*(d.cut-start))
def puE:=Section.pqG*d.slope^3*d.aax last/((start-last)*(mid-last)*(d.cut-last))
def pqW:=
 d.pqH*d.aax 0+d.pqJ*d.aax d.stop+d.pt4 d.pt9+33/1000
def pqK:Prop:=
 0<d.slope∧d.slope≤20∧mid<d.stop∧d.stop<d.cut∧d.gate<d.mass ∧
 95/100≤d.pqI∧d.upper≤8100/200∧d.slope≤15600/1000 ∧
 d.pt9<11*p∧61/10*d.puE≤33/1000*scale ∧
 Section.pqG*d.slope^2*(1673/10000) ≤
  40000000*(d.mass-d.gate+1673/10000*(d.gate-d.stop))*(d.gate-d.stop)
instance:Decidable d.pqK:=by unfold pqK;infer_instance
variable{d}
theorem pqx(s:d.pqK):
  f8Q.last<d.cut∧d.cut<d.gate∧d.stop<d.gate∧0<d.stop∧0<d.gate:=by
 obtain⟨_,_,hm,hs,_⟩:=s
 unfold cut at *
 exact⟨puB.trans (hm.trans hs),by linarith,by linarith,puC.trans (puB.trans hm),
  by linarith only[hm,hs,puC,puB]⟩
theorem pqC(s:d.pqK):
  Section.pqG*d.slope^3/(f8Q.last*f8Q.start*f8Q.mid*d.gate)≤d.pqH*scale:=by
 obtain⟨h₁,h₂,_,_,_⟩:=pqx s
 have hc:=puC.trans h₁
 have he:=s.1
 have hh:=Section.psL
 have ht:0<f8Q.last*f8Q.start*f8Q.mid:=
  by norm_num[f8Q.last,f8Q.start,f8Q.mid]
 have hm:=mul_le_mul_of_nonneg_right (le_max_left d.puF (2*d.puD)) gj8.le
 rw[puF,div_mul_cancel₀ _ gj8.ne'] at hm
 exact le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
  (mul_le_mul_of_nonneg_left h₂.le ht.le)) hm
theorem pqs(s:d.pqK):
  2*(Section.pqG*d.slope^2*710000000/(d.gate-f8Q.last))≤d.pqH*scale:=by
 obtain⟨h₁,h₂,_,_,_⟩:=pqx s
 have hh:=Section.psL
 have hm:=mul_le_mul_of_nonneg_right (le_max_right d.puF (2*d.puD)) gj8.le
 rw[puD,mul_assoc,div_mul_cancel₀ _ gj8.ne'] at hm
 exact le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
  (sub_pos.mpr h₁) (by linarith only[h₂])) (by norm_num)) hm
theorem pqE(s:d.pqK):
  0≤d.pqJ ∧
  371882391*(Section.pqG*d.slope)≤d.pqJ*scale*(d.gate-d.stop) ∧
  6700000*(Section.pqG*d.slope^2)≤d.pqJ*scale*(d.gate-d.stop):=by
 have hg:=sub_pos.mpr (pqx s).2.2.1
 have he:=s.1
 have hs:=gj8
 have hh:=Section.psL
 have hu:d.coeff*Section.pqG*d.slope/scale/(d.gate-d.stop)≤d.pqJ:=le_max_left _ _
 have hc:371882391≤d.coeff:=le_max_left _ _
 have hc':6700000*d.slope≤d.coeff:=le_max_right _ _
 have hv:0<d.coeff:=by linarith only[hc]
 refine⟨le_trans (by positivity) hu,?_⟩
 have hw:=(div_le_iff₀ hs).mp ((div_le_iff₀ hg).mp hu)
 constructor
 · linarith only[hw,mul_le_mul_of_nonneg_right hc (mul_pos hh he).le]
 linarith only[hw,mul_le_mul_of_nonneg_right hc' (mul_pos hh he).le]
theorem pqp(s:d.pqK):
  d.pqH*scale*(1673/10000)≤d.pqH*d.aax 0*scale*(d.mass-d.gate+1673/10000*d.gate):=by
 have hm:=sub_pos.mpr s.2.2.2.2.1
 have hg:=(pqx s).2.2.2.2
 have hb:0<d.mass-d.gate+1673/10000*d.gate:=by positivity
 unfold aax mdH
 rw[sub_zero]
 exact le_of_eq (by field_simp)
theorem pqq(s:d.pqK):
  d.pqJ*(1673/10000)≤d.pqJ*d.aax d.stop*
   (d.mass-d.gate+1673/10000*(d.gate-d.stop)):=by
 have hm:=sub_pos.mpr s.2.2.2.2.1
 have hg:=sub_pos.mpr (pqx s).2.2.1
 have hb:0<d.mass-d.gate+1673/10000*(d.gate-d.stop):=by positivity
 unfold aax mdH
 exact le_of_eq (by rw[mul_assoc,div_mul_cancel₀ _ hb.ne'])
theorem pqv{M E:ℕ}{i j:Bin}(s:(nU6 M E i j).pqK):
  (nU6 M E i j).mass<value M:=by
 have h:=(pqx s).2.2.2.2.trans s.2.2.2.2.1
 cases M with
 | zero=>norm_num[nU6,value,rat] at h
 | succ m=>norm_num[nU6,value,rat];linarith
end ahk.Certificate.a9e.f8Q.Frame
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.Section
variable[iρ:bpB]
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable{N:Net Ω (Fin 5)}{G C M d b₁:ℕ}{E z b t:ℚ}{rows:aeP (value M)}
variable{g J:a5j}{w:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}{P:Ideal R}
variable{r:I→K}{B₁ V₁:Polynomial K}  {F:R}
local notation "unitC" => baw.avW.factor
local notation "whole" => AlgHom.id Ω R
variable{a τ m₀:ℚ}{I₀:Finset (Ideal R)}{ω:Ideal R→ℚ}
theorem pua.pux(hl:pua N C z P d τ)(hs:kCp G C E)(hd:d+b₁≤5)
  (hq:Nonempty (pud N whole P 5 (puv b₁ G C d)))(a:ℚ):
  boa N whole ptF (unitC C) (fzb 5 baw.avW.baD.hHK) 5 P (fRZ d) (psI b₁ E P d) d
   (aS6 z τ a):=by
 refine⟨hl.psC,pun hs.aaS,⟨_,hq,(puo hs hd).le⟩,hl.top,?_⟩
 intro J hj hJ hu
 have hv:=hl.above J hj hJ hu
 have hd':=hHz hj hJ hl.prime.ne_top
 have hv':1≤dim J:=by omega
 change aS6 z τ a (dim J)≤age N C J
 have he:aS6 z τ a (dim J)=aS6 z τ 0 (dim J):=by interval_cases he:dim J<;>rfl
 rw[he];exact hv
def pup(z E:ℚ)(P:Ideal R)(d:ℕ)(x:ℚ):=
 (if d=0 then 1 else 1/2:ℚ)*(psI 2 E P d*puz z d x)
theorem pur(hz:median<z)(he:0<E)(ht:median≤τ):0≤pup z E P d τ:=by
 have hh:=mul_nonneg (pun (b₁:=2) (P:=P) (d:=d) he) (puA hz ht d).le
 unfold pup
 split<;>exact mul_nonneg (by norm_num) hh
theorem puq(hz:median<z)(he:0<E)(hd:d≤1)(ht:median≤τ)(hu:τ≤z)
  (ha:z<a):a*pup z E P d τ ≤
   arh a (fRZ d) (aS6 z τ a) (psI 2 E P d) d 5:=by
 rw[←puy hz (by omega) hu ha,pup, ←mul_assoc]
 refine mul_le_mul_of_nonneg_right ?_
  (mul_nonneg (pun he) (puA hz ht _).le)
 have hx:2*hGU≤z:=by
  exact(show 2*hGU≤ median by norm_num[hGU,median,value,rat]).trans hz.le
 interval_cases d<;>simp[fRZ]<;>linarith
theorem puk(ss:hEY N G C E rows)(hz:median<z)
  (hm:z< m₀)(hu:m₀<value M)
  (hp:∀i∈I₀,puc N C z i)
  (hl:∀i∈I₀,dim i≠4→dim i≤1∧dQI i∧pua N C z i (dim i) (ω i)):
  (m₀-z+1673/10000*z) *
   ((∑i∈I₀,if dim i=4 then 0 else pup z E i (dim i) (ω i)) +
   ((m₀-z)/m₀)*∑i∈I₀,if dim i=4 then pum E i else 0)≤1673/10000:=by
 have hb:z≤z:=le_rfl
 have hpos:0<z:=pus.trans (ajc.trans (pui.trans hz))
 refine Focus.puj (L:=id) (U:=I₀) (b₀:=z)
  (z:=fun i=>if dim i=4 then z else fRZ (dim i))
  (q:=fun i=>if dim i=4 then pum E i else psI 2 E i (dim i))
  (k:=dim)
  (y₀:=fun i a j=>if dim i=4 then a else aS6 z (ω i) a j)
  (ℓ:=fun i=>if dim i=4 then 0 else pup z E i (dim i) (ω i))
  (fun i=>if dim i=4 then pum E i else 0) ss.five
  (fun i hi j hj=>(hp i hi).antichain (hp j hj)) ?_ ?_ ?_ ?_ ?_
  (hpos.le.trans hb) ?_ ?_ hm hu ?_
 · intro a ha i hi
   by_cases hd:dim i=4
   · simp only[hd,ite_true]
     exact(hp i hi).pul ss hd le_rfl a
   simp only[if_neg hd]
   obtain⟨hn,hq,ht⟩:=hl i hi hd
   exact ht.pux ss.scale (by omega) (ht.both ss.weights (by omega) hq) a
 · intro a ha i hi j hj hk
   by_cases hd:dim i=4
   · simpa only[hd,ite_true] using ha.le
   simp only[if_neg hd]
   obtain⟨hn,hq,ht⟩:=hl i hi hd
   exact aL8 hz (by omega) ht.lower (hb.trans_lt ha) j hj hk
 · intro a _ i _;split<;>exact le_rfl
 · intro a ha i hi j hj hk hx
   by_cases hd:dim i=4
   · omega
   simp only[if_neg hd]
   exact(under hz (hl i hi hd).2.2.upper j hx).trans hb
 · intro i hi
   split
   · exact⟨hpos.le.trans hb,le_rfl⟩
   rename_i hd
   have he:=(hl i hi hd).1
   refine⟨?_,(puu hz (by omega)).trans hb⟩
   rcases he.eq_or_lt with h|h
   · rw[h];exact pus.le
   rw[show dim i=0 by omega];exact le_rfl
 · intro i hi;split
   · exact le_rfl
   rename_i hd
   exact pur hz ss.scale.aaS (hl i hi hd).2.2.lower
 · intro i _;split
   · exact pun ss.scale.aaS
   exact le_rfl
 intro a ha i hi
 by_cases hd:dim i=4
 · simp only[hd,ite_true,mul_zero,zero_add]
   simp[arh,mul_comm]
 simp only[if_neg hd,mul_zero,add_zero]
 obtain⟨hn,_,ht⟩:=hl i hi hd
 exact puq hz ss.scale.aaS hn ht.lower ht.upper (hb.trans_lt ha)
end ahk.Certificate.a9e.Section
end
noncomputable section
namespace ahk.Certificate.a9e.Section
variable[iρ:bpB]
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable{N:Net Ω (Fin 5)}{G C M d b₁:ℕ}{E z b t:ℚ}{rows:aeP (value M)}
variable{g J:a5j}{w:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}{P:Ideal R}
variable{r:I→K}{B₁ V₁:Polynomial K}{a:ℕ}{F:R}
local notation "unitC" => baw.avW.factor
local notation "whole" => AlgHom.id Ω R
variable{I₀ J₀:Finset (Ideal R)}{m₀ τ:ℚ}
theorem adJ.pue(hf:adJ N C z τ P)(ss:hEY N G C E rows)(a:ℚ):
  boa N whole ptF (unitC C) (fzb 5 baw.avW.baD.hHK) 5 P τ (psI (psD P) E P 3)
   3 (puw z a):=by
 have hb:3+psD P≤5:=by unfold psD;split<;>decide
 have hq:Nonempty (pud N whole P 5 (puv (psD P) G C 3)):=by
  unfold psD
  split
  · exact hf.puf ss.weights (by assumption)
  exact hf.pug ss.weights
 refine⟨hf.psC,pun ss.scale.aaS,⟨_,hq,(puo ss.scale hb).le⟩,hf.a4b,?_⟩
 intro J hj hJ hu
 have hd:=hHz hj hJ hf.prime.ne_top
 rw[hf.psC] at hd
 have he:dim J=4:=by omega
 rw[he]
 exact(hf.clear J hj hJ he).le
theorem naU(ss:hEY N G C E rows)(hs₀:0≤τ)(hs:τ≤z)
  (hm:z< m₀)(hu:m₀<value M)
  (h₃:∀i∈I₀,adJ N C z τ i)
  (h₄:∀i∈J₀,puc N C z i∧dim i=4):
  (m₀-z+1673/10000*(z-τ))*
   ((∑i∈I₀,psI (psD i) E i 3*(z-τ))+
   ((m₀-z)/(m₀-τ))*∑i∈J₀,pum E i)≤1673/10000:=by
 have hn:∀i∈I₀ ∪ J₀, ∀j∈I₀ ∪ J₀,i≤j→i=j:=by
  intro i hi j hj h
  rcases mem_union.mp hi with hi|hi<;>rcases mem_union.mp hj with hj|hj
  · exact hJX (h₃ i hi).prime (h₃ j hj).prime.ne_top h
     (by rw[(h₃ i hi).psC,(h₃ j hj).psC])
  · exact hJX (h₃ i hi).prime (h₄ j hj).1.prime.ne_top h
     (by rw[(h₃ i hi).psC,(h₄ j hj).2];decide)
  · by_contra hh
    obtain⟨hp,hd⟩:=h₄ i hi
    have ht:=hp.small
    rw[hd,puh] at ht
    exact ht.not_gt ((h₃ j hj).clear _ hp.prime (lt_of_le_of_ne h hh) hd)
  exact(h₄ i hi).1.antichain (h₄ j hj).1 h
 have hd:Disjoint I₀ J₀:=by
  refine disjoint_left.mpr (fun i hi hj=> ?_)
  have:=(h₃ i hi).psC
  have:=(h₄ i hj).2
  omega
 have hh (i) (hi:i∈I₀ ∪ J₀) (h:i∉J₀):=h₃ i ((mem_union.mp hi).resolve_right h)
 have nHK (u w:Ideal R→ℚ):
   (∑i∈I₀ ∪ J₀,if i∈J₀ then u i else w i) =
   (∑i∈I₀,w i) + ∑i∈J₀,u i:=by
  rw[sum_union hd]
  exact congrArg₂ (· + ·) (sum_congr rfl fun i hi=>if_neg (disjoint_left.mp hd hi))
   (sum_congr rfl fun i hi=>if_pos hi)
 have hv:=Focus.offset (L:=id) (U:=I₀ ∪ J₀) (b₀:=z) (x₀:=τ)
  (z:=fun i=>if i∈J₀ then z else τ)
  (q:=fun i=>if i∈J₀ then pum E i else psI (psD i) E i 3)
  (k:=fun i=>if i∈J₀ then 4 else 3)
  (y₀:=fun i a j=>if i∈J₀ then a else puw z a j)
  (ℓ:=fun i=>if i∈J₀ then 0 else psI (psD i) E i 3*(z-τ))
  (fun i=>if i∈J₀ then pum E i else 0) ss.five hn
  (by
   intro a ha i hi
   by_cases hj:i∈J₀
   · simp only[if_pos hj]
     exact(h₄ i hj).1.pul ss (h₄ i hj).2 le_rfl a
   simp only[if_neg hj]
   exact(hh i hi hj).pue ss a)
  (by
   intro a ha i hi j hj hk
   split
   · exact ha.le
   unfold puw
   split
   · exact hs
   exact hs.trans ha.le)
  (by intro a _ i _;split<;>exact le_rfl)
  (by
   intro a ha i hi j hj hk hx
   split<;>rename_i hv
   · rw[if_pos hv] at hk
     omega
   rw[if_neg hv] at hk
   rw[show j=3 by omega]
   rfl)
  (by intro i _;split<;>simp[*])
  hs₀ hs
  (by intro i _;split;exact le_rfl;exact mul_nonneg (pun ss.scale.aaS) (sub_nonneg.mpr hs))
  (by intro i _;split;exact pun ss.scale.aaS;exact le_rfl)
  hm hu (by
   intro a ha i _
   by_cases hj:i∈J₀<;>simp[hj,puw,arh,min_eq_right ha.le]<;>exact le_of_eq (by ring))
 rw[nHK (fun _=>0) (fun i=>psI (psD i) E i 3*(z-τ)),
  nHK (pum E) (fun _=>0),sum_const_zero,sum_const_zero,zero_add,add_zero] at hv
 exact hv
end ahk.Certificate.a9e.Section
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.Section
variable[iρ:bpB]
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable{N:Net Ω (Fin 5)}{G C M d b₁:ℕ}{E z b t:ℚ}{rows:aeP (value M)}
variable{g:a5j}{w:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}{J P:Ideal R}
variable{r:I→K}{B₁ V₁:Polynomial K}{a:ℕ}{F:R}
local notation "unitC" => baw.avW.factor
local notation "whole" => AlgHom.id Ω R
theorem ptg : ptF = «Y» * S^4000000 * T^bpB.b := by
 rw[←pw2]
 change ba8 slots Ω 88024 28896 _=_
 congr 1
 funext i;fin_cases i<;>rfl
theorem pw4(hp:P.IsPrime):1≤deg P ptF:=by
 have hh:0<deg P ptF:=pta hp.ne_top (hFj ..) (pwH slots Ω baw.avW.baD.hHK)
 unfold deg mixed at hh ⊢
 have hcast:(0:ℤ)<symbol P (List.replicate (dim P) ptF):=by exact_mod_cast hh
 exact_mod_cast (show(1:ℤ)≤ symbol P (List.replicate (dim P) ptF) by omega)
theorem pwV(hp:dim P=1):
  ps3 P 1=hGH P+f8Q.Frame.ps2*gdJ P+f8Q.Frame.ps4*hGL P:=by
 have h₀:hEW ([]:List System):=by simp[hEW]
 rw[ps3,deg,hp,List.replicate_succ,List.replicate_zero,ptg,
  pto h₀ hp.le (hDM.mul (geD.pow _)) hGD,
  pto h₀ hp.le hDM geD]
 unfold hGH gdJ hGL f8Q.Frame.ps2 f8Q.Frame.ps4
 push_cast;ring
variable{i₁ j₁:Bin}{τ x m₀ b₀:ℚ}
theorem pwX(hp:dim P=1)(hn:median≤τ)(hz:median<z):
  hGV P τ≤710000000/(z-hGU)*(ps3 P 1*puz z 1 τ):=by
 have h₁:0≤gdJ P:=ggN hp.le
 have h₂:0≤hGL P:=gdM (l:=[T]) (by simpa[hEW] using hGD) hp.le
 have he:171/20000≤hG2 τ:=by
  unfold hG2
  norm_num[median,hGU,value,rat] at hn ⊢
  linarith
 have hu:=mul_le_mul_of_nonneg_right he h₁
 have hv:=mul_le_mul_of_nonneg_right he h₂
 unfold hGV
 rw[pwV hp]
 change _≤_*(_*((hHU-hGU)*hG2 τ*(z-hGU)))
 rw[←mul_assoc _ _ (z-hGU),←mul_assoc _ _ (z-hGU)]
 have hpos:=sub_pos.mpr (ajc.trans (pui.trans hz))
 rw[mul_right_comm _ _ (z-hGU),div_mul_cancel₀ _ hpos.ne']
 rcases iρ with ⟨i⟩
 fin_cases i<;>norm_num[hGU,hHU,value,rat,f8Q.Frame.ps2,f8Q.Frame.ps4,bpB.b,bpB.tail]<;>linarith only[hu,hv,h₁,h₂]
theorem pw0(he:0<E)(hz:median<z)(hP:P.IsPrime)
  (hp:pqG*E^3/(hGU*hHU*median*z)≤b₀):
  1≤b₀*pup z E P 0 median:=by
 have hh:1≤ps3 P 0:=by simpa[ps3] using pw4 hP
 have hn:=psL
 have hd:=puA hz (le_refl median) 0
 have hv:0<b₀:=lt_of_lt_of_le (div_pos (mul_pos hn (pow_pos he _)) hd) hp
 rw[pup,ite_eq_left rfl,one_mul,psI,div_mul_eq_mul_div,←mul_div_assoc,
  le_div_iff₀ (by positivity),one_mul]
 have h₀:=(div_le_iff₀ hd).mp hp
 exact h₀.trans (mul_le_mul_of_nonneg_left (by simpa using (mul_le_mul_of_nonneg_right hh hd.le)) hv.le)
theorem pwZ(he:0<E)(hz:median<z)
  (hp:2*(pqG*E^2*710000000/(z-hGU))≤b₀)
  (hP:dim P=1)(ht:median≤τ):
  hGV P τ≤b₀*pup z E P 1 τ:=by
 apply(pwX hP ht hz).trans
 refine le_trans ?_ (mul_le_mul_of_nonneg_right hp (pur hz he ht))
 rw[pup,ite_eq_right (by decide:¬(1:ℕ)=0),psI]
 have hn:=psL
 have hd:=sub_pos.mpr (ajc.trans (pui.trans hz))
 exact le_of_eq (by norm_num;field_simp)
end ahk.Certificate.a9e.Section
end
noncomputable section
namespace ahk.Certificate.a9e.Section
variable[iρ:bpB]
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable{N:Net Ω (Fin 5)}{G C M d b₁:ℕ}{E z b t:ℚ}{rows:aeP (value M)}
variable{g J:a5j}{w₀:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}{P:Ideal R}
variable{r:I→K}{B₁ V₁:Polynomial K}{a:ℕ}{F:R}
local notation "unitC" => baw.avW.factor
local notation "whole" => AlgHom.id Ω R
variable{i₁ j₁:Bin}{τ x m₀ b₀:ℚ}
theorem Regular.pqw{p₁:ℚ}(q:Regular N C i₁ j₁ g w₀ Γ Δ cut)
  (ss:hEY N G C E rows)(hsTime:value i₁.stop<nUZ j₁)
  (hb₀:pqG*E^3/(hGU*hHU*median*nUZ j₁)≤b₀)
  (hb₁:2*(pqG*E^2*710000000/(nUZ j₁-hGU))≤b₀)
  (hm:nUZ j₁< m₀)(hu:m₀<value M)
  (hc:p₁*aae.scale≤b₀*((m₀-nUZ j₁)/m₀))
  (hmax:b₀*(1673/10000)≤x*aae.scale*(m₀-nUZ j₁+1673/10000*nUZ j₁)):
  ((pqB Γ cut).card:ℚ)+nX0 (hGd Δ cut)
   (fun i=>hE5 i₁ N C (hFq N C i₁ i)) +
   p₁*aae.scale*(∑i∈(divisors Γ cut).image cut,pum E i)≤x*aae.scale:=by
 have hz:median<nUZ j₁:=q.time.trans hsTime
 let picks₀:=(pqB Γ cut).image cut
 let picks₁:=nXY (hGd Δ cut)
 let t':=fun i=>hE5 i₁ N C (hFq N C i₁ i)
 let ω:=fun i=>if dim i=0 then median else t' i
 have hs (v) (hv:v∈pqB Γ cut):cut v=bhv g w₀ v:=by
  obtain⟨h,h'⟩:=mem_filter.mp hv
  exact hJX (q.has v h).prime (ptB g w₀ v).ne_top (q.pw1 v h)
   (by rw[h'];exact Nat.zero_le _)
 have hx (i) (hi:i∈picks₀):puc N C (nUZ j₁) i∧dim i=0∧dQI i:=by
  obtain⟨v,hv,rfl⟩:=mem_image.mp hi
  obtain⟨h,h'⟩:=mem_filter.mp hv
  exact⟨q.has v h,h',by rw[hs v hv];exact pw3 ..⟩
 have hy (i) (hi:i∈picks₁):puc N C (nUZ j₁) i∧dim i=1∧dQI i∧pua N C (nUZ j₁) i 1 (t' i):=by
  have hv:i∈hGd Δ cut:=(mem_filter.mp hi).1
  obtain⟨h₀,hd,hu,hc⟩:=q.kid hv
  have hb:=(mem_filter.mp hi).2
  unfold nX8 at hb
  have hi₁:dim i=1:=by omega
  have hline:Line i:=by
   rcases hc with hl|hl
   · exact hl.2
   have:=hl.2.size
   omega
  have hl:=(hFo N C i₁ i).hLi h₀ q.time hsTime.le hu
  rw[hi₁] at hl
  exact⟨h₀,hi₁,hline.asH,hl⟩
 have pick (i) (hi:i∈picks₀ ∪ picks₁):puc N C (nUZ j₁) i∧dim i≤1∧dQI i ∧
   pua N C (nUZ j₁) i (dim i) (ω i):=by
  dsimp only[ω]
  rcases mem_union.mp hi with h|h
  · obtain⟨hp,hd,hl⟩:=hx i h
    rw[ite_eq_left hd]
    exact⟨hp,by omega,hl,hp.hLi hz (by omega)⟩
  obtain⟨hp,hd,hl,ht⟩:=hy i h
  rw[hd,ite_eq_right (by decide:¬(1:ℕ)=0)]
  exact⟨hp,le_rfl,hl,ht⟩
 let divs:=(divisors Γ cut).image cut
 have hv (i) (hi:i∈divs):puc N C (nUZ j₁) i∧dim i=4:=by
  obtain⟨v,hv,rfl⟩:=mem_image.mp hi
  obtain⟨h,h'⟩:=mem_filter.mp hv
  exact⟨q.has v h,h'⟩
 have ha (i) (hi:i∈picks₀ ∪ picks₁):dim i≠4:=by
  have:=(pick i hi).2.1
  omega
 have hd:Disjoint (picks₀ ∪ picks₁) divs:=
  disjoint_left.mpr (fun i hi hj=>ha i hi (hv i hj).2)
 have hh:=puk (I₀:=(picks₀ ∪ picks₁) ∪ divs) (ω:=ω) ss hz hm hu
  (fun i hi=>(mem_union.mp hi).elim (fun h=>(pick i h).1) (fun h=>(hv i h).1))
  (fun i hi hn=>(pick i ((mem_union.mp hi).resolve_right (fun h=>hn (hv i h).2))).2)
 have nHK (u w:Ideal R→ℚ):
   (∑i∈(picks₀ ∪ picks₁) ∪ divs,if dim i=4 then u i else w i) =
   (∑i∈picks₀ ∪ picks₁,w i) + ∑i∈divs,u i:=by
  rw[sum_union hd]
  exact congrArg₂ (· + ·) (sum_congr rfl fun i hi=>if_neg (ha i hi))
   (sum_congr rfl fun i hi=>if_pos (hv i hi).2)
 rw[nHK (fun _=>0) (fun i=>pup (nUZ j₁) E i (dim i) (ω i)),
  nHK (pum E) (fun _=>0),sum_const_zero,sum_const_zero,zero_add,add_zero] at hh
 have hx':0<nUZ j₁:=pus.trans (ajc.trans (pui.trans hz))
 have hn:0≤b₀:=le_trans (div_nonneg (mul_nonneg psL.le (pow_nonneg ss.scale.aaS.le _))
  (puA hz (le_refl median) 0).le) hb₀
 have hb:b₀*((∑i∈picks₀ ∪ picks₁,pup (nUZ j₁) E i (dim i) (ω i))+
    ((m₀-nUZ j₁)/m₀)*∑i∈divs,pum E i)≤x*aae.scale:=by
  apply le_of_mul_le_mul_right _ (show 0< m₀-nUZ j₁+1673/10000*nUZ j₁ from
   add_pos (sub_pos.mpr hm) (by positivity))
  linarith only[hmax,mul_le_mul_of_nonneg_left hh hn]
 have hdis:Disjoint picks₀ picks₁:=by
  refine disjoint_left.mpr fun i hi hj=> ?_
  have h:=(hx i hi).2.1
  have h':=(hy i hj).2.1
  omega
 have hcard:picks₀.card=(pqB Γ cut).card:=by
  apply card_image_of_injOn
  intro i hi j hj he
  rw[hs i hi,hs j hj] at he
  exact bhw g w₀ he
 rw[mul_add,mul_sum,←mul_assoc] at hb
 refine le_trans (add_le_add ?_ (mul_le_mul_of_nonneg_right hc
  (sum_nonneg (s:=divs) (fun i _=>show 0≤pum E i from pun ss.scale.aaS)))) hb
 rw[sum_union hdis]
 refine add_le_add ?_ ?_
 · rw[←hcard,show(picks₀.card:ℚ)= ∑_∈picks₀,(1:ℚ) by simp]
   refine sum_le_sum fun i hi=> ?_
   have hd:=(hx i hi).2.1
   rw[show ω i=median by exact ite_eq_left hd,hd]
   exact pw0 ss.scale.aaS hz (hx i hi).1.prime hb₀
 unfold nX0
 refine sum_le_sum fun i hi=> ?_
 obtain⟨_,hd,_,hl⟩:=hy i hi
 rw[show ω i=t' i by exact ite_eq_right (by omega),hd]
 exact pwZ ss.scale.aaS hz hb₁ hd hl.lower
end ahk.Certificate.a9e.Section
end
noncomputable section
namespace ahk.Certificate.a9e.Section
variable[iρ:bpB]
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable{N:Net Ω (Fin 5)}{G C M d b₁:ℕ}{E z b t:ℚ}{rows:aeP (value M)}
variable{g J:a5j}{w₀:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}{P:Ideal R}
variable{r:I→K}{B₁ V₁:Polynomial K}{a:ℕ}{F:R}
local notation "unitC" => baw.avW.factor
local notation "whole" => AlgHom.id Ω R
variable{i₁ j₁:Bin}{τ x m₀ b₀:ℚ}
def psH(P:Ideal R):ℚ:=
 if psy P then 371882391*ps3 P 3 else 6700000*ps3 P 3
theorem Assignment.pqD(sel:Assignment N C (nUZ j₁) g w₀ Γ cut)
  (ss:hEY N G C E rows)(hg:value i₁.stop≤nUZ j₁)
  (hd:∀P:Ideal R,adJ N C (nUZ j₁) (value i₁.stop) P→(¬∃axis,Parent P axis) →
   ∀Δ⊆Γ,On g w₀ P Δ→(Δ.card:ℚ)≤psH P)
  (hm:nUZ j₁< m₀)(hu:m₀<value M)
  {u w:ℚ}(hp:0≤u)
  (hq:371882391*(pqG*E)≤u*aae.scale*(nUZ j₁-value i₁.stop))
  (hr:6700000*(pqG*E^2)≤u*aae.scale*(nUZ j₁-value i₁.stop))
  (hc:w≤u*((m₀-nUZ j₁)/(m₀-value i₁.stop)))
  (hx:u*(1673/10000)≤x*(m₀-nUZ j₁+1673/10000*(nUZ j₁-value i₁.stop))):
  ((dNL N C i₁ Γ cut).card:ℚ) +
   w*aae.scale*(∑i∈(Section.divisors Γ cut).image cut,pum E i)≤x*aae.scale:=by
 let B₀:=dNL N C i₁ Γ cut
 let R₀:=B₀.image (aSG N C i₁ cut)
 have hh (P) (hP:P∈R₀):adJ N C (nUZ j₁) (value i₁.stop) P∧ ¬∃axis,Parent P axis:=by
  obtain⟨z,hz,rfl⟩:=mem_image.mp hP
  obtain⟨hz,hne,hbad⟩:=mem_filter.mp hz
  have h₀:=hFo N C i₁ (cut z)
  obtain⟨hp,hd,hv⟩:=h₀.real hne
  refine⟨⟨hp,hd,hv,?_⟩,?_⟩
  · intro J hj hJ he
    have h:=(sel.has z hz).pure J hj (hJ.trans_le h₀.cover) (by omega)
    rw[he] at h
    exact h
  rintro ⟨axis,h⟩
  exact hbad (by rw[h.pwW];exact h)
 let V₀:=(Section.divisors Γ cut).image cut
 have hv (i) (hi:i∈V₀):puc N C (nUZ j₁) i∧dim i=4:=by
  obtain⟨v,hv,rfl⟩:=mem_image.mp hi
  obtain⟨h,h'⟩:=mem_filter.mp hv
  exact⟨sel.has v h,h'⟩
 have hh':=naU ss (by unfold value rat;positivity) hg hm hu (fun i hi=>(hh i hi).1) hv
 have hs:0≤aae.scale:=by norm_num[aae.scale]
 have he:u*aae.scale*((∑i∈R₀,psI (psD i) E i 3*(nUZ j₁-value i₁.stop))+
   ((m₀-nUZ j₁)/(m₀-value i₁.stop))*∑i∈V₀,pum E i)≤x*aae.scale:=by
  apply le_of_mul_le_mul_right _ (show 0< m₀-nUZ j₁+1673/10000*(nUZ j₁-value i₁.stop) from
   add_pos_of_pos_of_nonneg (sub_pos.mpr hm) (mul_nonneg (by norm_num) (sub_nonneg.mpr hg)))
  linarith only[mul_le_mul_of_nonneg_left hh' (mul_nonneg hp hs),mul_le_mul_of_nonneg_right hx hs]
 rw[mul_add,mul_sum] at he
 refine le_trans (add_le_add ?_ ?_) he
 swap
 ·
  rw[←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg (s:=V₀) (fun _ _=>pun ss.scale.aaS))
  linarith only[mul_le_mul_of_nonneg_right hc hs]
 rw[←pwY (I₀:=R₀) B₀ (aSG N C i₁ cut) (fun i hi=>mem_image_of_mem _ hi)]
 refine le_trans (b:=∑i∈R₀,psH i) (sum_le_sum ?_) (sum_le_sum ?_)
 ·
  intro P hP
  refine hd P (hh P hP).1 (hh P hP).2 _ ?_ ?_
  · exact fun _ hz=>(mem_filter.mp (hGb.mp hz).1).1
  intro z hz f hf
  obtain⟨hz,he⟩:=hGb.mp hz
  rw[←he] at hf
  exact sel.pw1 z (mem_filter.mp hz).1 ((hFo N C i₁ (cut z)).cover hf)
 let y:=u*aae.scale
 intro i hi
 rw[psI,div_mul_eq_mul_div (ps3 i 3),mul_div_assoc' y]
 apply(le_div_iff₀ (mul_pos psL (pow_pos ss.scale.aaS _))).mpr
 have ha:=pwA i 3
 have ht₁:=mul_le_mul_of_nonneg_left hq ha
 have ht₀:=mul_le_mul_of_nonneg_left hr ha
 by_cases hv':psy i <;>
  norm_num[psD,hv',psH,y]<;>linarith only[ht₁,ht₀]
end ahk.Certificate.a9e.Section
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.Section
variable[iρ:bpB]
open ahk.Geo
open baw baw.baA baw.avW abk.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open ahk.Dual (A B)
variable{axis:Bool}{d:ℕ}
variable{E z s r b a x:ℚ}
variable{μ:ℚ}{rows:aeP μ}
variable{k l:ℕ}
local notation "unitC" => baw.avW.factor
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
open ahk.Dual (Entry Family Phase dQA val)
open ahk.Certificate (Parameters)
variable{p:Parameters}{c:Phase}{D₁:dQA}
variable{ρ:Entry}
variable{tab:aeP (val p.mass)}
variable{κ:Type}{U₀:Finset κ}{M:κ→Ideal R}{ax:κ→Bool}
variable{w t count:κ→ℚ}{u:κ→Entry}{B₀:Finset κ}
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Certificate.Data
open dZX.dZY (dZ1)
variable{g:a5j}{w₀:K}{Γ:Finset K}{h:ℕ}{U₁:Submodule a6C.L dZ1}
variable{J₁:Ideal R}{Γ':Finset K}{τ:ℚ}
open ahk.Dual (ps8 Active Frame ps7 avX Curve θ)
variable{J₀ I₀:Finset (Ideal R)}{f:Ideal R→Finset K}
variable{t₀:Ideal R→ℚ}
variable{O₀:Finset (Ideal R)}{owner:Ideal R→Ideal R}{bag:Ideal R→Finset K}
variable{Q:aeH}{u₀:Ideal R→Entry}{cost extra:ℚ}
variable{cut:K→Ideal R}{z₀:K}{Δ Λ:Finset K}{M₀:Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable{j₀:Fin 5}{S₀:Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
open baw.nUE
theorem ptA(hp:P≠ ⊤)(hd:dim P=d):
  (14448/88024:ℚ)^d*deg P (standard (Fin 5) Ω)≤ps3 P d:=by
 have h:=ptb P (pti 14448 le_rfl)
 rw[hd] at h
 rw[div_pow,div_mul_eq_mul_div,ps3]
 exact div_le_div_of_nonneg_right h (by positivity)
theorem ptz(hp:P≠ ⊤)(hd:dim P=d):
  (14448/88024:ℚ)^d≤ps3 P d:=by
 let D:=standard (Fin 5) Ω
 have hh:0<deg P D:=pta hp (ptD ..) (ptC _ _)
 have h:1≤deg P D:=by
  unfold deg mixed at hh ⊢
  have hcast:(0:ℤ)<symbol P (List.replicate (dim P) D):=by exact_mod_cast hh
  exact_mod_cast (show(1:ℤ)≤ symbol P (List.replicate (dim P) D) by omega)
 exact le_trans (le_mul_of_one_le_right (by positivity) h) (ptA hp hd)
def ptq(U:System)(P:Ideal R)(d:ℕ):=
 mixed P (U::List.replicate d ptF)/88024^d
theorem psK(hp:P.IsPrime)(hd:dim P=d+1)(hs:gdy P 3)
  (he:geN∈P)(hm:P≤bhv g w₀ z₀):
  bb9*(14448/88024:ℚ)^d≤ptq T P d:=by
 let F:=ptx 3 (point g w₀ z₀)
 let H:=ptx 4 (point g w₀ z₀)
 have hn:F∉P:=hs _
 have hf:NZ P F:=fun x h=>(hp.mem_or_mem h).resolve_left hn
 have h₁:P⊔Ideal.span {F}≤bhv g w₀ z₀:=
  sup_le hm (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (pty _ _)))
 have h₂:=ptB g w₀ z₀
 obtain⟨D₀,h₀,_⟩:=Ideal.exists_minimalPrimes_le h₁
 have h₃:dim D₀+1=dim P:=MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hn h₀
 have h₄:dim (P⊔Ideal.span {F})=d:=
  le_antisymm (hf.aFO hd.le) (le_trans (by omega) (ptc h₀.le))
 have h₅:=ptz (show P⊔Ideal.span {F}≠ ⊤ from fun e=>h₂.ne_top (top_unique (e ▸ h₁))) h₄
 have hx:F^bb9-H∈P:=by
  let:CharP Ω bb9:=charP_of_injective_ringHom (algebraMap dVZ Ω).injective bb9
  unfold F H ptx
  rw[sub_pow_char,←map_pow,←(show point g w₀ z₀ 4=point g w₀ z₀ 3^bb9 from d0g g w₀ z₀),show ∀a b c:R,a-b-(c-b)=a-c by intros;ring]
  exact he
 have hh:H∈T:=by
  apply T.sub_mem
  · rw[ps9];exact Submodule.subset_span (by simp)
  exact Submodule.one_le.mpr hGD.1 (Submodule.mem_one.mpr ⟨point g w₀ z₀ 4,rfl⟩)
 have hv:=ptu hf (hEW.replicate (show amg ptF from hFj ..) d)
  (by simp[hd]) (show 0<bb9 by decide) hx hGD hh
 refine(mul_le_mul_of_nonneg_left h₅ (Nat.cast_nonneg bb9)).trans ?_
 rw[ps3,deg,h₄,←mul_div_assoc,ptq]
 exact div_le_div_of_nonneg_right hv (by positivity)
theorem pte(hu:amg U)(hv:amg V)(h:ptF=U*V^n)(hd:dim P=d+1):
  ((n:ℚ)/88024)*ptq V P d≤ps3 P (d+1):=by
 have hl:=hEW.replicate (show amg ptF from hFj ..) d
 have hv':n*mixed P (V::List.replicate d ptF)≤deg P ptF:=by
  rw[deg,hd,List.replicate_succ]
  conv_rhs=>arg 2;lhs;rw[h]
  rw[pto hl (by simp[hd]) hu hv]
  exact le_add_of_nonneg_left (gdM (hl.cons hu) (by simp[hd]))
 rw[ptq,ps3,pow_succ]
 convert div_le_div_of_nonneg_right hv' (show(0:ℚ)≤88024^d*88024 by positivity) using 1
 ring
theorem psE(hd:dim P=d+1):
  f8Q.Frame.ps4*ptq T P d≤ps3 P (d+1):=by
 have hh:=pte (hDM.mul (geD.pow _)) hGD ptg hd
 push_cast at hh
 exact hh
theorem ptp : ptF = «Y» * T^bpB.b * S^4000000 := by
 rw[ptg,mul_right_comm]
theorem psG(hp:P.IsPrime)(hd:dim P=3)(hs:gdy P 3):
  3*f8Q.Frame.ps2*ptq S P 2≤ps3 P 3 ∧
  2*f8Q.Frame.ps4*a7k P≤ptq S P 2:=by
 have hh:=ptd hp hd hs (hDM.mul (hGD.pow bpB.b)) 4000000
 rw[←ptp] at hh
 have hh':=hh.1
 have he:=hh.2
 have hw : mixed P [«Y»*T^bpB.b,«Y»*T^bpB.b,S] = mixed P [S,«Y»*T^bpB.b,«Y»*T^bpB.b] :=
  ptn ((hDS (hDM.mul (hGD.pow _)) geD).cons
   (hDM.mul (hGD.pow _))) hd.le
   (((List.Perm.swap S _ []).cons _).trans (List.Perm.swap S _ [_]))
 rw[hw,pth geD hDM hGD hd] at hh'
 have h₁:=gdM (I:=P) ((hDS hDM geD).cons hDM) hd.le
 have h₂:=gdM (I:=P) ((hDS geD hGD).cons hGD) hd.le
 rw[ps3,deg,hd,ptq,a7k,f8Q.Frame.ps2,f8Q.Frame.ps4]
 simp only[List.replicate_succ,List.replicate_zero]
 push_cast at hh' he
 rcases iρ with ⟨i⟩
 fin_cases i<;>constructor<;>norm_num[bpB.b,bpB.tail] at hh' he ⊢<;>linarith only[hh',he,h₁,h₂]
open ahk.Height
variable{v:K}
theorem ptE(i:Fin 5)(hi:i≠2)(y:Fin 5→Ω)(r:ℕ)(hr:r≤28896):
  ptx i y^r∈ptF:=by
 have hh:(j4Q Ω (MvPolynomial.X i:R))^r≤ptF:=by
  apply ptH
  intro n hn
  rw[ptF,fy4,ba8,MvPolynomial.mem_restrictSupport_iff,
   MvPolynomial.support_X_pow]
  intro m hm
  simp only[Finset.mem_coe,Finset.mem_singleton] at hm
  subst m
  let u:=Finsupp.single i n
  change u 0+u 1+u 2≤88024∧u 1+2*u 2≤28896∧_
  have h₀ (j:Fin 5):u j≤n:=by
   rw[show u=Finsupp.single i n from rfl,Finsupp.single_apply]
   split<;>omega
  have hz:u 2=0:=Finsupp.single_eq_of_ne hi.symm
  refine⟨by have:=h₀ 0;have:=h₀ 1;omega,by have:=h₀ 1;omega,?_⟩
  intro k
  fin_cases k
  · change u 3≤4000000;exact(h₀ _).trans (by omega)
  change u 4≤bpB.b;have hb:=bpB.range;exact(h₀ _).trans (by omega)
 refine hh (Submodule.pow_mem_pow _ ?_ r)
 refine Submodule.sub_mem _ (m7W _) ?_
 exact Submodule.one_le.mpr (m6V _).1 (Submodule.mem_one.mpr ⟨y i,rfl⟩)
theorem ptl(hp:P.IsPrime)(hd:dim P=2)(hz:P≤bhv g w₀ v):
  (28896*14448:ℚ)≤mixed P (List.replicate 2 ptF):=by
 obtain⟨i,hi,hn⟩:=ptG hp hd hz
 let F:=ptx i (point g w₀ v)
 have hf:NZ P F:=fun x h=>(hp.mem_or_mem h).resolve_left hn
 have h₁:P⊔Ideal.span {F}≤bhv g w₀ v:=
  sup_le hz (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (pty _ _)))
 have h₂:=ptB g w₀ v
 obtain⟨D₀,h₀,_⟩:=Ideal.exists_minimalPrimes_le h₁
 have h₃:dim D₀+1=dim P:=
  MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hn h₀
 have h₄:dim (P⊔Ideal.span {F})=1:=
  le_antisymm (hf.aFO hd.le) (le_trans (by omega) (ptc h₀.le))
 have h₅:=ptz (show P⊔Ideal.span {F}≠ ⊤ from fun e=>h₂.ne_top (top_unique (e ▸ h₁))) h₄
 have hx (r:ℕ) (hr:0<r) (hr':r≤28896):=
  ptu hf (hEW.replicate (show amg ptF from hFj ..) 1)
   (by simp[hd]) hr (show F^r-F^r∈P from by rw[sub_self];exact zero_mem _)
   (show amg ptF from hFj ..) (ptE i hi (point g w₀ v) r hr')
 have hv:=hx 28896 (by decide) le_rfl
 rw[ps3,deg,h₄] at h₅
 norm_num[List.replicate_succ] at hv h₅ ⊢
 linarith only[hv,h₅]
theorem ps1(hp:P.IsPrime)(hd:dim P=2+1)(hi:lWr P≠ ⊥)
  (hf:geN∉P)(hz:On g w₀ P Γ):
  ((28896*14448:ℚ)/88024^2)*Γ.card≤bb9*ptq S P 2+ptq T P 2:=by
 obtain⟨D₀,hq⟩:=gds hp hf hd
 have hh:=ggx hq hp hd hf hz (fun z _=>ggG g w₀ z)
  (show(0:ℚ)≤28896*14448 by positivity) (agx:=fun J=>mixed J (List.replicate 2 ptF))
  (by
   intro J hJ δ hδ hv
   obtain⟨hj,hle,hf',hd'⟩:=hq.has J hJ
   rcases δ.eq_empty_or_nonempty with rfl|⟨z,hz'⟩
   · have he:=psz hj hd'
     rw[div_pow,ps3,deg,hd'] at he
     rw[Finset.card_empty,Nat.cast_zero,mul_zero]
     exact le_trans (by positivity) ((div_le_div_iff_of_pos_right (by positivity)).mp he)
   have ho:=psZ hv (ptv hj (ptw hp hj hle hi hf hf')
     (g:=g) (w₀:=w₀) (z₀:=z) (fun _ h=>hv z hz' _ h))
   have he:=ptl hj hd' (g:=g) (w₀:=w₀) (v:=z) (fun _ h=>hv z hz' _ h)
   exact(mul_le_of_le_one_right (show(0:ℚ)≤28896*14448 by positivity) ho).trans he)
 have hl:=hEW.replicate (show amg ptF from hFj ..) 2
 have hk (n:ℕ) {D:List (Ideal R)}
   (q:Divisor P (MvPolynomial.X 3^n-MvPolynomial.X 4) 2 D):
   (D.map (fun J=>mixed J (List.replicate 2 ptF))).sum ≤
   n*mixed P (S::List.replicate 2 ptF)+mixed P (T::List.replicate 2 ptF):=by
  have he:=q.ptj _ _ hl (by simp) ((geD.pow n).mul hGD) (ptk n)
  rw[ptm hl (by simp[hd]) (geD.pow n) hGD,hJv hl (by simp[hd]) geD] at he
  exact he
 rw[ptq,ptq,div_mul_eq_mul_div,←mul_div_assoc,←add_div]
 exact div_le_div_of_nonneg_right (hh.trans (hk bb9 hq)) (by positivity)
end ahk.Certificate.a9e.Section
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.Section
variable[iρ:bpB]
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo baw.nUE
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable{N:Net Ω (Fin 5)}{G C M d b₁:ℕ}{E z b t:ℚ}{rows:aeP (value M)}
variable{g:a5j}{w₀:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}{P:Ideal R}
variable{r:I→K}{B₁ V₁:Polynomial K}{a:ℕ}{F:R}
local notation "unitC" => baw.avW.factor
local notation "whole" => AlgHom.id Ω R
variable{τ:ℚ}{z₀:K}{h:ℕ}{J:Ideal R}
structure pqo(z τ μ E:ℚ):Prop where
 akE:0≤τ
 order:τ<z
 limit:∃m,z< m∧m<μ ∧
  pqG*E^2*(1673/10000)≤40000000*(m-z+1673/10000*(z-τ))*(z-τ)
theorem adJ.ps0(hf:adJ N C z τ P)(ss:hEY N G C E rows)
  (sd:pqo z τ (value M) E):ps3 P 3≤40000000:=by
 obtain⟨hs,hg,m,hz,hu,hc⟩:=sd
 have hh:=naU (I₀:={P}) (J₀:=∅) ss hs hg.le hz hu
  (by simpa using hf) (by simp)
 simp only[sum_singleton,sum_empty,mul_zero,add_zero,psI] at hh
 have hp:=psL
 have he:=ss.scale.aaS
 have ht:=sub_pos.mpr hg
 have hm:=sub_pos.mpr hz
 have hv:0<(m-z+1673/10000*(z-τ))*(z-τ):=by positivity
 apply le_of_mul_le_mul_left _ hv
 have h₀:pqG*E^(5-3-psD P)≤pqG*E^2:=by
  refine mul_le_mul_of_nonneg_left ?_ hp.le
  unfold psD
  split
  · simp only[show 5-3-1=1 from rfl,pow_one]
    have hh:=ss.scale.ratio
    have h₁:1≤E:=by
     have hw:C≤G:=by
      have h₀:=ss.weights.high 3
      rw[ss.weights.first] at h₀
      exact h₀
     have h₀:(C:ℚ)≤G:=by exact_mod_cast hw
     rw[hh] at h₀
     have hpos:(0:ℚ)<C:=by exact_mod_cast ss.scale.pos
     nlinarith only[hpos,h₀]
    nlinarith
  exact le_rfl
 have hpos:0<pqG*E^(5-3-psD P):=by positivity
 rw[show ps3 P 3/(pqG*E^(5-3-psD P))*(z-τ) =
  ps3 P 3*(z-τ)/(pqG*E^(5-3-psD P)) by ring,←mul_div_assoc] at hh
 have h₁:=(div_le_iff₀ hpos).mp hh
 linarith only[h₁,hc,mul_le_mul_of_nonneg_right h₀ (by norm_num:(0:ℚ)≤1673/10000)]
theorem adJ.psA(hf:adJ N C z τ P)(ss:hEY N G C E rows)(sd:pqo z τ (value M) E)
  (hd:dim (psN P)=3):dQI P:=by
 by_contra hn
 have h:=psS hf.prime hn (hf.psC.trans hd.symm)
 rw[psR hf.prime hd,hf.psC] at h
 have he:=h.trans (hf.ps0 ss sd)
 norm_num[bb9,Dual.V] at he
theorem adJ.psV(hf:adJ N C z τ P)(ss:hEY N G C E rows)(sd:pqo z τ (value M) E)
  (hd:dim (psN P)=2):psy P:=by
 by_contra hn
 have h:=psY (n:=bb9) hf.prime (by rw[hd,hf.psC]) (.inr ⟨rfl,hn⟩)
 rw[hf.psC] at h
 have he:=(mul_le_mul_of_nonneg_left (psP hf.prime)
  (mul_nonneg (show 0≤ps5 by norm_num[ps5]) (Nat.cast_nonneg _))).trans
  (h.trans (hf.ps0 ss sd))
 norm_num[hd,bb9,ps5] at he
theorem adJ.psM(hf:adJ N C z τ P)(ss:hEY N G C E rows)(sd:pqo z τ (value M) E)
  (hs:lWr P= ⊥)(hv:gdy P 0)(hd:dim (psN P)≠1):
  ∃axis,Parent P axis:=by
 have hh:=psT hf.prime
 have he:=hf.psC
 have:dim (psN P)=2∨dim (psN P)=3:=by omega
 rcases this with h | h
 · exact⟨false,hf.prime,he,hs,hv,h,hf.psV ss sd h⟩
 exact⟨true,hf.prime,he,hs,hv,h,hf.psA ss sd h⟩
theorem adJ.psX(hf:adJ N C z τ P)(ss:hEY N G C E rows)(sd:pqo z τ (value M) E)
  (hs:gdy P 3)(hm:P≤bhv g w₀ z₀):geN∉P:=by
 intro he
 have h₀:ps3 P 3≤42468807:=by
  exact(hf.ps0 ss sd).trans (by norm_num)
 have h:=psK (d:=2) hf.prime hf.psC hs he hm
 have hb:0≤f8Q.Frame.ps4:=by unfold f8Q.Frame.ps4;positivity
 have hh:=(mul_le_mul_of_nonneg_left h hb).trans
  ((psE hf.psC).trans h₀)
 rcases iρ with ⟨i⟩
 fin_cases i<;>norm_num[bb9,f8Q.Frame.ps4,bpB.b,bpB.tail] at hh
theorem adJ.psB(hf:adJ N C z τ P)(ss:hEY N G C E rows)(sd:pqo z τ (value M) E)
  (hi:lWr P≠ ⊥)(hs:gdy P 3)(hz:On g w₀ P Γ):
  (Γ.card:ℚ)≤371882391*ps3 P 3:=by
 rcases Γ.eq_empty_or_nonempty with rfl|⟨z,hz'⟩
 · simpa using mul_nonneg (show(0:ℚ)≤371882391 by norm_num)
    ((show(0:ℚ)≤(14448/88024)^3 by positivity).trans (psz hf.prime hf.psC))
 have he:=hf.psX ss sd hs (g:=g) (w₀:=w₀) (z₀:=z) (fun _ h=>hz z hz' _ h)
 have hh:=ps1 hf.prime hf.psC hi he hz
 have hl:=(psG hf.prime hf.psC hs).1
 have ht:=psE (d:=2) hf.psC
 rcases iρ with ⟨i⟩
 fin_cases i<;>norm_num[bb9,f8Q.Frame.ps2,f8Q.Frame.ps4,bpB.b,bpB.tail] at hh hl ht <;>
  linarith only[hh,hl,ht,Nat.cast_nonneg (α:=ℚ) Γ.card]
theorem adJ.psU(hf:adJ N C z τ P)(ht:dim (psN P)=1)(hs:gdy P 3):
  600*psO P≤ps3 P 3:=by
 have h:=psW hf.prime hf.psC ht
 obtain⟨h₁,h₂⟩:=psG hf.prime hf.psC hs
 rcases iρ with ⟨i⟩
 fin_cases i<;>norm_num[f8Q.Frame.ps2,f8Q.Frame.ps4,bpB.b,bpB.tail] at h₁ h₂ <;>
  linarith only[h₁,h₂,h,psQ P]
theorem adJ.pqy(hf:adJ N C z τ P)(ss:hEY N G C E rows)(sd:pqo z τ (value M) E)
  (pk:baE.gip.Agreement g w₀ Δ h)(ht:nku h)(hs:Γ⊆Δ)(hz:On g w₀ P Γ)
  (hb:¬ ∃axis,Parent P axis):(Γ.card:ℚ)≤psH P:=by
 have h₀:=psz hf.prime hf.psC
 have h₁:0≤ps3 P 3:=by linarith only[h₀]
 have h₂:6700000*ps3 P 3≤psH P:=by
  unfold psH
  split<;>linarith only[h₁]
 have h₃:1≤psH P:=by linarith only[h₀,h₂]
 by_cases hv:gdy P 0
 case neg=>exact(psJ hz hv pk hs).trans h₃
 by_cases ha:gdy P 3
 case neg=>exact(psZ hz ha).trans h₃
 by_cases hj:dim (psN P)=1
 · have h₄:=hf.psU hj ha
   have h₅:=hf.ps0 ss sd
   have h₆:=mUk pk ht.high hs hf.prime hj hz (by linarith only[h₄,h₅])
   linarith only[h₄,h₆,h₁,h₂]
 have hn:lWr P≠ ⊥ := fun he=>hb (hf.psM ss sd he hv hj)
 have h₄:=hf.psB ss sd hn ha hz
 have ho:psy P:=by
  have hl:=psT hf.prime
  have hd:=hf.psC
  have he:dim (psN P)=2∨dim (psN P)=3:=by omega
  exact he.elim (hf.psV ss sd) (fun h=>ps6 (hf.psA ss sd h))
 rw[psH,if_pos ho]
 linarith only[h₁,h₄]
end ahk.Certificate.a9e.Section
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.Section
variable[iρ:bpB]
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo baw.nUE
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable{N:Net Ω (Fin 5)}{G C M d b₁:ℕ}{E z b t:ℚ}{rows:aeP (value M)}
variable{g:a5j}{w₀:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}{P:Ideal R}
variable{r:I→K}{B₁ V₁:Polynomial K}{a:ℕ}{F:R}
local notation "unitC" => baw.avW.factor
local notation "whole" => AlgHom.id Ω R
variable{τ:ℚ}{z₀:K}{J:Ideal R}
variable{j₁ i₁:Bin}{cost e h:ℕ}{D:f8Q.Frame}
theorem pxT(ss:hEY N G C D.slope rows)(s:D.pqK)(hm:D.mass<value M)
  (hd:d≤2)(hb:d+b₁≤5)
  (hl:∀i∈A₀,pua N C D.gate i d median)
  (hp:∀i∈A₀,Nonempty (pud N whole i 5 (puv b₁ G C d))):
  (∑i∈A₀,ps3 i d)≤pqG*D.slope^(5-d-b₁)*D.aax (fRZ d)/puz D.cut d median:=by
 have hg:D.cut<D.gate:=(f8Q.Frame.pqx s).2.1
 have hc:median<D.cut:=by
  rw[show median=f8Q.mid by norm_num[median,f8Q.mid,value,rat]]
  exact s.2.2.1.trans s.2.2.2.1
 have hz:=hc.trans hg
 have ht:=s.2.2.2.2.1
 have hv:=puu hz hd
 have hn:0≤fRZ d:=by
  have h₀:=pus.le
  have h₁:=h₀.trans ajc.le
  interval_cases d<;>first | exact le_rfl | exact h₀ | exact h₁
 have hh:=Focus.offset (L:=id) (U:=A₀) (b₀:=D.gate) (x₀:=fRZ d)
  (z:=fun _=>fRZ d) (q:=fun i=>psI b₁ D.slope i d)
  (k:=fun _=>d) (y₀:=fun _=>aS6 D.gate median)
  (ℓ:=fun i=>psI b₁ D.slope i d*puz D.gate d median) (fun _=>0) ss.five
  (fun i hi j hj h=>hJX (hl i hi).prime (hl j hj).prime.ne_top h
   (by rw[(hl i hi).psC,(hl j hj).psC]))
  (fun a _ i hi=>(hl i hi).pux ss.scale hb (hp i hi) a)
  (fun _ ha _ _=>aL8 hz hd le_rfl ha)
  (fun _ _ _ _=>le_rfl)
  (fun _ _ _ _ j _ _ hj=>under hz hz.le j hj)
  (fun _ _=>Or.inl rfl) hn hv
  (fun i _=>mul_nonneg (pun s.1) (puA hz le_rfl d).le)
  (fun _ _=>le_rfl) ht hm
  (fun a ha i _=>by rw[mul_zero,add_zero];exact(puy hz hd hz.le ha _).le)
 simp only[sum_const_zero,mul_zero,add_zero,psI,←sum_mul,←sum_div] at hh
 have hx:0<D.mass-D.gate+1673/10000*(D.gate-fRZ d):=
  add_pos_of_pos_of_nonneg (sub_pos.mpr ht) (mul_nonneg (by norm_num) (sub_nonneg.mpr hv))
 have hu:=(le_div_iff₀ hx).mpr (by rw[mul_comm];exact hh:
   ((∑i∈A₀,ps3 i d)/(pqG*D.slope^(5-d-b₁))*puz D.gate d median) *
    (D.mass-D.gate+1673/10000*(D.gate-fRZ d))≤1673/10000)
 have hw:puz D.cut d median≤puz D.gate d median:=by
  have hp:=pus
  have hq:=hp.trans ajc
  have hr:=hq.trans pui
  have h₁:=sub_pos.mpr ajc
  have h₂:=sub_pos.mpr (ajc.trans pui)
  have h₃:=sub_pos.mpr pui
  interval_cases d<;>simp only[puz] <;>
   apply mul_le_mul_of_nonneg_left<;>first | positivity | linarith only[hg]
 apply(le_div_iff₀ (puA hc le_rfl _)).mpr
 apply le_trans (mul_le_mul_of_nonneg_left hw (sum_nonneg (fun i _=>pwA i d)))
 rw[div_mul_eq_mul_div] at hu
 rw[mul_comm (pqG*_)]
 exact(div_le_iff₀ (mul_pos psL (pow_pos s.1 _))).mp hu
theorem pxP(ss:hEY N G C D.slope rows)(s:D.pqK)(hm:D.mass<value M)
  (hl:∀i∈A₀,pua N C D.gate i 1 median):
  (∑i∈A₀,ps3 i 1)≤D.puE:=by
 have hh:=pxT ss s hm (by decide:1≤2) (by decide:1+1≤5) hl
  (fun i hi=>(hl i hi).pxS ss.weights)
 simp only[puz,fRZ,show hGU=f8Q.last by norm_num[hGU,f8Q.last],
  show hHU=f8Q.start by norm_num[hHU,f8Q.start,value,rat],
  show median=f8Q.mid by norm_num[median,f8Q.mid,value,rat]] at hh
 exact hh
theorem pt7(ss:hEY N G C D.slope rows)(s:D.pqK)(hm:D.mass<value M)
  (hl:∀i∈A₀,pua N C D.gate i 2 median):
  (∑i∈A₀,ps3 i 2)≤D.pt9:=by
 have hh:=pxT ss s hm (by decide:2≤2) (by decide:2+0≤5) hl
  (fun i hi=>(hl i hi).raw ss.weights (by decide))
 simp only[puz,fRZ,
  show hHU=f8Q.start by norm_num[hHU,f8Q.start,value,rat],
  show median=f8Q.mid by norm_num[median,f8Q.mid,value,rat]] at hh
 exact hh
end ahk.Certificate.a9e.Section
end
noncomputable section
namespace ahk.Certificate.a9e.Section
variable[iρ:bpB]
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo baw.nUE
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable{N:Net Ω (Fin 5)}{G C M d b₁:ℕ}{E z b t:ℚ}{rows:aeP (value M)}
variable{g:a5j}{w₀:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}{P:Ideal R}
variable{r:I→K}{B₁ V₁:Polynomial K}{a:ℕ}{F:R}
local notation "unitC" => baw.avW.factor
local notation "whole" => AlgHom.id Ω R
variable{τ:ℚ}{z₀:K}{J:Ideal R}
variable{j₁ i₁:Bin}{cost e h:ℕ}{D:f8Q.Frame}
theorem pua.pxQ(hl:pua N C D.gate P 1 median)(ss:hEY N G C D.slope rows)
  (s:D.pqK)(hm:D.mass<value M)(pk:baE.gip.Agreement g w₀ Δ h)(ht:nku h)(hs:Γ⊆Δ)
  (hz:On g w₀ P Γ)(hb:¬ Line P):(Γ.card:ℚ)≤61/10*ps3 P 1:=by
 have h₀:=psz hl.prime hl.psC
 have h₁:1≤61/10*ps3 P 1:=by linarith only[h₀]
 rcases Γ.eq_empty_or_nonempty with rfl|⟨z,hz'⟩
 · exact le_trans (by simp) h₁
 by_cases hv:gdy P 0
 case neg=>exact(psJ hz hv pk hs).trans h₁
 by_cases h₃:gdy P 3
 case neg=>exact(psZ hz h₃).trans h₁
 by_cases h₄:gdy P 4
 case neg=>exact(pxR hz h₄).trans h₁
 have hn:¬dQI P:=fun h=>hb ⟨hl.prime,hl.psC,hv,h₃,h₄,h⟩
 have hv':=pxO hl.prime hv (g:=g) (w₀:=w₀) (z₀:=z) (fun _ h=>hz z hz' _ h)
 have hd:=le_antisymm ((psT hl.prime).1.trans hl.psC.le) hv'
 have hu:=psS hl.prime hn (hl.psC.trans hd.symm)
 rw[hl.psC] at hu
 have h₂:ps3 P 1≤8700000000000:=by
  have hh:=pxP (A₀:={P}) ss s hm (by simpa using hl)
  simp only[sum_singleton] at hh
  obtain⟨_,_,_,_,_,_,_,_,_,hs,_⟩:=s
  norm_num[f8Q.scale] at hs
  linarith only[hh,hs]
 norm_num[bb9] at hu
 have hc:=mUk pk ht.high hs hl.prime hd hz (by linarith only[hu,h₂])
 linarith only[h₀,hu,hc]
theorem Assignment.pt5(sel:Assignment N C (nUZ j₁) g w₀ Γ cut)
  (ss:hEY N G C (e/1000) rows)(s:(f8Q.nU6 M e i₁ j₁).pqK)
  (pk:baE.gip.Agreement g w₀ Γ h)(ht:nku h):
  ((pxN Γ cut).card:ℚ)≤33/1000*f8Q.scale:=by
 let D:=f8Q.nU6 M e i₁ j₁
 have hgate:median<D.gate:=by
  rw[show median=f8Q.mid by norm_num[median,f8Q.mid,value,rat]]
  exact s.2.2.1.trans (f8Q.Frame.pqx s).2.2.1
 have hm:=f8Q.Frame.pqv s
 let B₀:=pxN Γ cut
 let R₀:=B₀.image cut
 have hh (P) (hP:P∈R₀):pua N C D.gate P 1 median∧ ¬Line P:=by
  obtain⟨z,hz,rfl⟩:=mem_image.mp hP
  obtain⟨hz,hd,hb⟩:=mem_filter.mp hz
  have h:=(sel.has z hz).hLi hgate (by omega)
  rw[hd] at h
  exact⟨h,hb⟩
 have hl:=pxP (A₀:=R₀) ss s hm (fun i hi=>(hh i hi).1)
 rw[←pwY (I₀:=R₀) B₀ cut (fun i hi=>mem_image_of_mem _ hi)]
 have hs:B₀⊆Γ:=Finset.filter_subset ..
 calc
  _≤ ∑i∈R₀,61/10*ps3 i 1:=sum_le_sum fun i hi=>
   (hh i hi).1.pxQ ss s hm pk ht (fun _ hz=>hs (hGb.mp hz).1)
    (sel.hGc hs) (hh i hi).2
  _≤_:=by
   rw[←mul_sum]
   obtain⟨_,_,_,_,_,_,_,_,_,hs,_⟩:=s
   exact(mul_le_mul_of_nonneg_left hl (by norm_num)).trans hs
end ahk.Certificate.a9e.Section
end
end
section
noncomputable section
namespace ahk.Geo.baE.gip
open abk.Geometry MvPolynomial Finset baw baw.baA Flow ahk.Dual
open baw.avW (fzd)
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open a6C (L a7X)
open scoped Classical Pointwise
variable{H:Raw}{f e:lI2}{g:a5j}{s z:K}{t Γ Δ:Finset K}
variable{J:Ideal lI2}{d w h n a:ℕ}
variable{c:Phase}{P:Ideal R}{i j:ℕ}
variable{A B:MvPolynomial (Fin 3) dVZ}
variable{D:ie4.Family}
local notation "wide₃" => MvPolynomial.map (σ:=Fin 3) (algebraMap dVZ Ω)
local notation "ρ₀" => algebraMap K L
local notation "bX" => algebraMap (Polynomial L) dVZ
local notation "x₀" => (2:dVZ)⁻¹
section
theorem pxw(hf:owe slots (pxe f)<110457/10000):
  f.totalDegree≤204∧depth f≤40:=by
 have h₁:=(pxF f).trans_lt hf
 rw[pw8] at hf
 have h₂:=((pw9 f).pxf Dual.slope).trans_lt hf
 norm_num[gc6.c,Plane.a,θ] at h₁ h₂
 have h₃:(f.totalDegree:ℚ)<205:=by linarith only[h₁]
 have h₄:(depth f:ℚ)<41:=by linarith only[h₂]
 have he:f.totalDegree<205:=by exact_mod_cast h₃
 have he':depth f<41:=by exact_mod_cast h₄
 omega
theorem pxs(hD:D.g=g)(hs:Γ⊆D.aaR)(hw:ie4.aj0 D a)
  (hf:owe slots (pxe f)<110457/10000)(hp:Prime f)(hv:0<degreeOf 2 f)
  (he:bb4 H=pxe f)
  (hz:∀z∈Γ,aeval (jets g s z) f=0)(hb:∀z∈Γ,aeval (jets g s z) (pderiv 2 f)≠0):
  (∃Q:lI2, ¬f∣Q∧Q.totalDegree≤500∧ ∀z∈Γ,aeval (jets g s z) Q=0) ∨
  (Γ.card:ℚ)≤a*(a+1:ℚ)*(4*owe slots (pxe f)^3/V^2):=by
 obtain⟨A,hA⟩:=pxq he
 obtain⟨ht,hu⟩:=pxw hf
 have hq:Prime A:=ie4.igh (F:=Ω) (by rwa[hA])
 have hq':=ie4.igb (inv_mul_cancel₀ pxI) hq
 have hd:(ie4.aQI x₀ A).totalDegree=f.totalDegree:=by
  rw[ie4.ige (inv_mul_cancel₀ pxI),←hA,ie4.dZy]
 have h₁:1≤f.totalDegree:=hv.trans_le (degreeOf_le_totalDegree ..)
 have h₂:=pxa f
 letI:Infinite dVZ:=Infinite.of_injective bX (IsFractionRing.injective ..)
 have h₃:=ie4.igo hw hq' (pxb hv) hu (pw5 hA)
  (by rwa[hd]) (by rwa[hd]) (by rwa[hd]) (c:=owe slots (pxe f))
  (by rw[pw8,hd]) hs
  (fun z h=>pw7 hD hA (hz z h))
  (fun z h=>pw6 hD hA (hb z h))
 exact h₃.imp_left (pxo hD s hA)
end
section
theorem pxt(hD:D.g=g)(hs:Γ⊆D.aaR)(hw:ie4.aj0 D a)
  (hf:owe slots (pxe f)<110457/10000)(hp:Prime f)(hv:0<degreeOf 2 f)
  (he:bb4 H=pxe f)
  (hg:Agreement g s D.aaR h)(hh:h≤5588)
  (hz:∀z∈Γ,aeval (jets g s z) f=0)(hb:∀z∈Γ,aeval (jets g s z) (pderiv 2 f)≠0):
  (Γ.card:ℚ)≤a*(a+1:ℚ)*(4*owe slots (pxe f)^3/V^2):=by
 rcases pxs hD hs hw hf hp hv he hz hb with ⟨Q,hq,hd,ht⟩ | hu
 · have ht':∀z∈Γ,ajR f (jets g s z):=fun z h=>⟨1,hb z h⟩
   exact(pxJ hp hv he (pxA he) hq hd (Or.inl rfl) hg hh hs hz ht ht').trans
    (pxp hw.allow (pvx ..))
 exact hu
end
end ahk.Geo.baE.gip
end
/- AtlasStoneRaw71 -/
noncomputable section
namespace ahk.Geo.baE.gip
open abk.Geometry MvPolynomial Finset baw baw.baA Flow ahk.Dual
open baw.avW (fzd)
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open a6C (L a7X)
open scoped Classical Pointwise
variable{H:Raw}{f e:lI2}{g:a5j}{s z:K}{t Γ Δ:Finset K}
variable{J:Ideal lI2}{d w h n a:ℕ}
variable{c:Phase}{P:Ideal R}{i j:ℕ}
variable{A B:MvPolynomial (Fin 3) dVZ}
variable{D:ie4.Family}
local notation "wide₃" => MvPolynomial.map (σ:=Fin 3) (algebraMap dVZ Ω)
local notation "ρ₀" => algebraMap K L
local notation "bX" => algebraMap (Polynomial L) dVZ
local notation "x₀" => (2:dVZ)⁻¹
section
theorem pxr(hD:D.g=g)(hs:Γ⊆D.aaR)(hw:ie4.aj0 D a)
  (hf:owe slots (pxe f)<110457/10000)(hp:Prime f)(hv:0<degreeOf 2 f)
  (he:bb4 H=pxe f)(hg:Agreement g s D.aaR h)(hh:h≤5588)
  (hz:∀z∈Γ,aeval (jets g s z) f=0):
  (Γ.card:ℚ)≤nVi a*owe slots (pxe f)^3:=by
 let test z:=aeval (jets g s z) (pderiv 2 f)=0
 let U:=Γ.filter test
 let W:=Γ.filter fun z=> ¬test z
 have hU:U⊆Γ:=filter_subset _ _
 have hW:W⊆Γ:=filter_subset _ _
 have hw':=pxb hv
 have he':depth f≤extent f:=le_max_right ..
 have hc:=pxD (hf.le.trans (by norm_num))
 have hn:=pxl hv hc
 have hi:=Ideal.isPrime_span_singleton_of_prime hp
 have ht:∀z∈U,aeval (point g s z) (pderiv 2 (bb4 H))=0:=by
  intro z h
  rw[he,show pderiv 2 (pxe f)=pxe (pderiv 2 f) from pderiv_rename nsx 2 f,
   pxm]
  exact(mem_filter.mp h).2
 have hl₀:=pxx hw' he' he (pxA he) hi (pxG hp) rfl hn hc hg hh
  (hU.trans hs) (fun z h=>pxh hz z (hU h)) ht
 have hl₁:=pxt hD (hW.trans hs) hw hf hp hv he hg hh
  (fun z h=>hz z (hW h)) (fun z h=>(mem_filter.mp h).2)
 have hm:=hl₀.trans (add_le_add_left
  (mul_le_mul_of_nonneg_left (pxi hv) (show(0:ℚ)≤66063/4 by norm_num)) _)
 refine le_trans (le_of_eq ?_) (pxH hw.allow (pxy hv) (pxF f)
  (Or.inl ⟨hm,hl₁⟩))
 exact_mod_cast (card_filter_add_card_filter_not test).symm
end
section
theorem pxc(hg:Agreement g s t h)(hh:nku h)(hs:Γ⊆t)
  (hf:owe slots (pxe f)<110457/10000)(hp:Prime f)(hv:0<degreeOf 2 f)
  (l:Lift (pxe f) H)(he:bb4 H=pxe e)(hq:¬ f∣e)
  (hz:∀z∈Γ,aeval (point g s z) (pxe f)=0)(ha:75184≤a):
  (Γ.card:ℚ)≤nVi a*owe slots (pxe f)^3:=by
 let test z:= ¬ajR e (jets g s z)
 let U:=Γ.filter test
 let W:=Γ.filter fun z=> ¬test z
 have hU:U⊆Γ:=filter_subset _ _
 have hW:W⊆Γ:=filter_subset _ _
 obtain⟨hd,hc⟩:=extract_size l he
 have hn:e≠0:=fun h=>hq (h ▸ dvd_zero _)
 have hl₀:=pxj hg hh (hU.trans hs) hn
  (hd.trans_lt (pxD (hf.le.trans (by norm_num)))) (fun _ h=>(mem_filter.mp h).2)
 have hl₀':(U.card:ℚ)≤550802*(f.totalDegree:ℚ)^2:=hl₀.trans (by gcongr)
 have hl₁:=pxJ hp hv he hc hq (hd.trans ((pxw hf).1.trans (by decide)))
  (Or.inr rfl) hg hh.high (hW.trans hs) (fun z h=>by rw[←pxm];exact hz z (hW h))
  (fun z h=>extract_zero l he (hz z (hW h))) (fun z h=>not_not.mp (mem_filter.mp h).2)
 refine le_trans (le_of_eq ?_) (pxH ha (pxy hv) (pxF f)
  (Or.inr ⟨hl₀',hl₁⟩))
 exact_mod_cast (card_filter_add_card_filter_not test).symm
end
end ahk.Geo.baE.gip
end
/- AtlasStoneAll71 -/
noncomputable section
namespace ahk.Geo.baE.gip
open abk.Geometry MvPolynomial Finset baw baw.baA Flow ahk.Dual
open baw.avW (fzd)
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open a6C (L a7X)
open scoped Classical Pointwise
variable{H:Raw}{f e:lI2}{g:a5j}{s z:K}{t Γ Δ:Finset K}
variable{J:Ideal lI2}{d w h n a:ℕ}
variable{c:Phase}{P:Ideal R}{i j:ℕ}
variable{A B:MvPolynomial (Fin 3) dVZ}
variable{D:ie4.Family}
local notation "wide₃" => MvPolynomial.map (σ:=Fin 3) (algebraMap dVZ Ω)
local notation "ρ₀" => algebraMap K L
local notation "bX" => algebraMap (Polynomial L) dVZ
local notation "x₀" => (2:dVZ)⁻¹
theorem pxz(hD:D.g=g)(hs:Γ⊆D.aaR)(hw:ie4.aj0 D a)
  (hf:owe slots (pxe f)<110457/10000)(hp:Prime (pxe f))(hv:0<degreeOf 2 f)
  (hg:Agreement g s D.aaR h)(hh:nku h)
  (hz:∀z∈Γ,aeval (point g s z) (pxe f)=0):
  (Γ.card:ℚ)≤nVi a*owe slots (pxe f)^3:=by
 obtain⟨H,l⟩:=h5o hp.ne_zero
 obtain⟨e,he⟩:=pxd l
 by_cases hq:f∣e
 case neg=>exact pxc hg hh hs hf (pxg hp) hv l he hq hz hw.allow
 obtain⟨u,hu,hu'⟩:=l.dS9 (by rw[he];exact map_dvd pxe hq)
 have hq':Prime (C u*f):=
  (associated_unit_mul_right _ _ ((isUnit_iff_ne_zero.mpr hu).map C)).prime (pxg hp)
 have he':bb4 H=pxe (C u*f):=by rw[map_mul,pxe,rename_C];exact hu'
 have hv':0<degreeOf 2 (C u*f):=by
  rw[degreeOf_eq_sup,pxv hu,←degreeOf_eq_sup];exact hv
 have hz':∀z∈Γ,aeval (jets g s z) (C u*f)=0:=by
  intro z h
  rw[map_mul,←pxm g s z f,hz z h,mul_zero]
 rw[←pxu hu]
 exact pxr hD hs hw (by rwa[pxu hu]) hq' hv' he' hg hh.high hz'
theorem pxC(hD:D.g=g)(hs:Γ⊆D.aaR)(hw:ie4.aj0 D a)
  (hf:owe slots (pxe f)<110457/10000)(hp:Prime (pxe f))
  (hg:Agreement g s D.aaR h)(hh:nku h)
  (hz:∀z∈Γ,aeval (point g s z) (pxe f)=0):
  (Γ.card:ℚ)≤nVi a*owe slots (pxe f)^3:=by
 rcases eq_zero_or_pos (degreeOf 2 f) with hv|hv
 case inr=>exact pxz hD hs hw hf hp hv hg hh hz
 have hq:=pxg hp
 have hm:1≤f.totalDegree:=by
  by_contra! ht
  obtain he:=totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ht))
  have hn:f.coeff 0≠0:=fun h=>hq.ne_zero (he.trans (by rw[h,map_zero]))
  exact hq.not_isUnit (by rw[he];exact(isUnit_iff_ne_zero.mpr hn).map C)
 have ha:=pxn hg hh hs hq.ne_zero hv (pxD (hf.le.trans (by norm_num)))
  (fun z h=>by rw[←pxm];exact hz z h)
 have hn:0≤owe slots (pxe f):=pvx ..
 have hx:=pxH hw.allow (by exact_mod_cast hm) (pxF f)
  (u:=Γ.card) (v:=0) (Or.inr ⟨ha,by positivity⟩)
 rwa[add_zero] at hx
end ahk.Geo.baE.gip
end
/- AtlasStoneFinal71 -/
noncomputable section
namespace ahk.Geo.baE.gip
open abk.Geometry MvPolynomial Finset baw baw.baA Flow ahk.Dual
open baw.avW (fzd)
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open a6C (L a7X)
open scoped Classical Pointwise
variable{H:Raw}{f e:lI2}{g:a5j}{s z:K}{t Γ Δ:Finset K}
variable{J:Ideal lI2}{d w h n a:ℕ}
variable{c:Phase}{P:Ideal R}{i j:ℕ}
variable{A B:MvPolynomial (Fin 3) dVZ}
variable{D:ie4.Family}
local notation "wide₃" => MvPolynomial.map (σ:=Fin 3) (algebraMap dVZ Ω)
local notation "ρ₀" => algebraMap K L
local notation "bX" => algebraMap (Polynomial L) dVZ
local notation "x₀" => (2:dVZ)⁻¹
open ahk.Certificate.Data
theorem pxE(p:Agreement g s t h)(ht:264940000000000000=t.card)(hh:nku h)
  {F:R}(hp:Prime F)(hf:Fixed F)(hc:owe slots F<110457/10000)(hs:Γ⊆t)
  (hz:∀z∈Γ,aeval (point g s z) F=0):
  (Γ.card:ℚ)≤nVi 84528*owe slots F^3:=by
 obtain⟨D,hD,rfl,hw⟩:=pxB (a:=84528) p ht (.inr (.inr ⟨hh.high,rfl⟩))
 obtain⟨f,rfl⟩:=hf.pxk
 exact pxC hD hs hw hc hp p hh hz
end ahk.Geo.baE.gip
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.Section
variable[iρ:bpB]
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.f2k
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable{N:Net Ω (Fin 5)}{G C M d b₁:ℕ}{E z b t:ℚ}{rows:aeP (value M)}
variable{g J:a5j}{w:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}{P:Ideal R}
variable{r:I→K}{B₁ V₁:Polynomial K}{a:ℕ}{F:R}
local notation "unitC" => baw.avW.factor
local notation "whole" => AlgHom.id Ω R
open baE.gip
variable{h:ℕ}
theorem pxM(x y:ℚ)(hx:0≤x)(hl:x<110457/10000)(hy:95/100≤y):
  nVi 84528*x^3≤y*(1/20*(444/100*x))*f8Q.scale:=by
 have h:0≤nVi 84528:=by norm_num[nVi,Dual.V]
 have h₁:=mul_le_mul_of_nonneg_left
  (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hl.le 2) hx) h
 have h₂:=mul_le_mul_of_nonneg_right hy hx
 norm_num[nVi,Dual.V,f8Q.scale] at h₁ ⊢
 linarith only[h₁,h₂,hx]
theorem pxL(hs:ahk.Geo.f2k.Roots A₀ φ)(he:∀P∈A₀,f2k.lGN N (z*unitC C) P)
  (th:pqM N (z*unitC C) G C)(hl:0<E)(hu:E≤20)
  (sel:Assignment N C z g w Γ cut)(hs₀:Δ⊆Γ)(hm:∀v∈Δ,cut v∈A₀)
  (hf:∀P∈A₀,Fixed (φ P))(u:Agreement g w Γ h)(hh:nku h)
  (hn:264940000000000000=Γ.card)(y:ℚ)(hy:95/100≤y):
  (Δ.card:ℚ)/f8Q.scale≤y * ∑P∈A₀,pum E P:=by
 have hx:=pqT hs he th
 rw[hs.total] at hx
 have hh₀ (P:Ideal R) (_:P∈A₀):0≤owe slots (φ P):=pvx _ _
 have hy₀:0≤y:=by linarith
 have hb:=pwC hs he th hl hu (1/20) (by norm_num) (by norm_num) (by intro h;norm_num at h)
 refine le_trans ?_ (mul_le_mul_of_nonneg_left hb hy₀)
 apply(div_le_iff₀ (show 0<f8Q.scale by norm_num[f8Q.scale])).mpr
 rw[pwK hs,mul_sum,mul_sum,sum_mul,←pwY Δ cut hm]
 refine sum_le_sum fun P hP=> ?_
 have hz:=hh₀ P hP
 have hsmall:=(single_le_sum hh₀ hP).trans_lt hx
 have hin:φ P∈P:=by
  have h:φ P∈Ideal.span ({φ P}:Set R):=Ideal.subset_span (Set.mem_singleton _)
  rwa[←hs.span P hP] at h
 have hon:On g w P (fiber Δ cut P):=by
  intro v hv F hF
  obtain⟨h,he⟩:=hGb.mp hv
  rw[←he] at hF
  exact sel.pw1 v (hs₀ h) hF
 have hfit:=pxE u hn hh (hs.prime P hP) (hf P hP) hsmall
  (Γ:=fiber Δ cut P) ((filter_subset _ Δ).trans hs₀) (fun v hv=>hon v hv _ hin)
 refine(hfit.trans (pxM _ y hz hsmall hy)).trans ?_
 exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
  (le_trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
   (le_add_of_nonneg_right (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))) (by norm_num)) hy₀)
  (by norm_num[f8Q.scale])
def pqu(Γ:Finset K)(cut:K→Ideal R)(E:ℚ):=
 ∑P∈(divisors Γ cut).image cut,pum E P
theorem pqt(ss:hEY N G C E rows)(b:pqM N (z*unitC C) G C)
  (sel:Assignment N C z g w Γ cut)(u:Agreement g w Γ h)(hh:nku h)
  (hn:264940000000000000=Γ.card)(hu:E≤20)
  (y:ℚ)(hp:95/100≤y):
  ((divisors Γ cut).card:ℚ)/f8Q.scale≤y*pqu Γ cut E:=by
 let D:=divisors Γ cut
 let I₀:=D.image cut
 have hs:D⊆Γ:=filter_subset _ _
 have he:∀P∈I₀,f2k.lGN N (z*unitC C) P:=sel.divisors ss.scale
 obtain⟨φ,hφ⟩:=pxK he
 let A₁:=I₀.filter (fun P=>Fixed (φ P))
 let A₂:=I₀.filter (fun P=> ¬Fixed (φ P))
 have hs₁:A₁⊆I₀:=filter_subset _ _
 have hs₂:A₂⊆I₀:=filter_subset _ _
 let f:=fun v=>Fixed (φ (cut v))
 have h₁:=pxL (hφ.sub hs₁) (fun _ h=>he _ (hs₁ h)) b ss.scale.aaS hu sel
  ((filter_subset f D).trans hs) (fun v hv=>mem_filter.mpr
   ⟨mem_image_of_mem cut (mem_filter.mp hv).1,(mem_filter.mp hv).2⟩)
  (fun _ h=>(mem_filter.mp h).2) u hh hn y hp
 obtain⟨r,B,V,J,a,ch,hg,ha⟩:=u
 have hc:a6I.Input r g Γ B V J a w:=
  ⟨ch,hg,by have:=hh.low;omega,by have:=hh.high;omega⟩
 have hpay:0≤y:=by linarith only[hp]
 have h₂:=pq8 y (by linarith only[hp]) b hc sel ((filter_subset (fun v=> ¬ f v) D).trans hs) (fun v hv=>mem_filter.mpr
  ⟨mem_image_of_mem cut (mem_filter.mp hv).1,(mem_filter.mp hv).2⟩)
  (hφ.sub hs₂) (fun _ h=>he _ (hs₂ h)) (fun _ h=>(mem_filter.mp h).2)
 have hb:=pwC (hφ.sub hs₂) (fun _ h=>he _ (hs₂ h)) b ss.scale.aaS hu
  1 (by norm_num) le_rfl (fun _ _ h=>(mem_filter.mp h).2)
 rw[one_mul] at hb
 have ht:=add_le_add h₁ (h₂.trans (mul_le_mul_of_nonneg_left hb hpay))
 rw[←add_div,←Nat.cast_add,card_filter_add_card_filter_not,←mul_add] at ht
 have hw:(∑P∈A₁,pum E P)+(∑P∈A₂,pum E P)=pqu Γ cut E:=
  sum_filter_add_sum_filter_not _ _ _
 rwa[hw] at ht
end ahk.Certificate.a9e.Section
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.f8Q
open baw.avW.Mixed.dQE.kRE
variable[iρ:bpB]
def pvA(m e:ℕ)(l:List Bin):Bool:=
 l.all fun i=>l.all fun j=>
  if i.lo=j.lo∨i.hi=j.lo then decide ((nU6 m e i j).pqK) else true
set_option maxHeartbeats 48000000 in
theorem pvz:pvA 11168834 kR9.e (bp0::kRQ)=true:=by
 rcases iρ with ⟨t⟩
 fin_cases t<;>decide+kernel
theorem pt6{i j:Bin}(hi:i∈bp0::kRQ)(hj:j∈bp0::kRQ)
  (aih:i=j∨i.hi=j.lo):(nU6 11168834 kR9.e i j).pqK:=by
 have h:=List.all_eq_true.mp (List.all_eq_true.mp pvz i hi) j hj
 have he:i.lo=j.lo∨i.hi=j.lo:=aih.imp (fun h=>congrArg Bin.lo h) id
 simpa only[ite_eq_left he,decide_eq_true_eq] using h
end ahk.Certificate.a9e.f8Q
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.Section
variable[iρ:bpB]
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable{N:Net Ω (Fin 5)}{G C M d b₁:ℕ}{E z b t:ℚ}{rows:aeP (value M)}
variable{g J:a5j}{w:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}{P:Ideal R}
variable{r:I→K}{B₁ V₁:Polynomial K}{a:ℕ}{F:R}
local notation "unitC" => baw.avW.factor
local notation "whole" => AlgHom.id Ω R
open f8Q
variable{k e f:ℕ}{i j:Bin}{L:aeP (value M)}
variable{ls:List Bin}{limit:ℕ}
theorem pqA(s:hD7 N G C ((e:ℚ)/1000) L f ls i j)
  (hs:(nU6 M e i j).pqK)  :
  pqo (nUZ j) (value i.stop) (value M) ((e:ℚ)/1000):=by
 obtain⟨_,_,h₀,h₁,_⟩:=Frame.pqx hs
 exact⟨h₁.le,h₀,_,hs.2.2.2.2.1,Frame.pqv hs,hs.2.2.2.2.2.2.2.2.2.2⟩
def pqz(d:f8Q.Frame):=d.pqH*d.aax 0+d.pqJ*d.aax d.stop
theorem pqr(s:hD7 N G C ((e:ℚ)/1000) L f ls i j)
  (hs:(nU6 M e i j).pqK)
  (sel:Assignment N C (nUZ j) g w Γ cut){h:ℕ}
  (u:baE.gip.Agreement g w Γ h)(hh:nku h)
  (hn:264940000000000000=Γ.card):
  ((pqB Γ cut).card+(dNL N C i Γ cut).card+((divisors Γ cut).card:ℚ)+nU1 N C i Γ cut)/scale ≤
   pqz (nU6 M e i j):=by
 let d:=nU6 M e i j
 have hd:d.pqK:=hs
 have hwin:=pqA s hs
 have hs₀:median<value i.stop:=by
  have h₀:=hd.2.2.1
  change mid<value i.stop at h₀
  exact lt_of_eq_of_lt (by norm_num[median,mid,value,rat]) h₀
 have hsg:value i.stop<nUZ j:=hwin.order
 have hgd:nUZ j<d.mass:=hd.2.2.2.2.1
 have hμ:d.mass<value M:=Frame.pqv hs
 have h₀:pqG*d.slope^3/(hGU*hHU*median*nUZ j)≤d.pqH*scale:=by
  have hx:hGU=f8Q.last:=by norm_num[hGU,f8Q.last]
  have hy:hHU=f8Q.start:=by norm_num[hHU,f8Q.start,value,rat]
  have hz:median=f8Q.mid:=by norm_num[median,f8Q.mid,value,rat]
  rw[hx,hy,hz]
  exact Frame.pqC hd
 have h₁:2*(pqG*d.slope^2*710000000/(nUZ j-hGU))≤d.pqH*scale:=by
  rw[show hGU=f8Q.last by norm_num[hGU,f8Q.last]]
  exact Frame.pqs hd
 have hx:=(sel.keep hs₀).pqw s.hFy hsg h₀ h₁ hgd hμ
  (p₁:=d.pqF) (by
   change d.pqF*scale≤d.pqH*scale*((d.mass-d.gate)/d.mass)
   unfold Frame.pqF
   exact le_of_eq (by ring)) (Frame.pqp hd)
 obtain⟨hₐ,hb,hc⟩:=Frame.pqE hd
 have hy:=sel.pqD s.hFy hsg.le
  (fun _ hP ha _ ht hz=>hP.pqy s.hFy hwin u hh ht hz ha)
  hgd hμ hₐ hb hc (w:=d.pqL) (by
   change d.pqL≤d.pqJ*((d.mass-d.gate)/(d.mass-d.stop))
   unfold Frame.pqL
   exact le_of_eq (by ring)) (Frame.pqq hd)
 have hz:=pqt s.hFy s.bounded sel u hh hn hd.2.1 d.pqI hd.2.2.2.2.2.1
 rw[div_le_iff₀ Frame.gj8] at hz ⊢
 change ((pqB Γ cut).card:ℚ)+nU1 N C i Γ cut+d.pqF*scale*pqu Γ cut d.slope ≤
  d.pqH*d.aax 0*scale at hx
 change ((dNL N C i Γ cut).card:ℚ)+d.pqL*scale*pqu Γ cut d.slope ≤
  d.pqJ*d.aax d.stop*scale at hy
 change ((divisors Γ cut).card:ℚ)≤(d.pqI*pqu Γ cut d.slope)*scale at hz
 change _≤pqz d*scale
 unfold pqz
 unfold Frame.pqI at hz
 linarith only[hx,hy,hz]
end ahk.Certificate.a9e.Section
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE.gip ahk.Dual a9c
open scoped Classical
variable[iρ:bpB]
variable{N:Net Ω (Fin 5)}{C M G h f:ℕ}{E:ℚ}{P:Ideal R}
variable{g:a5j}{w:K}{Γ Δ:Finset K}{cut:K→Ideal R}{i j:Bin}
variable{L:aeP (value M)}{ls:List Bin}{p:f8P}{xx:ℕ→ℕ}
open f8Q
/-- A common shell for the short report. No marked-pair surcharge is needed. -/
theorem Assignment.pt3{e:ℕ}(sel:Assignment N C (nUZ j) g w Γ cut)
  (s:hD7 N G C ((e:ℚ)/1000) L f ls i j)
  (safe:(nU6 M e i j).pqK)
  (u:Agreement g w Γ h)(hh:nku h)(hn:264940000000000000=Γ.card)
  {count agx:ℚ}
  (short:((kR7 N C i Γ cut).card:ℚ)≤count*scale+(nU1 N C i Γ cut+agx*scale)):
  (Γ.card:ℚ)/scale≤count+pq2 Γ cut (e/1000)+agx+(nU6 M e i j).pqW:=by
 let d:=nU6 M e i j
 have h₁:=sel.pt5 s.hFy safe u hh
 have hgate:median<value i.stop:=by
  rw[show median=f8Q.mid by norm_num[median,f8Q.mid,value,rat]]
  exact safe.2.2.1
 have hsg:=hgate.trans (show value i.stop<nUZ j from (Frame.pqx safe).2.2.1)
 have hcap:d.pt9<11*f8Q.p:=safe.2.2.2.2.2.2.2.2.1
 have h₃:i.hi≤8100:=by
  have hu:(i.hi:ℚ)/200≤8100/200:=safe.2.2.2.2.2.2.1
  have hl:(i.hi:ℚ)≤8100:=by linarith only[hu]
  exact_mod_cast hl
 have h₄:e≤15600:=by
  have hu:(e:ℚ)/1000≤15600/1000:=safe.2.2.2.2.2.2.2.1
  have hl:(e:ℚ)≤15600:=by linarith only[hu]
  exact_mod_cast hl
 have h₂:=sel.pt8 s h₃ h₄ hgate hsg hcap
  (fun _ hi=>pt7 (D:=d) s.hFy safe (Frame.pqv safe) hi) u hh hn
 have charge:=pqr s safe sel u hh hn
 have cover:=sel.cover i
 rw[div_le_iff₀ Frame.gj8] at charge ⊢
 change _≤(pq2 Γ cut (e/1000)+d.pt4 d.pt9)*scale at h₂
 change _≤pqz d*scale at charge
 change _≤(count+pq2 Γ cut (e/1000)+agx+d.pqW)*scale
 unfold pqz at charge
 unfold Frame.pqW
 linarith only[charge,short,cover,h₁,h₂]
end ahk.Certificate.a9e.Section
namespace baw.avW.Mixed.dQE.kRE
open baw.baA ahk ahk.Geo ahk.Dual ahk.Certificate.a9e
open ahk.Certificate.a9e.Section ahk.Certificate.a9e.f8Q
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
variable[iρ:bpB]{g:a5j}{w:K}{t:Finset K}{h:ℕ}
variable{N:Net Ω (Fin 5)}{rows:aeP (value 11168834)}{i j:Bin}{cut:K→Ideal R}
variable{a:Certificate.Interval.gio (kR9.e/1000)}
variable{ayn:Finset (Ideal R)}{r:Ideal R→Entry}{z:Ideal R→ℚ}{u:ℚ}
variable(s:kRY g w t h N rows i j cut)
include s
theorem kRY.bound
  (report:pqV a N (kR9.cost h*1000) rows i t
   (kR7 N (kR9.cost h*1000) i t cut) cut ayn r z u):
  26494/100≤(∑P∈ayn,(r P).N)+pq2 t cut (kR9.e/1000) +
   pq3 u i+(nU6 11168834 kR9.e i j).pqW:=by
 have loc:=s.sel.hFQ
 have safe:=pt6 loc.row loc.aTj loc.aih
 have hl:=s.low
 have hh:=s.high
 have hv:=s.reg.toAssignment.pt3 s.sel safe s.data ⟨hl,by omega⟩ s.size
  (count:= ∑P∈ayn,(r P).N) (agx:=pq3 u i) report.net
 rw[←s.size] at hv
 norm_num[f8Q.scale] at hv ⊢
 exact hv
theorem kRY.close
  (report:pqV a N (kR9.cost h*1000) rows i t
   (kR7 N (kR9.cost h*1000) i t cut) cut ayn r z u)
  (aKV:(∑P∈ayn,(r P).N)+pq2 t cut (kR9.e/1000) +
   pq3 u i+(nU6 11168834 kR9.e i j).pqW<26494/100):
  False:=
 (s.bound report).not_gt aKV
end baw.avW.Mixed.dQE.kRE
end
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.aAy.kRX
open baw.avW.Mixed.dQE.kRE
open ahk.Geo ahk.Dual Section f8Q
variable[iρ:bpB]
/-- An exact comparison of the five natural fields, without exporting an instance. -/
def pq1(a b:Lot):Bool:=
 a.stop == b.stop && a.weight == b.weight && a.anp == b.anp &&
  a.steps == b.steps && a.denom == b.denom
theorem pq1.sound{a b:Lot}(h:pq1 a b=true):a=b:=by
 cases a
 cases b
 simp only[pq1,Bool.and_eq_true,beq_iff_eq] at h
 rcases h with ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩
 rfl
/-- The first window fixes the report. The gate can use the same or the next window. -/
def kR3(i:Bin)(p:a9c.avX)(s:Scheme)(probes:List Lot)(limit:ℕ):Bool:=
 a7W s i.hi limit && decide (100000000≤ s.main) &&
 decide (i.stop≤p.tick p.n) && decide ((p.row p.n).C≤75000000000) &&
 (s.fE9 ++ probes).all (fun a=>p.rate.fE9.any (pq1 a)) &&
 (bp0 :: kRQ).all (fun j=>
  if i.lo=j.lo∨i.hi=j.lo then
   decide (a9c.budget limit+pq3 (value (p.row p.n).C) i +
    (nU6 11168834 kR9.e i j).pqW<26494/100)
  else true)
theorem kR3.sound{i j:Bin}{p:a9c.avX}{s:Scheme}{probes:List Lot}{limit:ℕ}
  (ok:kR3 i p s probes limit=true)(hj:j∈bp0 :: kRQ)
  (adj:i=j∨i.hi=j.lo):
  a7W s i.hi limit=true∧100000000≤ s.main∧i.stop≤p.tick p.n ∧
  value (p.row p.n).C≤750∧(∀a∈s.fE9 ++ probes,a∈p.rate.fE9) ∧
  a9c.budget limit+pq3 (value (p.row p.n).C) i +
   (nU6 11168834 kR9.e i j).pqW<26494/100:=by
 simp only[kR3,Bool.and_eq_true,decide_eq_true_eq] at ok
 obtain⟨⟨⟨⟨⟨hl,hm⟩,ht⟩,hc⟩,hlots⟩,hj'⟩:=ok
 refine⟨hl,hm,ht,?_,?_,?_⟩
 · unfold value rat
   rw[div_le_iff₀ (by norm_num)]
   exact_mod_cast (show(p.row p.n).C≤750*100000000 from hc)
 · intro a ha
   obtain⟨b,hb,hab⟩:=List.any_eq_true.mp (List.all_eq_true.mp hlots a ha)
   exact(pq1.sound hab).symm ▸ hb
 · have he:i.lo=j.lo∨i.hi=j.lo:=adj.imp (congrArg Bin.lo) id
   simpa only[if_pos he,decide_eq_true_eq] using List.all_eq_true.mp hj' j hj
end ahk.Certificate.a9e.a9c.aAy.kRX
end
noncomputable section
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry Finset
open ahk.Geo ahk.Dual a9c a9c.aAy
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
variable[iρ:bpB]{E:ℚ}{a:Certificate.Interval.gio E}
variable{P:Ideal R}{e:Entry}{v:Family}{sc:gil.Score}{z:ℚ}
/-- At the empty prime both weighted coordinates vanish, independently of the chosen grade. -/
private theorem pqY(hg:e.G=0)(hh:e.H=0)
  (ok:hEI a P (hEJ e v) z∧gil.gij sc (hEJ e v) z):
  hEI a P e z∧gil.gij sc e z:=by
 obtain⟨ht,x,u,⟨hx,hu⟩,hsc⟩:=ok
 have h₁:e.g=0:=by simp[Entry.g,hg]
 have h₂:e.h=0:=by simp[Entry.h,hh]
 have he (j k:ℕ):coord k (aAy.row e z j)=coord k (aAy.row (hEJ e v) z j):=by
  match k with
  | 0=>simp[coord,aAy.row,hEJ,Entry.g,hg]
  | 1=>simp[coord,aAy.row,hEJ,Entry.h,hh]
  | 2=>rfl
  | _+3=>rfl
 refine⟨⟨fun h=>(h h₁).elim,fun h=>(h h₂).elim,fun h=>(h h₁).elim,ht.extra⟩,
  x,u,⟨?_,?_⟩,hsc⟩
 · intro j
   have h:=hx j
   exact⟨h.nonneg,h.hLi,h.child,fun k=>(h.slope k).trans_eq (he j k).symm,
    fun k=>(h.base k).trans_eq (he j k).symm,h.count⟩
 · exact fun j=>(hu j).trans_eq (he j j).symm
theorem pqZ{N:Net Ω (Fin 5)}{C:ℕ}{i:Bin}{Δ:Finset K}
  {cut:K→Ideal R}{ayn:Finset (Ideal R)}
  (offers:∀P∈ayn, ∃(v:Family)(z:ℚ),
   let e:=hEJ (hFn N C i E Δ cut (fun _=> .base) P) v
   hEI a P e z∧gil.gij sc e z):
  ∃(pick:Ideal R→Family) (z:Ideal R→ℚ), ∀P∈ayn,
   hEI a P (hFn N C i E Δ cut pick P) (z P) ∧
   gil.gij sc (hFn N C i E Δ cut pick P) (z P):=by
 letI:Inhabited Family:=⟨.base⟩
 choose! pick z ho using offers
 refine⟨pick,z,?_⟩
 intro P hp
 by_cases h:P= ⊥
 · have eq:hFn N C i E Δ cut pick P =
     hFn N C i E Δ cut (fun _=> .base) P:=by simp[hFn,h]
   rw[eq]
   exact pqY (v:=pick P) (by simp[hFn,h]) (by simp[hFn,h]) (ho P hp)
 · have eq:hFn N C i E Δ cut pick P =
     hEJ (hFn N C i E Δ cut (fun _=> .base) P) (pick P):=by
    simp[hFn,hEJ,h]
   rw[eq]
   exact ho P hp
end ahk.Certificate.a9e.Section
end
noncomputable section
namespace baw.avW.Mixed.dQE.kRE
open baw.baA ahk ahk.Geo ahk.Dual ahk.Certificate.a9e
open ahk.Certificate.a9e.Section ahk.Certificate.a9e.f8Q
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open a9c a9c.aAy
open scoped Classical
variable[iρ:bpB]{g:a5j}{w:K}{t:Finset K}{h:ℕ}
variable{N:Net Ω (Fin 5)}{rows:aeP (value 11168834)}{i j:Bin}{cut:K→Ideal R}
theorem kR8:kSa.E=(kR9.e:ℚ)/1000:=by
 rcases iρ with ⟨x⟩
 fin_cases x<;>rfl
private theorem pqX(aCF:kRY g w t h N rows i j cut)
  {E:ℚ}(he:E=(kR9.e:ℚ)/1000){a:Certificate.Interval.gio E}
  {ayn:Finset (Ideal R)}{r:Ideal R→Entry}{z:Ideal R→ℚ}{u:ℚ}
  (report:pqV a N (kR9.cost h*1000) rows i t
   (kR7 N (kR9.cost h*1000) i t cut) cut ayn r z u)
  (aKV:(∑P∈ayn,(r P).N)+pq2 t cut E +
   pq3 u i+(nU6 11168834 kR9.e i j).pqW<26494/100):
  False:=by
 subst E
 exact aCF.close report aKV
/-- Select the grades, charge all the registered rows and settle the window at its actual gate. -/
theorem kRY.kR2(aCF:kRY g w t h N rows i j cut)
  {O:Certificate.aOL.bpD.khO}{m:bpA}{ak5:a9c.avX}
  {s:Scheme}{probes:List Lot}{limit:ℕ}
  (bhv:bpC O m i ak5)
  (checked:kRX.kR3 i ak5 s probes limit=true)
  (offers:∀P∈hFt N (kR9.cost h*1000) i
    (kR7 N (kR9.cost h*1000) i t cut) cut,
   ∃(v:Dual.Family) (z:ℚ),
    let e:=hEJ (hFn N (kR9.cost h*1000) i kSa.E
     (kR7 N (kR9.cost h*1000) i t cut) cut (fun _=> .base) P) v
    hEI kSa.asH P e z∧gil.gij (kRX.score probes s) e z):
  False:=by
 have sel:=aCF.sel
 rw[←kR8] at sel
 obtain⟨hs,hm,ht,hc,hlots,hbill⟩:=
  kRX.kR3.sound checked sel.hFQ.aTj sel.hFQ.aih
 obtain⟨pick,z,hw⟩:=pqZ offers
 have hrow:=bhv.kSh sel.hFQ.valid
 have hpay:=kSe sel.hFy sel.hFQ bhv.hE4
 have rep:=aCF.reg.pq0 (p:=⟨ak5,0,[]⟩) (n:=ak5.n) aCF.data
  aCF.low (aCF.high.trans (by decide)) aCF.size sel kSa.aFk hrow hpay
  le_rfl ht kSa.range.2 pick z (fun P hp=>(hw P hp).1)
 have hu:value (ak5.row ak5.n).C≤1532:=hc.trans (by norm_num)
 have aKV:=kRX.nmo hs hm rep.amv.1
  (fun a ha=>bhv.dHd sel rep.src rep.reg rep.m0p rep.nVj
   (rep.height.1.trans hu) (rep.height.2.trans hu) a (hlots a ha))
  (fun P hp=>(hw P hp).2) rep.amv.2.le
 exact pqX aCF kR8 rep
  ((add_le_add_left (add_le_add_left aKV _) _).trans_lt hbill)
end baw.avW.Mixed.dQE.kRE
end
end
end
