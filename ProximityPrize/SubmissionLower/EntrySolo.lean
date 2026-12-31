import ProximityPrize.SubmissionLower.EntryDuetSheet1
import ProximityPrize.SubmissionLower.EntrySeedGrid
import ProximityPrize.SubmissionLower.MidPlan
import ProximityPrize.SubmissionLower.SwellTwin

set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Contact.MidSolo
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census ProximityPrize.Benchmark Koala73.Protocol Banner Biv Swell
open scoped Classical Pointwise
structure Window where
 a:ℕ
 w:ℕ
 l:ℕ
 block:Swell.Block
 tier:Swell.Tiers

def passes(b u x i:ℕ)(z:Window):Bool:=
 decide (z.a≤z.l) && z.block.mid_passes b u z.a z.w z.l 0 z.tier.cap i &&
  z.tier.mid_test b u z.a z.w z.l z.block.scale x (z.w/3) (2*z.w/3)

def ready(b u x:ℕ):ℕ→ List Window→Bool
 | i,[]=>decide ((b+u)*178305≤ i)
 | i,z::zs=>passes b u x i z && ready b u x z.block.top zs

structure Ready(b u x i j:ℕ):Prop where
 get:∀L h,h≤1042→i≤L→ L<j→(131071+h)*b≤L →
  ∃(a w l m e δ:ℕ) (o:Tiers),o.mid_test b u a w l e x (w/3) (2*w/3)=true ∧
   Biv.allowed (131071+h) L m e∧Funding b u L h l a w m e δ o.cap

variable{b u x i j n q:ℕ}

theorem Ready.cons{z:Window}(hz:passes b u x i z=true)
  (hr:Ready b u x z.block.top j):Ready b u x i j:=by
 constructor
 intro L h hh hl hr' hd
 by_cases he:L≤z.block.top
 · simp only[passes,Bool.and_eq_true,decide_eq_true_eq] at hz
   obtain⟨ha,hb⟩:=mid_coupon hz.1.1 hz.1.2 hh hl he hd
   exact⟨_,_,_,_,_,_,_,hz.2,ha,hb⟩
 exact hr.get L h hh (by omega) hr' hd

theorem Ready.append(a:Ready b u x i j)(c:Ready b u x j q):
  Ready b u x i q:=by
 constructor
 intro L h hh hl hr hd
 by_cases he:L<j
 · exact a.get L h hh hl he hd
 exact c.get L h hh (by omega) hr hd

theorem ready_sound{zs:List Window}(h:ready b u x i zs=true):
  Ready b u x i ((b+u)*178305):=by
 induction zs generalizing i with
 | nil=>
  rw[ready,decide_eq_true_eq] at h
  constructor
  intro L h' hh hl hr hd
  omega
 | cons z zs ih=>
  rw[ready,Bool.and_eq_true] at h
  exact Ready.cons h.1 (ih h.2)

structure Plan(b u n:ℕ):Prop where
 tall:MidGrid.Quote (117768^2) b u 292 128 n
 terms:∃x,MidAllows b u 0 0 n x∧Ready b u x (131071*b) ((b+u)*178305)


local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][CharP k 2130706433][CharP E 2130706433][Infinite E]
 {fam:Family}{ρ:K →+* k}{H R:Form k}{D:Polynomial k}{S:Axis k}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

variable{T:Finset K}{F:Form k}


private theorem mapped_frame{a w:ℕ}(h:F∈box k a w w):toE F∈flat.frame E a w:=by
 rw[flat_mem,base_degree,base_index]
 exact full_box.mp h

private theorem tall_cost(hA:Atom R H)
  (h:Full fam jets (toE H) H.totalDegree (Raw.index H) T)(g:MidConcrete k fam jets)
  (fit:Fits fam 132125)(ht:(H.totalDegree+Raw.index H)*178305≤altitude 132125 H):
  (T.card:ℚ)≤ mid_slice H.totalDegree (Raw.index H) 292 128:=by
 obtain⟨F,hF,hne⟩:=JointSeed.Ordinary.pick (JointSeed.Ordinary.ranked ρ fam)
 have f:=JointSeed.Ordinary.to_raw hF hne
 obtain⟨G,hG,hn,m,hh,ha⟩:=remove_tall hA ht f.ne f.height f.local_contact
  (full_box.mpr ⟨f.degree,f.order⟩)
 refine h.mid_intersection g.toMidSetup (mapped_frame hG)
  (fun he=>hn ((local_dvd hA.prime hA.degree_pos).mp he)) ?_
 intro z hz
 have hz':=h.inside hz
 rw[←aeval_eq_eval,←thick_one]
 exact sample_order (j:=0) (g:=46180) hz' (fit z hz') (by decide)
  (by rw[mul_zero,add_zero];exact hh) ha



private theorem left_reject{a w l m e n x cap:ℕ}{o:Tiers}{μ:I→ℕ}
  (τ:JetTrace ρ fam D S)(hh:Rich fam jets R H n)(g:MidConcrete k fam jets)
  (hd:D.natDegree≤1042)(ha:H.totalDegree≤a)(hw:Raw.index H≤w)
  (hc:MidAllows H.totalDegree (Raw.index H) 0 0 n x)
  (ht:o.mid_test H.totalDegree (Raw.index H) a w l e x (w/3) (2*w/3)=true)
  (hμ:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hv:Biv.allowed (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e)
  (hb:cap=limitAt (131071+D.natDegree)
   (altitude (131071+D.natDegree) H) m e+D.natDegree*a):
  finrank k (archive (grid ρ) (word ρ fam) (fun i=>m-e*μ i) H D
   (S.swap l) l a w (131071+D.natDegree) cap) ≤
  (l+1)*o.cap+(l+1)*columns (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H)
   (131071+D.natDegree) (cap-altitude (131071+D.natDegree) H):=by
 let V:=archive (grid ρ) (word ρ fam) (fun i=>m-e*μ i) H D
   (S.swap l) l a w (131071+D.natDegree) cap
 have hn:¬ toE H∣toE (1:Form k):=by simpa using hh.full.prime.not_dvd_one
 have ho:Raw.index (1:Form k)=0:=by
  simp[Raw.index,weightedTotalDegree,support_one,Finsupp.weight_apply]
 have hx:altitude (131071+D.natDegree) (1:Form k)=0:=by
  simp[Raw.altitude,weightedTotalDegree,support_one,Finsupp.weight_apply]
 obtain⟨U,hU,hi,hj⟩:=τ.mid_step (V:=V) (b:=cap) hh g hd hn ha hw
  (by rw[totalDegree_one,ho];exact hc) ht hμ
  (fun i=>unit_precision _ _) (by rw[hx,add_zero];exact hv)
  (by rw[hx,add_zero];exact hb) (by simp only[add_zero];exact le_rfl)
 have he:=hU.trans (show V≤physically k l a w (131071+D.natDegree) cap from archive_le)
 have hz:=layer_stop (H:=H) (r:=0) he (fun P hP=>hj P hP.1)
 rw[layer_start he] at hz
 exact hi.trans (Nat.add_le_add_left hz _)




theorem Plan.reject(z:Plan H.totalDegree (Raw.index H) n)
  (τ:JetTrace ρ fam D S)(hh:Rich fam jets R H n)(g:MidConcrete k fam jets)
  (hd:D.natDegree≤1042):False:=by
 let d:=131071+D.natDegree
 let L:=altitude d H
 have hc:d≤132125:=by dsimp[d];omega
 have fit:Fits fam 132125:=fun z hz=>(τ.fits z hz).trans hc
 by_cases ht:(H.totalDegree+Raw.index H)*178305≤L
 · have ht':=tall_cost hh.toAtom hh.full g fit (ht.trans (altitude_mono hc H))
   exact(not_lt_of_ge (Nat.cast_le.mpr hh.large.le:(n:ℚ)≤_)) (ht'.trans_lt z.tall.basic)
 have hb:d*H.totalDegree≤L:=altitude_degree d hh.prime.ne_zero
 have hlo:131071*H.totalDegree≤L:=(Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hb
 obtain⟨x,hx,hr⟩:=z.terms
 obtain⟨a,w,l,m,e,δ,o,ho,ha,hM⟩:=hr.get L D.natDegree hd hlo (lt_of_not_ge ht) hb
 choose μ hμ using fun i=>precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
 let cap:=limitAt d L m e+D.natDegree*a
 have hz:=left_reject (cap:=cap) τ hh g hd hM.meter.size hM.meter.width hx ho hμ ha rfl
 exact hz.not_gt (archive_surplus hh.toAtom τ.positive hM.large hM.small hM.labels S.stable
  hμ IRSProfile.card_index hM.meter hM.whole hM.extra)

end Aster71.Contact.MidSolo
end
namespace Aster71.Contact.MidSolo
noncomputable section

-- Tier k of the n equal subdivisions uses the exact integer abscissa
-- floor(k*u*w/(6*n)). Its quoted ordinate occupies one 32-bit field.
private def tierRows(u w n:ℕ):ℕ→ℕ→ℕ→ List (ℕ×ℕ)
 | 0,_,_=>[]
 | r+1,k,v=>
  (k*u*w/(6*n),v%4294967296) :: tierRows u w n r (k+1) (v/4294967296)

-- The fields below start with the low bits. End, scale, total degree,
-- width and length take 23, 15, 22, 21, 22 bits. The charge, cap and final
-- ordinate take 83, 94 and 32. An 11-bit excess above the depth bound of
-- Block.mid_passes precedes the ordinary tier ordinates.

def soloWindow(b u n v:ℕ):Window:=
 let j:=v%8388608
 let e:=(v >>> 23)%32768
 let a:=(v >>> 38)%4194304
 let w:=(v >>> 60)%2097152
 let l:=(v >>> 81)%4194304
 let d:=(v >>> 103)%2^83
 let c:=(v >>> 186)%2^94
 let z:=(v >>> 280)%4294967296
 let m:=(e*(j+47234)+j+131071*(a-b)+178304)/178305+(v >>> 312)%2048
 ⟨a,w,l,⟨m,e,j,d⟩,⟨c,z,tierRows u w n (n-1) 1 (v >>> 323)⟩⟩

open Aster71.Contact.MidPair.Duet.FastDuet
open Biv Swell

private def quickSolo(b u x i:ℕ)(z:Window):Bool:=
 atomN z.a fun a=>atomN z.w fun w=>atomN z.l fun l=>atomN z.block.scale fun e=>
 decide (a≤l) && z.block.mid_passes b u a w l 0 z.tier.cap i &&
  quickTier z.tier b u a w l e x (Nat.div w 3) (Nat.div (Nat.mul 2 w) 3)

private theorem quickSolo_eq(b u x i:ℕ)(z:Window):quickSolo b u x i z=passes b u x i z:=by
 simp only [quickSolo,atomNEq,quickTier_eq,passes] <;> rfl

def soloRows(b u x n j:ℕ):ℕ→ List ℕ→Bool
 | i,[]=>decide (i=j)
 | i,v::vs=>
  quickSolo b u x i (soloWindow b u n v) && soloRows b u x n j (v%8388608) vs

theorem readyRows{b u x i j:ℕ}(n:ℕ)(vs:List ℕ)
  (h:soloRows b u x n j i vs=true):Ready b u x i j:=by
 induction vs generalizing i with
 | nil=>
  rw[soloRows,decide_eq_true_eq] at h
  exact⟨by intro L h hh hl hr hd;omega⟩
 | cons v vs ih=>
  rw[soloRows,Bool.and_eq_true,quickSolo_eq] at h
  exact Ready.cons h.1 (ih h.2)

end
end Aster71.Contact.MidSolo
