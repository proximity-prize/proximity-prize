import ProximityPrize.SubmissionLower.EntrySeedApply
import ProximityPrize.SubmissionLower.MidPlan
import ProximityPrize.SubmissionLower.SwellTwin
import ProximityPrize.SubmissionLower.EntrySeedGrid
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
set_option autoImplicit false
noncomputable section
namespace Aster71.Contact.MidSeed
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census ProximityPrize.Benchmark Koala73.Protocol Banner Biv Swell
open scoped Classical Pointwise
set_option maxHeartbeats 4500000
set_option maxRecDepth 24000
structure Joined(b u n A U L h:ℕ):Prop where
 witness:∃(a w l m e M r p q δ δ₀ x y:ℕ) (o:Tiers),
  0<r∧M*178305≤217*178305+(r-1)*L∧w≤a∧w-u≤a-b∧a≤l ∧
  SlopeMeter b u a w m e A U y M r p q δ ∧
  MidAllows b u 0 0 n x∧o.mid_test b u a w l e x (w/3) (2*w/3)=true ∧
  Biv.allowed (131071+h) L m e∧L+131071*(a-b)≤limitAt (131071+h) L m e ∧
  Good b u a w l m e δ₀ o.cap L h ∧
  0<p∧262144*δ+q*(132125*cropDegree A U y) ≤
   p*(262144*δ₀)+q*((M*178305-r*(L+73*b))*cropCount A U y)

structure JointPlan(b u n A U:ℕ):Prop where
 reduced:A+b≤292∧U+u≤128
 tall:MidGrid.Quote (117768^2) b u 292 128 n
 care:∀L h,981≤h→h≤1042→(131071+h)*b≤L→ L≤(b+u)*178305 →
  Joined b u n A U L h

structure JointPlan₀(b u n A U:ℕ):Prop where
 reduced:A+b≤292∧U+u≤128
 tall:MidGrid.Quote (117768^2) b u 292 128 n
 care:∀L h,981≤h→h≤1042→(131071+h)*b≤L→ L≤(b+u)*178305 →
  ∃A' U',A'≤A∧U'≤U∧Joined b u n A' U' L h

private theorem seed_allowed_down{j m e L h:ℕ}(ha:allowed 132052 j m e)
  (hl:L≤j)(hlo:981≤h)(hhi:h≤1042):allowed (131071+h) L m e:=by
 have hx:=Nat.mul_le_mul_left e (show L+178305-(131071+h)≤j+178305-132052 by omega)
 exact⟨by omega,(Nat.add_le_add hx hl).trans ha.2⟩

private theorem seed_lower_line{i b h p q:ℕ}(hlo:981≤h)(hhi:h≤1042)
  (hline:OnLine p q 981 h 1042)(hi:i≤132052*b∨132113*b≤ i):
  OnLine p q (max i (132052*b)) (max i ((131071+h)*b)) (max i (132113*b)):=by
 have hm:=Nat.mul_le_mul_right b (show 132052≤131071+h by omega)
 have hM:=Nat.mul_le_mul_right b (show 131071+h≤132113 by omega)
 rcases hi with hi|hi
 · rw[max_eq_right hi,max_eq_right (hi.trans hm),max_eq_right (hi.trans (hm.trans hM))]
   exact((OnLine.fixed p q 131071).add hline).right b
 · rw[max_eq_left (hm.trans (hM.trans hi)),max_eq_left (hM.trans hi),max_eq_left hi]
   exact OnLine.fixed ..

theorem _root_.Aster71.Swell.Good.seed_trapezoid{b u a w l m e δ c i j h L:ℕ}
  (hs:allowed 132052 j m e)(hi:i≤132052*b∨132113*b≤ i)(hj:max i (132113*b)≤j)
  (h₀:Good b u a w l m e δ c (max i (132052*b)) 981)
  (h₁:Good b u a w l m e δ c (max i (132113*b)) 1042)
  (h₂:Good b u a w l m e δ c j 981)(h₃:Good b u a w l m e δ c j 1042)
  (hlo:981≤h)(hhi:h≤1042)(hl:i≤L)(hr:L≤j)(hd:(131071+h)*b≤L):
  Good b u a w l m e δ c L h:=by
 obtain⟨p,q,hp,hq⟩:=weights hlo hhi
 have hleft:=max_le hl hd
 have hlow:max i (132052*b)≤j:=
  (max_le_max_left i (Nat.mul_le_mul_right b (by decide:132052≤132113))).trans hj
 have hx:=seed_allowed_down hs (hleft.trans hr) hlo hhi
 have hy:=seed_allowed_down hs le_rfl hlo hhi
 have hA:=Good.linear hp (seed_lower_line hlo hhi hq hi) hq
  (seed_allowed_down hs hlow le_rfl (by decide)) hx
  (seed_allowed_down hs hj (by decide) le_rfl) h₀ h₁
 have hB:=Good.linear hp (OnLine.fixed p q j) hq
  (seed_allowed_down hs le_rfl le_rfl (by decide)) hy
  (seed_allowed_down hs le_rfl (by decide) le_rfl) h₂ h₃
 obtain⟨r,s,hp,hr'⟩:=weights hleft hr
 exact Good.linear hp hr' (OnLine.fixed r s h) hx (seed_allowed_down hs hr hlo hhi) hy hA hB

local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][CharP k 2130706433][CharP E 2130706433][Infinite E]
 {fam:Family}{ρ:K →+* k}{H R:Form k}{D:Polynomial k}{S:Axis k}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

private theorem slope_rank{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
  {a w m e A U y M r p q δ:ℕ}
  (hm:SlopeMeter H.totalDegree (Raw.index H) a w m e A U y M r p q δ)
  (hh:Atom R H)(hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hc:Fintype.card ι=262144)(d n:ℕ):
  p*(∑i,leftRank H a w d n (m-e*μ i) (pin i) (msg i)) +
  q*(∑i,cropCost A U y (M-r*μ i))≤262144*δ:=by
 let rankCost (i:ι):=leftRank H a w d n (m-e*μ i) (pin i) (msg i)
 let rightCost (i:ι):=cropCost A U y (M-r*μ i)
 change p*(∑i,rankCost i)+q*(∑i,rightCost i)≤_
 rw[mul_sum,mul_sum,←sum_add_distrib,←hc,←card_univ,←smul_eq_mul,←sum_const]
 refine sum_le_sum fun i _=> ?_
 obtain⟨t,ht,hbal⟩:=hm.enough
 have hr:=modTest_bound (H:=H) (full_box.mpr ⟨le_rfl,le_rfl⟩)
  hm.degree hm.width (hp i) hbal (show m-e*μ i-μ i≤t by omega)
  (physical k a w w d n) phys_le
 have hl:=hm.tariff _ (contact_bound hh (hp i).divides)
 rw[Nat.succ_mul,←Nat.sub_sub] at hl
 have hx:=(Nat.add_le_add_right (Nat.mul_le_mul_left p hr) (q*rightCost i)).trans hl
 rw[mul_add,add_right_comm] at hx
 exact Nat.le_of_add_le_add_right hx

private theorem shift_altitude{h:ℕ}(hh:981≤h):
  altitude 132125 H≤altitude (131071+h) H+73*H.totalDegree:=by
 apply altitude_iff.mpr
 intro i hi
 have he:=Raw.ceiling (131071+h) H i hi
 have hg:Finsupp.degree i≤H.totalDegree:=le_totalDegree hi
 have hm:132125*Finsupp.degree i≤(131071+h)*Finsupp.degree i+73*Finsupp.degree i:=by
  rw[←Nat.add_mul]
  exact Nat.mul_le_mul_right _ (by omega)
 have hx:=Nat.mul_le_mul_left 73 hg
 change (H.coeff i).natDegree+132125*Finsupp.degree i≤_
 change (H.coeff i).natDegree+(131071+h)*Finsupp.degree i≤_ at he
 omega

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

theorem Joined.seed{n A U:ℕ}
  (joined:Joined H.totalDegree (Raw.index H) n A U
   (altitude (131071+D.natDegree) H) D.natDegree)
  (τ:JetTrace ρ fam D S)(g:MidConcrete k fam jets)
  (hh:Rich fam jets R H n)(hlo:981≤D.natDegree)(hhi:D.natDegree≤1042):
  ∃F:Form k,Residual ρ fam E H F A U:=by
 let d:=131071+D.natDegree
 let L:=altitude d H
 have hd:d≤132125:=by dsimp[d];omega
 have fit:Fits fam 132125:=fun z hz=>(τ.fits z hz).trans hd
 have hmono:L≤altitude 132125 H:=altitude_mono hd H
 obtain⟨a,w,l,m,e,M,r,p,q,δ,δ₀,x,y,o,hr,hM,ha,hw,hal,hm,hx,htest,had,hbound,hgood,hp,hsum⟩:=
  joined.witness
 change 262144*δ+q*(132125*cropDegree A U y) ≤
  p*(262144*δ₀)+q*((M*178305-r*(L+73*H.totalDegree))*cropCount A U y) at hsum
 choose μ hμ using fun i=>precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
 let cap:=limitAt d L m e+D.natDegree*a
 let cost:= ∑i,cropCost A U y (M-r*μ i)
 have hcost:p*(∑i,leftRank H a w d cap (m-e*μ i) (grid ρ i) (word ρ fam i))+
   q*cost≤262144*δ:=slope_rank hm hh.toAtom hμ IRSProfile.card_index d cap
 have he:cost+132125*cropDegree A U y <
   (M*178305-r*altitude 132125 H)*cropCount A U y:=by
  by_contra! hle
  have hshift:=Nat.sub_le_sub_left (Nat.mul_le_mul_left r (shift_altitude (H:=H) hlo))
   (M*178305)
  have hv:q*((M*178305-r*(L+73*H.totalDegree))*cropCount A U y) ≤
    q*cost+q*(132125*cropDegree A U y):=
   (Nat.mul_le_mul_left q ((Nat.mul_le_mul_right (cropCount A U y) hshift).trans hle)).trans_eq
    (Nat.mul_add q cost (132125*cropDegree A U y))
  have hb: ∑i,leftRank H a w d cap (m-e*μ i) (grid ρ i) (word ρ fam i)≤262144*δ₀:=by
   apply Nat.le_of_mul_le_mul_left _ hp
   have htotal:=(Nat.add_le_add_right hcost (q*(132125*cropDegree A U y))).trans
    (hsum.trans (Nat.add_le_add_left hv (p*(262144*δ₀))))
   rw[Nat.add_assoc] at htotal
   exact Nat.le_of_add_le_add_right htotal
  have hz:=left_reject (cap:=cap) τ hh g hhi hm.degree hm.width hx htest hμ had rfl
  exact hz.not_gt (hybrid_surplus (S:=S) hh.toAtom τ.positive ha hw hal hm.degree hm.width
   hb hbound hgood)
 obtain⟨F,hF,hF₀,hcontact⟩:=
  split_crop (pin:=grid ρ) (msg:=word ρ fam) (r₀:=fun i=>M-r*μ i) hm.two hm.narrow he
 have hM':=hM.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (r-1) hmono) _)
 exact⟨F,assemble fit hh.prime.ne_zero hr hM' hμ hF hF₀ hcontact⟩

theorem JointPlan₀.seed{n A U:ℕ}(plan:JointPlan₀ H.totalDegree (Raw.index H) n A U)
  (τ:JetTrace ρ fam D S)(g:MidConcrete k fam jets)
  (hh:Rich fam jets R H n)(hlo:981≤D.natDegree)(hhi:D.natDegree≤1042):
  ∃F:Form k,Residual ρ fam E H F A U:=by
 let d:=131071+D.natDegree
 have hd:d≤132125:=by dsimp[d];omega
 have fit:Fits fam 132125:=fun z hz=>(τ.fits z hz).trans hd
 by_cases ht:(H.totalDegree+Raw.index H)*178305≤altitude 132125 H
 · exfalso
   exact(not_lt_of_ge (Nat.cast_le.mpr hh.large.le:(n:ℚ)≤(hits fam jets H).card))
    ((MidPair.tall_cost hh.toAtom hh.full g fit ht).trans_lt plan.tall.basic)
 have htop:=(altitude_mono hd H).trans (le_of_lt (lt_of_not_ge ht))
 obtain⟨A',U',ha,hu,hjoined⟩:=
  plan.care _ _ hlo hhi (altitude_degree _ hh.prime.ne_zero) htop
 obtain⟨F,hF⟩:=hjoined.seed τ g hh hlo hhi
 exact⟨F,hF.nonzero,hF.degree.trans ha,hF.width.trans hu,hF.height,hF.hits⟩

theorem JointPlan.seed{n A U:ℕ}(plan:JointPlan H.totalDegree (Raw.index H) n A U)
  (τ:JetTrace ρ fam D S)(g:MidConcrete k fam jets)
  (hh:Rich fam jets R H n)(hlo:981≤D.natDegree)(hhi:D.natDegree≤1042):
  ∃F:Form k,Residual ρ fam E H F A U:=by
 let flexible:JointPlan₀ H.totalDegree (Raw.index H) n A U:=
  ⟨plan.reduced,plan.tall,fun L h hlo hhi hl hh=>
   ⟨A,U,le_rfl,le_rfl,plan.care L h hlo hhi hl hh⟩⟩
 exact flexible.seed τ g hh hlo hhi

end Aster71.Contact.MidSeed
end
noncomputable section
namespace Aster71.Contact.MidSeed.Rise
section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Finset Tests Biv Swell MidGrid
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w A U L M δ:ℕ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
def ValidBridge(b u n A U L h:ℕ):=
 ∃(a w l m e M r p q δ δ₀ x y:ℕ) (o:Tiers),
  0<r∧M*178305≤217*178305+(r-1)*L∧w≤a∧w-u≤a-b∧a≤l ∧
  SlopeMeter b u a w m e A U y M r p q δ ∧
  MidAllows b u 0 0 n x∧o.mid_test b u a w l e x (w/3) (2*w/3)=true ∧
  Biv.allowed (131071+h) L m e∧L+131071*(a-b)≤limitAt (131071+h) L m e ∧
  Good b u a w l m e δ₀ o.cap L h ∧
  0<p∧262144*δ+q*(132125*cropDegree A U y) ≤
     p*(262144*δ₀)+q*((M*178305-r*(L+73*b))*cropCount A U y)

structure Bridge where
 top:ℕ
 a:ℕ
 w:ℕ
 l:ℕ
 m:ℕ
 e:ℕ
 M:ℕ
 r:ℕ
 p:ℕ
 q:ℕ
 bill:ℕ
 left:ℕ
 price:ℕ
 trim:ℕ
 tiers:Tiers

theorem bridge_linear{slope k₀ i' h' k':ℕ}(hp:0<p+q)
  (hj:OnLine p q i j k₀)(hh:OnLine p q i' h' k')
  (hi:Biv.allowed (131071+i') i m e)(hd:Biv.allowed (131071+h') j m e)
  (hk:Biv.allowed (131071+k') k₀ m e)
  (h₀:Good b u a w l m e (δ+slope*i) c i i')
  (h₁:Good b u a w l m e (δ+slope*k₀) c k₀ k'):
  Good b u a w l m e (δ+slope*j) c j h':=by
 have ht:=hj.limits ((OnLine.fixed p q 131071).add hh) hi hd hk
 have hδ:OnLine p q (δ+slope*i) (δ+slope*j) (δ+slope*k₀):=
  (OnLine.fixed p q δ).add (hj.scale slope)
 have hr:=((((((ht.right (sizeBox (a-b) (w-u))).add
  (OnLine.fixed p q (131071*degBox a w))).add (hh.right (derBox a w))).add
  (hδ.scale 262144)).add (OnLine.fixed p q c)).scale (l+1)).add
  (hh.right (poleBox a w))
 have hs:=(((((ht.right (sizeBox a w)).add (hj.right (sizeBox (a-b) (w-u)))).add
  (OnLine.fixed p q (131071*degBox (a-b) (w-u)))).add
  (hh.right (derBox (a-b) (w-u)))).scale (l+1)).add (hh.right (poleBox (a-b) (w-u)))
 exact hr.below.strict hs hp h₀ h₁

private theorem rise_allowed_down{j m e L h:ℕ}(ha:allowed 132052 j m e)
  (hl:L≤j)(hlo:981≤h)(hhi:h≤1042):allowed (131071+h) L m e:=by
 have hx:=Nat.mul_le_mul_left e (show L+178305-(131071+h)≤j+178305-132052 by omega)
 exact⟨by omega,(Nat.add_le_add hx hl).trans ha.2⟩

private theorem rise_lower_line{i b h p q:ℕ}(hlo:981≤h)(hhi:h≤1042)
  (hline:OnLine p q 981 h 1042)(hi:i≤132052*b∨132113*b≤ i):
  OnLine p q (max i (132052*b)) (max i ((131071+h)*b)) (max i (132113*b)):=by
 have hm:=Nat.mul_le_mul_right b (show 132052≤131071+h by omega)
 have hM:=Nat.mul_le_mul_right b (show 131071+h≤132113 by omega)
 rcases hi with hi|hi
 · rw[max_eq_right hi,max_eq_right (hi.trans hm),max_eq_right (hi.trans (hm.trans hM))]
   exact((OnLine.fixed p q 131071).add hline).right b
 · rw[max_eq_left (hm.trans (hM.trans hi)),max_eq_left (hM.trans hi),max_eq_left hi]
   exact OnLine.fixed ..

theorem bridge_quad{slope:ℕ}
  (hs:allowed 132052 j m e)(hi:i=132052*b∨132113*b≤ i)(hj:max i (132113*b)≤j)
  (h₀:Good b u a w l m e (δ+slope*i) c i 981)
  (h₁:Good b u a w l m e (δ+slope*(max i (132113*b))) c (max i (132113*b)) 1042)
  (h₂:Good b u a w l m e (δ+slope*j) c j 981)(h₃:Good b u a w l m e (δ+slope*j) c j 1042)
  (hlo:981≤h)(hhi:h≤1042)(hl:i≤L)(hr:L≤j)(hd:(131071+h)*b≤L):
  Good b u a w l m e (δ+slope*L) c L h:=by
 have hh₀:max i (132052*b)=i:=max_eq_left (by omega)
 obtain⟨p,q,hp,hq⟩:=weights hlo hhi
 have hleft:=max_le hl hd
 have hlow:max i (132052*b)≤j:=
  (max_le_max_left i (Nat.mul_le_mul_right b (by decide:132052≤132113))).trans hj
 have hx:=rise_allowed_down hs (hleft.trans hr) hlo hhi
 have hy:=rise_allowed_down hs le_rfl hlo hhi
 have hA:=bridge_linear (δ:=δ) (slope:=slope) hp (rise_lower_line hlo hhi hq (hi.imp_left Eq.le)) hq
  (rise_allowed_down hs hlow le_rfl (by decide)) hx
  (rise_allowed_down hs hj (by decide) le_rfl) (by rw[hh₀];exact h₀) h₁
 have hB:=bridge_linear (δ:=δ) (slope:=slope) hp (OnLine.fixed p q j) hq
  (rise_allowed_down hs le_rfl le_rfl (by decide)) hy
  (rise_allowed_down hs le_rfl (by decide) le_rfl) h₂ h₃
 obtain⟨r,s,hp,hr'⟩:=weights hleft hr
 exact bridge_linear hp hr' (OnLine.fixed r s h) hx (rise_allowed_down hs hr hlo hhi) hy hA hB

def Bridge.test(b u n A U i:ℕ)(y:Bridge):=
 let⟨j,a,w,l,m,e,M,r,p,q,δ,δ₀,x,y₀,o⟩:=y
 let slope:=(q*r*cropCount A U y₀+262144*p-1)/(262144*p)
 decide (0<r∧M*178305≤217*178305+(r-1)*i∧w≤a∧w-u≤a-b∧a≤l∧U≤A ∧
  (i=132052*b∨132113*b≤ i)∧max i (132113*b)≤j ∧
  e*(j+178305-132052)+j+131071*(a-b)≤m*178305 ∧
  MidAllows b u 0 0 n x∧0<p ∧
  262144*δ+q*(132125*cropDegree A U y₀)+q*r*(73*b)*cropCount A U y₀ ≤
   p*(262144*δ₀)+q*(M*178305*cropCount A U y₀)) &&
  o.mid_test b u a w l e x (w/3) (2*w/3) &&
  corner b u a w l m e (δ₀+slope*i) o.cap i 981 &&
  corner b u a w l m e (δ₀+slope*max i (132113*b)) o.cap (max i (132113*b)) 1042 &&
  corner b u a w l m e (δ₀+slope*j) o.cap j 981 &&
  corner b u a w l m e (δ₀+slope*j) o.cap j 1042 &&
  slopeMeterTest b u a w m e A U y₀ M r p q δ

theorem Bridge.sound{y:Bridge}(hy:y.test b u n A U i=true)(hlo:981≤h)(hh:h≤1042)
  (hl:i≤L)(hr:L≤y.top)(hd:(131071+h)*b≤L):
  ValidBridge b u n A U L h:=by
 rcases y with ⟨j,a,w,l,m,e,M,r,p,q,δ,δ₀,x,y₀,o⟩
 let slope:=(q*r*cropCount A U y₀+262144*p-1)/(262144*p)
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at hy
 obtain⟨⟨⟨⟨⟨⟨⟨ht,hM,hw,hu,ha,hU,hi,hj,hk,hx,hp,hs⟩,ho⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩:=hy
 change L≤j at hr
 have had:Biv.allowed 132052 j m e:=⟨by decide,(Nat.le_add_right ..).trans hk⟩
 have hb:L+131071*(a-b)≤limitAt (131071+h) L m e:=by
  have hv:=Nat.mul_le_mul_left e (show L+178305-(131071+h)≤j+178305-132052 by omega)
  unfold limitAt
  omega
 refine⟨a,w,l,m,e,M,r,p,q,δ,δ₀+slope*L,x,y₀,o,ht,hM.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (r-1) hl) _),hw,hu,ha,slopeMeterTest.sound hm,hx,ho,
  rise_allowed_down had hr hlo hh,hb,bridge_quad (δ:=δ₀) (slope:=slope) had hi hj (corner_sound hw hu h₀)
  (corner_sound hw hu h₁) (corner_sound hw hu h₂) (corner_sound hw hu h₃) hlo hh hl hr hd,hp,?_⟩
 have hdiv:q*r*cropCount A U y₀≤p*(262144*slope):=by
  have hm':0<262144*p:=by omega
  have h1:262144*p*slope+(q*r*cropCount A U y₀+262144*p-1)%(262144*p) =
    q*r*cropCount A U y₀+262144*p-1:=Nat.div_add_mod ..
  have h2:=Nat.mod_lt (q*r*cropCount A U y₀+262144*p-1) hm'
  have h3:262144*p*slope=p*(262144*slope):=by ring
  omega
 have hL:q*r*cropCount A U y₀*L≤p*(262144*(slope*L)):=by
  have hmul:=Nat.mul_le_mul_right L hdiv
  have h1:p*(262144*slope)*L=p*(262144*(slope*L)):=by ring
  omega
 have hsub:M*178305≤(M*178305-r*(L+73*b))+r*(L+73*b):=by omega
 have hqsub:=Nat.mul_le_mul_left q (Nat.mul_le_mul_right (cropCount A U y₀) hsub)
 have heq1:p*(262144*(δ₀+slope*L))=p*(262144*δ₀)+p*(262144*(slope*L)):=by ring
 have heq2:q*(((M*178305-r*(L+73*b))+r*(L+73*b))*cropCount A U y₀) =
   q*((M*178305-r*(L+73*b))*cropCount A U y₀)+q*r*cropCount A U y₀*L+q*r*(73*b)*cropCount A U y₀:=by ring
 omega

def bridges(b u n A U j:ℕ):ℕ→ List Bridge→Bool
 | i,[]=>decide (j≤ i)
 | i,y::ys=>y.test b u n A U i && bridges b u n A U j (y.top+1) ys

theorem bridges.sound{ys:List Bridge}(hy:bridges b u n A U j i ys=true)(hlo:981≤h)(hh:h≤1042)
  (hi:i≤L)(hl:L<j)(hd:(131071+h)*b≤L):ValidBridge b u n A U L h:=by
 induction ys generalizing i with
 | nil=>
  rw[bridges,decide_eq_true_eq] at hy
  omega
 | cons y ys ih=>
  rw[bridges,Bool.and_eq_true] at hy
  by_cases hx:L≤y.top
  · exact y.sound hy.1 hlo hh hi hx hd
  exact ih hy.2 (by omega)

def Band(b u n A U i j:ℕ):=
 ∀L h,981≤h→h≤1042→i≤L→ L<j→(131071+h)*b≤L→ValidBridge b u n A U L h

theorem bandOf(ys:List Bridge)(hy:bridges b u n A U j i ys=true):
  Band b u n A U i j:=
 fun _ _ hlo hh hi hl hd=>bridges.sound hy hlo hh hi hl hd

theorem Band.append(s:Band b u n A U i j)(t:Band b u n A U j l):
  Band b u n A U i l:=by
 intro L h hlo hh hi hl hd
 rcases lt_or_ge L j with hj | hj
 · exact s _ _ hlo hh hi hj hd
 exact t _ _ hlo hh hj hl hd

theorem joined_of_band(h:Band b u n A U (132052*b) ((b+u)*178305+1))
  (limits:A+b≤292∧U+u≤128∧MidGrid.Quote (117768^2) b u 292 128 n):
  JointPlan b u n A U:=by
 refine⟨⟨limits.1,limits.2.1⟩,limits.2.2,?_⟩
 intro L h' hlo hh hl hr
 have hi:132052*b≤L:=(Nat.mul_le_mul_right b (show 132052≤131071+h' by omega)).trans hl
 exact⟨h L h' hlo hh hi (by omega) hl⟩
def rowPairs(w u n:ℕ):ℕ→ℕ→ List (ℕ×ℕ)
 | 0,_=>[]
 | k+1,z=>(u*w*(n-k-1)/(6*n),z%4294967296)::rowPairs w u n k (z/4294967296)

def ledger(u w n z cap:ℕ):Tiers:=
 ⟨cap,z%4294967296,rowPairs w u n (n-1) (z/4294967296)⟩

end
section
open Finset Tests Biv Swell MidGrid
variable {b u n A U i j : ℕ}
-- The first twelve fields have the order used by Bridge, then trim,
-- number of tiers, cap and the original base 2^32 ledger. The price
-- x and the index u are common to every bridge in the band.
def bridgeWord (u x d : ℕ) : Bridge :=
  let w := (d>>>45)%2097152
  ⟨(d%8388608),((d>>>23)%4194304),w,((d>>>66)%4194304),((d>>>88)%4194304),((d>>>110)%32768),
    ((d>>>125)%1024),((d>>>135)%64),((d>>>141)%128),((d>>>148)%9223372036854775808),((d>>>211)%618970019642690137449562112),((d>>>300)%9671406556917033397649408),
    x,((d>>>383)%64),ledger u w ((d>>>389)%16) (d>>>487) ((d>>>393)%19807040628566084398385987584)⟩

theorem wordBand (x : ℕ) (ds : List ℕ)
    (hy : bridges b u n A U j i (ds.map (bridgeWord u x))=true) :
    Band b u n A U i j :=
  bandOf _ hy

end
section
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 25000000
set_option maxRecDepth 22000
section
private theorem rt2_5_10345_260_108p0:Band 2 5 10345000000000000 260 108 264104 1248136:=
 wordBand 10341725299 [0x31e214202be9e28025fd5018202288581a65bcc814e01db80fcd4d700bc9cc2837e212280003344ae47b4fae937ba3b358000982890aceea148deb00016068aa16eb255f4ff880000c1061f7ad804a29962ea046870310a3040d8c2edcb0562c5,
0x28401bb8236c83d01ea1ee7819e51610153f9b2010c50a500ca44a88095b47d02d1da1d000015044aac3eaedc534f313780003d565d9ef67b4ba4e00010820f9cdb23c332ac100000a77239db1cd7421961e9837b51267d74345f624d6c081902,
0x3305a3002ccbd63026a53da820a983581acade001521bfe80fe8eda80bbefca0393fb540000312851865ed018f469c93b00008673ceb441636326c00008f335ca0db76897e28800006cd120014a11619921c704241c321df8421ac2b7c60d857d,
0x47c7fd083f3252e0369d6dd82e0a1e18257967401cee04d015a4b9f00fc74fd0505e3e80000b3107b292be133a7e563348001de85e01007fa04f6d000dc0f3ace9b45cf335010000bb772b29437368119614105a4884045545b3883bdc4930b87] Kq

theorem rt2_5_10345_260_108:JointPlan 2 5 10345000000000000 260 108:=joined_of_band rt2_5_10345_260_108p0 Kq
private theorem rt3_5_10345_260_108p0:Band 3 5 10345000000000000 260 108 396156 1426441:=
 wordBand 10341147412 [0x3bb89d38349a77682d8b42c8269329101fc1e7c819376910133e0d300e92691842e109200006b2ef6e8ad2a7cf5b4f73680012f5678ec192fbeafd000219e2b9342174ef507d800012080abde54f38299c3678536fa3de2f44d7d637035077771,
0x2b09e6c825e704e020cea2481bc6940816d9c820121ee8d00dcaf4c00a658558303c0b600001c71c8e168dc15347913378000503fb6ca39c0416fb0000899af451937c15c9198000054acf1dae7b2e219c20343b93b2bc5d837e0a272320a4f5e,
0x72717fb0648676f056d60008498a04703c873498300a898824a13eb81bb2a598805d1448005425c16abaf701a748de534000e7c7c37b078e72a951002a7fc3c9dee086e636248001e1bd154bbb093e199c40a099b3978782893cbc645408fff39,
0x89fdb698794daa38689e92a85874a8b848e8fd383a0543302c7756f021ef2e789aae98c8009e02269ea2c54e9b8d3bb3480190cad52d28f4f2a06d000a52f6fe2b31c60d2ec500007381d94f4bd10819a64440aaaaca1d094b13e26e17d95c408] Kq

theorem rt3_5_10345_260_108:JointPlan 3 5 10345000000000000 260 108:=joined_of_band rt3_5_10345_260_108p0 Kq
private theorem rt4_5_10345_260_108p0:Band 4 5 10345000000000000 260 108 528208 1604746:=
 wordBand 10340569524 [0x3894089831dc9bf82b346ba824a3bd401e3a6cf8181859a0128680280e37ba403f55f23800057a6580aa91d74793475368000ec4bec8d4501405710001d8758f7aba3fed0ed480000f73a163aa573e29a432044df2a3d66384946c3303f898c1d,
0x2a3a25802535fa28203d0c481b558e80168b0c6811f535700dca4cf00a8faf202f5567a00001aebc782242bd16d52d3330000487f9383cb9255923000073758f46911c72d1928000044ccb4f3b672a21a41eb839d522d7fe436b4c25bfc8c85ba,
0x4574db903d0997e034b45e002cb1453824ddb7701d60ba6816936088114f70284de05020000b6d0b415153c93902f7b3a8001d65393a960c697f0b00024f29281242c0caa49000001a8c5dc58d4f1a199c26045ad674d12b85968c3af009278f5,
0x88c44be8783dfb2067b8ab105789199848211490395dc6602beab6d021736680994b59e0009658208a908d05861a885350016074dca1183e836499003d4b296d03fd91fcd4ab0002ab07ae9e7a013419aa4100a2afa9aa0f0af84468425187c89] Kq

theorem rt4_5_10345_260_108:JointPlan 4 5 10345000000000000 260 108:=joined_of_band rt4_5_10345_260_108p0 Kq
private theorem rt5_5_10345_260_108p0:Band 5 5 10345000000000000 260 108 660260 1783051:=
 wordBand 10339991637 [0x50d8f868472823a83d892b5034065fd82ab27e8821b58c60196e38d812d9a5785ab054b0001710aead3fd857ad8aaab348003c0ed530b2456edcaf000858e1311647b2c8628e8000503e6152e6d73a21a43a946dd45450730692e647d188ba0ca,
0x3875875031c365502b20e02024965ca01e33af7818191700129061200e4bad483f569928000545d5f3d25c7e57d449b3a0000cf9fdd2185219c6a80001a8c57a03868c273ed600001049cb5008173421a4274c49f233df500491602fed28ebc19,
0x5ec9fa805354d8d047e46b503d03c5503266eb9028448a201f18b648180c0d806a3f9f200027e6e454b65bf9f4615c13480060e72c4cab0a2f5cf4001a7a5430f19517cdcc170001267e842d0ced5819a43220796916b0be479b264e57494f2b8,
0x8a1d4a587973a96868cb43f8583175c848a3efc039ba7b082c20da402185fd609ac7b9e0009946281b2c509780217d53500149ef38945f245fc643007a2c00cf59d287a7470b000540df643c696f6a19b03dcc9cf479628e0b0fe26404e9b350a] Kq

theorem rt5_5_10345_260_108:JointPlan 5 5 10345000000000000 260 108:=joined_of_band rt5_5_10345_260_108p0 Kq
private theorem rt5_5_40000_176_74p0:Band 5 5 40000000000000000 176 74 660260 1783051:=
 wordBand 39994991637 [0x398a2e28327330f02b60ccb82455b3181d572b3016710e800fc3f52009ca62e840a440880005c4cc3b7dece9e184637300001143379846ef31583c0001e6a1bae4c8211305520000392ae0b0eee34a313849dc50ef7417c844bd38337e00ba0ca,
0x2d9b3210281a5df022a208001d37313817e340b812b9be400deb99300a0394703321f958000243f97f5b08ed46be7512c0000685f1b563a7e7449000013d84aa82b239a7c1768000244c7fdf64227e314038783f491806fdc3b84e27a3b0ebc19,
0x4f58a4b845c741403c454be832db4b902999b28820a35a68184e4e40118d3c9858f441580013ec066e56b7c100f7fb52e800375e95eb369a0e195d00030247b5a1fe777b387c00006b9351c71d6120293e53c06a77de9969c678384259811d769,
0x4abde38041c0191038d198802ffadec0274c7b501ee8cbe81723835810e3ca7053c60678000ed1f91d9060d1fc919372d80027a8eeb2dbf9c8642b00033fe07fa332c3681aec000072f6bf5b52d52e294a487c600b2f1808c6166c3b32094f2ba,
0x477992f03ecd9f48362d38f82d9ef900252fa4501cfa496815441c780ede8b10503441d8000b6cdff911aaa8d0c9c192d8001c6dfabc44662adbae000506baa3a4ea4254c3fd8000dc5a72d58d3952214635f855936bb31685d83434fc8980e0c,
0x605c44b05476181848ba57683d104e70318499c826330b981b654ec8121504d06c455ba00020e09eea7b8e92df51c712a8004a49d16a8e392927cb000b4365fa94b63724655c8001f44055767d254021503b2c67533bebfa07e6b63fd3c1b350a] Kq

theorem rt5_5_40000_176_74:JointPlan 5 5 40000000000000000 176 74:=joined_of_band rt5_5_40000_176_74p0 Kq
private theorem rt6_5_10345_260_108p0:Band 6 5 10345000000000000 260 108 792312 1961356:=
 wordBand 10338402446 [0x46342ad83dd9c06035917b602d65653025683a901dc092c816c778b0115ab5304e9aea40000d3f801fb11a1bd7e8c053700020e0210ee3098aa5c400074fabd865a7f979563880003b370ea8911a6a29b23a5c5ddcb3bfa7c5b0503c8eb0db576,
0x49a7d7a040fd2758386f6c9030061d5827d8cbe020161af819246b1813e9249052972118000ff3e7c40973edc0052a733800264323525e9a3512ab000b7aa5aa90a0648a52bb00006ab635d489bd7a21ae3298612cc50215c5ee0e3e9b910f275,
0xa58896b091a511887dc36b586ac8b9f8588930a04733549837a901602bea4568b96d54f801722f20115daddfb54d6a335003410725474e6f75727a006f9a57d12bb4fc3c9baf8004cf3626662c262a19a85420cdb43b2e7c4d34e883fc9176c74,
0x93fe6d988233a200706a67c05ea39cd04db2a7a83dce09102f546b482412bbb0a5ca60f000c3c07d0484856f2357477350017b2480a516835a41390090b0127e21c426184cfd0006284b29a5ce1d6819b63d649e90c8aa00cbd05e6481a9ded8b] Kq

theorem rt6_5_10345_260_108:JointPlan 6 5 10345000000000000 260 108:=joined_of_band rt6_5_10345_260_108p0 Kq
private theorem rt6_5_40000_176_74p0:Band 6 5 40000000000000000 176 74 792312 1961356:=
 wordBand 39993402446 [0x472d30703e641c40359fe6502ce39e50243528181ba14528134c59500bc227c04ff9bd90000dbea4cc58491ec4cd96f3000026641e10382e253ed60000dd4a0d80646029da8a0000273b90e172fb0c212c445c61e423c0cf85de023ebc08db576,
0x2441afe81fe4bcb81b8f249017450c88130e31e80efb73200b351bf0082b2d3828a39d300000ed153ffd2d942c6657d300000274c14d89f4328d260000285d56899dcdcbd7d1000007038036c22522213021f03118a5ce9302f41a1f0dc90f275,
0x3e8470e036f901a82f795d88280c31c820be152019aa58c0131396580db84d58462d9e200007d47dfef6cdd8c567c212e800139a7fefeb1c21574300040152f2ae10c46bb3eb8000dee1edcdbee956192c2c8050fab974bb8519783372e142f75,
0x4382faa83b49c5b8332e12602b256820233cb9a81b8fe5681464c8e80e8655884bcf9cc80009e6c46e0ba87d14cda9d2e000178896b803ed9eacbc0003330057889fb4c7448d8000af58a4c0d0483619342be852a539f09945819834132976c76,
0x4387f2e03b37858033047a882aebe94822ee1a581b22ad8813c71dd80d9b13d84bd874f80008ec57b2fd6e94322da8d2e80013a5ab42d2b3533b6400048e97a74a2e8e5d7be68000faac63ad405e56193a27544c269876b34584102f9759aa978,
0x61241e805524bc10492575003d335040317f09c025fa4a981ae35298111b14d06d2392e0001f45bc79db8d7238a19632c8003ab11345f43d6cd59500081025d1a2d84f91cddb8001bcd8d19133622e19422c4c5c59a8246c87f592398369ded8b] Kq

theorem rt6_5_40000_176_74:JointPlan 6 5 40000000000000000 176 74:=joined_of_band rt6_5_40000_176_74p0 Kq
private theorem rt7_5_10345_260_108p0:Band 7 5 10345000000000000 260 108 924364 2139661:=
 wordBand 10336668783 [0x41f95b083a2dc1e8327544582ada86802370fcc81c6016e8160025501120e72849d22e28000a93de49737cfb07ba1653600019399485100cf1391100020842d6e7631998eca380000ffb5b1c004f2629ba3580578c33798e45542a380878fca22,
0x48ff12984062876037fe53d82fc1ba1827c61890203cb4f0198e15d0149937b051ceb158000f74255ef0c8dcfe835c53400022c329f5f9d34736cc000678f2d0f24f59d4558c00003b538de1a5f64a21b430285e05a4d34ac5d92e3c3711328d1,
0x70cbeb086358761055e6c43848e758c83cb174e83128dcf026ecc7281f5241b07e408760004f0324307e15f6d5add0f35800a360b8a5f329983705003c29a5d5ddd0cf44e88800029342a0d10d337019ac36b8872f077b59c8ef825643299e630,
0x92f54520814f8f986fab9c205e0a31484cbf71a83ce61d082e69ac302311dfc8a49bec5800b659de4054e83eee321d735801388535005e6279d793005e58ac1cea3d871799078004040f24a4b8964e19ba38149279b71a44cbb7d45c529a0a60c] Kq

theorem rt7_5_10345_260_108:JointPlan 7 5 10345000000000000 260 108:=joined_of_band rt7_5_10345_260_108p0 Kq
private theorem rt7_5_40000_176_74p0:Band 7 5 40000000000000000 176 74 924364 2139661:=
 wordBand 39991668783 [0x4bf4f1e842989328394232682ff552c826b8d6601d9c33e814ca01280ce2d1c05555550000120e3c44c6aeb30e4c0832f8003008ea4fae9ec7a6370006cdf025f6ee470d021c00012ee32c12cd784a2132468866b5e3ed430641b04150b8fca22,
0x4184449039affcc031eb44802a3ea83022baae101b8116d814e17bb00faa5e7849633ae80009fe7d3cf4c3d6775a99b2f00018f10bada95c1ef06b00007b2ba86dba55fb707580001505e52f05d90a21363b0056e81acc134551d83688a1328d1,
0x5c5fa080513e1f504636c6203b4d548030962f58263c66a01ca83aa814f800a067b512f8002568081caa09167b425e12f0005753673c878c076e7a0004afd61191bdef51d462800102a6522423031619303f08742ecd6bc7078504494de168781,
0x3b519348340d15082cf1387825e66aa81ef850b8184048c811fc4ed80ce00f604299b3080005d3197615d61b6e27b332e8000cbe4a2651f5e0a17900040c04216be3f6d66f3e0000dcd0ca7a4c1c7a193824984595f7d15404d4ce2b87019e632,
0x3eac7188370402c82f5bd35027edaa5820a77138199bf030130e34a00dbcb32046550998000614593d5276a5a8bd9932e0000b2e95edf3f20493a800004358f153a68cfd27d180000e9906ac38b908194020103f64a917c90514e626f10a0a395,
0x66b0ca085a3f53c04dce7e88415ead3834f087d028862b381c252f60111de1007322cb800022849514871dbd32386eb2f000667bb23bcb6608cb140000333dd91de5b304658a00000000000000000219040f8050b2e65c1988424a34de920a60c] Kq

theorem rt7_5_40000_176_74:JointPlan 7 5 40000000000000000 176 74:=joined_of_band rt7_5_40000_176_74p0 Kq
end
section
private theorem rt8_5_10345_260_108p0:Band 8 5 10345000000000000 260 108 1056416 2317966:=
 wordBand 10334935120 [0x50f2d6704784acc03e338308350e89302c31ff9823d4cc401c6b38a816ecb3805a74a8c800183044dcbf21e405a46773580035439003f7021c65c7000ec3762eef67ee9088f3800072eef99cb0418029c03f28688ec4ba29067eba4283511dece,
0x52ea54084919d9f03fa819783666e7f02d74d260250c73181da70b68183bfa385ce062180019c823e4e793862a5217134800365b116da8ef968bb800042efd3fb07be5da8958000026189aac14591e21b834f8682cd54ec4869d00424a3155f2d,
0xb723ca00a14651c08c379c4077f68580646985c05214bf304205641836549e18cd031e50022c28bcb6d877fbab0f19b3480445497effdf53dd7261006570ae88f61f817fe278000392c61cc8d7432221c26a9cd675ac9b72ce865285c2c9c5fec,
0x101b78320e2a2a090c38ff6b0a481442086f208806afb8ee05163e9383d4d1da120cdefd8066169b7a2705851ad4250334009d41059e1c1d84abfba03f2d9476ac1a23903535c0023c8f8a74386087a21d66c44eb8beaf6abd4a29090f50a35e8d] Kq

theorem rt8_5_10345_260_108:JointPlan 8 5 10345000000000000 260 108:=joined_of_band rt8_5_10345_260_108p0 Kq
private theorem rt8_5_40000_176_74p0:Band 8 5 40000000000000000 176 74 1056416 2317966:=
 wordBand 39989935120 [0x49eb87f840d7d45837cb87e82eca9fe025dd81181d16b13014a797300d411f70530e1e080010785690d237153b5950f30000280375da0ef79ac05d00027375107f3105fd0961000089b336d329d61a192a35c06107143d6346141a3e18a11dece,
0x3cabac58356b63502e395850271dacf8202789d0197600881352ff480e7d59a044090f2000077662a89418f6da4cbbf3180011475019bdd83476fa0000cec84c8cd65acae18d00002c9b343806e914192c2c344e6c58ca6044ed3431879955f2d,
0x3e5c539036da2f082f888aa028512220214568301a889898146baeb00fb3579845f345c8000797d2b4621370c558ad92e800101ee55ec49ed27dd30002b2231825b360149a7800009288fe16777e42193627ec4ac89acdba0509662e54b1c5fec,
0x50aceaa046c932783ce594b8330ec828298c9518204675701784f040102c54b85a90e9e0000fe1dbb36e463fab1f3b12d80019e4d103c980ca994b00069070a45bfd85268ae5000167e0fe3c118a52194624844ae747e3d3468fe22dcd1a35e8d] Kq

theorem rt8_5_40000_176_74:JointPlan 8 5 40000000000000000 176 74:=joined_of_band rt8_5_40000_176_74p0 Kq
private theorem rt9_5_10345_260_108p0:Band 9 5 10345000000000000 260 108 1188468 2496271:=
 wordBand 10333201457 [0x517f9c88480ea6d83ebcea08359a9f982cc5b2a0247783201d27937017ca45485b05cc20001921dfc407b4e3cf1f25d36800360db71cf2d696cb57000b9bdddd4aa4321ee7c880004b84dbe3fba96e31d44654685d749a244685a8414d393f37a,
0x4bcff1f042d556b03a4a735031efcbf829e325b8225c83781bccd598170f198054df4d78001213b4b040ae7f27e40bd3880023c7f63c871322e2a80005322c36f01e8aa26a7500002f5281a5107f3821ba2f745cfbc4cf4fc6043a3abe3979589,
0x5436e9e04a7683c840b90150370080802d5085f823f8de581c9bacb0172b62f85df96e400016ff32682b01c7c87e6b73500026d05f97f3d543b9de000b573e6dd1b234fb5f1a000093246437f8ab3c11a419f45be9b47903c67dce3b5159ed9a8,
0x6e4183f0611f2f3853fe77e846e05d8039c6e6882cb6e3702054e3c8170aab907b64e9e00035523884416467c64073f35800449d4d035465bfe95c001c0c92fd3761222fab980001688612782be04611ae18a45d7c02f1f1c8b97e3bd9ea6170e] Kq

theorem rt9_5_10345_260_108:JointPlan 9 5 10345000000000000 260 108:=joined_of_band rt9_5_10345_260_108p0 Kq
private theorem rt9_5_40000_176_74p0:Band 9 5 40000000000000000 176 74 1188468 2496271:=
 wordBand 39988201457 [0x43055e083acefa58329fee802a7c5e60226cd4201a838a0012f173680c5f98284b40b0c0000b4ee4cdfb4c36a2cb03b300001b59be6215e649a4d90003fdf1bd4adefadf71e50000ac007a86a39c4a213c3aa457ec53d82e8581803712713f37a,
0x3d9e9ab8364219582efb0ee827cc34e020c5cbf81a08ec3013e322600f16d558452573a0000800d847019e01ca958a12e800115fc09fa7fa57bfd00001c4e7c08b7634ecd1fc80005fe7337f56742a19322a044db99894bb44fe8030e15979589,
0x6008997854770d7048e650983d571c00328f60c0283d3db81ed8c178178dccc86b9ae3180029be2b6b669860f1ffa8f2f0004e76ffde29e1ed1bad0008dd71a4f096c53f648f00026f4cca86afa52011282a846d6c3e12b407ae56452fa1ed9a8,
0x837a2fa07364c5e0634fa980533b4038432818103384e1c824e534601842128893900230006fe98d36c53c87bf8cda72e0009f32ca819c1fe93c87005563b3fb266eaf72782080170419388968007e113428f872e1e8a9d88aac2047ee6a6170e] Kq

theorem rt9_5_40000_176_74:JointPlan 9 5 40000000000000000 176 74:=joined_of_band rt9_5_40000_176_74p0 Kq
private theorem rt10_5_10345_260_108p0:Band 10 5 10345000000000000 260 108 1320520 2674576:=
 wordBand 10331467795 [0x46cd21203ec1359836d62cb02f1c998027b24d5820ce42301adba3d8169f87004f1ce330000e7464a7f2a41272ef0ab350001c31a87cf42ab6f2430007ef1606885c115b4ae300003b856982718b7e29ce338057ca2486e6459da036fc4960826,
0x715e37806400cb7056a5e7c0499138783da4c378327af27028b9881821a680d87ebd82980057414f9259658080c85d3350009d76c6d149603cfc69003dd4b1ffc781056caba2800295157d2a62b87619b23504850f963ea148e2a25504619cbe5,
0x10c9bbb58ecf26c80cd4f54e0adb65e48902e3af0754e4ab05d9bb9e04c2ef1212c491f8009a356e5d114687e361fb493580fdf9424bca16105c0be06f6174fd58af37680f7770049e4e54a3b33db7a19ba705d20871daa21550c5ab5508215364,
0x19ee0dd996cee05513aff3e510916bed8d739d3b0a6da65087bfd9ff05923d811d0d62d802b4493d39f4d56d08ef6a6f348394ad915d7ba7f12a8aa02cdc359ff0571c4717655001ca8eb6ec855730c19cc7db55d095a973ae12982d905a28cf8f] Kq

theorem rt10_5_10345_260_108:JointPlan 10 5 10345000000000000 260 108:=joined_of_band rt10_5_10345_260_108p0 Kq
private theorem rt10_5_40000_176_74p0:Band 10 5 40000000000000000 176 74 1320520 2674576:=
 wordBand 39986467795 [0x3f09dd10375d36b82fb9a3302824788020a782101958bd6812707da00ca0d09846cffaa00009146793c7f74d14531f730800143a21c53a1afe87a900048ce24a21a0bd9bb9390000f5185ec2b7985e19322c3c50db3455e78529b832f83960826,
0x2c869b78272c9fb821ec58381cbdab1817ac356812d069900e621ed00aee143031f55008000230243e1a8fabfbbdc4f2f000047e7fa54597619de500001c7c42405c5ecf6ed5000005f68a2d1b670a19361d3c36c9f5ab2cc39ad8223d599cbe5,
0x4df931484480cf383b3b34a032359d682964998020f39c501945d8e01350aa305771e6a000123f753a39378a2ea2b5d2e80021a6c70203818e19e20004284aaa47445717b05f0000dbebfa95eeeb2e19402cb856ba1a8fe5464922350b7215364,
0x6bbd50785e7dd610513eb3e843ffed0037089ee02a6db3401e62aaf813fa7bc878fcced80033dd706a90a0feaed420b2d0004d6549924e0b75c293001b61ef018260266d6b7e000571d1ce8717ed7419522c145e0886674148ca0a38cf728cf8f] Kq

theorem rt10_5_40000_176_74:JointPlan 10 5 40000000000000000 176 74:=joined_of_band rt10_5_40000_176_74p0 Kq
private theorem rt11_5_10345_260_108p0:Band 11 5 10345000000000000 260 108 1452572 2852881:=
 wordBand 10329734132 [0x3c76e228359304302eca5698282b29a821ce1d401be209f816c1e5881318434043a799b80007bd03f9e15082c351867350000e75950b3089ec29f30004027bb9b07639e3246100001dbb097ad0937a29d42aa04984d36fcb04cd4c2db29981cd2,
0x566f32b04c3087884240052038d834d82fccc5d0275f5d782010fba81ad4b8c860af2620001e43ed118ef9504f686a53600034ed95912cbe2549ae000ec079d48b76a2b848fe000081c6fc92213c6621c831006407f4d05d06cf123e8b01c0241,
0x8e557a007d7bee286ca555585c7e5f884d6b8f803f499f4832e826b829e585c89f31152000c2c0a70d5243aac4acf8f34801321b23a02ecb60796d0029e4bbd0f552966bf4e180016ab2890d6ec12e21d645b4937c873a034b32ec5a60823cd20,
0xf09b1c88d38154b8b66962d099546f707c73392861c27cb848fe3e703500d3e90db618e805141ce3490b01772323b4533806f968302a24a66f4c6e009f279c5c3a0db660e2ae00050d39b6dce36f1c21ee5848ca99b5ebca5351367a8c92b8810] Kq

theorem rt11_5_10345_260_108:JointPlan 11 5 10345000000000000 260 108:=joined_of_band rt11_5_10345_260_108p0 Kq
private theorem rt11_5_40000_176_74p0:Band 11 5 40000000000000000 176 74 1452572 2852881:=
 wordBand 39984734132 [0x3e7c713036dd82902f471f4027be00d0204b855819040bb0121d16580c42c8584620ea400008c7e6ab6cec0b3243a5f30800136459703a57278c810003fef43faf900b02e47c0000a61c01c8635066214633dc4f5263ad69051f3630db9181cd2,
0x384833e0319872302af7cc30246e67081e0bab3017ef3818126183400e147de83f05435800059ac8ea5580f603a29592e8000b5dc6999f10090d1b000285307a84306f35339f000067053de3b58e6a214e2b40444976e65f848eaa299899c0241,
0x6ae599085e1be33851924dc0453682383926ff002da165482331c3e81b295d8077e8de08003ff7f7c0c5f601b35b7e12e00071bc77dbd4fe156a8600152bd54c453f1c04b48080036298b3acd0c952215a467c72f2de2913c8a2a44422423cd20,
0x81afbe1871c0f6d061d258b851e453f0424645283323acb024b3029018440f60919eb5b8006ff23d50f0a71e939e1452e000a2e53c5ac70bcf0ffb0006c298e806f31d8bdc5300014c8ce5aecda10e195634406f7f8733a30a922c42cf1ab8810] Kq

theorem rt11_5_40000_176_74:JointPlan 11 5 40000000000000000 176 74:=joined_of_band rt11_5_40000_176_74p0 Kq
private theorem rt11_5_110000_176_72p0:Band 11 5 110000000000000000 176 72 1452572 2852881:=
 wordBand 109984734132 [0x3ec7dd183700daf82f3d0108277e0ce81fc7eeb01822eb1810a6b96009b61e3046911c600008d86faa042257c6ecef73000014660d54bc2767bf930002f79e1fcb84f2e1ddd200008408d3b738174821463454505083b38bc52f1431614181cd2,
0x31fbfe002bea2fa025e03be01fe2a11019f9e0b01438e3800ecefd180a4d8578381317f0000379b74b7374240e999992e800076a5ab6c4bf9a33b50001c2982e2a516551252300004d9f358f062372214c27143d79d999914416c6256e69c0241,
0x38fa2898320a5bc02b2c39f8245cfaf81da6a650171f821810ff88e00bee8ae03ffe777000052b3169cb3a11b25072b2d80009af33df4ea7138265000059e780801dff8fcd5780000f600caf3cd510215a25f83e22bbe8f3c4a7ae24d9223cd20,
0x51b520e0479c12483d831830336a6038297585d01fb402a816425c780dcc65d85bce1c500011c24953b123d27b3cbf52d8001a6b59e5295c50ac2c000668fb83870551b3fb22000151587fccb636521956210c46bce849c9c6b2e42a6722b8810] Kq

theorem rt11_5_110000_176_72:JointPlan 11 5 110000000000000000 176 72:=joined_of_band rt11_5_110000_176_72p0 Kq
private theorem rt12_5_10345_260_108p0:Band 12 5 10345000000000000 260 108 1584624 3031186:=
 wordBand 10328000469 [0x4022bdd038ca08a831a0edd02aa4e81023f0f2b81db6e8801857c388148593e047c902680009c492d1cda489b3f053b350001156d12110e62154440004a8107c10d768366d29000021e030a7f1f17429dc2b644bf8137a4e05148a2ebb81a317e,
0x675f98c85b5272d04f4877f04343d9a83838d4182e481bb825a7f1c01f77d5b0736f09e0003b42acf56d5d083e87e0d350005cfed9d8fbf8db35b200029a9592a69ca8f54ae200001b19dbfe63530819bc2bf071825529ec0804d247e609e389d,
0x7dddd0386f1348c8604c06b05189e10842dae768362cd7a82aee9fb8229727a88caa48e80073e7e670fe1542de6165b35800a244b78bf2f9db087000076d399fe354c2a8b85e80004cf375703c750c19c42e9c7b9f9506b149d5b04cfd02646dc,
0xe62425e0ca6c3d60aeb67610930404007757e0705c113f884417b6403074650901dd960804577b7985d0ebd6ba3cccf3480584a00114d7445e4db302afdcbd7d574dfa6f0fb90019aaa23ed0f2817e19d8425cbc03e48e6a12671c73b61ae4091] Kq

theorem rt12_5_10345_260_108:JointPlan 12 5 10345000000000000 260 108:=joined_of_band rt12_5_10345_260_108p0 Kq
end
section
private theorem rt12_5_40000_176_74p0:Band 12 5 40000000000000000 176 74 1584624 3031186:=
 wordBand 39983000469 [0x445b23783c044fc833b6b4802b775000235064281b583cc813c85df80d5c77c84cb81638000cb14f1d25c6cd85bed5d2f0001aa6df81cb0550194f0004146a8324bd5388da398000a7180f9b1b794a214c362854f313a8b7059a9a340091a317e,
0x3d257f5835efec782eccae9827c5f50820ee4f381a6b4a20148fc220101be7b84467c7280007cc901f9ec7b76d47f952e8000f6260ca9ad0bdf17500000eb0d3353162ffe85d800001d4f20e0a4702296833a448b3e7f07c44ef122b3651e389d,
0x6c8187505fa64a4852e96f18465b58083a1b23302e67914023cf89701ba9963079b4109000429c6ef03cc1a8a90f91f2d800711bc921373038c04c00024bf2530333d9a60a8900004a057c64b2f80a29784c046f775d642a88c672403dc2646dc,
0x6e2ae17860928968530b5f7045bc2338389021f02ba7a3381f57f78014c0a9407bc351e8003cf3c4d42659db00ce9032e8006268565a65ede0740f00015319abf13973672b6000002eee69f27b390621763c546247c5a6050904ea37c802e4091] Kq

theorem rt12_5_40000_176_74:JointPlan 12 5 40000000000000000 176 74:=joined_of_band rt12_5_40000_176_74p0 Kq
private theorem rt12_5_110000_176_72p0:Band 12 5 110000000000000000 176 72 1584624 3031186:=
 wordBand 109983000469 [0x409ad7103899ecc0309c1d2028a371c020b3b05818d590d811213c3809fbd090489e0b18000a09cbc3880679e846d0d2d80015fba4f6b57e67cd100005052214c8316b5c66880000da1b0a8378b46e214e330450e2437d084555ac318969a317e,
0x320ded482bfb88a825f16a981ff41a981a0c84d8144de9d00ee8f4800a70c3603825b12800037e4fe5c266de34818b92d8000755b8a0eb4060de0600014fe3e5672dcc51ee7780002cc8791e12b16029682ad43c76e93687c417b223f3d1e389d,
0x444e49903c0611a833c93d382b9dfa582390ba501bbc2830146303280e4ef2b84cb3c820000a762d317075e6fde2f3f2c80012b67bb980192390b10001d2489dd151b907e02200003ec72d490a453029783068472c5d3580c595742909f2646dc,
0x5373d088491aed403ec21520347df6902a5459b820491370168559800da9e4005dccdba0001405fb149f4aef3dd232b2d0001fd0ce7ca359e9b6c90006770c886ff603ddf7088000fc4e9ec74f8056217828c0496a16a71c06dd342a758ae4091] Kq

theorem rt12_5_110000_176_72:JointPlan 12 5 110000000000000000 176 72:=joined_of_band rt12_5_110000_176_72p0 Kq
private theorem rt13_5_10345_260_108p0:Band 13 5 10345000000000000 260 108 1716676 3209491:=
 wordBand 10326266807 [0x4fc15708467f65003d98504034e8a5702c9168e824d0b5b01e1e8340195935d05941e16800177c52fe389c6c356cb073580027afd17f2d4b6be879000985dea420620d6500d00000447609cdb68e6629e2340c5c64f3f2aa464fa638afe1c462a,
0x6cbf4a605ff5df38532f4830473c44403bfd51a831883930287ec1b0220cffc8798a9008004ac12ce1e06f3f45c8d8b3400073ac51589e41e07988001d23c519f2bf1458194c8000f55707cc59e75821d8376c75f0955473c880b6490bc206ef9,
0xd03582c8b7c4a2989f59164086f630e06ea2b83058ffeb5046462ad838508278e8aa05b8035e36eb256c20021917db1358045d241f5e292cf95fe20223087f4e6da270a979388015e4df49c1af7e7e19c84908c3f4576bdf9040a07974fa8c098,
0xeee68108d25de8c8b5d86fa09957e1c87ce06770607b24c04473beb82f7ca7090b714a38051ce0a85d9d81c15e768fd34805d3bd8891c6ee786fe803f46a1c1850194d2c2019002e229fb24998818011be3038bc05a3b43f92f3827687f30f912] Kq

theorem rt13_5_10345_260_108:JointPlan 13 5 10345000000000000 260 108:=joined_of_band rt13_5_10345_260_108p0 Kq
private theorem rt13_5_40000_176_74p0:Band 13 5 40000000000000000 176 74 1716676 3209491:=
 wordBand 39981266807 [0x4486ef483c2d518833dd5f002b9c55882374ed381b7e449813f431980d9607d84ceb2be8000cf28cfc15364268608b52f00019d85bc088506291de00064de51ddea8acc534480000fd6fd1b91d67742152342c5345c3910b859d6632a611c462a,
0x3796c458310d2e902a952c502437f8b01e073be01825a95012e028a80ee45d083e2c2408000552a005bb54655f9e4b32d8000a47f7f258b4514bfb0000f46087e93e763f4ecb80001817517e24db363186318c40c386ffd6847ade25a31206ef9,
0x732eadd86553918057afb9f84a36b8003d0551683057407824b95ac81b96471081431360005494fbdeb9ce058cc07232e00089655568ec19bd384000179e821d32d7717579ed0002e4982a8374c35429804c7072664b1d4e8957a2416eda8c098,
0x9f449fb08b9fbdd877fb35486484cc20516dd5383eafc1302cbd10c01d224750b2e9a690011256fc862cd004be73ea72d801a98188031a5a2f15560077ad1bc11470d826ec1d80102625d3a573697a21804b988a9f76c2d94d083c4f9e3b0f912] Kq

theorem rt13_5_40000_176_74:JointPlan 13 5 40000000000000000 176 74:=joined_of_band rt13_5_40000_176_74p0 Kq
private theorem rt13_5_110000_176_72p0:Band 13 5 110000000000000000 176 72 1716676 3209491:=
 wordBand 109981266807 [0x43efe5083b85f4a8331fae402abee848226803581a242320120e23080a931a184c5d73d0000c6495967cf091e1729b32e80019c0dbf4fbab56dffe00069cb3e1209d7aa1eae380011ccac0b58c727a215233e85327e38b55859bda3293f9c462a,
0x2ec64538291e0990237e3f401deb6108186e95d8131b51b80e2183500a0e107034741ed80002aa5aab97cb18f61f2a92e0000574b0076447a5733b0000645b86259c80ba905300000ab9eef9bc792a31822abc376c08c597c3d1b6202a2a06ef9,
0x32de27482cb993b8269e6f50209213881a9eb19014da0a680f79e8280b18e5a83911c0c0000335221b72018e48d949d2d80005953ad3b6484b0a7800014afdf7bb819db78a0180002344d07575f97e319825d033709a51bdc426881cdd2a8c098,
0x40287e683835f6b83043592828686060209f7a9818f15850118164480ad69a40481b2da0000758f0224233f3637b4c52e0000be814ea121aceb85b0003702e0d4240460f72f180007f969e84a5e580217c2074396df566204545b420c36b0f912] Kq

theorem rt13_5_110000_176_72:JointPlan 13 5 110000000000000000 176 72:=joined_of_band rt13_5_110000_176_72p0 Kq
private theorem rt14_5_10345_260_108p0:Band 14 5 10345000000000000 260 108 1848728 3387796:=
 wordBand 10324533144 [0x4b6c2288429130203a46b4f0323531782a7d91c8235caf301d441a6018fbcdc8545581e80012b55eb20d933864865b5350001d78be3d0e7b76d4ef0007a070f318337a298419000035d411ac154b6c29ea2ec054a303dc2885ebd633d5b1e5ad6,
0x69243eb85cc3b6785065ef38449be17839a8dc982f73125826963f6020399c0875865f58004147f2e892a9357eaa779350005f19eb13a741651d2c0005887ea43fa150abbee600002e9f9d8ede431421da33d46e9bf49122483ab84413ba2a555,
0x616c5db055dc85484a4e77b03ec335b833c5715029c1402820d063a81a1b56c86cfd63800029abaa16d546edf6df0813500034d7a3d35b55732bd3000750031d2a32c73b717500003c8608e82fc32c21e8279c5855a320cd07aecc354902b3a54,
0x3d24150035cd88782e7786b82722bb881fcfbfe81883aa40123716a80d17e700447b32f00005e47b987e389f349aedb350000752de17f93e1adf3f0002037d00a819f1d041c20000120f980f4a3f4c19e2111431286115c1c4df701df0733b193] Kq

theorem rt14_5_10345_260_108:JointPlan 14 5 10345000000000000 260 108:=joined_of_band rt14_5_10345_260_108p0 Kq
private theorem rt14_5_40000_176_74p0:Band 14 5 40000000000000000 176 74 1848728 3387796:=
 wordBand 39979533144 [0x50cae55846f796403d307a68337c3ef829e857302091d10017c290c81061f2f05ab83ad0001941ba0cda1b0f393f0ed2e8002fbaf8bdc4db5ca060000bde5e8bd94275a32f610001d081bc87d66774215a3a745fa2043834469d2039eb59e5ad6,
0x4d4279e0441a90683b07fc483216a948295c80e8210658b01979615813a9d128567c3ef80014076fd32dc95e35ffbdb2e80023c548b2a0c6398dbc000306c33d0cb8f691a66980005d749c1ac6bf2c29763b9056de37ea2a063fba32dc522a555,
0x5fe41f98547470b8491c59783de9458832f3a558286ed5701ed1d250174baf606b90e8b800292a777efb7c5559e6fc12e8004362104b7877ce4126000d52c273e0121f1be4cb0001451b32c264596c31a2441c5e38e8ed6bc7c76034661ab3a54,
0x63f3817057a12fe04b4f25d83f3702b83347839827959a201c6f036012d930107045ec70002c99cd298c67b397c4ec72f0004792f2ba3dbe385d4b0013c757e92fd12d93c10200027f8a4ce4408180218432f858e5a45ce3082ca83208433b193] Kq

theorem rt14_5_40000_176_74:JointPlan 14 5 40000000000000000 176 74:=joined_of_band rt14_5_40000_176_74p0 Kq
private theorem rt14_5_110000_176_72p0:Band 14 5 110000000000000000 176 72 1848728 3387796:=
 wordBand 109979533144 [0x467669503dbeb398350b2e382c5dfe1023bbfcb81b2fe2f812d7e5180b2dd3504f359760000e80f1f0ca2b95dfa59cf2e0001ca1182e6126d615db00063ccfe58de6ba50f7188001075d110c5ee766215833c0544c73ccbc05d08832f719e5ad6,
0x32d562582ca8025026824c282068f5f81a6453d814873b300f00e2600a6430903908fd980003c09bb8331951fc3d6612d00007177435956d3d694b00012ccba26ed2ca2c80150000268b403149e3562978275839f7b796cb0428f021fec22a555,
0x505b89704679fce83cb337a832fbd3c8295f13c81ff4f34816fd7a980f4d5ff85a4a2750001429cc154b8f58c6ecf252e00020a0fa3bf86a9f3f1b0007daf635235fa2968a98000100ac141c67bf76298633a44e3b89c88e4696b42c5962b3a54,
0x578fdf884cb47c6841d924d8370ba1d82c5fdcf021d2b4a0178de8100e35b1c8626b4a40001a13643008785b7c9e1992d80029339298e78c89bad60000ebc22f53ae4062cfca80002079bbc69c1b0a218629144c6c45ac900733c22b92733b193] Kq

theorem rt14_5_110000_176_72:JointPlan 14 5 110000000000000000 176 72:=joined_of_band rt14_5_110000_176_72p0 Kq
private theorem rt14_5_160000_145_63p0:Band 14 5 160000000000000000 145 63 1848728 3387796:=
 wordBand 159979533144 [0x4655d5403d9bb36834e4c0782c32866023889f401aeebe00127bc9200a9092584f18afb0000e5fc983d208e44b9f5552c8001bf215d1a2244bd57d00073fad5ea90dc9ca01b30002de7e1038218972191630a053aeb403f0c5cfc432f499e5ad6,
0x37c5c40830ee46b02a2f2910237ce7481ce088c0166d91e01056b2180b3a35883ea5fcc8000573e1a1b33cf9c910f172c80009a825448aff25fdb0000272c75f7f1ed0be24690000f41af5922e216c191c23783e8b8b8938848fc625a4ca2a555,
0x47f58f083f1308f836493c782d8b53a824e1b2501c5f7c4014373a680d1a484050ddd3a8000d01b38e4101bd8d703b72b800152f15b68f8f763f4c0004c67d0042b45dc78f7c00015c869120b6e16c21422d1c4639bad2c885e89c280612b3a54,
0x608e3a885492b930489741e83c9bdb2030cc2e182518c2d819a8e4980f1c82b06c89a1e800267cf05b70f4cf5e146b12b8003b1f453b7357b777c3001067e01ad2845d55962400056c98d030f95574193a2a085346b78ed6c7f2da3009db3b193] Kq

theorem rt14_5_160000_145_63:JointPlan 14 5 160000000000000000 145 63:=joined_of_band rt14_5_160000_145_63p0 Kq
private theorem rt15_5_10345_260_108p0:Band 15 5 10345000000000000 260 108 1980780 3566101:=
 wordBand 10322799481 [0x57686a284d81357843e200f03a860cf0319488302954a608224a98481d5c6ce861c521d80022508be52582c991ea2d1358003558ee2c097e735ee4000eaae16f135d3b60e5e3000055958c4ebfd98032083b2460cfc44f9806e2503a016a06f82,
0x6323dc40577410384c64e5704199e290373be0f82d97592025414b301f4ea8486eef3c3000354dd7ee670ba06797b13348004f6d922cf7217a271900092d4052f74091a0bd9b0000352a39e550e93432123df867b834471b87d5823d747a4dbb1,
0x99dc0ae8877fcb407525e6a0631723605256d1004279cf003456314829c16728ac39b530010b30678fcf54295071c17350015c1ac0256f67b5cffd0017d40f2014c5e18fde1080009e23a0d524231a2a0c476c8b1704b8becc324451a872db410,
0x968d72188458efb0722594385ff419684dc5dc103ccb15482d2ba77820774008a8c2b66000e3bb948298ddab14f222934801311802ccd77a5b7943000529a5a81728684cda4c000023d47d5382e906220a33a87b9e4280280c15b648f59b66a14] Kq

theorem rt15_5_10345_260_108:JointPlan 15 5 10345000000000000 260 108:=joined_of_band rt15_5_10345_260_108p0 Kq
end
section
private theorem rt15_5_40000_176_74p0:Band 15 5 40000000000000000 176 74 1980780 3566101:=
 wordBand 39977799481 [0x457952183d0827e834a23d402c4d39f8241510301c131e801488cba80e3f30804e0abd08000deec73d5374934b877872e00018f367d150d7ac48fc0006f4074ece07c693079b00010b1f35d4f19580216030185026d385e305af3230481206f82,
0x401030783878e39830f36e8029899fd8224dadf81b64c1b015230f201052f6f047b3a1e0000975c5f7934e785ce9c1d2e00010a40157e8a6333f0500020e6592b1ec37aa42af800031e59dcff13f46319833904661f62bf4052e60284e824dbb1,
0x8f2490407d9aa0c86c7ff8505b90fac84aebbdd03acfa9e82bd8c2201fbdbff0a0b0bb2000cec2d68d946939f44fc6f2d8013cbfa52d93c105840300149030047473a2244841000250cd159759a1202992576087bf59a033cba4724c7e0adb410,
0xf36aea18d5691840b7678268998859107c5dd1c85fbabb90444cb3582c7083b9116d191006471f69ded7bcc781b8e3f2d009c25ac98c494df5e26001d549cac14b89fb6ee23b8038c19ffc8279165621906ea8d2b778cfa7d3e860777fab66a14] Kq

theorem rt15_5_40000_176_74:JointPlan 15 5 40000000000000000 176 74:=joined_of_band rt15_5_40000_176_74p0 Kq
private theorem rt15_5_110000_176_72p0:Band 15 5 110000000000000000 176 72 1980780 3566101:=
 wordBand 109977799481 [0x447aea983c02bbc8338ec1a02b21236022bebe581a727100125a31380aef31304cfe5660000d0ed043d08d7450ec1d12e800186f945bf1de300a6b00001b1d4cf0345c5d01eb00000464314c356702215e301c4fce03936f85a66a30001206f82,
0x3b04c85833dcb1682cbe4fa825af2dc01eba08f017f58798119b91e80c5a2cf8423d52780006db485e76dc3759746d12d8000c32a4f44dcf0b90920000550bea49c8d92b948580000ab96a5ce1350e297e2ba8413638e3b2c4d32625f31a4dbb1,
0x62e268a856b061284aa3d2683ea921a832cceb90272b90101c0f97a812776c806f1ca778002f7ab38bfe1d5c208941d2e8004be68ca591a359a91f000187c763b2394210165000002fe26901c9e70a298e3df05f892a75cec81c9235c0a2db410,
0x8964d7b8785aac306750711056544b484590e77834fafc6024d14700160c39f89a6f0e6000a3e84a9949086232ea8592d001036fdbe978d0508fbb004623e282b764ad9736a400092835bb3a4c617c218e3ee477a3f7d2ea0b4dc043d5b366a14] Kq

theorem rt15_5_110000_176_72:JointPlan 15 5 110000000000000000 176 72:=joined_of_band rt15_5_110000_176_72p0 Kq
private theorem rt16_5_10345_260_108p0:Band 16 5 10345000000000000 260 108 2112832 3744406:=
 wordBand 10321065818 [0x5b49202850883390462528d83c5d64a032ff4d302a52c86022e103401d9f4c60660b8e980027fa273a9439977d5a0bd35800392611bda5f451d58f000d8333e1a9dfb3faeb8100005c48caa394956029f833f060e113f01ec7266a3a98022842e,
0x7baed8806d236aa85e9b1d385017e8b042fe93e036d25f202c2c882824713c688a3c53e8007c33415640ddd2bbe7a2535000a17da38b539a6bad4b0009b41243dedd9904b88880004e9e82c8b2871421e836b879716451c509abd24a19e27120d,
0xb063ee309b6b02108674f5b07183cce85d0450684aa0f8f03a178a002d868408c55ef3c001d07b51300d3a5854ad411358022d499276d9d2737eb5000dc04e1097f04a90597200006b1d1ac1e2670821f643789a23147dcdcdef325bf4fb02dcc,
0xfe8c8180e001b3b0c1799608a2f62a60847ac348661032784b852ba0361485e91d194b080766f01445840ede3c5cb3d340092f1d9cb896f9c23dfd031cef6581e1e9686b293f0019fc029440faff6419ee4504cb15c3d4525447f87a8a4b92295] Kq

theorem rt16_5_10345_260_108:JointPlan 16 5 10345000000000000 260 108:=joined_of_band rt16_5_10345_260_108p0 Kq
private theorem rt16_5_40000_176_74p0:Band 16 5 40000000000000000 176 74 2112832 3744406:=
 wordBand 39976065818 [0x45b788a03d41caa834e43fb02c9ad55824736dd81c8baf38152cfd580f2accc84e495620000e3a7d8f7e75a16a9bdd12f00017ee62c07cdbfe8182000127bf4cea849b2d028400002bd787f547c21621642e7c4e2a13fea685af782ec4ea2842e,
0x5423d0204a1147804013d5c03634a4c02c884f582339b1581aadb2a813ed13e05e711cf8001c5c05afc3b44a294c9c12e8002dea052746d7045e66000ab16a8ae7bfcb23150c00013c039a7b0e887629863a2c58bae63cd606d5d43350527120d,
0x602bafc054856950490150003d9a47a0326429002789a7481d72d770154654086bfb6568002b5f5a00de111937d0c072e0004533e80f3eec5bcff80006b50ba9a368c0db49f18000948a3beeb93e3631b640405c1955fd9f47d61e325fd302dcc,
0x9d95d8408a276a6876b93650635fee00507a1b803dea67882c1f83701c9d0d20b1048c680124fb233aaab770ddab6752d801cbba10673028b4ad8800631d3ae4e49c93045001000b64aa8c387216662196478488ed0536ee8ce42e4cf99392295] Kq

theorem rt16_5_40000_176_74:JointPlan 16 5 40000000000000000 176 74:=joined_of_band rt16_5_40000_176_74p0 Kq
private theorem rt16_5_110000_176_72p0:Band 16 5 110000000000000000 176 72 2112832 3744406:=
 wordBand 109976065818 [0x4a66529041351870380d51102eee2c9825ddf0a01ceabe90143bbe980c673b6853a40270001262972e7f552d7a236b52e000206db663be05870f8c0007fc023346add4bb2b4c800144c0a93f4cc770216431e4545a64806e46214c3282da2842e,
0x50aed1d846d8d1b83d0db6b83353f9d029b7faf8205441f0176e88100fe640405aa541a00017ffbacef89518bf8f3bf2e000289a48c7ee4f74ea380003aea19b853fb5b9dc6c800074770e0754f62e2986384856272969ab069cc831dac27120d,
0x69898dd85c95ab604fb6302842e96f58363d1ae829cecaa81ded7cd013a76628769940b0003ef0b7cfce1f772f6d5092d00067c295ad152be042ce0005f764f05b1552643f3b00008db9c1a72dd92031b646e065f35a553708aa2637cf6302dcc,
0xd508a158ba9d35d8a03205a085d8d4106bdb30085224104839148720222da890ef73fdc003d830a5165d13c87a5a6d72c80626ce96906b7c068f7f019d0d7ca8e5c8c832b8950032e21b17115fcd7c219660b0ba32fb4f1591869468cd6392295] Kq

theorem rt16_5_110000_176_72:JointPlan 16 5 110000000000000000 176 72:=joined_of_band rt16_5_110000_176_72p0 Kq
private theorem rt17_5_10345_260_108p0:Band 17 5 10345000000000000 260 108 2244884 3922711:=
 wordBand 10319332156 [0x565470c04c2ae0b0421c586038d677a02ff1cb9827b1a3202096f0501b8cd8e0607f72a8001fe3187169d9f969c2105358002b696a0e44f900de5e000261efa93a2d0f520a9c80000ff29ac57cd5162a002ebc58d4e362e4c6c1d4357162498da,
0x690aa6485caeebb85055ca504400e498389464b82e2871682500e0581e501048756815d80040c26cd2f67f0cf3824ff358004f95cf22e687bb283400179c6b9833c35e65c1c20000bd2f8c47c2596221ec2c8863da534ad90837923c9d2a94869,
0x690f30305ca65c00503fd41043dcb100377ff2f82b74dfb021734ef819ba255875795258003add021b32fb4996f8d79358003ffb2aa810f2eef66500104c7a1ee57b3a4c6b320000993ee4bce9074219dc1f7058e8b2375dc83f72362a932a788,
0x8c37cd107b70b9f06aab476859e8ad58492b45c8387821d029ef4dd81e5646b89d0028e000b3cee713e600a4126c7b335000deceb966165a04f4120001752a4082ab35f2f35c80000bd233e518bf0219f225c86fa3b217f78b248442fef3bdb16] Kq

theorem rt17_5_10345_260_108:JointPlan 17 5 10345000000000000 260 108:=joined_of_band rt17_5_10345_260_108p0 Kq
private theorem rt17_5_40000_176_74p0:Band 17 5 40000000000000000 176 74 2244884 3922711:=
 wordBand 39974332156 [0x4b4d22d042362a80392d4fb0303a72b8276d0de01ee57be016f3c8e0107d9140548112b000137a5c660bb3fbd361f052e80020ad02921d6a34cb820000a2073076f090efe01180001283dc7aab840a298436c853220426be46249c309022498da,
0x53f827d049b70bd03f9ddb8035c189082c14711022be74a81a204100133e7cc85e39a058001bfdf523e5a4655dd2d8d2e80028ab14d34bb622db760009b2e5eed66b5c1c8c6e000163de2dfcc4e76821722fa85427e5633806ce0e316caa94869,
0x6c1c59985edc47b8519c895844b33830380736c02bb50a182026dc40169aee58795ca1f80046a5f73e89fc5cb10d7452f000638a518119b6b17531000898c141f7be04316fd78001268363a0e25f26218037286350f55f1808cab6387c8b2a788,
0xb6b9d350a0345ff089af3350732a7aa05d3c0d2047b59a583310e0e0210c6210cd3f74f80222a581d1361e72d8b34dd2d00353c0514ffe774944400058b9e94cbae0f34ba5450009c169c235ba8432219e4f389d9495985c8ef0f85870fbbdb16] Kq

theorem rt17_5_40000_176_74:JointPlan 17 5 40000000000000000 176 74:=joined_of_band rt17_5_40000_176_74p0 Kq
private theorem rt17_5_110000_176_72p0:Band 17 5 110000000000000000 176 72 2244884 3922711:=
 wordBand 109974332156 [0x4a6dc040413e2c70381404682ef2442825dee7f81ce7f748143377980c55722853a6ec08001282d813313cb8dc1c4372d80020ad6f78ca57b9594400026797bf957cd6e0115e80004b4b3202036b26298436ac533084229ec62282309cda498da,
0x521de73847fc8c583df30540340bbc782a404c5820a9f5e8178b85a00fc0e1f05c3f34e80019c67ab73f7221a4a7c852d00027065cbfb4ce42ea8500053380b9663db069d4d38000ca99ce34d8163a21742ea45340584a3e46b86e30f9ca94869,
0x8d1a74207bb06e506a46954858dd059047cd40d03711f36026f37a6018b53cc89e84973800ce56444d8bdc6848303af2f001133abaab856c201c060056390ef007e4ea46c722001063b725714eb57019603b607fef5a5c5acb8d824b1b232a788,
0x10b65b458ea5a0438c94e7290a84368088738f4b06646161846b661c0299422412c71ae9009d61754e9fc240eae24bb92e00d0629535b074045bc050281af5d02360269219a0a808f9a10128049a63a115048ecdb575b79ca15ec2883f093bdb16] Kq

theorem rt17_5_110000_176_72:JointPlan 17 5 110000000000000000 176 72:=joined_of_band rt17_5_110000_176_72p0 Kq
private theorem rt18_5_40000_176_74p0:Band 18 5 40000000000000000 176 74 2376936 4101016:=
 wordBand 39972598493 [0x1b71881818d1ebd81636322813a00a581111b6c00e8f96400c215ea809d64d2007ce23b8064ccdb81e174ac800004fcce28954578e5ef5f6e000008480c80e5d9acdb300000e814e472e1aeb13b80000014b3c66b8433e31a814601cfb41eb95822d921093fa6ad86,
0x202d59301d0558f819ed446016dce4e013d4103010d6e6a00deced200b25dbf008a445d806b9d678235563b000008d2422b68e12107b8d76f00000d557934b505037fb0000297252ef706e769fd68000048a5cc6ec0c62299413d01f4d61cc4dc28f4811debab7ec5,
0x3acb3fb835058d902f3fd1b0297b46d823e150401e58306018eaf32013b170f80ee381800b1541a8409122c80005b71cc54531b82eddd6b6f800082e34e40045578a4a000105ab36e74181c7886a000021ae876d52353821861ce034aa02877384ae5c1dbf7352144,
0x40c1e7403a672868340ca2182db21de02757eed820fdf5281aa4b60014873ff80ed2881009f5d418471c96d00007ef03fb92d6d03d751eb6d8000a9045d3f2f198a95500021d0e187d3bd4e9c0dc00006c114dc8c5aa3e115610cc337011879f4527201ed55be9397] Kq

theorem rt18_5_40000_176_74:JointPlan 18 5 40000000000000000 176 74:=joined_of_band rt18_5_40000_176_74p0 Kq
private theorem rt18_5_110000_176_72p0:Band 18 5 110000000000000000 176 72 2376936 4101016:=
 wordBand 109972598493 [0x15b62ab01397f928117ba9080f61b4480d4b89e00b3b198009342b70073f37f8056fe61803fcbf1817d5fcc800001f399499f1ae51709a16e00000368dee808e8147ae0000046a4ef2c5ec5787540000006c7a90837f2e31a61068174992507f81bd560d50c26ad86,
0x1a8008b017e0ded0154a5ad012b6afe8102697700d9c6b980b1bf2a808ae0bc8066810e80489e5701d1f14c80000413c3f2ac23e6aabc256e800006723917828e0f1b3000015a7f6f0829307718a8000028a4ed02c956a2994107c1a2ee254c18220220ef66ab7ec5,
0x3d9899a8377eb7c8316716e82b6276a02564c9a81f720f401991fc8013d560380e67a9f009d3410843b280700006ec2d70171a5b19b5f716e0000ae72dee59b3d90772000185c328be5faa71863c8000296d703fad594829a822c838b134644c44f25e1f3ee352144,
0x431f5a583c78a7c835d1fb582f2b57e82884c21821de22301b5b27e814f205380ec08958093c76c049c631f000094c70c068892f4fd5d2b6c0000e12cb46502d287937000128b93aa70a097ca3db80002cc2d73cbc4f22197e17343790f2d2a805648e200ed3e9397] Kq

theorem rt18_5_110000_176_72:JointPlan 18 5 110000000000000000 176 72:=joined_of_band rt18_5_110000_176_72p0 Kq
end
section
private theorem rt19_5_40000_176_74p0:Band 19 5 40000000000000000 176 74 2508988 4279321:=
 wordBand 39970864830 [0x18b118581653dd1813f9dfb011a49b880f563e800d127cb80ae032a008cc77c806f3dfd80593e1b81b19ddd8000034b79b0a5a78a92fad16e8000053b68ec2d738e19800000b984e05408cdbbc400000010331814ee04e31b01174195a619338c1f6180e6aea8c232,
0x38831f10330486e82d973b302832b77822db47781d98156018766708139134700f2524700bc1fac03e10ad68000562bda58942b1dcd09176f0000879f497ec11537a97000161940e4ef4519ee9a800001d87f50a19ed5c31bc257c376052f26e8480b81ede92db521,
0x60bab098573775f84db45b9044687e483b2fba78321342c8292624d82090198018aeeab0127710286a3e0240002b3e7b67aebcc3d4e26cb6f8004213c96d97ce282d910002c36a8dbb4c1575c6ad8000435a4053240e1629ae35c8584a640f7fc7b6bc30390379b00,
0x6ffb306864f6091059f0e0284eebe42043e74d2838e305e02e353a8023d94ac01a0ccab011ca2a107b008e900049cea82985b040ec05d276d0006dfd9e3ddce1760cff000b6df9cd0fd3de071a7400018aa4455085352c198425ec5c08e2c2b948efae34d25c14c18] Kq

theorem rt19_5_40000_176_74:JointPlan 19 5 40000000000000000 176 74:=joined_of_band rt19_5_40000_176_74p0 Kq
private theorem rt19_5_110000_176_72p0:Band 19 5 110000000000000000 176 72 2508988 4279321:=
 wordBand 109970864830 [0x1827d7f815cbd8781371d3b0111a4e500ec6c9680c7935b80a35f9200805a3b005fde958045a82181a88c75800003031aa8f5580a6a1a056e80000505282079311bb570000119d210620cb92edb5800001a74f4b30fb7c31ae11601927525110c1efc60e4b6a8c232,
0x1f1e19601c0a0ca818fc3fe815f4f49812f1d0700ff512780d0383480a26c8c0077765f8053f6e30223249d000007e14f9b5def15c2cf096d00000c263cdc60a51461c0000304b7d429aef48e276800005692552e1e77e299e12a01e312279b9427f001128a2db521,
0x4223f8483b9844d0350c79202e80da302810d17821ac73301b5ac550152d16600f4fc0e00a53980848afb1b8000979a61cdcced39942edd6f0000de9122fb829d44c990001577726b36c8e56d56480002d8de573d0b12c218c20243b9e1428fc854eb2217adb79b00,
0x44eb0f683e1a6eb83749d72830794cc029a8d66022d860101c0844f81562d0d80f01e948094994b84bbbd728000aab098915dc4843f3f496e0000e9c3f0f9f145f71ca00038a3ad8dd423d4726d10000bcc6139df3724e115811ec374792858e45869620fa5c14c18] Kq

theorem rt19_5_110000_176_72:JointPlan 19 5 110000000000000000 176 72:=joined_of_band rt19_5_110000_176_72p0 Kq
private theorem rt20_5_40000_176_74p0:Band 20 5 40000000000000000 176 74 2641040 4457626:=
 wordBand 39969131167 [0x15df69f813c2d46811abc0d80f988d000d8b05500b865a48098ff09807b32980060895e004c74c08180466e8000020bbff9bf1649998f5f6e000003252a3456bb8e72300000a5d25e6fec47e089b000000df64b31c6d7431ba0ec815e771387b41bd460c6262ad6de,
0x2773d3182394b2101fbe2de81bfa0c58183e91b01490a03810f8d6400d8974400a6be058080437602b53002800014c3020f33eed543b0d56f80001e8d6fb79a52e5d760000669bd2eed396b84ed280000a5efe9f5ba56c29a417002597d1d7610323b8153372feb7d,
0x57e9af104f47df8046a631883e04b48035949c782d49e2f8252790501d4feca0161509d010530108608b96b8001e39efc1350411a657bd96f0002b0bfba62c1b5d024a0007fc749248582259e2750000f196d66b704756219429984e4c03403cc700002bb42ba14bc,
0x56e9f8884e63e7b045ddd8303d581a3834d2a6b82c4dac8023c96b681b9023f013eb27780d6a1eb85f7021d0001b7e01dc969e92cd90ecd6e00024f1fec861a78d91ba000e142f354042ac0c0aec8002a5bcbe3abe727e115c16384518d1dc1dc6e98c29084440499] Kq

theorem rt20_5_40000_176_74:JointPlan 20 5 40000000000000000 176 74:=joined_of_band rt20_5_40000_176_74p0 Kq
private theorem rt20_5_110000_176_72p0:Band 20 5 110000000000000000 176 72 2641040 4457626:=
 wordBand 109969131167 [0x15bb6d50139bc788117da0680f61c4680d496c600b3643c8092c0fb00732acb8055cde1003e065d817de579800001feb84bb35d3e9c8a9b6c80000356db862476f7fb60000078cac608f926b567a0000008d5a91199e5639da0ffc164fb1eca181be300c74eaad6de,
0x19eff198176126a814d79fd8125085400fccd2600d4e78e00ad913c00874eb2006362db8045a29681c81848000003e400c05d821e16cd136f800006397699a3a48369f00000a74483317a8272a9c800000e7b19561cd3c31c210ec195311ed0782152e0e02b2feb7d,
0x1bcb2598190a64401649a60013903b2010dbb1200e2be6c00b84361008ebf3280676298804605cd01e8be91800004ddffbf077c5f7f95336d800007a4bb3ef06e26a4400001779e6442bcd2fe7f800000243f2277ee66629ba0f08197861b3ca023b6a0ddf23a14bc,
0x1ba42fe018e73e40162a2ec8136d43c810b05eb80df362f00b44538008a119a00614f91003d116801e61440000004936fa7675569732d316c80000708b46e7cd2d31a0000011fdbd0dcb190f1a4e0000027eb0148c9f461988096816fa010e3ac2385c0d19fc40499] Kq

theorem rt20_5_110000_176_72:JointPlan 20 5 110000000000000000 176 72:=joined_of_band rt20_5_110000_176_72p0 Kq
private theorem rt2_6_12414_260_108p0:Band 2 6 12414000000000000 260 108 264104 1426441:=
 wordBand 12405301169 [0x489acf10406dd6703845a0283024c5d82840dd0821e67bc01c8c761818dd316850cad73000089f2f4d24c6eea67b9293500012325affb832c20d5f00003a92c3ac2d25a203d100000177820a4c1d08319c39304f56024c08c48c5a348c285a175,
0x3d4cae40365f55382f7585202891665821b74ac81af12f1015955ce011fcefc8443c7f3800041b893dd5b19256b61113700008e0c85e01a2af40340001bce2bb704c7514675080000faeb2a5078760219822e041bf31613603da002b6b988d512,
0x616b90f856a354a84be2cc48412e4330368ef8502c1913b8220545d01ac456e06c38d8400016f2994cc1dc3519a6f0f3b0002e098aeb786f51bafc000b88f48480b40e42b6a40000802725a1bd6360199428b4613151ffb48602323f92d8f3c4d,
0x7fa115f071c76f6063fa64085641c1c848ac19103b5abc382ea6123023bca0e08d835c10003f76e3c80588eb1439503350007d2544cdca79b31c9a0021b1a822175a2bfeeaa500015c775173f1696419a431587c0422d35f07bd045005795c408] Kq

theorem rt2_6_12414_260_108:JointPlan 2 6 12414000000000000 260 108:=joined_of_band rt2_6_12414_260_108p0 Kq
private theorem rt2_6_40000_176_74p0:Band 2 6 40000000000000000 176 74 264104 1426441:=
 wordBand 39991301169 [0x410f7a40393e04f0316d473029d15790229c68d01bbf749015913a2810dbfe5048e1882800063941db98c05cfb40dbd2e8000f8b64817dfd48f0130002cd0a2d5ae6477c435c80005b04afd1720180291c3e984cb693276044538432a1105a175,
0x4e30f08844ef14403baeb3e83270bcd829371380209dfc701936d890138840e05773c700000c2e210a9ff4e171f27c12c0001e253dc6398f958bf700061485f3398d3ffeecc600013d1f9da83ecb6c191833345a31a38c804520603b70c08d512,
0x5be52d60511d1000465741f83b9532f030d9ee702698d7a01e250c2817bf85a066aed0b800158f070401ed9ec96cf6d2f000341835a4a79f01fab30007662934fe349e44e8a5800181bca74f69db4a191c3938664524bca645f96c41ffa8f3c4d,
0x8891a3407958d6986a2993d05b0997504c0441c83d3381782edfd8f023fcecd097d0e8b8005884ce5f6709da0df8fc92f000bad88528768f552d320035664221975bafe3d39e000e1eadb35b27666a111c362089c71823e50879b658f6495c408] Kq

theorem rt2_6_40000_176_74:JointPlan 2 6 40000000000000000 176 74:=joined_of_band rt2_6_40000_176_74p0 Kq
private theorem rt3_6_12414_260_108p0:Band 3 6 12414000000000000 260 108 396156 1604746:=
 wordBand 12403941978 [0x4cf522e8448076883c12985033afa0802b5fa8682334ffc01c88e4f8188916e0556e5560000a39630bf881b62f04ac536000148a550e0a139afac9000491357db6ad083dcac1000028dddfbcc6d36e21982b60516ac211dfc4b7b035f3707b621,
0x560eca104ca2fe00433edc2039e74bc830a537c0278d7f001ed7f2a818c9af085f7fe718000f5feba5ec648c77447a1348001eff53859c42c187cb0006aa4101940a5fbcfbbd0000464574d19901561998258c59db71db2a4542063b6548b0b6e,
0xcbf04918b65338a8a0d00ff88b7643e076630ec861d732684e78cc303e5070a0e19eea4001b65adb9fba6d3f51e92633580328e3def9bc3a59554b0164eef49ffcda0f9ebaf20011af68bbda6b3f801194423cc87c641cd00c1e02839a011b609,
0x1259bba3907088668e8a0f0c8ca7e04e0acd059c890000c68751267905f0b1a39444c5f0806957fbf468c6182fd26da73680af97fc13709f15b739605264dbb38ceccae9ae5cb00416e81e7989a8b7c119a4c890ab8b56f1991301cade33187c89] Kq

theorem rt3_6_12414_260_108:JointPlan 3 6 12414000000000000 260 108:=joined_of_band rt3_6_12414_260_108p0 Kq
private theorem rt3_6_40000_176_74p0:Band 3 6 40000000000000000 176 74 396156 1604746:=
 wordBand 39989941978 [0x489383a83fedd200374941d82ea689f8266653881ed4e9481808210812df39b0513a13d800097f9ca3ef73ea69510c32f00016aa46f12974f6754a000126891a3c5ae531f90d80002ef064e5dff320211c3adc53df53811bc4c97e371cf07b621,
0x389c8d9031f076302b459e40249cccc81df7972817b4a570126d05200e677c983f4997f800035be1218b705de43be692c80007fcb22f797fd54d7f00011e4ae706615be7d0c9800039590f8f9f864a191c2430407382a453c3b2342a2d60b0b6e,
0x54f1ff484b49453841a4d1d038073e282e75bce824fc53a81bbdabf015c845d85e9db008000e9979af1b6454831a543318001f238a15089d13844f0009de334768d2bca402200002aea4312ae4477a111624cc58aaf46496455dd839a9991b609,
0x60526f90554531e84a3bf9e83f393a283441ba80296121e81eb88fc81706b2d86b6278b00017287e1e5ddf584589efd2f00030fa890a318c36b10e0010fd5031fab7ab246b3d000468e39c313ac47e112025f4618fc438fa8622843f205151949,
0x55fa38a04c226548424e4e10388037302ebcc9d0250e48a81b935af014027cd85fd486b0000da0ecb65d664f0bda15d2f0001b6ed6c5a3ed7a00d30004ec527f1d2ebcd8c9be800146346b2b86b33e11241eec529133a3474576fe351de987c89] Kq

theorem rt3_6_40000_176_74:JointPlan 3 6 40000000000000000 176 74:=joined_of_band rt3_6_40000_176_74p0 Kq
private theorem rt3_6_110000_176_72p0:Band 3 6 110000000000000000 176 72 396156 1604746:=
 wordBand 109989941978 [0x4003abe8382c8a7030559aa8287efc4020e164f01982ba88128a24780caa012047daedf00005e4fd458de97f47ebbd12e8000f654c499d673681660002004b094b1aa92bd1620000573169f69ac452211c35384c3d33c4af8455cc321b487b621,
0x3b0c22c033e6b8502cc1b988259d6a181e7a54e817b41288118352900c6ed8104231f4780004217136e1cd2610cb6a32b8000a932f9908a7d9a87f000283f3f47f9be6f7da3f000089933df321647e191c26b8453d94554903f3f22d5198b0b6e,
0x4b3e9458423387d03929621830205e6027199b801e70be7016c28960109294d8544a2368000a2a6de3a4990ea751c012e000196d65704bc38e867f00004bdb5b7d912caeebab80001037ca5d17b10619202efc553ca68cab4500ee3698911b609,
0x55f3f3304ba26ee84151d6103702bb602cb64a88226f51e0198a5480124e666860463328000fe8182782b26b1154f752d000261d084a12157f9c8e0009dd33c1dd0476ef1eae00020afdebf252b37c192e2f845bf1170da1c5b5aa3a7d4151949,
0x5145d05047a105683dfd9060345c42a02abea2e82128d88817a691880fc00ea85aeb9e30000b9a48662427706d274d12e0001936eb8c94c9ddcb8700095aacdd1c437904ab4180029c565cd4701f7e11241af450d0753fe40556e43450a987c89] Kq

theorem rt3_6_110000_176_72:JointPlan 3 6 110000000000000000 176 72:=joined_of_band rt3_6_110000_176_72p0 Kq
end
section
private theorem rt4_6_12414_260_108p0:Band 4 6 12414000000000000 260 108 528208 1783051:=
 wordBand 12402582786 [0x45a77bc03de00960361d94702e63272826b6f2481f8680f81a46a888169e4bf84d723c800007366ca9ba26d6b41eec1368000e6c0abd8b13f6f3a8000114d81c2272d07f2050800007e0167c18b12a29a62da84a4591df4ec454e230a5689cacd,
0x4f0528a0464b34483d97c4b034eec7382c57e47823e504601ca275b0185e46f857c39248000b61eb833c14d023283df3180016bb04aee79756d7110001ca40cc351289366a9480000f2f4448cbfb2621a62a9c530271ec6984dd88362330d41ca,
0xa330f540919323a08006a3986e9608d05d5548904c718ee03c61e8a82f21b308b4da8cc800baad8a215d1d6fd3ec501380015faf7474c866998c380061141bb6f34dad4d3c7b8003ef1d3d07a77a6a19a04238a25fd396bb49d9ca690a2142fc5,
0xfc24eeb8e2798290c8fae698afc2ea189701da407f1e98e86910e608577e6a0115eec940037465cd8ca767c926adc9f3500537e94cef31877a408c01f677527fd21041e6173b00186b40ff48c0b96011a03d88dae844c4f04e7cce8e2fe1b350a] Kq

theorem rt4_6_12414_260_108:JointPlan 4 6 12414000000000000 260 108:=joined_of_band rt4_6_12414_260_108p0 Kq
private theorem rt4_6_40000_176_74p0:Band 4 6 40000000000000000 176 74 528208 1783051:=
 wordBand 39988582786 [0x427430a03a937dd832b40af82ad6a1502339d4f81c6340c81646a9f811ae50c04a55d6200006b0815ad87a57b449a0f2f8000f5af84a71455d489200031df48dc7453ef9cad300007c9edb7563197e2122341c4bc8d356b3c45cc83169109cacd,
0x3a23a088335212902c8200c825b436e01eead5781861a89013070d400ef8fe3040f649c00003a9af9c82c301a5ebac531000082bfed4bd4181ccc500020809c1265c8a633781800069c8a5f74f3980191e23b0401ce2c65ac3c75029a960d41ca,
0x4f3d745046607e903d88d20034b99e382bf937d8235616701af8e560150f8a00581e0e18000b2f802b67a102c7ed9fd2d00016f7b500963e41579e0000d74dd72e755d3e5a5f800037dd5d16e3730e111c20dc526a14650e04eee4355fe142fc5,
0x53a64c484a27dc2040addef0373ab1c02dd3cda02484fca81b710b68145c08505d279b80000cddf7ccab8662e075c872e000192d831f5d02e59f5900054c2336dca615d3239080015b7fd1cbf6f14a11241f4051a4c3d3af854688348d897b268,
0x468140a83e69c5c8365532b82e454ac0263db5581e466180167744180ff48d504e9aa96000061242ac8b9a48ec7a1eb2f0000b6e2d1ce1b6445b52000421bce9ee117c65856b00010f60691e5c557811281818413112b915c47dce29b6d1b350a] Kq

theorem rt4_6_40000_176_74:JointPlan 4 6 40000000000000000 176 74:=joined_of_band rt4_6_40000_176_74p0 Kq
private theorem rt4_6_110000_176_72p0:Band 4 6 110000000000000000 176 72 528208 1783051:=
 wordBand 109988582786 [0x40aecce838c6bde030deeaf028f77a582142331019dae87012dfb5300d0873f8489723d8000634834ab1ffb7b8e638b2e8000fab6df60ba20f7cb700010ef4f1d9e253793b7700002d1d3b1c48832a2122343c4c4913f440845f3e31bef89cacd,
0x2a945dc8256b5b282042c3081b1a833816121a68115715000cf370d80968cf002fbd90e800012117bdc3054f02b284d3000002cd6253b5027431df000072365482023c389edb000012cb12f9d2ac6221262164316dd385ac42daaa1fcc98d41ca,
0x3469f6102e22e8c827dc826821972c101b62198815c3f44010a4b9780ca6ec783ab19188000268cdcd26d53c42a25412e00005d44f6758b0389d4e00013a7521faed0f7e160e800032f78910a79f7e212e26f03ac215c75783796624c9b142fc5,
0x595b1ac84ea4cf9043ef8f80393be1902e8b5d682469ab081b6f08181448b14064123668001282a3293b6ab0eedc88b2d8002add3130a83e2443d100092e4883f2a4a10560bb000174a845cf221076214239645dd478ab7305ed943a59997b268,
0x5940be304e9547e843eaf17839426ca82e9d021823fe4d7819c1125811fc8df063ed13300010bf8cacd7d9172102edf2c800238fb914ef4cfbe16d00044f9e185c65f56ee6560000e6dee253954d34193a264856ad465c6cc5e7bc36c7f1b350a] Kq

theorem rt4_6_110000_176_72:JointPlan 4 6 110000000000000000 176 72:=joined_of_band rt4_6_110000_176_72p0 Kq
private theorem rt5_6_12414_260_108p0:Band 5 6 12414000000000000 260 108 660260 1961356:=
 wordBand 12401223595 [0x47812de03f95d8f037b02ea82fd3f1f82807dcb8207ade781b343bc8178cbfc04f707ae00007f7a4b09eabc1dd84751368000f4a009f4d1b7f80ad00035e7882a0783ddc5c6500001822eeb53d777a29ac2da44b12e1f3cf446a1830d240bdf79,
0x57a354784e0cff70447edb183afdcf7031936a582855b3301ffc2a281b61dff8613f3d380010fdd71c93071c848c531338002025d4c51498a6fbbb0006e7bf4a1f50780fb5e100003a3f71c7b0fd6621aa2de859f1922c22055a203a4700f7826,
0x6d450bb8617e2c1855c331084a1b22083e93dc18334ba04828934f301f764ce07913dd000025420e0372fed5d24c0cf378004249ae8b45396de95b00121afeb79f01bcf308f18000baeeb13b6f6d6619a42ad869e9824df9c696384420d16a981,
0x8ea6a6e07f8c642870848820619a240852e1edb04489f4183707ce102bc9d4e89dcd7378005dc37001e335312477bed35800939c98d8e388f7f45a00355f8d62660cc14288960002187edccdfcb87a19b42fec7c9d2304e5c8781e4f0651ded8b] Kq

theorem rt5_6_12414_260_108:JointPlan 5 6 12414000000000000 260 108:=joined_of_band rt5_6_12414_260_108p0 Kq
private theorem rt5_6_40000_176_74p0:Band 5 6 40000000000000000 176 74 660260 1961356:=
 wordBand 39987223595 [0x3c1ecf70350890102df3ad8826e102a81fecfad019d3b9501467f720105e2768433614c800047f2b7fc330e5497c2e72d00009f6f548bb8562535d0001c3166927cbefe39caa8000440bdae600276c212a2d9443c60323b1c3ed0e2bdbd8bdf79,
0x3b64ef203477bdd82d8c73c826a3e9981fc07a7819020f0813a277700f991a8842534c980003fd416c5dd40b0e5a055310000885e801206ebcfd110000a347f306a50e75fd90000020b239d474f426192223844077e2ed8c03d704299b18f7826,
0x62346fd0570122d04bd2aa2040abdae83592e7402a9582a021e1edb81bdc97206d6b0f80001b688a523b30167c89e3f3080038869745f67294b021000576704016f639d00458000111dd64bcbd7130192837d866990621ce8638d040afe16a981,
0x9366107082654d80716a2c0860781fa04f95fb303ed43ff82fbabff025ab9580a46aae08007e9b49d09fa0a3dfdc7d72e800f8448c858710b300980044220c07b94897177cc3800cfc43c5c0b3617c193848a48f0ed75e74c96f4059a4a9a4b86,
0x9cac7b008a75d1607843efb8661a185853fe190041fe64e03049134024a75408aee685180092953a8970fe2ca2f3be52d0010fcce1e588dcac2f4e004b472d3a84cbe4d8dc39800e405ce7b5240974194243148ce0167365ca196c57cb09ded8b] Kq

theorem rt5_6_40000_176_74:JointPlan 5 6 40000000000000000 176 74:=joined_of_band rt5_6_40000_176_74p0 Kq
private theorem rt5_6_110000_176_72p0:Band 5 6 110000000000000000 176 72 660260 1961356:=
 wordBand 109987223595 [0x40bec99838ceb0f030dec70028fb28d821597b2819e7f18012e0f6580cfbaf9048af2160000658e5a0bd702d71c34c12f0000fe540b5a567f9ef920002dfeb5095e48e69a2ef80005d91b7a0d22f7c29303afc4c6833c93704639a311288bdf79,
0x3d702f8036024a382e94ff1827285a081fdc279019122fd012c997900dbe4c6044de64a80004f3ef0735c9025d3cb412b8000bf2ac9d8f96807e960000c9ec1e3caab2cb3c010000200f985d8e1928212e2ecc46cb8524d9041c102d3248f7826,
0x4b5298c84263a6d039760be8308a9d7027a30e381ede465817895f4011ccd66854426ce8000a2118ebeeb75d8f20fcf2d00016d35d65a8805bb4620005a10f25a4327f5ed64b000129f482f713957a192a2be851df37c2d6c4f25433ade96a981,
0x84adb46074d2851064f910a055226a004550c0f035894da0276c43401c5ffa28948a07f8005850ac4506ef0e85112a72d800bbe4363540801aa2650000d45fc67384c3deda1900002b352c03447f02193843788591fabbdf88c6a053bc39a4b86,
0x882b112877d52e306780c530572ebfe046e119d0369bfe38270346481aef3c809881edc80058ac521ce67074fda434b2c000b06346b684392325e9001354d637bcf17b9923468003f50ef3260f632e19403b447eb4090671490a0a4f16a1ded8b] Kq

theorem rt5_6_110000_176_72:JointPlan 5 6 110000000000000000 176 72:=joined_of_band rt5_6_110000_176_72p0 Kq
private theorem rt6_6_12414_260_108p0:Band 6 6 12414000000000000 260 108 792312 2139661:=
 wordBand 12399864403 [0x4afb29d042d5b8d03ab80fb032a6d7402aab5ab022d9e5001d1e38781984d0205325c83000095ba3ccdefbd3de9a9693600010d704bd45c3823c2900012d3a5c234be33cba17000008464f827d872629b42dc04c73e2327d848d7c3161c8df425,
0x4ce1b660448bb9e83c3de06833fcaf902bd1a6a023d1d2101c352568184414d0553d09b0000a053756983509b47916333000122e3099acfae827080003cd066cf9d5b66ea28b00001f76607ccf5a6221b027244daad1eb5284a8c23204291ae82,
0x97ccbf7087aa6310779b324867aa6a7057eddec0489570283a1cef282e08dc20a7fbf05800899ee0682f742206c76213a800e6a52a9e631d0bbaa400027cad4d86d087c8c6cd0000199381e8280b0419a63a8c8feab356b9890b0a5bfa919233d,
0xc54d2ec8b076ac009bba5b80872780e872dba3305f1729e04c7f0bf03d0fca08da3541800150b709510b936d2d2c3df35001eaa4e768687b40fae000be619694bb013352127400076622b3ac6ef07e19ba3eb4a56983f307cbb0906857020a60c] Kq

theorem rt6_6_12414_260_108:JointPlan 6 6 12414000000000000 260 108:=joined_of_band rt6_6_12414_260_108p0 Kq
private theorem rt6_6_40000_176_74p0:Band 6 6 40000000000000000 176 74 792312 2139661:=
 wordBand 39985864403 [0x41f894e83a3ba588328072e82ac7f2b8231676b81c7a946016a1a138124f174849b6c99000068554017176eec91c6032f8000de5dfc484555745080002708672e2172466004c80005d6675ba1cff6a212e30c4494c338cf70449d02f1020df425,
0x2d6d7e682829c4a022e7a3581da816c0186d1cf01344bda00f40cc380c450ed032b2460800015a829f5900e31962a493280002be2e234967997b030000886d617b2f7d43ea5f00001b2a8db6e8676219241b00302d825f4842eb8e1ed4811ae82,
0x46b394383ebc314036c922082edd08b026fd28301f35a07818c1e570149c18604eadd59800073321b828a58f5c884db308000de44b48436365bffe00037c6273336a84c087770000ad634aa651907a192c26a04797f4ae8dc46e5a2ccbf99233d,
0x5aa0c8c8502e6fb845bf98e03b5669d030f713d026abecb81cfe3d3816b7a898651595400011caccd5497a933a9d7f12e80020c72f5845e8554a7b00099a986ded59dbe69d938001cf4842f071bb80193e2a3454ce6441ef85cc0834cda1ce4a5,
0x731ec2e065a43840582cc7184aba01003d4fb3582ff6a25022c86b00196d86a0809b458800295ba39bcb971837b751d2d000465e1300795d0a90bd00123ca88bc3b58cb2296b00037853f8cc577b6819462e14619da4003ac778323c64520a60c] Kq

theorem rt6_6_40000_176_74:JointPlan 6 6 40000000000000000 176 74:=joined_of_band rt6_6_40000_176_74p0 Kq
private theorem rt6_6_110000_176_72p0:Band 6 6 110000000000000000 176 72 792312 2139661:=
 wordBand 109985864403 [0x3d563d5035d6d4f02e57c62026d8f3e81f76c378186bf4a011c3fb980c2a2a5044d5cb1800051e3e9e0fcc24321643d2e8000c395a71fae12d7b000001fbbfdfae504e2f6cae8000512bfc3f5e8d62212e2f14470b136784c425562da008df425,
0x2bfb6e5026b45ba8216dc6a81c27dd7816e381d011ce7df00d566c7809bf8d803142f4480001443382ad4efd7812ff53200002cf900eeccebfcdc1000093b81626f7185cd6ea00001f52bbb39f976819241afc30a26393c302eba81f24491ae82,
0x311ee4802b50a4d0258360b81fb7940819eebd40142baf800f6718280bb58bc836edeac00001d3d1cc6cabc0cb311112d80003ed12123fd5199f9f0000fcca0a8caa7f481d5c000033ce70fca4b07a192e1bb0344f55191c43372c20c8d19233d,
0x452e8bc03cef926034b1ba302c756128243beae01c0878e8148432480ec697084d6e2ea800066a9cc7115381b4346552d8000cc2e6853c1f382a350002f7a184cc8ad4ffd72e800098a677909bb866193e2148431285853004908029c5c1ce4a5,
0x5b69ea38506a5dd0456bad503a6e60782f738b40247dbee019bc2b981158e150666a07f0001155f93ef5728979f97f32c0001f8d49cdaf61781b3f000259af25275a8b7881e200007a399b9ebf711e194625244ffbc53fd30615c631902a0a60c] Kq

theorem rt6_6_110000_176_72:JointPlan 6 6 110000000000000000 176 72:=joined_of_band rt6_6_110000_176_72p0 Kq
end
section
private theorem rt7_6_12414_260_108p0:Band 7 6 12414000000000000 260 108 924364 2317966:=
 wordBand 12397980952 [0x5f6f4f80550a12684aae6e90406224a836308a002c330d88249e1f201ff247d869daef600018cc941d477e95728a6d3370002b76078c9168be4c070006f9927f001d446d679f000030828d7174ec5629ba38f06056e2a0ff45cec23dce19008d1,
0x4ff413a847517d083eb7bcb0362bbf582db7c8c0257287481d9798681920b9c8589c79c8000ba2bbe654ef51b71187135000140e532ae3f24fbf140004472ce609ed870037d200002359c3f55dc26221b427744eeaa1f28484d4483280a93e4de,
0x834e61d07597bb2867f4f4885a719ca84d23d780403bfab834325c282aa7c2a891127bc0004ab8cfd3f64ffca2f41ab360007718bf584da1e38e1e00067a422b31fb4e203ca60000353f61be70931821bc3ba4792433aba8c7b5c24bccd1b9cf9,
0xa2b85090917c3d00805522c86f4f3d205e823b684e21e3883eb3756031d687f8b402736000993135dc7109aec81fd2f34800ce8e0f157e852709d800538dba2fd88613b49d9d800337ccc6f94b1f7e19c030a8828532fba009a9f051eb8235e8d] Kq

theorem rt7_6_12414_260_108:JointPlan 7 6 12414000000000000 260 108:=joined_of_band rt7_6_12414_260_108p0 Kq
private theorem rt7_6_40000_176_74p0:Band 7 6 40000000000000000 176 74 924364 2317966:=
 wordBand 39983980952 [0x59fb93184f565ea844b2fa903a1289c82f775ed826232d101dd035a81786384864a2199800170748674ff124caec9e92f80030e25bd452ca458f0100080c5131116431f4da9f00012e3ec95bbf6e622134414063e7640a9485e5563fa721008d1,
0x37de4c8831695b582af6b140248763081e1e44e0187e939813caf0c810641ed83e54a8f800032f029c93aecfeb2975d318000660dace71e8380587000162120af1e7764ffa9180003407f084a17f80213627443b87b3799d8395222554d13e4de,
0x703582b8633efc48564cc790496190b83c82bfa030a4f7d02711e7182016e6407d2f039800316cb3350d7dc216180092f000621dda03b409b3cb900001617561d021126fa55880003314ef5267f908214049e8747e46b1b9c7315a482cc17c0ec,
0x88f08e88793559986980097059d43e284a3946783ac03a882f0b2e40267a1c1098afc96800649630e349913f21fce9f2e000bea6d11373042d2a4a0024267a3d1e3641a109f7000522c015320d7466214e5180862458208848bbaa523989b9cfb,
0x86a2bad8770804186771fc7057e385c8486251a038fc4b482c03f61022dadc709640aaf80055bcd84a5089bb9ed37c12e000996f2263c692eee07b0022c0887314d187a9e57c800502a98d6d87dc72215848207a8b36bff788a7c64a4909f790b,
0xd9e995e0c02619c0a666b0b88cae318073019688596d7f48405ab3c82e80d818f3affa1001f1013726cbb30635f3b7b2b8030c9ccd1bd9c1dce7b500b8e1aabbd67fbaae7696801b6adabb80b1fb6a21665b04a9ea56d7290e44b266bf2235e8d] Kq

theorem rt7_6_40000_176_74:JointPlan 7 6 40000000000000000 176 74:=joined_of_band rt7_6_40000_176_74p0 Kq
private theorem rt7_6_110000_176_72p0:Band 7 6 110000000000000000 176 72 924364 2317966:=
 wordBand 109983980952 [0x51c3364047bbd6883db4ce4833adff2029bf52e0203adb10172807480f5c22585bcab9f800103e814b63d1423d9df3f2f80025bc1e55921814c1530005343d2d48696ccdf14c8000d44ef58d97a75221323d545d7b73b101c58b843b9319008d1,
0x36274b782fa2a218291e8568229b4ea01c65d520168f0840113b16b80d12b9c03cac71b00003091afc238887a8ec2392e00006e50e3ee1cb31bfa2000150fc46ec302463a9ba000028a9289955737e29442d083d243562fe839b4a25f6a13e4de,
0x538a21884986b9a83f843750358380f02bc5cfb022d66f401ab4f9e014654c405d8e561000102cd2ea54230608f5ad12e00023c809860972b54fb2000683559acd53421a4c170000c7ae518d63d974295041005ad438d0fec58aa83791c17c0ec,
0x65dd1b7059b52cc84d8ebb38416ab5e8354b06e02a5f0a4020856f1018e35ae8720625300020f1372fae712f7d3cd512e000459c8bd997bc88598b00019a25047488351ae99b8000310b69002b030e295e487c68b08b2df986ba983f3061b9cfb,
0x6a385cc85d8678a050d61c784427e6c8377dbfc02adc08b01febf180173901b876eb2e000022f5c5d40b3ff7f33da672c8004344b25ba9acd890e000011311ef7ab014d95e0680002a2e8846e1f308215a398c63b438f4374706b63c7ee1fdbd9,
0x935975b88176e7a86f9531385db4d7e84bd6eb7839fdf5d8289c77e01a525e60a53c9228006b50caf8cffa8f0f9a8b32a800b1bfc98afe2a061ff50007e586e4c03c240e0d9e00013f8bdc21675d1421663d60746666d69849e44e4685f235e8d] Kq

theorem rt7_6_110000_176_72:JointPlan 7 6 110000000000000000 176 72:=joined_of_band rt7_6_110000_176_72p0 Kq
private theorem rt7_6_160000_115_52p0:Band 7 6 160000000000000000 115 52 924364 2315569:=
 wordBand 159983980952 [0x4c1c333043d259d03b888b58333f1fe82b050270231a62201b69386014355bb00e47275054664b18000bb8db96b34b48da5254b498001c6366afbf67028cf80004557602994fdaa941de00037862d4722ecd6218d03df857adc5c5584517a23795d9008d1,
0x2ac153482626b928218c5aa81cf25778189229b01451c4e0104425c80c9bf1b009d05f702f5c168000011f71fb6a2ce3b18cdd94b80002a83045e51323a433000032f0e14d260df591ab80001cb6fea318d73620de27b8303f85da1a82d45e1d9f013e4de,
0x46d4ad203f3475483794a0082ff5616828903a18217dca601abc1910149d01d00fe639204e754970000825b7e87c05bca7558954a800130f6e972d271cb280000329675b66163c90d46f8001c252c47892cd7420e83ddc4dfb894b2c84afdc2f99115d2e5,
0x363da0e83067b1282a91eee824bcc4601f031348199802501469bde80fb6c8e80c1642583c13e6f80002b70d3c9b1f9a87a6be54b000064dc24b74c2d417630000eabc03df779f2252310000819471210c356420ee2d983a9097145d43963e237a597c0ed,
0x338463302dfa1a4828701cd022e692781d5dc4781833b178134249e80ec294380b441cf0390ee03000021ef1c4f70fdb3169c294a00004d64487e0dc7e965d000028d9c5c5c3b992b86a8000168c311f69c31620f628a8360c1682638367b82092019aef6,
0x2800dc8823b156181f6223e81b13201816c4bdc812af4d500ecd07980b3e17c808715fd02c5086b00000bcecdf9f5ed31c27e334a00001a6edfc1548b00e4c000049cc8b5c09453c8c9900002923a27992677220fa1e7028b964ac7242a62c185501b9d00,
0x2b78bbe826c67148221455981d62a1f018b1429014225a600fd7ddf00bdf152008aedba0302b26e80000f8ce6ea8f0db13296ff49800021b52733f37960c1e0000290ead69bf8aaea40c80001752e1c418f33021001ee02a5cf473b1c2e2ce192a61d8b0b,
0x33a7d8c02e0e84a828755bb822dc74981d43f8d817b3e4781280ca900da1c0e8099e076839414ac00001ce1523f31b28968d71f4900003bd591fc6b62617030000426f6fbd16869af3908000269f7efd5ed22a210621a42f8ac46a0a0370b21c1b91f7917,
0x4c0ab35043d5ddc03ba15b38336d56882b3a1e30230852481ad97338136e6fe80d4adae0543fc2780007436b0aee4d8678adee1480000c65a10b0428c16a0a00001aa0e4064682cc2bdb800016c22d1007210418f4230c3c9dd5ae81050b02244b9a35530] Kq

private theorem rt7_6_160000_115_52p1:Band 7 6 160000000000000000 115 52 2315569 2317966:=
 wordBand 159983980952 [0x4d9cb9384532e3003cc944c0345ffab82bf737f8238f63601b296f0812c839e00a7a4c785606b678000732dd0c8cd1c9cb011db47000130796afc1f43b58bf00000983cb57e0fa1dac5f80000000000000000218fa09cc34a1116450052b5a226a6a35e8d] Kq

theorem rt7_6_160000_115_52:JointPlan 7 6 160000000000000000 115 52:=joined_of_band (rt7_6_160000_115_52p0.append rt7_6_160000_115_52p1) Kq
private theorem rt7_6_200000_105_40p0:Band 7 6 200000000000000000 105 40 924364 1967774:=
 wordBand 199983980952 [0x3c2aa04034bc32602d4df5f825dfb4c81e9c6ec817767380109177080a753938439919380004d9da8dfe50ca5d2c089270000beeeb6e6a95adbe3e0001e4ca0450260b319a4800034b680703908d6a18be343c467cd39f16441bb62c8751008d1,
0x1ddd1c181a41be3016a6a130130bee300f99a6800c56ff08095895e806fb23a02178a4880000482f358cd210a82f4572900000a62dd99fc8b8051400001da645dcb290cb013c000033b6f117cbd97618c018d821dc44ed9241fece1508213e4de,
0x3c62ca903513ba882dc53e0026775ca81f59300018abd080127e48280d89545043b2260800048fa32564fb05f94d8af278000a654ea529081a322d0001440e35c3022eb5782a80022815b72134074e18c82f7842e068f97fc40af829665955764,
0x5598edf04b3c3d3840e02cf0368522882c5cbab822df68b81a13a6f012fe66e05ff628800011f3403b1f8f00e27aff928000287487e22f9c47b2d800078d5d90e617744ca07e800cedba94f6af727618ca41c45d379c7e9305bb5c395e596c9eb,
0x549fef204a617ee04023ace835e6dd502bc6ca20225f843019a459101295eac85edec7580010cbdd5be31da64577e9f2800025ba3005b284d7026e00022e2b87271827bc76d18003b01024517e952418ce3f0c5af63c196005aa9a37ba3983c73,
0x6a1719f85d3be74050618dc84388411036b2ccf02ad4b2181fc3c1b016bd59d076f2c60800281c0cfea1cc55bb8818f27000588e329cd3ba8689e6001250af409f4f72b4b8a0801ee6646a1337b67e18d24c0c6f3fae5173471c7043d4619aefc,
0x69d6ea805cfe9268502701a843506048367ba7082a7a21381f4e8b60161b682076afb03000268126168ba1134dd81432800053b37ddd47f633faee000478e72352810c9681b880079f21da3104432018d449946c7f0d6136071ac041cbb9b2186,
0x609fdaa854e03ec8492148e03d630bf031a65510267bb3d81c218db0137dc7b06c5fce480019bf5700fde1c846bb2b92780036d02b721fad5bc5c200018043e4bd27ce67669000028f0b822ba9171018d840206029ab1f4e067f5c3a1271c9411,
0x792d01706a67d7785ba317884cdf59c03e1d10102fe1943822acfe28177ba71887f2a708003d0a33675cdcfa6e1757f280007eaabdc6c1c6319885000cd7f8b54312899c02c100162d937b4cd5093a18da4d4074aafc6e87082b0e4614c1e069d] Kq

private theorem rt7_6_200000_105_40p1:Band 7 6 200000000000000000 105 40 1967774 2317966:=
 wordBand 199983980952 [0x81045ba0715b021061b28bd8520b31d042660e0032edc67824fc075819383e1090ae35800047d44c42fbbf75419e7e7260008a05b01db0a6b6515f0015034745d41898da5852802512a14f864d075218e0498073ba5e2c12c8a97e450f820ebb6,
0x9f9bb8908c18f9787896e45065158d485195c2c03e1946402b2d6a201aed8d38b31ed260008f7634fec64b27316f5e125800f504324f5c5754206200107436943abf47167f16001d9c58569d76372218e644587afcaab8044ac9da4a058235e8d] Kq

theorem rt7_6_200000_105_40:JointPlan 7 6 200000000000000000 105 40:=joined_of_band (rt7_6_200000_105_40p0.append rt7_6_200000_105_40p1) Kq
private theorem rt8_6_12414_260_108p0:Band 8 6 12414000000000000 260 108 1056416 2496271:=
 wordBand 12394291718 [0x57be2a304e6af1a8452314103bed1fe032d6503829fb014021a493001c58483061191a500010f053d3ed29086b717c1370001b5ba1fd019a684baf00048a8d0df66d5971ad3c800025ae14c92f994c21b42a80552ca20716853a6c36cf3921d7d,
0x56f313484dc1d618449c92083b89f9c83297c36829e317f821b75b401c481660602c3df0000fac371daa6f349b907153a00018eb068c5f5af08a9e0000c46f9cc49b5a7f9fb10000065c308f7f3f0e21b629bc528582140b45287034691161b3a,
0xbed87cb8ab0aa6c0975b4f6883dbfd3070aecd385e1c5a384cd8b3f03ee61098d2baeaf80149a20f0783d110c24456b35001eeb5ad86fe5b5ce86d008c670dccfdb4bd06369480046e2ea3c491077a21c452c0aafe24a9bfcb25846a5a01e16b5,
0xc5281388af9716609a185c2084b6a8086f87a7b05abb5bf846d413e838295cb8dac55cf801562245d23f46e3214d45534801ea101194f68c7f22060006bb25d33ff2a4d08f1100002c99d989f9c00629f2533c9ef073aef18c09f660cb32216e2,
0x10d79b960f0b7d168d415b7f0b7a5ffa09b8c97f0801901306619c478502988f12a51135803c40a4f9056f12432939ef358040e226f5225ce70d4150150c2cc5f843f2c387af8000caf81940140215e19cc3e6cafb0237050101ab86e0a026170e] Kq

theorem rt8_6_12414_260_108:JointPlan 8 6 12414000000000000 260 108:=joined_of_band rt8_6_12414_260_108p0 Kq
end
section
private theorem rt8_6_40000_176_74p0:Band 8 6 40000000000000000 176 74 1056416 2496271:=
 wordBand 39980291718 [0x520a4510484ef3983e954e5034de0d802b9d1a8823312dd01bae4328160d86805bc69a6800102b74321958533194cdd2f80021b0f094dbbede52b30001f3eb9930cf0758dd47000038710b2338cc26294642a05a8f338019c5639238b2d921d7d,
0x5c71f8c851e35508475943203cd673303260d08028cd01382146e5f81be5b4586703c2200017530d24d89ac1504cb9d308002bd0dd9eb8296aaccd00057bc28f0b3f557f491e0000cd32c1d44f0d48213c3d7c5f7cc5888e05dd563b784161b3a,
0x9aeb34a089378838778b5e6065eb54a85460d5004378e38836a1cff02d5e0c08aca3d85800af33615ac5a0a7e7ceea72f00146885df8770402fe0a0041f29442ae9bb818945580095f39e673617370214860889b7738cae289d51a5fa341a18f8,
0xdc74ff20c3654a40aa613e18916ffb50789fede06011ff904c7711383f23db78f58c6c880292480c4e4d3f52079a64d2e0048a40df00d21efa756e00eef44dfd986d958583e00021b4fb20972f8b6c21547c58cfe87c48948ded527e7519e16b7,
0x1122255b8f26e3818d2c3e0a8b329472893aa8ac074636de855a69f9040793cf931dcedc80592f23d89075cc0f51a8e92d808d9b782deb081650009020d5a9850ea544d1dc6018061175409a63d905e194a7020e9d1e98ea2d1964e8fcdc221477,
0x1858e25c95767629929479de8fb32cb08cd31a7e89f57f6c871e26c784c2e3c71b3b975b813779afae1fed78fd007afd2d81b555d64e4497ca8db02071a3b6988740fcec8cbdd815017f8e683ab19621952815d1c17683c40998e20ada1126170e] Kq

theorem rt8_6_40000_176_74:JointPlan 8 6 40000000000000000 176 74:=joined_of_band rt8_6_40000_176_74p0 Kq
private theorem rt8_6_110000_176_72p0:Band 8 6 110000000000000000 176 72 1056416 2496271:=
 wordBand 109980291718 [0x4e12ee30447c28b83ae591f0314f478827f976081ee447c0163f31500ed94c8057a9d230000da02149643bd5c0cdc45300001f2e6745549af77e4800010c1a29aa3382276bbe000020e17f92a89c162944417058aba34346c54d3e37800921d7d,
0x3b193ef8340f3e102d060a8025fe7a701ef97df81897bfd812e7b6200e8204f04223fce800043687b4fe3c6c278baab2f80008d2b55d35df208f720000b35c15de7ad555ce5080001bc9d3dc56352e213c29104045958ab003e5a0280ea161b3a,
0x5fd658f0546c3c104903bef03d9d9028323bda10278a56901e362da016ef8bd06b417220001b9acb8c54ce147739b4b2e00038b7191b1829f0550d000cd65425ce4a5ee1b0a20001f160d7a7c4127e21483e30649e089452c651a63ded31a18f8,
0x83e27fb07435d3b0648b7cd054e499c0454417a035fcc310291290981ef0023093909ff0005ae95d8696825ec8d5d852e800b05e0027d6ee843fa500200e0f8de9da724981998004df274491d3436021524e1481ed3b92a988ada44efb21e16b7,
0x82cf0858731ff0b86372580853c72c5844205280348251a8268baae81b7011e8927f1cb0004eb605ed61f0e710e88332d8008cd770b29696f71e6c00049f9b6006c17c61a74b0000b4bd0cdb15131021604338750a48a4ba08ade046795221477,
0xe3d30090c82cbb50ac87c50890e4cc407545b75059ae53a83e750ef0282e2ec8ff7a43b802604246d84b032f3397f7f2b003af427abe4412eca1af00f944133010b205f1a644802688dac99c693176216c5a24ac7ef8d1e1cf4ae267aaca6170e] Kq

theorem rt8_6_110000_176_72:JointPlan 8 6 110000000000000000 176 72:=joined_of_band rt8_6_110000_176_72p0 Kq
private theorem rt8_6_160000_115_52p0:Band 8 6 160000000000000000 115 52 1056416 2496271:=
 wordBand 159980291718 [0x54e963184baac440426c5738392e36502ff6020027203e901e8a2f58167e90700fdc6dc85e2844e000124caeb7c9d07928cdd9b498002afeac3d31829faab8000435ac5ee4a7503dabf38003529a527d982a3e18d4435c60b545a68f85ae003cd3a921d7d,
0x32cea2f82d5df22827eda2f8227de9101d56f2681860a91813ad90280f7cf9180c5a0738383f9718000241c101c7220d10f2f7f4d000052914883a3566efdf0000284635750939e48e630000160e0e3bfe2b1620e22eb438bb472922435828226cf961b3a,
0x41f21ab83ae187e833d14d502cc1eba825cd71401f4bacf8191a2ea01387a8b00f4afad04903217000060bda91877cbd7696d9f4a8000d6a150d24e4e6c4c200013737c85ddcfe67300c8000aac66a3caeec3e20f036a04687f86c940457d42aa33184d30,
0x2a5fa5d025d21ae82144d1c01cb7ed001830c62013f649f80feb37f00c401bd8096b0b082eed5e280000ff0fe2f0d055ba83ee14b0000230649f3e9b6804d000000ba9a36ce38af4e4560000067036a023320e20f422082c4b94e702c2cc681a95c19f2a9,
0x296d18c824f8f0402084e4981c115720179e62c8136902080f6c9e780bc9eab808f46b782de18c400000e28b5835e83bca828f54980001ee559c537d9844e9000037c5d72d9776fc2ed980001e6e2b011b964a20fc1f7c2a71b47f1642bcd0196379b9823,
0x31030b982bbaff7826733250212bc5301be4f50016d3b8d8120ced880da991800a314968364b43400001aa4b5f26065995ffb114a8000391358f988c9c0bed0000a47c765ae2905df35a80005a75d1080b5374210023e430bc84daea033ef01cf351d3d9e,
0x342a6ab02e87d98028e580e823435df81da1e8581820e86012f86e980e30f2880a585a1839cd4388000208d81512f6732537e714a0000439820af142ddba4c000086a0cabc12962b260f00004b60eeb0d31e4e2104243831e45498c38376821d7709ee31a,
0x4401daa03cb229d03562ba902e14011026c63a981f7a075018bf52401296f3a00daa78884b51efd80005581ed2604797cb7796f490000a35e3f3b337e750690001d3715d387497f73d428001110b6068abb56a210a2a5c3c4ae6759d847e6c233c8a22e13,
0x8b63f8087c48e1606d2e3ad85e145ec04efb75a83fe477b830d18ab822a4c53016c528f09a7f5c7800503c7cd6366bb729046434800080530fbd272f5261c5000a4b79db7a0fa21681ab00087d40631039ae2618fa3af868d6873c13c948123e5f0a6170e] Kq

theorem rt8_6_160000_115_52:JointPlan 8 6 160000000000000000 115 52:=joined_of_band rt8_6_160000_115_52p0 Kq
private theorem rt9_6_12414_260_108p0:Band 9 6 12414000000000000 260 108 1188468 2674576:=
 wordBand 12390602483 [0x70cf285064fe9778593f38e04d9ac6984224c010370695702ce5e46827fec9207cab26e0002dc971fd2e02164864c793880047221770f83c546c1c00049b76982644f24ceeea80001f147bdff6c72229c63ee86bb282ea89c6a43244199143229,
0x82d485c875bf66c868c568f85bf627904f6e48b8436a07f03874fae02ff1c2e08ffc2e60004abcac9991f0420c2cb753a00065904d45b94f996ed60003e4a5f5b194646d332a0000272d0b141e200e19ac2eec7470a2b91d4769b24a9d1185196,
0x12da29f890f828fd0f1a1a698d4231c48b749b9d09b9fec0882677c906ed04b294bed49c807ae2ceb44af965517f24a136009ebfa8bb995f8e45adf030f915915935325ff875f801e36144ade5c376a19b6630cfed9f5edb9911264a0790a09071,
0x18f3651e965b6fda13c7458b913915460eb50d768c4434b789fd08c408215b279b8de9568139950f9476a1f37718e2f330814922b1d8f660cd12c2e0907410c4948bf828d13008057b2c80e5149377c19cc62f5148545604997569cac09328cf8f] Kq

theorem rt9_6_12414_260_108:JointPlan 9 6 12414000000000000 260 108:=joined_of_band rt9_6_12414_260_108p0 Kq
private theorem rt9_6_40000_176_74p0:Band 9 6 40000000000000000 176 74 1188468 2674576:=
 wordBand 39976602483 [0x566980504c8575c842a588b038cbea202efda49025464b501d56299817e3cbb060502eb80012ab1ab4f2278501902432f80022695b54a37dfaf34a0002aba6e7653363b10c030000805004ad4c0f2619302fb45a4453b23e057e16397ad143229,
0x4458dca03caffd88350bb4b02d6eca1025dec8481e68648017f0066013f98ec04c04c7100006d5e74797255df80b3e52e8000c1047dca3865548dc000059e9060ea8563418e0000010b07254fc530e1934240044f083744e4443622b5f3985196,
0x8a0dcfd07a7fdd106afa55b85b8235304c21ece03cf0cde82ed702b82669411899a17958006b1dc243cdb5635c97bef2f000b61cf1f32d91c60d91002fcdfca4cb17585c3c650008cf4324848eab78193c437484a9e6530fc8a6de528e11c7104,
0xa6229de8935d6ec080a1f0086df5ac585b6473384908a060372e5ac02bc995b0b8ee268000ce80d30b229a1cea701bf2e80148827749f1e4d1a65d00266444fd577a51413583800701277ebbeda932194648cc949d96dbadca6fc65b9fd209073,
0xaf4be7789af38ea886a0eba872577aa05e1e3d104a059338363de8f0277d8de8c3a829f000e6b0460cc857a5debad252e8014bbee1096117a45fe10067cad64a6cc089a0479400133f116ee407c57a194e427c8c24a4e5d04b4860559c624afe3,
0xd4785d28bb409410a20c6ad888ddc4606fb912d856a8a5483dcb02f8287490f0edb277a001bcc61f9fb4bb598bebe032d8025b1628e66bde28e727006170da3a6ac34acea4d6801143e866f865013e195842c0960a83a35a4df6505b3aa28cf8f] Kq

theorem rt9_6_40000_176_74:JointPlan 9 6 40000000000000000 176 74:=joined_of_band rt9_6_40000_176_74p0 Kq
private theorem rt9_6_110000_176_72p0:Band 9 6 110000000000000000 176 72 1188468 2674576:=
 wordBand 109976602483 [0x59a56a484ed23d0043ffca50392e86d02e5f60f023b6cff81a4421c012756cc0647912780017520d76628e1ee22c16f2f8002f8511545f4f05e52b000063ef640ea12b9bf1c380001473eb7a7a8104192e339c618c947a7285fd043e233143229,
0x357a9cf82f31e57828ea9a0022a546e01c63acc81629c62810f697380d0ecfc83bc42f680002c3fe2f72c0e01984c9d2f8000552fe662af4261674000027a60239f5c9be97ff000007fc538c50d30e19321d60381da48545c37b54234c1185196,
0x5ad71ab0501e7fb84567aaa03ab409083005bc402562abf01c03cc80150c71d0659117600015e216765a96e39ea67832e0002912f2135e59c0f1b8000b18e47c813bda29816d80022e2d18c5362b7c193c2e645b9cc6c83cc5f0423907d1c7104,
0x80cf78b0718cf858624cd1705310772843dada6834b2f458269101d81c2ce5689013868000515e7f355c16abf4c53872e8008ea57067842ede2a3500231527218c26803e1a9d8006e63bb1e8e6f36a19443b9478e6386a2a08733a4a7d7209073,
0x850464c07515a1b065288b58553dd4e84557aeb0357a70b825b4754019c0077094f42dd800519f1dedb184fc76a8f2d2e0007f33db13d74945fca0002249a1d5e4d14d500fce8006c57d7699ec756a194e34406ea4362f9648d124439f9a4afe3,
0xb4b11f709ec9aa1088e34d0872feb4b05d1d3e5047422838317770101e5e7c60ca994e6000f2997fef3b390220bb1412c80159cad9dbf93181f03f0062e1a0795b59786f957c0012b98c05feca616e1958391c828455213c0c1d7a4f83328cf8f] Kq

theorem rt9_6_110000_176_72:JointPlan 9 6 110000000000000000 176 72:=joined_of_band rt9_6_110000_176_72p0 Kq
end
section
private theorem rt9_6_160000_115_52p0:Band 9 6 160000000000000000 115 52 1188468 2674576:=
 wordBand 159976602483 [0x696220e05df714c0528c6620472246383bb90fe030dbe0302666cce81cb4d2e014e5390874cd8e18002bb53eb397ab26c168a99498006271215fe5c27855d300142183b08f6ef7445c4e800f9ea1466407ab8018d8514c765477906187041a49d92943229,
0x3677041830af68e02ae86570252249201f5da59819e3316814e305d8106cf8a80d1518083c3f28d80002eedc7721fcab814d59d4a00006333037f30c76cb0d0000c9890fb219474ce56f00009ba4e8adacf64e18dc27cc3aad76c3ae038e0224055985196,
0x40cdb1f839e5900032fe22c82c1776a825325a881e6f1e181855c9c012d2e7b00e9962f047b63a780005a09566a65be4d67d4fb4a8000ba1d6bcfaa47c4ab900020205c90d3e70869dd200018982236cf6e96618e42c184351d6ec70443f282936699dd60,
0x5eeade0054c94a184aa85f204088c740366b22c82c63436023605f581b317fd814ddb630690d1df00019235a5ebba6b2e62e5fd4a800330773c52375a6789600002d048e0f493ee7d2f5000022c09da861f30218e63eb86065b99a79463aa43aadc9b692b,
0x5162800048bebd88401bb4c0377a18082eda96a0263eb8c01e7f5618179db8301259a0405a06fa20000ce255af5bc7ffa05920f4a800193a62c131ad19d722000044789d9324cebe3025000034ee0033d8ed0618ea33204fa298fe2ec550442feee1e80c2,
0x6ed7d98063061538573541e84b65dc703f98c96033cfbb30288ead001ec7f1881714f0b07aaa65580028a22d596dc46b14c6e05498004a8451c5d5072e39f7000c5770e913083d3b6c8c8009a78a613896af5818f23e0c64aaca2e760744683c152a1e783,
0xa112eeb88fb099207e4ef3806cee58d05b8f6f584a336a4838ddba20293667881c3b8538b275def8009cd49d4881050351a9adf49800fd2d7dbf874a8cc66e00426045e96d85e196cfca00356b7f57a6fcd58018fa4b087f6c3936850aaedc4b876254e45,
0x141fdac591efc52a0fbfb9d68d8fc3330b5fe8c2893046318701100b84e5978f031bca4d964ffaf700902027331d9cb268b952f74780e4b79ea588f54ed9c030076ee9a60cba370be77828059d67b110935cf1019027d7ce9ecdbe9ef1581be8ac2aa8cf8f] Kq

theorem rt9_6_160000_115_52:JointPlan 9 6 160000000000000000 115 52:=joined_of_band rt9_6_160000_115_52p0 Kq
private theorem rt10_6_12414_260_108p0:Band 10 6 12414000000000000 260 108 1320520 2852881:=
 wordBand 12386913249 [0x72017d206633a5e85a78ca284edbe9e043723ba03868aeb02e2e76402869bcb07ddc1038002f574c87ec8c5b3f42a053400046927367b5410f1dd2000d704e293968feea50ac8000584ea3f9ec8d6229d03ca06afce2b28a46a60a4339b1646d5,
0x9e625e708e6b95a07e9400a86eed4bd05f98d8a050dc7bb0435d30f038c89930ae6e360800a3b75000c834bbb6c0abb36000d7c19fef908954e82c003b78d6201103348edcc000024bda16806cf36219b236a88b9392c8fa490802591f49a87f2,
0xb69597a8a4816ef89295ad0880e898986fa490285f201058502265c84496bfb0c8c505280103e29d06162e44277d1573580139497e5ceb04857496005f84c83a17426eb6d1380003a0af0e7a61b76619bc3910951d6335d00a43325d74fa30a2d,
0x10c3e79f0f0f82e20d5e28218bb18bfc8a0cf427887746328701163b85d77939927a57fb003c0f11261289258dd88da32f0036f0aac735f4888865400a64e9d71e591257e0be5000643db05b8e6db3419d03cacab8ee351a4cf660c6a349ab8810] Kq

theorem rt10_6_12414_260_108:JointPlan 10 6 12414000000000000 260 108:=joined_of_band rt10_6_12414_260_108p0 Kq
private theorem rt10_6_40000_176_74p0:Band 10 6 40000000000000000 176 74 1320520 2852881:=
 wordBand 39972913249 [0x60259d6855504cf04a80e9d03fbb0e883505ed902a7219c0217596c81bc722b86afedc18001c2b80b460dc85a33eb132f800311f0c7c0ffbcf04af000a21f6234f3be32d53720001de94d19f4e436419343360622ee437de0606a63e2271646d5,
0x43dbb5003c35dd60349468b02cf9b070256b29e01e1e80c818c8bbb81502d5404b845ee80006cccc83d0b149f5e1cbf300000bfea14dcf4a60bbc30002563cbd2730341f6d1600005352b338defa6e21482ab0447ff38a7884411c2a0ce1a87f2,
0x64d62030597b03504e263b6842dba36837a2cfa82c8dbfb823d295681e06745070359000001e8f76c59747cbd89fabb2f0003312f847e3a7c036e70004352de0399739b8f1ad800095795d57a8532c215439985fa4b4ee4046514639f839ec910,
0x8bd036d87bf8ab286c292b385c664c904cb9e0383d3a73183129fe4828eb58589bad017800668b6cac6f8472b3037c92e800a3d951c750ff0f7c08001ed41b4cf4ce399c442b00035e41cbc753e76a297850a07adda6be5488ce9e48500a30a2f,
0xa0022fa08d7a81887af83f90687f0e1056157cc043cbb82031d07f98255f9788b28daba0009645a04e5dfef43853b712d000c98a5c113d33d23caf000ad3c8cff5403475c482000188eb16b4187f18217041347701c487990a474446372a96bde,
0xe76e3530cbe325f8b05b8d2094d98a10796187185dfd652842cc03e82c2f89e102fb8f900275765ff76092050cc57172b80411b317ebdcb7bcd26000467d5d1880d896ef0bf20006e6b5578d4fb92821824cdc9f20b392460f3f505ef40ab8810] Kq

theorem rt10_6_40000_176_74:JointPlan 10 6 40000000000000000 176 74:=joined_of_band rt10_6_40000_176_74p0 Kq
private theorem rt10_6_110000_176_72p0:Band 10 6 110000000000000000 176 72 1320520 2852881:=
 wordBand 109972913249 [0x5c31b06051189e4046006df83ae98bd82fd558a024d114701b33743013503088674b77d0001a2374708545a385100cf3000032f14c09d84f895acd000a309b7ca21ab47933c180020f121c693ebf60193233ac6281b46ea94623ee3e5d19646d5,
0x5b8ad83850cbb1e0460ed1a03b559f4830a3145025fdad981ce7b64016314760664b7f200017c68cd16a3e4291a2c052f0002bc877b023aabc6ed2000a62e4a7ee298e9c4b520002125d6a2fe10170193630b85e3366e9e845f46e3ae3d9a87f2,
0x9efef9d08c4b9ce8799bf23066f24160545328c041c9948831140b7024fed940b1b4c82000cbc5c2e22e2f11a22af3d2e00168c7a4d8793f64c4fe00437ab21092b1568174c2800d2a82940c4b555419404e009bd73af7af4a5c54606799ec910,
0xc88694b0b0caec3899130698816134f069ba28b85228fe183b859aa82b2db790e044da6001d68c861ff82ee7f879d9f2d802ffc81f3885fc6fe9eb000b07a95d1a6477314f56800223e4fe3400c106194a5758b48dfb6ac90d249a6e9d0a30a2f,
0xe3b57858c8af4728adace0b892b0980077bf1f385ce38c48423f71602c992ac0febe4d08027f285331fdbd745366d9b2d0034c177ba9a4023208f900e0c0052ad82295164546002ca00d149d22796219544e2ca9bffa508f4ef66c65f392b8810] Kq

theorem rt10_6_110000_176_72:JointPlan 10 6 110000000000000000 176 72:=joined_of_band rt10_6_110000_176_72p0 Kq
private theorem rt10_6_160000_115_52p0:Band 10 6 160000000000000000 115 52 1320520 2852881:=
 wordBand 159972913249 [0x5746bea84dd3c188446116303aeec718317d649828719bd81fcaa87017c5b42011508fb060ba14c80014b8c4302373faa762f674a0002d4624d5f6a59d2b990004d43303117f9a2ca6238003b03b4c38388c4218dc419c60d575b54205ce6e3bf979646d5,
0x348b15b02efe4cb8297232e023e723781e5dc5e0190892f014459c70100bd5200ce82cf03a1857e800028b2e41371d8c920495f4a000052b15bc412053c2dc0000f4582104b2659a76ea8000ba06e6e135e97018e0252837b2d64b16c36a0e21ee81a87f2,
0x307aa2902b55de5026317f68210e0c901bebe4d816cbed0812485d380e3931880b231da8359fe4100001bb3e8e5be39163d0f894a800035f752b888e2bdf6e0000b5eceea90ba16e5c5e00008ab4c111c63b7a18e81f9830b7e4fe728329e01d7c99cdef6,
0x39ad7268338ac5782d68a61027473d38212752981b09d90015705440107c81780ca8c2883fd0a1e80003525826834b8d424524d4a000064e5b3981455ffb1d0000c4216a6c3c2c808e87800094fe55d8551f4418ee233c37e84557dfc3c5e221a239f35fb,
0x43196fd83becc08034c091d82d9526a0266af9381f4303c0187c92c81282a7000dc6c5204a4678500005bf72c89426a9c3b36f14a8000a7637821f1cd0f47600026ffc3c3062344fd38c0001dfdaa3fa25ab7e18f2267c3dd865448904692224ea6218d01,
0x56a9e3c84d6c7508442fa0383af4068031ba16a8288377901f533f58176df6c0112d6d885fe7f468000dfe055e1ff2624af8cb54980016668c668f887acf0300023e69cc64d47e0d74148001c4dcdd7a31a03218fa2a4446f1c66eecc5ae6a29d36263b0e,
0x8385e3787549d5c0670e3c3858d352c84a99a7183c61d6a82e2e16b020953600155c001891c241f0004245085f5dde5bea0272d4780062a64a3d83e6f824df001100f1dc681360c0209c800d13b56550acc252190433fc5f902547db48bf2038041ab8810] Kq

theorem rt10_6_160000_115_52:JointPlan 10 6 160000000000000000 115 52:=joined_of_band rt10_6_160000_115_52p0 Kq
private theorem rt11_6_12414_260_108p0:Band 11 6 12414000000000000 260 108 1452572 3031186:=
 wordBand 12383224015 [0x884fb3a87aeb5cb86da6bf686093827853d2852047a6ed103ca8a9103444a45095c98ae80059291adaf4d2de86e36c1370006d4d434ded438cae94001932aa9937eb4946c23f8000f92e10cba4e25219b22e1875c5d25c7c479d7c4b8f8985b81,
0x707b75e8651574b859c53ff84e96f00043a224703917bba82f6ca2a027d327387bf01248002a45b7269589b44c4546b34000389edfa6f6faedd201000d6c68e1a7c12bb0eb740000689643aa942c6621cc2f28635bd224f54671923e2839cbe4e,
0x62c1991058a2ffc04e95ca7844a3f0a83ae06fe83173978028bf2d8821ceef186cec06580017b0105a27ea6a97f14b3358001dfa7055bdf1c48e06000282bc17f8ddaf1db8b70000138b1153db3a2221d6260c522cd1afa285b55032dd6a1211c,
0x69662d085ea9575053ffb008497425e83f1b9a703521aa682befffe824a3d2a0742ff000001a3cfbea6088300867df9350001c3711d6075ebf82430000276d30c920cd6c0f7400000134a4fee5c70221e422204c3c719f1d060fec2e2c7a9e6b9,
0x791627f86c6a9c885fd064e05351d7d8470220c83b0b7b502fd7985026a3465085cd8ce0002777ca0928a15a49c6d6f3600028cdeb7f1b192e16bd0009c0c9f8fdb2f8c993ae8000430a6c4ce33b5e21fc1f884999d16237071e522c46e2e4091] Kq

theorem rt11_6_12414_260_108:JointPlan 11 6 12414000000000000 260 108:=joined_of_band rt11_6_12414_260_108p0 Kq
private theorem rt11_6_40000_176_74p0:Band 11 6 40000000000000000 176 74 1452572 3031186:=
 wordBand 39969224015 [0x666678105b089e984fb2d7f84469ae603936c3802e2fd6b02427a9d01e64412071c999b8002347e1c91419ae513b4ef2f000397a9278dbdac3e3dc000ae49e1b65dba317456f0001fe6495e9aa825a19383430652ea4773e0655743fa0b185b81,
0x907930d88077c1387081cde8609e208050daab50415668c832a5d9802a797fd0a08263c80086a74097660d0d7abc75f2f000d80dc3a989a7a9cebc001f91bb3d10e33c440a360005bbbd4f2c9ed544193c47188b74663d7fc8ebc656ad11cbe4e,
0xb53b3b90a102eec08cd79ff878c0cfa064ce22d8512278383e204b48321ba070c97c160801376fcd86190778f7f98372e801d7c4365623c3a9dcb20022821384e55c28f3a7bb000631c0d6c8cb4120194650fca42426e2658b425c64f1221211c,
0xdd046ec0c3e0f2a8aac8c76891c274a078dba7f86033cd104824b4c836aa8f78f62f58d00279e12463c43bc097feb5b2f0036ed95778415ebd18cb00a967a0a9d38a0cc415a3001eb4903bc2ccde4e194e5778b673b673b10df7a66f0a72583eb,
0xee6c31a0d2f3a028b78427d89c234d8080dc3e6065c864884b32ddd033efb33109eacdc802dc50dd7b848e8d8943a892e0036687d1f826492eef440129b63fae44857c3c442100357b1d07ac29f07e195a4c3ca79fb5201e0f3e546407aae4091] Kq

theorem rt11_6_40000_176_74:JointPlan 11 6 40000000000000000 176 74:=joined_of_band rt11_6_40000_176_74p0 Kq
end
section
private theorem rt11_6_110000_176_72p0:Band 11 6 110000000000000000 176 72 1452572 3031186:=
 wordBand 109969224015 [0x5d52ee10520638c846ba2eb03b6f3b8030263c68258d5df81bcacdb813cebc7868a013e8001c2f8bb5371b17097ccef3180037e33814e51113d72a000a04238cc856bd2811ad000180590a75c1796621463f64648da439adc6401a3e303185b81,
0x5bb5973051010468464f3d683ba1a68030fbb3e826655db81d3dd1b816b04fc8666beda800180bffa3e28de17e6e6932f0002aa0c76a7c559da79b0003758ab818f42cd6619f8000ad742e4f10a226193a2fb05d1606b87645ef3839d451cbe4e,
0x943d7dd082eaa1a0719be8486053dcb84f17c2583df370b02e0fa650230f15c8a59316700097e6b7e9f1b56cd775f332e800fbfdc88c69377cd4be0015c2eebaa5dca77a2226000436ec66312c7f26194445908c9d09e108499a2e5672c21211c,
0xf184b678d4eaacb0b8552e089bc6b1187f44d62062dcbf3846d1571032c088d10e21ac4803cd7a63fb31cefe15ff9932e805bc6f2cf6b52337a40500eed87a37b15c63b01a4b802e438741681bca42194e62fccf8cebc2c88fd69e7e649a583eb,
0x106f26e30e7931858c8375210a8e14a5889956b386a5e24a04b5b34c0315a5f8926541fd004862717d82425717a614dd2d005c71ba94561d17ee49d0198d30b10f13a6173adbb804e87541c8fc02066195a5668bf6bb95164915d5e7259b2e4091] Kq

theorem rt11_6_110000_176_72:JointPlan 11 6 110000000000000000 176 72:=joined_of_band rt11_6_110000_176_72p0 Kq
private theorem rt11_6_160000_115_52p0:Band 11 6 160000000000000000 115 52 1452572 3031186:=
 wordBand 159969224015 [0x1940ef88168fad0813dea728112dfdf00ea831580c3a71e009f0f10807ec3120066fb9d81bf25bd000002540738ce80a723f0ad4a000004e9b6337922c65490000046179b90dd72ef970800001b0b562ef7d2a290217841bbae2f6e9c1a7d2108f2185b81,
0x15a0fe581353c8601106cab00eba43600c8a83980a7789800883e2f006cb374805873e7017ee5b20000013895c871803f401d554a00000292e4f639f49be2e0000045026fe2c17778816800001a2a0bafae94e290a13701768429464816a520dd9f9a8ce8,
0xd2e8f400bc6bca00a5ee84008f76358079b5348065455e8051f2750040c98e803403c700e9697a800000299951562db5925a8d4a800000564f24ec43369e8000000de8026c94ae10e6d800000551c97ff4b7629100b680de1f1742400dd4a082791c31f6,
0xe46e3880cc08ab80b3a50e009b4464808345cf006cf4128057c8c50044dd0f8036a3d680fcd51b80000037354391df1286e60f4a80000070627a425b1820e000001277e0ee956da89a4000000728b6a7cab7629160bd40e9ea1792540effc088841dd705,
0xe21e5e80c9f57f00b1cc668099a8190081884b806a4f288054f0ba80419a0d8032c15b00fa4a8780000032fc6f85883514ded34a00000062f9257705122e900000121b93e49caf15bb580000098ccac51897621060a1c0dec5140ad40edb00832d1f7c15,
0x9cd6b4808c25e8807b78a9006acbaf805a247f8049aa25803af55c802db1e100238d5200ad888d8000000b0cb5d8f6643dff6149800000146bfa28b61acc1000000397abb5f5a9da7c30000001eb31904456e210c0688092cf0e94400a4300555ca2c636,
0x105e7b100ea023300ce211c80b24197009669f2007a9ab58060356180494da400375cf38121ced38000004a42824a5587fe82e74980000078706bf72e074780000016b51cc190b58f198000000ca42f9a81f6e211609480d7011510dc1126c07ac827b569,
0x22a7db801eea2bd01b2ca100176f4e0013b255680ff5fdb80c3aef8008ab156805c65c382665a4d00000541baf948455086f0894800000799681dc1c665e3f000018659f3e05a06afab7000012388b9e2dbf6019080dbc1912d1617e024c820e88aae4091] Kq

theorem rt11_6_160000_115_52:JointPlan 11 6 160000000000000000 115 52:=joined_of_band rt11_6_160000_115_52p0 Kq
private theorem rt12_6_12414_260_108p0:Band 12 6 12414000000000000 260 108 1584624 3209491:=
 wordBand 12379534780 [0x7b2b35286edde98062aae05856a0c8a04adbb2683f95211035528c382d628e10878a5d90003d7c46db0fdde8341bb79370004dd8807765c0f56fd700061b80f04041d819dc9f800030441f34d9532221c833ac6bb8d24834c6f97843cab1a702d,
0x8cad2c987f2c4f6071d08df864ae827857eb5b284bd221804105a17838f48b889a477fd8005fcf079fe03bdda2d7565350006bbf9228ced61a67200026448e19d98bf4aa821880016f1de77d4ae17a19bc2c24737522489507b7644912a1ef4aa,
0x145c6c3e92653dba907341288e8950680cacad890ae7ebab895257a60821646b16572330809ca2e4d8d208b060cd495f3580a07b4ffa67c9d96a28803591beeab3754ef91b50e801fe30cfc800d696a19c65b50f4f244c5d791f2249817727fda5,
0x291b40a1a51d3134a12920361d448e019979a7e795dd129c129ce3ef1025b6292d201d1607fde9030a5d08385efa47a7350645bb889034bc86deca125e28cabf37e8de1d3d47b015cbe55d6a18a6c6a19da86a97fc7375742246436eae8430f912] Kq

theorem rt12_6_12414_260_108:JointPlan 12 6 12414000000000000 260 108:=joined_of_band rt12_6_12414_260_108p0 Kq
private theorem rt12_6_40000_176_74p0:Band 12 6 40000000000000000 176 74 1584624 3209491:=
 wordBand 39965534780 [0x516663d8486dd8203f7c43403695d3382dc2cb182515d9d81cc23d28183e4fd05a6391c0000ddf0faf66c9a312e82e12f80015734ed75d158a7448000149cebcb5ad9e081ca000003bd9191840b91c193c27e44e48b355f24500e230d399a702d,
0x5af81d18512b627047689d783db5acf8341de7c82abaf41821cfd6481a3a9e2864cba08800143f2093b462555e296bd2f0001c1d8bcc35825dff04000515e85f830ed703df8e00013fda9b31f7d03e112c1f4052bc431415057b503468f1ef4aa,
0x4e88bd1045f5c1483d6a0ef034e9f7802c7df4b8243900501c4e5ca81571331057209678000a96590c0316edb1677b12e0000dae93868b87e92e970002aaee9d2e4da16d2f940000a4b4920201953e11341844429b423e3f04c96629dfe237928,
0x542115584acc8a30417e1d383839c6b82f069cb025f577f01d340608156de5e85d79eb38000c1d4daab5d0b5b9f05832e8000d13654ce456be578e00014c89adfbb170e3be1a0000512f4f7f50ed1c113a15883d3561daa6c532b225d43ac8225,
0x50f2ab00476355903dd5b430344a7c182ac3de00214625f017df3d480f6045105a830c28000a062da38c759780078a32d8000d38f6dbc2de0d6d7000027761b881430ba3473680005efbfe5b525950196a175036a631052b054b6220a5630f912] Kq

theorem rt12_6_40000_176_74:JointPlan 12 6 40000000000000000 176 74:=joined_of_band rt12_6_40000_176_74p0 Kq
private theorem rt12_6_110000_176_72p0:Band 12 6 110000000000000000 176 72 1584624 3209491:=
 wordBand 109965534780 [0x4bab95f842a8f12839a776f830a7e0c827aba7b01eb64ed816e80d0810d3d46854af2058000bfb1f623e74e4b8011d32e00015c03f8be1aae718c00003ccd6b2ac082722cf1f8000bba349f59f8b52193c280c4ee183b45484fcf4313789a702d,
0x61013c6855b29c084a6707a03f200a4033e1857028b3c2501eaf11d817b2ff906c51cb40001e16ad0ecec0ba6a66c992d80033159068bf0efc5b12000c4fa7e92f56f4646fbb000257980d77c8416e19422ff46046065e248644c83b8d71ef4aa,
0x4d8dbb184478cb003b66046032566680294c9898204eadd817bc8c8011d4d07856a40400000b5ee6d12c580d3f4839d2e00011eddde4638c699afa000558580c0e8ae19157ca0001048a38e5818180194a22ac477e646a500508742bba6a37928,
0x9526652083b42bc87246078860de22504f819b103e3b9c182d2e73001fe15370a69b3db00081c68f854aa0eb0272c452b000a7dcab45bad3106119002bea6a654ac2471e307f80086d5219fddd9564195635b873ad07490749ab40453122c8225,
0xcdf887a8b5175f389c37b7d0835a7c706a81669851b116b038f6be7820a29488e6dad01801b70cd2376de90c1487d6f2d0023132117b09eae5e5a1008bca117b9f5d0f9453e8801f6bb8d889361d5211482d8c8a71e3596d0dc33c5553eb0f912] Kq

theorem rt12_6_110000_176_72:JointPlan 12 6 110000000000000000 176 72:=joined_of_band rt12_6_110000_176_72p0 Kq
private theorem rt12_6_160000_115_52p0:Band 12 6 160000000000000000 115 52 1584624 3209491:=
 wordBand 159965534780 [0x5289772049bab4e040ec85f8381f89682f542ad826cfef581f09187018023e60129fa8485b58d650001078627eca77a6b9466db4b0001ffb3703876972c179000642b71ce44f038153cf8004be186f57bb2a7618e23a04574ad698f2456a5e3572a99507c,
0x54c69c504bdc755042f398e03a0cd33031291dc828727cf820da1a281a23b898152fe8185db1a8380011b26e0edf50c7a0c43394b000213dda3867f351be510005ff1a79d734c1ca1f410004839d98a2135b6c18e439e857cd18f051057c5a355251b9597,
0x5add763851498af847b6e3683e26279834988b202b10616022c837c01b6e82b815f1ecd8647262380016c7bc88a22e053f3a0074b0002aaf0b4a60fab0aa580004a7d558b8d20f412554000370a6593de99b4018ea3b705c6298daec05e49c37be39ddab3,
0x63346ba058b667784e3998c043be7f90394682982ed3d8e025619c481d20092016dc4d686db366c0001ece2b2f6c2d4948b2d994a800374a57c04b509affb0000031ea7405f6a2c7aec18000255c20d940880218ee3d4c607438b1af06744a39beb201fd0,
0x5bf64d905246c318489862783eec17403542f8902b9f601822837bd01ae39e70151a9a1065a6dd980015064516d95b7db69bb094a8002387055c6bef8c312c0002fee1daf0cfb323165b00023fc7fae5b5db2e18f4344453f2582c9785f5a83178024aa0b,
0x74b0e5906821e5605b93a2c84f062e60427a5eb035f1250029ea40301f222fc8165cdb08814052a00030d33d92e12f5c45b3dbf4a0004e5e3f93142662b2a400004474382701f8a7983d8000251486e33c3202211a41645f95f66ba147b7e8369982811b8,
0x53de08f04ad9d11041d5ee2038d2dde02fd0ce4826d0e2e01dd4fa0015e540900f66d1c05ce2b2e0000bcb1cddf67cbbfc78ecf4780011c73387aff168bcf000033a9117cda0b90ab2fe0001b49bcb49428966212828403ecfc42afe858ab6233d8aee113,
0xc9ed5d98b3eb2af89de957f087e8158871e7bd205be9049845ed9eb02ffaf1301d2f9130dfeff3400183117f9a6f018ec5ca9ed48003aafdfa9dd97086acf10001d57efd4eecb8435678800000000000000002213a42948bbd841b144d85565220ab0f912] Kq

theorem rt12_6_160000_115_52:JointPlan 12 6 160000000000000000 115 52:=joined_of_band rt12_6_160000_115_52p0 Kq
end
section
private theorem rt12_6_200000_105_40p0:Band 12 6 200000000000000000 105 40 1584624 3173277:=
 wordBand 199965534780 [0x2fc3c1902a0c49e0245557801e9f9480194c66181446cb400fc0f7100c4f38d8357bc6880001fe2ca6eb87739693ba52900003fbd79c8809de74140000088ffc7e70ccb699280000098e2d29fbd80620e2295c34448635e0c32a081f69b18c0a4,
0x362084c82fa60b50292c4d3822b3c0f81c9f523816eb688011c6fa680dda05103c9b7920000343a1a5851f07c140ea928000068b0984a1d24e179800010d3829bd421cff8b9b000127e82ea607757220e62e083aff46ecdc4395ea23658199cb5,
0x2fc9fb882a10ef98245864101ea0ffb8193a2830142cca500f9c3ee00c1d3f80358391880001f51aebbbebb6f5c9bcb2780003ebb811112879826f00000b629780c39337d85f80000c7a47306bb10820e8282833b265fca3832ae01ed529ae6d0,
0x326367902c5a6d582651fa28204ab8d81a85d868152c9ab810545f480c9a1500386cf04000025844265b8f9615048c126800049f44b944c9dfcc7d0000d3160d93c50a2cb2418000e7b3fa6acee17c20ec2908354676263883571a1f8071cd5f9,
0x321b84d02c16e1482612cf88200f8b281a395a8814d550300fea3f600c1454e83820a8a000023b9f6010ac3944ed98928000045980414e5cdb3e960000cd10e1bd5463fb1d420000e31b7e0ac8a77e20f0276833d69594370354901e7d09e4959,
0x265575b821c3a8c81d32719018a22da01413bc900fc906900c098f48091b52502ae7a5400000b9842247315602cc71728000014f8022d2b40c685d00001599424f81f8e69e47800022b462865b092618de18c425bf7430e5c287901665621301a,
0x23c0b3081f74c4b01b2936c816de45a012946c380e623eb00ab522d807ba3e40280ce0e8000084a54e387257bd572152700000e5188247a8f33c6e00000e9d6c0bf03273f044000017680f151b2b2418e61518213513071e0260a0139d4235d2c,
0x2a9afa90257c9e58205eb4b81b41646816257fb0110c41c00c81c60008da20002fb9c2e00000f0d5a2cf9c7f1e5fc43268000177822f4ece338a03000052e841372c31902b1980008771cd65236b7618ec164023e1a34d4b02d51614e44a7b751,
0x3c45bd78350532282dc53a80268631f01f48d260180ed760112b12880bbce3784386aa580003497033cb937ac0c24a12600004a1c0b75893a6320100004f404166b0c7c9cc1880007f671284920d2218f61aac2cd7e3f0bd4403301961c306b9c] Kq

private theorem rt12_6_200000_105_40p1:Band 12 6 200000000000000000 105 40 3173277 3209491:=
 wordBand 199965534780 [0x3e1278f8367490782ed6cb6827393f701f9c391017ffdf8810659530091c11c845b078f00003ab6905960917c5bb26f2400008d1757f0486bc07f700000468babf82435e03fb800000000000000002bbd60f5c29f7f1201f84361619906b0f912] Kq

theorem rt12_6_200000_105_40:JointPlan 12 6 200000000000000000 105 40:=joined_of_band (rt12_6_200000_105_40p0.append rt12_6_200000_105_40p1) Kq
private theorem rt13_6_12414_260_108p0:Band 13 6 12414000000000000 260 108 1716676 3387796:=
 wordBand 12375845546 [0x6f8b4278650b52605aac78b850808c6046a7d4f03d61fb1835341bd82f3744307a21e8b0002630761ee4372a8d5a22d350002b3e42aff514cb20da00084522607a22a13cd79500003f8beab6399c5221d02b8c5c8d72338186078439ca29c84d9,
0xac723f289c4a77108c5642907cb101e06d8ce1b85f4bca8852ba85e04988f578bcbd33d000d0aa70494c6d85d9e023f35800d79b39a0e43ecf197500465fdee7f9247471f48100029d784f6a09f36e19c0337487e6a2ad0809484255a10212b06,
0xc9b7e028b6b85cc0a3f326a89187a6007faedb586ed947705ff4a7c054ff4700dcdf563001602c5449e2de8bae6a3d5348014622b969cae87ec23b000652de500cf330b2afc580003b4f9dce623e0619cc34b48fc162c7214ae67058e42aa7761,
0x15aa46c0939d36d4919631280f98745d0da9f7340bd67b168a3740ba09039c5317bb74fb809a64a1095bcbec54c38e193500725ae65a15837b397fd007307610babac92db5c998004021cae039a561219e043f4c34db3b77452cca676ee8b3b193] Kq

theorem rt13_6_12414_260_108:JointPlan 13 6 12414000000000000 260 108:=joined_of_band rt13_6_12414_260_108p0 Kq
private theorem rt13_6_40000_176_74p0:Band 13 6 40000000000000000 176 74 1716676 3387796:=
 wordBand 39961845546 [0x55f483f04c88bdb84324dd6039cd7c78308c2b902775c2181ec31bd819c55e585f65acc80011643f3ca13dc17a1b3792f00019f92807e3ab5989ab000544c0d2a5b6faf366360000efe8e2f063bb5e1940295851c523543d85422832d8d1c84d9,
0x6bbb0c00603907c054c3e7d049633b903e25b628332bb18028c98290200d72d07745b170002784fbe0e38c680ad6ae72f00033c0efa889e723ea0b000fb0bd56428a7eaa6fee8003c98199e5af90661130237c5f61136a880671f23c2dfa12b06,
0x59e35438500f69e84643abd03c84f1f832dcbf18296062c820498f081863386863bcb39800121e1e1bf2d2414b841492e80015e806e6056ce43ee400089c60ace64ca74cb201800212bf87bf34417a11361aa849bbd244ac457c482e23fa5d134,
0x8f17ac387f15a3286f1ce4485f32fc004f62e5083fc599e830a111d02303a9109f1fe6c800661fccf764ca3adf2fa052e80067fee332a82618d7130012bd232a380d2439eebf80047d5c7ee3fa6e32113e22a864441293f488e8a83db962f1d91,
0xa1f54b988ef0bcd07befd13868f514485604e0d0432a425830852a101f5214d0b4fc7a4800a3ddbacbbeb64641b237f2d800d746c1698399f4db3c0019f6f70f7af2825e6d508003ad2f66291f823619702d8c6c0d52015e0a896e402bc33b193] Kq

theorem rt13_6_40000_176_74:JointPlan 13 6 40000000000000000 176 74:=joined_of_band rt13_6_40000_176_74p0 Kq
private theorem rt13_6_110000_176_72p0:Band 13 6 110000000000000000 176 72 1716676 3387796:=
 wordBand 109961845546 [0x4e8c83984538fc283be6ac503296aa38294a66282006276817d5a17811965ca057e10eb8000de66a997d2239121fa572e000181f86dba4000f24ee0006aeb2677d7f4668e2cf00014643f657617f8019402844503873a8870529fa31b491c84d9,
0x623ef7d056d9cee84b77fdf0401b921034c8ade8298903c81f3d2db0184a7c806da677b0001f7b99d17e25f76f9f0e32e000329a5bfba603ad2cc0000d4173ccebeb9759a5fa8002851a8cce971f7619442f385f259637ac4651f83a780a12b06,
0x825fb2d0734e4b406441a5d8553caa78464530603768da7828cfd1701f0a3278917462300055b457539fe456791e4d52e0007a6f177762dcff9e5800165485c1c9508d85601700043f08795d59fd4c194e36a470eaf7c3bf485c0a4396d2a7761,
0xb3d752389e8e2810894843d87407a5b85ed0770049abf65834b6e390229e2628c922a7c80104beaa4aba6710b83541b2d801394f66c52537469653001f2897f8b62e07f5529c0005945333db446126196437ec7e2855e7d58bc9844a5cc33b193] Kq

theorem rt13_6_110000_176_72:JointPlan 13 6 110000000000000000 176 72:=joined_of_band rt13_6_110000_176_72p0 Kq
private theorem rt13_6_160000_115_52p0:Band 13 6 160000000000000000 115 52 1716676 3387796:=
 wordBand 159961845546 [0x4d6ff308451b0a303cc691783472a3602c263ef0246301181cf36988162ecb9010ed108055c549d8000d07cebc4ba00827698fb4a8001a3385023cac9d954b0004b432fbbd5461999dbf000268593a0419a27a20fc3ddc52b3553ca1c51ef6313081c84d9,
0x5661d4004d4ce3f8443923603b27815832191be029105b9021264e501a39598015136be85f77cd500012d01c34e848ed07ee35d4b00021e614ee7699a613bc00039a7ac1e4dcea95123a8002a4e852a1aed53e18ec378056bb9803f0c596bc342771ed7f0,
0x59e3d2505078d3f0470f38683da808d0344471902ae799b022535d801b205a7815c454f0634ffdd80014a4229eefd541a44881f4a800238a4137b3362c812d00044a0fd1d95b7862ebef800324ee56b93ced4418f235b455c1985a7d85cc0632bc5237e1f,
0x86ab2c20786bf1486a2e2aa05bf2e9b04dbb6a203f8af280316872a825ae7f901c97c3b094eba058005c5c53cab607a81935d894a0008dfb75587e7572d996001b5ca8e90b7e5787971b00143d3c0c755a9f6418fe43b471c8f92418c8c37a4277d289b54,
0x99ab7920895f43887914c7f068cc977058887188484b1d18381beb0828fc82501dd27fc0a9f8cb60008627164462600d27a9d6f48800b53e2d0dc0407fa0b2000fa318279475e86e5bd6800b5e3a72526aaa2a190a3f487005a86cfb4a05e83f741b2d5bf,
0xcdd0eb50b791cb90a15348a08b1603d074da6aa05ea21ec8487021b0324eac281d09a258e410af9001a913e3014805409909ad542803ed627a072df5264d410001f6b13d0396fa9326a0800000000000000002a3a42bcc864f5387208dab925263ab3b193] Kq

theorem rt13_6_160000_115_52:JointPlan 13 6 160000000000000000 115 52:=joined_of_band rt13_6_160000_115_52p0 Kq
private theorem rt13_6_200000_105_40p0:Band 13 6 200000000000000000 105 40 1716676 3387796:=
 wordBand 199961845546 [0xb4a32c609ead88a088b8f628730c54785e4e30e84a48a5c837c8d07028fcbc30ca99a38801a0615049d2c2af376a42b2700362ebee103438f0939c005fa92a95f38753368195804ab6f67a41f5975428fea854c75daf3f85cc253a751fe9b5cdb,
0x7095a9a063193080559e35404841b0483bd8fcf0300b59e02570a3601d659ef87e131d18003d735a37fecabc0d11c2d280007b77b0e35f6142e75e0007270353a010e9e71b92800591af2e8371952c2900668c7a414e15b28776ce4765b9ca5dd,
0x622b1d105665e5c04aa1eb283edff60833f0dfa82990de982033bdd0190ad8486df144a00022540eef75ddf7788ee8f2800043de486a9a27fdbb4c0002e7447e7c0b59a7896c800246d6505d8fe3202906560867d96baab5c6839e3c1fb1e9361,
0x7ecc41606fa45e48607e42b0515b0d404274da4834fb943828c165901f4ffed08df57060005a9aad55d0a6d3084891928000a91ad11b8622a924cb0016807ffffcf4c84c8810801882cddfa0cec75a20f65fb07fe6ce12d4c863904a390a177a8,
0x8229f6d0727eda0062d52b70532d7be04389bad835294e2028014da01d83b74891d5ef08005fdac3304ce9ab3d31ee728000ad3664888868ffa5a0001f31e2ad66bab0b80eb2002248d8b4894eb27620fe5b607d363b8b5d88ab504831da3a2de,
0x6b1e77905e3c4650515b3378447bf2f8379ff6002bca7db820ff9c3818692e00780165200027d52e56ec6ccb949690f278004481e95c7beaa6abcf000a8c537c7e8bf70d01678008b8388abda6ef6a29204abc5f6af9e1644720f435066a7f94b,
0x879961f87724181066afa4d8563c8f6845cbece83633a6f027ceee781be3ce10980f3918005d14440bf97e7c748c245280009d6fd2dd91394cb28a001427bf239fc9838a44c9800c5189366bf76f5c314e5a286f79796336491a5e3bd0bacbec4,
0xc5c9c5c0ada640b89583a4507d622be8654317004d2888083676ce9822fd9100ddedceb8018a8b684fb7ebe19b5757b260026757f21acffb2c562f0040b8d9d3238fe146ef6f00415e8609431f394021225fd0942848451c8d59285129433b193] Kq

theorem rt13_6_200000_105_40:JointPlan 13 6 200000000000000000 105 40:=joined_of_band rt13_6_200000_105_40p0 Kq
private theorem rt14_6_12414_260_108p0:Band 14 6 12414000000000000 260 108 1848728 3566101:=
 wordBand 12372156312 [0x754210f06a8377c85fec09c8559070f84b9599704241fb383a237c283451e510801baa00002cffe7b9427c713db4959358002f05386c1a307e725500011c6180cf1cc4c77772800008799081d79a0a21d42bd05db8723d8d8635a23a4e61e9986,
0xe091e460cc023578b7bc9d60a3e80b2090ca8e187ee990686f531608642071a8f5548f78024413d9432f85a579fa32335802296293c7328078054800d58386bfe4b68e6622190007da5c6f0c30f38019c44028aa30e355bc8be0d46ab79236165,
0x191c5db916cd8d099486d495124c7b9d90262c2b0e22a7a50c5ffe3c8b1ad69f1b70be36814af68914504988050b6b6d350114f21093a1b7d89bb66060e03ae6dffb239ac3bca803859ae3a47bb586a19d062650f26a53719554e94a6e32acf124,
0x31cfc5c72d3422a6a8a7f40b24336f0c9fe55a091bda58c6984d9aac95b946f9b676030a10968c31aa86ef6a1df0c12f358bb4408c13d0d002fbe0003d492a7905d0614c243250021549ac6bb20a50619e497e9b4712841372a761f0826e366a14] Kq

theorem rt14_6_12414_260_108:JointPlan 14 6 12414000000000000 260 108:=joined_of_band rt14_6_12414_260_108p0 Kq
end
section
private theorem rt18_6_160000_145_63p0:Band 18 6 160000000000000000 145 63 2376936 4279321:=
 wordBand 159943399375 [0x19323c8816dd7680148942181235df980fe3bb400d9399b80b7a5c2009ade1d0082aede8072166301b876b98000022369862c49ef5ac8ef6c8000036cf83faf87f6110000008fd0e40484097628f8000013415df132d72317a117417a65295e5c194ac0d625a6ec36,
0x3864ec8033053c482da60f902847c13022ea72b01d8ef8e81836c3a01396eed80f7d4e280c7088a83dc4fb880003437d097121bad3c921f6b00005201dfd49f3212f3b000075acfc6ac7cabd0e6f800014378587fc2f38296c217c3259032ebe03a2c41c5e1ac3ad5,
0x7ca9a97070c158b864da09e858f42ed04d108798413073083556bb182a01cbc0208483b81940c0688892b440004440351b9d1af7483f81b6b80060e75f53c83e59499a000b24d98d0b84d5c92c020001d613eab6257f4629803eb0613ae5d1af480e283487cb6d814,
0x84b02d1077d03de06af0a2905e11cf305133d87844579ba0377e14a82aaa76f81de5954813f37c08919091080053ce963575b2c119b1d1b6a8006df3a0101a07f468680017a2126c1708ee2083190006269e74a0fe5566195629585c0842946348b40e33f00c14c18] Kq

theorem rt18_6_160000_145_63:JointPlan 18 6 160000000000000000 145 63:=joined_of_band rt18_6_160000_145_63p0 Kq
private theorem rt19_6_40000_176_74p0:Band 19 6 40000000000000000 176 74 2508988 4457626:=
 wordBand 39939710140 [0x280036082489c6182115fcf81da5fdc01a3ba97016da51b8139110a81144c8200f7141980e44ed182b7892d00000c154ab70f4e78c78b136f8000110f163aa130718dc00001d5861fe9b642e741b80000132b76d271f504a041b4c22db01b754425df01342b2900e2,
0x55de22504e1e58984661aeb03ea9814036f816b02f51661827bdc8c8218f34981cc40608198910205da04f30000fe36f461d729f12c840d6e8001653522eb9fa2c8579000106883de3bcffc7119b00000cdce39ac6d32041fa344c476ef26e4245448c26f4aae7131,
0xdb2a82b0c79ab6c8b41439c8a09b11408d35ed7079f0c1b066e303805440fc6046baaee03e49ca18eec10e880253c29370dab12c99363db6e80309300033139c92a988008fd1172824d297f387ef8007f0adcb62a3867a39f66edca40f35c7eb8d501a567633951d0,
0xe2412938cd974060b8f38890a4585df08fca5b207b510d2066fc267852ee85703f8a50b02e420c58f6ef7930028ce74c5770b4937ed846d6e002dbe697036cfe88cbfe006a884effd33be87b333b000de103406025cd4019863cd4927c329a71ce062c534e3c40499] Kq

theorem rt19_6_40000_176_74:JointPlan 19 6 40000000000000000 176 74:=joined_of_band rt19_6_40000_176_74p0 Kq
private theorem rt19_6_110000_176_72p0:Band 19 6 110000000000000000 176 72 2508988 4457626:=
 wordBand 109939710140 [0x1a25246817c07f28155c969012f9bd8810987ef80e39f6300beb7ef80a187b90089236b007884f701c8a5200000026d5af721788c2635476e800003a63530c30cd3ec100000a2993a3a5da2b2c0f800000a64bf1e6f97639cc10d817a5b1d84c019fd60d570a900e2,
0x26a274d8230237281f628a381bc3ad9018260bc8148a86b810f263f00d6156100a772d4808682f482a431b300000b33f894c3f1158a94bf6e00000eee185dc1133de5c000035bb8957690b163bd2000006fea93f750570217e115c203f51675842749e12bc8ae7131,
0x39e73158346aaa502eeea0002973983023f9e6181e823b68190e817013a27ef80ea699f00b31fc403f644a900003332e8393fd6b72015ad6e00003eed10cbe5f5d23c20000b607eac02d9dd6ef600000166f5939563b58219016542aefe1934f03b69618249b951d0,
0x35a18a00307767f82b4d8da02623f9c020fb21e01bd3450016ad2410118a67600c70bcb8084651b83acc007800024705eceb1d295e47e996d00002d1db06b1968a9e7b000009e80d1f1078c4bf198000016346737f970619860edc247610bfd0837e0814cf3c40499] Kq

theorem rt19_6_110000_176_72:JointPlan 19 6 110000000000000000 176 72:=joined_of_band rt19_6_110000_176_72p0 Kq
private theorem rt20_6_40000_176_74p0:Band 20 6 40000000000000000 176 74 2641040 4635931:=
 wordBand 39936020906 [0x45c671c03f9595d83967f668333ef8802d1ced2027061500210243681b2377e016dc298814407dd04bf9a6a80007340c471c650af838e3d6f000093612774e43a5b13e00012fd346bdecb37caf9000001c221ce3fddb4a299a23743a5da1ca2384375c21a282b158e,
0x8566e770797586f86d896b4861a4d95855cb96904a043f483e5c4d0832f12bb82811e29021feeb78915c3b30005b011824f10523200e2f56e80068db6a062766b46567001aef2c6428e7010bd82f800334d6adae3cb87e2186360466a4c291d9881fb43b66ab0a78d,
0xd2d27760bf996470ac666ed8993bed50861e5290731581c860309e904d92cd683b9d94903037b338e60fe1f00216c8b3b6b2da11f30fd9b6f8025c4fcfc88a415ec9d7003ad1c7408018364f7d36000689a448cd38cf3021964d3c95b563264ccd0cb453933bbcb8c,
0xd762f9d8c3d674c8b0506e889cd3d220896503b8760c72e062da85004ff467883dbfe9082db38098eaf436900221f911fd45babe3ad62856e0025fedb7d171be13dc9700a4b9568d983e9568eee900148cd6b7bf59747a198c38c08a93b273584d468c4e6b0c6bd1a] Kq

theorem rt20_6_40000_176_74:JointPlan 20 6 40000000000000000 176 74:=joined_of_band rt20_6_40000_176_74p0 Kq
private theorem rt20_6_110000_176_72p0:Band 20 6 110000000000000000 176 72 2641040 4635931:=
 wordBand 109936020906 [0x42ce52c83c8a06283646c0b03004f67829c56b40238963381d53f09818080ab8138bd3d81054201849137dd00006bd2c925d47381c194bd6e80009fe36f3d73940b4230001e73cfe07baacfaacfe000025edbf6b73657831b8275c3bd9e3034cc43e9c21fa1ab158e,
0x469a5c483ff2f400394c979032a76d882c044470256479581eca4be01847b8101333ebf00f6d49584d426ea00007e19cc95e855bbaa711d6c8000aa1b6008d5594a1900001f19d297f5512a298ee800030636e3129b96629a822083a2b3274be0481402100d30a78d,
0x69a809385faabe3055aea7704bb42b6841bc6d7837c8e8402ddcd93023ffbca81ac33760147f53f073a653d800241f07a00f0802a56a8076d0002bc54a54383af530590004fce09a2f8cb00317a2000096e066c3c2cd38219827ac4da052c27d46c2fa2b6c53bcb8c,
0x6a32dc28600ebbf855eb47804bc9186041a8a288378ad2102d7203f823630a20196c92c80fd9fe307457b0f800239c1de99773d2fe6d4db6d80027235dcfb9b46a540a000d1ba4ec05ad12c98f7c000293757f4223b172115e1610456141484186dc2a2908346bd1a] Kq

theorem rt20_6_110000_176_72:JointPlan 20 6 110000000000000000 176 72:=joined_of_band rt20_6_110000_176_72p0 Kq
private theorem rt21_6_110000_176_72p0:Band 21 6 110000000000000000 176 72 2773092 4814236:=
 wordBand 109932331672 [0x2c7213d02841f700241253601fe3adf01bb658e0178b05201364cac80fea38c00ce248280ab2749830a2c00800015609fd67665ad486e1d6d00001fc0a62e84e09abd5000050981ead2c7d3b398f000004ee0ee50bf26a39e21af4276401d63842d5f215f68ad2a3a,
0x3c348078367efbb030ca1d782b162f702563add81fb37b501a0764a814e97e001094bcb80d5f007041ea7d78000440a51c2600aa710e7f56c800060f6d0b909d934a3900011fe298fbb696bf1cab00001149171e5c957a39f2215431feb2100ac3dd241b4a832dde9,
0x577ccc804f29ff8846d7e3c83e8716983637f2882debd40825a4b9981d69b0b816ca826011baabc05fd0517800118b0f5b984c4c07ba9cb6f00017f74ab71e8de3ab1e0004d50df3e0c4b4c318f7000053a96af409fb7e31e828dc42b982692305a1d023550be4548,
0x5b4ca11852836db049ba97d840f297a0382ba8e02f6652c026a429281de82c90153bbe080e0909b064165058001444fb98c8c9bc908566b6c80019518db04c84f1499a000236ee9b092a49ff943b000048f41424eab928199218983e128122b205f0f42317fc9759b] Kq

theorem rt21_6_110000_176_72:JointPlan 21 6 110000000000000000 176 72:=joined_of_band rt21_6_110000_176_72p0 Kq
private theorem rt3_7_14483_260_108p0:Band 3 7 14483000000000000 260 108 396156 1783051:=
 wordBand 14461680105 [0x63dc216059887c384f4534b0451bc0203b1e5da83173a270287b5a0021435fb06e3ac3780012f7cc657eac010125d41360001e606b807d3cbc9613000485f4adc325feb4a2f4800024316fa7b96f5221982cc456a582380b44fc0a396b407f4d0,
0x507e336847d283783f2fbf10369b2e602e1f06b825d275c01df1fa58185dfa38592ff80000083a7c629e488e7890eb3390000e0e2ef72ad30b20ce00033afa6006a24e6b154e000019a814af96b77c219e23fc46e83173cbc428582e7978bc77b,
0x8cbef9787e17e8786f860f306116043852df5d0045153038383738f02dbaba609b745fc80044e96c31ef2e589232645368006b909cba46fc83c98c00157064d26f3f7ccb80f70000cfeb97852ba556199e2ee07451b25b73c70ffc4b6e7936cd2,
0xc9f505a8b4fb1010a0202c788b762720771fa11063666b305102cd18420c73d0df03dd000110bcffb4b1b34b8b32483348019fb632a5ce82b9ef7e007cee498389910718bae380048b224f2aa3cf7a19ae3cf4a05063332a8a1d1e666551b350a] Kq

theorem rt3_7_14483_260_108:JointPlan 3 7 14483000000000000 260 108:=joined_of_band rt3_7_14483_260_108p0 Kq
private theorem rt3_7_40000_176_74p0:Band 3 7 40000000000000000 176 74 396156 1783051:=
 wordBand 39978680105 [0x42c546b83af234c83320e8a82b525c4823890eb81c5382181648474011c114504a99a4480004c9089fb99949b4bb1713000009c513be028ac67cb6000140a5ace73a186ccb9180002bddc33324ff58211c2be04196b22b1703b7882b20b07f4d0,
0x599a6db04f36bd9044d63c083a7a89603027b17825e65ca81d0f856016e4180864000298000ea5a44ef510652b982632f8001d8bce3ae49d392fe300042b2fb1c031fed7844c8000bf693e1ae8aa52191c2eac55fe12b470c4f0643836d0bc77b,
0x6947fea85d9004b851df93d8463b31c83aabd4702f45de30244222a01b42109075051cf80018f97e30f69b6d3d61521310002f12b79213b28f6f4f0009e0d0431f4e1d6552800002618a4ce5bd075e1118278c5ff67383de0598083e296136cd2,
0x670e88305b71f9484fdb4ec8444e68a838d25a702d77a5b0226d1bb0186cc5e872af1800001571b7b3a4e6262010d232e800270da9e337a18882090004bf474097b5f8b6f5550001201078650c5632112221e4593a22d2cf8588e8398279750ee,
0x61e757d056d7e5804bcde10040cc8e7835da6cc02b066220207ad2a016e1f4206cfa66e800107094239bac918009ad72f0001cef82ed6cfb950bb8000954e637cbd77273481b000230e24c1dca4b7e11281d58511822756fc5453833f551b350a] Kq

theorem rt3_7_40000_176_74:JointPlan 3 7 40000000000000000 176 74:=joined_of_band rt3_7_40000_176_74p0 Kq
private theorem rt4_7_14483_260_108p0:Band 4 7 14483000000000000 260 108 528208 1961356:=
 wordBand 14459058807 [0x6c500c986117072855ef7f984ae393f84006ca90358285602bbdc75823dcb2f87794d008001a8ae50a75672da0f74bd35800298fa2f9c2fb170b2100002716e4f445b69dc4d000000132bad1c72302219e2fa85d60b24a19c56a543d8340a097c,
0xa54865e09442d2a88358d398729a418062256490523adc7843792b48379d0250b6608580008cb0223360a2c887adf5333000d9230a92c974bd2f5200126c717f0dc57970af0d0000ad7e8b8764a526199e39d88cadb2e2ed88386e5c5db0dfdd7,
0xfe215158e57d9490cd1856b0b513fea09db030c8876da2b0736aefa06446a81116ef87b802a9bbb2ec37966a3823387360038aa60742e3445dbf62000b366398e80dbe348c6b000084c9a87cc90b0411983d70c601940a094c09408141295e68e,
0x1735ca8614ffc07792cff42f90a9c49a8e9367df8c99388f0ad600d88985a20f197014bc00ac8cb058b9cf05dfee53fb3580cfac63f88f892bd8d5e0181a4371c54f72b2ff2da0011a3bc105fa4c12211a249c50a638562ebd1582aac5d79ded8b] Kq

theorem rt4_7_14483_260_108:JointPlan 4 7 14483000000000000 260 108:=joined_of_band rt4_7_14483_260_108p0 Kq
end
section
private theorem rt4_7_40000_176_74p0:Band 4 7 40000000000000000 176 74 528208 1961356:=
 wordBand 39976058807 [0x492bf16040a5556038211fd02fa098f027267c581f25802818a26e3013ca94c851b3ecd00006e2b6db4c5170be6f1212f0000d9bced0e51f509c3500026a3cf6e6d6e2172429800052068079c7fb7821242e84470352715d040d3c2e5980a097c,
0x5f7c3268547b33b8497e17483e870a50339ab01828c3e0401f32abe818c644a86a7f8d480012b6cea03297796775e0b2f8002418dc5404b8a8bf2f0007321a9a8608999224cb8001475138d0f6cd721920305459e2e2f6f9c53be23a5d40dfdd7,
0x8fd94ee0800e4848704fafd060a4ebb8511c8d6841d75cd8332ec0e826620d789fac9fd80053b5ee2b6dc1948a633692e800905333df74277d8f8700227e29ba86fac403176c0008564e4d8d387b66111c31287d5ab4cf15878d3650ec215e68e,
0xbb1e99f8a619b3b091202be87c392af06772264852eab5a03efb12b02cfe5af0d02b475000e7a2502c24bc2910effb92e80190d3bf5cd40eb4893e003a0008034aa77d5212e2800d95c597ce5a0f3a11263b3c9e3c04fc68ca05c06577d19ea0d,
0xacfcc5d0997dbea88608b52872a3a9285f5a85904c48926039bb212828e5b0c0c0827390009db4a4438dab90ba12ea72f001049b082b5830bd2170003e11630c390f62edb0c6800e76238aadde345a112c316c8a96442e28c94ae4585971ded8b] Kq

theorem rt4_7_40000_176_74:JointPlan 4 7 40000000000000000 176 74:=joined_of_band rt4_7_40000_176_74p0 Kq
private theorem rt4_7_110000_176_72p0:Band 4 7 110000000000000000 176 72 528208 1961356:=
 wordBand 109976058807 [0x5112a5b0474818603d7e555033b5a69029eec65020af31081846ee68116fe8b05add8210000af1073aaaed97f4906e92e00017c0a57cdfebb89c3e00042388313a2252df70e5800095dba40307a0762124355051c2d3d9bf44a482356008a097c,
0x3ed97ad837558ac02fd26900285095c820d1163819565a4812bd12280d865a90465e13880003b7a329184a9a90839273100007c6ddb3698c57917e0001bcbfbf3ccbae197d7e000055c18382882b80191e20e83d3da318af0390b427c3f0dfdd7,
0x6bfed0e85f3e3d80527fdff045c516403910a6c02c692688214174a818f209f878c0da08001eb5e703450f1653ee445318004051782e9f2eafad70000caba0607b769032197580025cef9f0a203d7019243720678736b8ab860dd8418ca95e68e,
0xa03b14008d47f5807a580950676cf2f8548aa84041ba3ce02fd5572822e6b798b3303a20008864ba29c68b51b8885512e00111138e38f6e80a8c010042c5833b2e5a5ac96bac800c109e022350bf8019364748907bb8cd5108fec45adca99ea0d,
0x9b86168089242ab876c53d68646b2510521998d83fd95e202dc4f96820425f80ade9fda8006fe46c1b73a27735349892c000d6197efb6e2a6e4264001a48a969607328343f140004c4101b5458f33c19403b90848687ad84c8b9e2530351ded8b] Kq

theorem rt4_7_110000_176_72:JointPlan 4 7 110000000000000000 176 72:=joined_of_band rt4_7_110000_176_72p0 Kq
private theorem rt5_7_14483_260_108p0:Band 5 7 14483000000000000 260 108 660260 2139661:=
 wordBand 14456437509 [0x73c79ba867a8bd985b9b1f604fa8785843e41e883877a7482dcbadd0251466707ff1f4b800238b5e3ef76c06aecdee93500037723c47559850374f000383402d85f01dcf945d80001ada3ed6a8b42221a632206404623c6085d6a2418460c1e28,
0xba0678b8a6e3073093dee508810c0aa86e8cc8c05caa45804c1796703ec96f18cd3efac000dde5910fc9fb63ba78c853680142e6e59474cc289e1400268913aec030b600b39000016f2484fe02913419a03f1c998ce32230493e9a64460903433,
0x12bdef0510e5347a0f10b26a0d42bd648b7fb7e609d09c918849ec64071dd9591499849380550087a943864aca97b0953680713649f02600fb3ae3b026defb50fdd14c446bfc4801c5a44fbe43af970119a4e44ea57b4bfa74e62e697ba218604a,
0x1c32faa09988421e16e56523144ea05511cbb6010f6bf5518d5033688bc063b69ee3109181711114f7a05b8465dc7a433481a0306d29d9abce37bea0520ce90a5f8eda976175d003b81d841d06ca53811a655c5398a1650b5d4f436ca16ba0a60c] Kq

theorem rt5_7_14483_260_108:JointPlan 5 7 14483000000000000 260 108:=joined_of_band rt5_7_14483_260_108p0 Kq
private theorem rt5_7_40000_176_74p0:Band 5 7 40000000000000000 176 74 660260 2139661:=
 wordBand 39973437509 [0x46c51ff03e930fc036638f202e38332826144f381e3dee70180ec720137e4f084ef8e110000606469f539e3efecb4f52f0000b8cdbd570dad750ec0001b16806ad104f146ff380003851f2d44c0662212a2bbc43fc026ec943e59a2c0d10c1e28,
0x4bbc81b04313e0903a6ee73831cf7cb8293a34c820b8dd20190a41d0141bf140546758f000076c069d73f7ffa48aecf300000ddc2ae5da545a2f8b000219b104ea9be63852d980005dbad2bf370f561924257c46a41273c2441f242d928903433,
0x82af7028740e675065764de056ec5608487af6503a3aa8902c6f5b082467ecc8915632b8003bbde2ecf18c540e5ab47308006b8f4a4625178d05fe0008f75e6a7560cf86060c00018cf65b7eb8562e192a3cf0749e15028a06faba4959998604a,
0xcc16a200b5145a409e1e4a80873b8110707acda859fd6120442284b8349e1188e320d2100147dc6dd68367721d3e7ad2e8023648dccdcc29f38fb9000b2628d1f3b0276b02870001de8d88c495310a193c5348ab4466b2770af7ca6afca1c832b,
0xc57e2090af27059898dacee882a00ec86c83dc2856a44c9041572fa82f4a66c0dbdc7930010759fd450300249bd1d672c001aea5536cc9d56c99ef0071ec9b309fb0259e211c80131766cc80a8457c194844c09adcf592b8caa5126060620a60c] Kq

theorem rt5_7_40000_176_74:JointPlan 5 7 40000000000000000 176 74:=joined_of_band rt5_7_40000_176_74p0 Kq
private theorem rt5_7_110000_176_72p0:Band 5 7 110000000000000000 176 72 660260 2139661:=
 wordBand 109973437509 [0x484b90183f99d32836e8d2e82e3905a0258b5d681d4a2d9815ea60e00ffbc13050fdc9300006f45fd0c5e38a3924fcf2d8000ea3ea23f66fe09fab00027e306a97c7c761c787800058699a69fd0d72212a2e48483f13a8fa841f962ed288c1e28,
0x4e861c10452a68483bcffdc032775388292200d01fd382e0179b20701138737857e293b000092e700371c615e1a872b3180012c82336b42048b7910003af7b6f67b88da913178000b1a3507cbd8370192228a04c44e4005d8470b431317103433,
0xaec715509a84f12086489c2872159fe05df3164849f190983641e62826409a00c30d142800c2da71f92072e45a2253f310015eb1d2ba8fed9fa3110032e16fb31c002e8326af800d7adc09f654ed3c111c3c609a5cb9a7af89a1626314198604a,
0xbb825450a598d7888fb4802079d83c60640a32504e58a59038ee9de0266d7068d16f04e800f93d809b8f8b40d6a58fd2d801c0ed32d363930f805a006ba643ca9c1c7f27daf3801a95cbed1862955e112a3b1ca14288a809ca68d266f059c832b,
0xbdd27918a787fc989141e2607b02d5c864d035004eb6934038db75e024bb0c60d41fde5000f180aa6036d1166d2bb5b2d0019c8364579837a3debe005bd70af72810be0cf0bc001695bc38f67ca3521130358c99344794378a95f2613aa20a60c] Kq

theorem rt5_7_110000_176_72:JointPlan 5 7 110000000000000000 176 72:=joined_of_band rt5_7_110000_176_72p0 Kq
private theorem rt6_7_14483_260_108p0:Band 6 7 14483000000000000 260 108 792312 2317966:=
 wordBand 14453816211 [0x65ab8cf85b4b8a9050fe13c846cda5803cceabd8332bb1b02a4b4e502342507070182b38001482742d62d639123474d350001db32091536f46c3ce000039794a555824b52a07000001b0d42548b10421ac2a20552fc2151b45053c377d10e32d5,
0xa07bfa00900a50187fb48fe86f8ab2e05fab282850569168422a0c8836d6b798b1006ed0007aae56a1ba2fffec400bd39800ab3bf6812bd253ebaf0032f4f4e8480f308ccb440001e5fe6bf6258d8019a23548824612a50a07f2f254a14126a92,
0xd62e4f60c206b2e0ae1c99389a911e8887a07b8075c1274065ee9a005a469168ea7ff350014f052b55e8f9e2e1dfc51348018cd5f087c17e98bcd300a363860b16d6759e74f30007716857bb2eeb80119e2e849f8ef33c2ac9e908678559ada0d,
0xb0dccf60a0405e608fd705387fbc06a070210980616815c0546053684ac81d18c19bf9a000889cc7d3576ee384004c1348008ffa4f8d1eb1ac5cb4002cfe4dea8707391a4b97000205bc2d20b9ff5611aa201c76c3c2620b882b804c417235e8d] Kq

theorem rt6_7_14483_260_108:JointPlan 6 7 14483000000000000 260 108:=joined_of_band rt6_7_14483_260_108p0 Kq
private theorem rt6_7_40000_176_74p0:Band 6 7 40000000000000000 176 74 792312 2317966:=
 wordBand 39970816211 [0x4ff5f14846d78b603dbd119034a8c8282b9fbba822aced101a8ded6815681e085916f0a00009890b5580925b7a2b74d2d8001145d4205b41333d9b0001285128033a321c1c87000032dadc4b8c8626192627744abe828eff045788308ae0e32d5,
0x30c0a6a82b34029025a9d95820238db81aa4677815334a98103efc480d2246b0364eef9000014473ee605f20a9cee4d328000246fa8f36074e4b0d0000339178eb3cfbc2d8de000008f024cb59e632192618042cb2d19d7702a4941c9be126a92,
0x417eef303a1868d032b5abb02b590398240706201cca425815c11db0119e9f1048e7f8c80003ef47c851b43ed7115672f80006f5317d6dfa5194f8000095ffe684b509e48806800019828c2b20b42e192e1e303aa39237050386ee2521e16a250,
0x57fa48704e13f8d04432f4183a5aa1383091a63826e6bb801d848e9817492a9861e45208000c0a3f1abdfacce6b2fcb2e80014a3ad95431f62304300050c670c0f6f286a8e0e0000d78ef4ed6ab980193825b84bb1b2f230c4b8682f6cb9ada0f,
0x62eb916857cc2ef84cb2ec3841a39ac836a553002bc90a78213e60c8194482f86e0f06080011db26e3b44082e7b11ad2e0001d4a0df35b27d5cbf30006095aca02316d81f5b200010007a4b2a0a166194226a050af932320054db43215f9f11cf,
0x8f6321187f1af8906eda31385ea53fc04e8506903e8dfb882efac4a8217066209fb031680047a3337ce888568efb4692c0006e0b2613eb36d5bbd4001d7f3f276c18a149a6ed0004f33f1c1488fc7a194c30186c08d3bb6507c14842b46235e8d] Kq

theorem rt6_7_40000_176_74:JointPlan 6 7 40000000000000000 176 74:=joined_of_band rt6_7_40000_176_74p0 Kq
private theorem rt6_7_110000_176_72p0:Band 6 7 110000000000000000 176 72 792312 2317966:=
 wordBand 109970816211 [0x4dee1348449ce3983b4cd7f831fe710028b2f6d81f6d791817331ba810b9a478573fcdb000094a18f67ff06b4d58fa72e800129cb72244c7aa8e5b00020735690f965fda13ff8000606565fc8d203e1924284c4c351396c4846b7a317d20e32d5,
0x35be64c02f5cebd028fc5d98229d6be01c40fd1815e9f018104275500bf79da03c20583000020a9ab920fd62df24a7b2f0000415291b08fd0ad01900003ef9d84a9f5e2cf32900000b7ce0135c6f2219281b183409b2cd64c30734215f0126a92,
0x3eb49ae03765d0483018e70828cf2720218aa4801a50fa78139ba8d80f05c8404604a3f000036d9d338aed7556a640d2d8000688465418ee38382700009a0453c29ecdac866900001bcdad30e7dc3219301d6839acf438f6837900241049ada0d,
0x4cd140f843c442183ab90ce031b065a028ac9d081fb24fb016d069c01090180855df38c800070a6428bc3c071eafcc92d0000cc2c5dd03d781027f00033cabf2f4595db489f000009261d666b7647e19421f54419c740236844c1a28bba1f1c4d,
0x50262f3846a85fc03d2be14033b1d7102a3bea0020ce30b01775a8d00ff999a859a4f36000078d032581e278d1a2f0f2c0000cc3707f2a963382300001b8d4e10b677192c9bd80004e9fc605870c3e194c1c0c3f18c370ed44814e26f6b235e8d] Kq

theorem rt6_7_110000_176_72:JointPlan 6 7 110000000000000000 176 72:=joined_of_band rt6_7_110000_176_72p0 Kq
end
section
private theorem rt7_7_14483_260_108p0:Band 7 7 14483000000000000 260 108 924364 2496271:=
 wordBand 14451194913 [0x6298c6e058caffb84f12c6a8457c37583c1e0450332704782b030ac824bce4286c7520a0001192275757b99b7ba64e13600017a3f21d09d5d6400a00029f247969fb436189fc8000139c3ecae9173a21b02744501b021f8684c49c33df8904781,
0x97765388882898b078f8127069f54e905b3f9a984d189980401c260035e47fd0a6d7c3c8006141a08edbda9ce828f8d3700081febb7eb340b24847001f4dd9b55c7654ef869f0001242db993b2c16619a82fc07975027511476abe4ea2294a0ee,
0xcaf4ded8b6547de0a1d98d388d99581079bc41a066976d9854f71a5847001b78dfae7e88012cc624c94c2bb0585ab873500192d157e505fc022e4b0077b8a5e962a67603c89d80044802631ebed57a19b03d9c9f4e432a4089fc426520e1d53c9,
0xf87e7068df2e41c0c60ac028ad2d36b894c625687d3b63386782c9105639df8911ecdfe80256e25e964001dab4af8bb35802cebf7b2eabe8a9103800b6c457a55c31228d78bf0006690f9e2fb6ef5e19c2406cafbc8376f90c3f566edf221b56c,
0x105dcd518eb09f910d063f000b60449789c1bae98831176e06be184385948ef7920cde7f8028dc17725a0b34e4f8495335002c6c19f200a7670a37e0090e37faa6203bfb9bd6300050eb7c56be10f4619cc3af4a6bf4343dd8cf6b6687bb26170e] Kq

theorem rt7_7_14483_260_108:JointPlan 7 7 14483000000000000 260 108:=joined_of_band rt7_7_14483_260_108p0 Kq
private theorem rt7_7_40000_176_74p0:Band 7 7 40000000000000000 176 74 924364 2496271:=
 wordBand 39968194913 [0x534fde8049dd7c38406fa700370923302daf7958246f71a01bc7b878168270805cc54588000b1eb9153f078e55c6c9f2d800135b97abdda813559b000174c1483b5b8f9e9b3c00003f6140738c472a192a27f44c71f2b315c48034313d1104781,
0x70b9cf3863f93ba0573f15184a8f22b83df171603177dce825c738e01eba69a87d7ea6400023f7504c0cde2d0cb11e5328003e0d38a3030bf1829800020082f605a4a965f02e000057c6d4b87b9512192a3628658b83cc8bc613c4408e394a0ee,
0xafefe0389c241af8886340e874b3ece0612347184dcf82b03b0e39802f4e8ca0c3c2e5f800cc649e7037263dcf8b29f2f0015c36bddf0577b3294d0040ee059f70ab32143ff5000ad3fe8cf094016419344e4c9af6a5dba8c97070618c318fa5c,
0x12b95f2390a0a6e10e892e438c73b3e30a61ba6f8856aa6a865c1e9704f233be14d2ebec8063f296fe6e282458fe92ef2e80a317145966270539d9d00b7ad1cf043ddb45fe589001e3704d451ee6524193e7b14fb3a99e2be9000e69c7119d53cb,
0x127b4054906776cc8e54d3718c4405770a36712f882f3b25063748d404a2ced3148fcf848057ceb9418d083a0a2dfbd52e008872620661a7d23079000f50fbcc00ad6e9ea590a00283a44964cfbf13619486e08e98ec8dc968fd9509015421ad3b,
0x18b65cbc95e2a32f1310054e903f2b758d716a088aa9d22d87f14dc58584a42f1b8acf6900fbef23f82bca4833d2c8d32d016a3009359bbdee4a03e03cd26a3adda4de1a13e3380a2235e1432e3f44a19527e291b70890ceed58736adabca6170e] Kq

theorem rt7_7_40000_176_74:JointPlan 7 7 40000000000000000 176 74:=joined_of_band rt7_7_40000_176_74p0 Kq
private theorem rt7_7_110000_176_72p0:Band 7 7 110000000000000000 176 72 924364 2496271:=
 wordBand 109968194913 [0x4a311b184144a7d8385916302f6ebe48268697281dec3eb0164e7e8010255508531dece80007cabbd042290c7b3e9212e8000f95856c341a3033500003010ed457498271bd2700006837fb07a7bc7e21342d8048b3937537843b642e6e7104781,
0x4a0f6d70413e42b8386e43702fa02a2026d573181e3fa4a816f2691811319f4852e15d880007615ff2b22fe953cdabb300000e78c42bdfcf9b24620001f8d0e2ae5f7e3844280000443adecbb7ff5821382bf446ed2442c9c42f142c94594a0ee,
0x6a0439985d778fa850ecf1b84465a4f037e43ec02b6ee5002112f3d01905b49076923d40001da0fb41473c30aa129b92d8003998705920dd26f4e7000755689ba938a953157e0000f6188a54f5755021443b90634da687cd45f5063d91698fa5c,
0x79f5f6f06ba16c085d4fd5a84f02e6a840be92a0328b78f8262d4ec01d1c2440884c9638002ff0f9b5128cdfbcb46772e00058fd45525e9bcfbb5e0009784f90b6415053322e80013d42bceee2b54021503f146c71f80dd406ce4e425c91d53cb,
0x7377b54865de77585847cd684ab54e383d2a31182fae10782325db901a2cb7408112a7a00023826e9d0effb6796a9272d8003f27b2e973ac4dae99000dce82ba36d5cc5577670001d01e13f53a857c215e35c460bc96dc168675063a93921ad3b,
0x97db287885d12f0873c985e861c5ecc04fc947e83ddab6f82c0fcb781d27eaa8a9e6bfe0005e698a770617fc2f0a0152c000941219888a55135036000f5faa9e0f95040b50e00002baf456f9ade32e195231b4718115bdb3888f7845ab826170e] Kq

theorem rt7_7_110000_176_72:JointPlan 7 7 110000000000000000 176 72:=joined_of_band rt7_7_110000_176_72p0 Kq
private theorem rt7_7_160000_145_63p0:Band 7 7 160000000000000000 145 63 924364 2496271:=
 wordBand 159968194913 [0x50673a104690db403cbac16032e51808291038e01fbda7d016e3d5d80f55a2405a3dc630000b1817edfd06f5d10670f2d80017d96b51b8435fd4d700040fa7bec9692ee260270000ef131cc6d34e7a2108387c5142437feb84a99a33770104781,
0x345302e82e07076027bbb34821713ac01b284b70154b5a800ffbc2780bbb6ce83a9f36a80001e4cbf7d30785e3de8912d80003e874b253cef331e10000b4efd1c50b3045f95580002992146fbbbb80210c2358336a03e67242fc742006694a0ee,
0x40cb8488390c1690314d86b029905fc821d5bdb81a8056f8140ffc900ef941b8488ba548000436387881a0dd4ca7a512c8000883152e239c021ded000058af9d6e5d53609c7d8000142da31369db1c211629543dbb95697ac3acf825d7b18fa5c,
0x65b22be8598969484d61d738413c87a8351ae2d029011f981e04d4e01576a23071dbed900017e50ef6a95c3c71b76cf2c0002de80c23088c29293d0006e86df3f9743aafa5e200022c27de39da6a56191232305bdee6c02cc5c4b63899a1d53cb,
0x66e115205aacbd604e7a2f30424a6450361fd98029ffb9901e681c6015eccd907316bbf00016b9117cae1b9f4916d7d2b80028b56dfed3b687d1ac00021ee6e8fbe8804b6a6b0000abbaf3efa2a51c191c2d3056a657603845cada34de1a1ad3b,
0x881c722077d1fc706789298057431b5847019ac836c99df826a9ee5819ec5d289867fce0003daac5d351c3c49dca0252980064ab5431000499855f000dff686488d5f688f810800490dbcf68baab44192631e86755572fc1c7ba483eb89a6170e] Kq

theorem rt7_7_160000_145_63:JointPlan 7 7 160000000000000000 145 63:=joined_of_band rt7_7_160000_145_63p0 Kq
private theorem rt8_7_14483_260_108p0:Band 8 7 14483000000000000 260 108 1056416 2674576:=
 wordBand 14448573615 [0x6c5bcca0611040e055d5c1e04ab5e4683fc3b0383527fe402b4801f823f352e877b2b220001bb2a7150a7ef20aa4507360002849b052e05e98d54a0005123a0c4c1c2e11fb7e00001e177497702e4a29c433185b45823146c572383a32b125c2d,
0x6b9f3a50604ff158550febd849e85f903eea59f8343b87902a3b0ea02204dfd876f8f408001abf9632983333f86375f3380026ff4b2bfc0b72f2eb00099e6548896995f7197600004587288ce0387e21bc2b145a0cf1ca4e4571da3949c96d74a,
0xea984fb0d389c1b0bcb18d40a62db7e8903649887b3e4248684994f059cc2d2101cb81280209b4e8ab2d8be0948afab358028db1681c2fa3f7946f00c165c79422f31ad031658006c3d1c6711a597a19b44600b3c144031dcb3c6e716059fcd85,
0xdb8b4f08c548ab18af2ed9c89954ffd083e710286f4107785c3fcb084d335370f1e980800165619ed5c277579648ee1350019067be2f371bc3249e0071d7c39bcc54f95cd4d70003f3b34ad0ee866619c8360c9571a2eeac0ac7885dd58244e8a,
0xf73f6e20ddfa4628c4e03218ac09835893a494787c1423e06647455854d44ff110a16e3801eaf3421a1e2f6077a505335001ded972f081468911e80097586cca81a92aa7af2900054243812f1e856819d232bc91f152d84f0c37a05b09e28cf8f] Kq

theorem rt8_7_14483_260_108:JointPlan 8 7 14483000000000000 260 108:=joined_of_band rt8_7_14483_260_108p0 Kq
private theorem rt8_7_40000_176_74p0:Band 8 7 40000000000000000 176 74 1056416 2674576:=
 wordBand 39965573615 [0x50f6df9047bad1f83e82d420355142882c2b5c40231c9d901bf8a94017057ac85a35bdf0000a3a935fac39bb7658ced3000011c52f4c83222693180002ced30cb8c6780f41f5800059ab81e1ff5c66213a2e384ab7f2e1e1c465c42f614925c2d,
0x35c77fc82faed93029991700238851581d7ff8201788d45012b36c280f7b4ee83be246b80001ec906283687b475c19b2d000035a8a35cfef67ee3c0000994861b8ccaa33d739800012b58d8904d07221401df031188201b402e7ac1ea3d96d74a,
0x30322a882ac772b8255fb7081ffd1b481aa342a8155ab31010b848080de05d98359ef2d00001278caa390171be8e39d2f80001f1c89129ddafb571000065b12eaf1b4971d99200000c67330e31547e214a19082a24e1dcb382956619eca9b5268,
0x5c4c25b851fea46047b7b8d03d7b04c033505cb829496f581f971a901849d060669df310000e4dda05ca1bc05600fd72f000164cb4c0300ecd918f0005ade48a1c06a8f10dd40000eda8b3b1c7ff80194224b84babf2fac204eabc2ece91fcd87,
0x5fb57c1054eec4304a2dd2383f76403834ceb7802a472e68200c9b4817670bb86a7fea68000f336dcccaeedd7c380e52e0001657b9aaf2f0f6cf2b0002332b216cdba184d3f580005ba66555f4b22e194e21d4490502a7d88523342cc712448a7,
0x5d5d13685295cca847d1eca03d13a330325ecfc827bd27901d4ab108138a6fc068269c90000bfc066f24ac08f8dfc4f2d0000fb758a37e9ef994100003f37db63b0de4aae4de8000a886d579e01d6a19581b343e4c71c4d645202425f61a8cf8f] Kq

theorem rt8_7_40000_176_74:JointPlan 8 7 40000000000000000 176 74:=joined_of_band rt8_7_40000_176_74p0 Kq
private theorem rt8_7_110000_176_72p0:Band 8 7 110000000000000000 176 72 1056416 2674576:=
 wordBand 109965573615 [0x4b3f4d504236ba48392efd6030289c782724a8d81e5fe0a816b108c8107f58c854486d700008463baebc9c9602a52033000010104e427f777ffbdc00017086e7f6c95051ca7e000031a09a8733733a21382d2848e8e386a38448e02e3a9125c2d,
0x363807582fdbd438298120082328a2101cd40ec816876c3010bf40900ca80f283c9501b000021a5ed045dd9f9f4006f2c80003e2976826bddd462f00005aafe10f505b3b843300000ff5f5e757f432193219d032e2a325d883054e203c996d74a,
0x7b7271286d9b55405fcc02d052097ab8445d0a2036dc17f029c372b01dfe0498894ed1680031339ba40f0c22b5c7e3b2f8004f9527742f97e4a7b30012ff03444617570b3ff58004b11693df7ea7621126289c6a62b878a64699ee433431fcd85,
0x6d3659d0607229a853b0dd9846f437703a3fbe902d9bb20821208a281574503079fc7538001bc530a5070c9d03eb0dd2e00029f712fb4a9845ae7b00082a8d87c5eb006ab8930001fbd246ae48324611341e685583e4462e46108e35c4ca44e8a,
0x7f372e80701aedf06100ce9851e9e7e042d8ad9033d2e1b824e9d5401670f1f88e54a2e0002c953d4c5936ea9e28ff32d0003bb300c9fac4904cae000cc8c48e56aa3ed2c93600031889603ecc4b46113c1d44574c1361fa472b9636a16a8cf8f] Kq

theorem rt8_7_110000_176_72:JointPlan 8 7 110000000000000000 176 72:=joined_of_band rt8_7_110000_176_72p0 Kq
end
end
end Aster71.Contact.MidSeed.Rise
end
set_option linter.all false
set_option maxHeartbeats 25000000
set_option maxRecDepth 22000
set_option Elab.async false
noncomputable section
namespace Aster71.Contact.MidSeed.Rise
private theorem rt8_7_160000_125_56p0:Band 8 7 160000000000000000 125 56 1056416 2674576:=
 wordBand 159965573615 [0x46a2ef883f008748375e4b182fbc83c82825a09820f80e301a0ed1d013b46d400eacddd04e45ad20000646f6d588bddac1fce394a8000d576b8a883e1157540001db0a24f21d3d2aafbe00007830b41aa0e97028fe38d44634047ebd44057e2b84c125c2d,
0x4be382d843c790003bac1b683391b9782b78e30023f22bb81cd78338167434c8119a37c8540003f8000804e099b2e7e8719b1614980010c44cdf915faf644a0001fa0a009aadacb3473300007f2428fd40155e29043b044a0646a40f4446062cebe96d74a,
0x7b1094906e137b786117fd60541ece404729b3103a3ba1102df4969823a319101bc1ee80880eeb400033308f2d824a4aad202474c00062e0888d2502280b7f0010bdca0e5c6e11d6c04280087072f06ebc4f6c18ee455c70fb2a69ca86d96a4540e1b5268,
0x87d3f9c87977b5606b1d16605cc4f6204e7101c040241f00320306a0265c49381d535710963162a8004795bd7bdb4c15c4329774b00086600135ede58957e900175fd37c387dc37b4488000bb55c2d0098b66a18f8467c776eca83538792564897d9eaebf,
0x7ef06960717d7fa0640bfce8569c99f84930c8283bcaf3302e71971022e2f2001a12b9488c644c6800333035d9db916eca6d8874a8005cbe549fc9784ebec4000c775821eeedb37133970006395031355bd74e19023bf86a2618d2bfc7170e400f3a20b17,
0xb9181328a5585ca0919a24287dde4ec06a2601905674353042cfafc030b9b42022d34e28ccd8d32000d3b0e111ba026899a25114a00167afb678f211efc45d003097f85393a55033d61d8019001f2dc87d5b4a19084ef48fb2ca5a4a4a684c55fc8a56770,
0xf3d7dcf8d993b260bf50ce88a50f87088ad12f607097b390566882c03c535708277d9cb90e1cb3b0021f0841f63f279339473274800329164bc8f429f307aa0090b641410897b306b74f804d2d5cea2df5045a191051fca32fb8d8488dd60a61b3128cf8f] Kq

theorem rt8_7_160000_125_56:JointPlan 8 7 160000000000000000 125 56:=joined_of_band rt8_7_160000_125_56p0 Kq
private theorem rt8_7_200000_105_40p0:Band 8 7 200000000000000000 105 40 1056416 2671581:=
 wordBand 199965573615 [0x48457a503f766fe036a7d8582dd9c690250ca3f01c44897014478f500d66222851149a78000741fd6a8b28c439911bd288000ec42cabaf00ee653a000065a15eb38b7fa9b0e70000ed59de925d191010b4277c47905384f1c42cde2dbc5925c2d,
0x392de3d8326195002b963f2024cc7de01e05af6817baeaf0123b30300dfa30503ffad6a80002a6a737a5854799e09132a0000527d03b016a846ed00000e2bc722b18be7702b480014a827223e8be7a18c425f036ac56be8a4339e621b2a96d74a,
0x59f9f4984f30b078446880a839a1f1782edea550249a73501b8b57c01452330864c3eea800101cf3c44f23b97d5766d28000202bdd4a6e590a9e720005f557463e8d4a8389be80085d41dee2b6ff8018ce38d855d1288be7451dd034a511914d9,
0x7b65de906c9e5d985dd885e84f152c30405624e0320ca418259997581ba62f788a2e41b8003738234be31349ef44c0d278006d2e60a95be4699ab7001116cad2dd23d0399d7d8017bad61f9cc08c6a18d44ac07354eba2270702be464319b5269,
0x7813d3b869af62905b4c60f04cebb4183e8f50683071b83024383bc01a607b5886793718002f7df20514790e7954dc5278005bf1cb2e3f1b81cc3f000354ca9bfae3ed897b0b8004ab63197505011818d845ec6d00fae4bf86d3b241dfe1d8ffa,
0x75bfefb8679dc9f8597d14304b5e5e603d4373602f3050c8230a8ab8192a27c883e2f2b0002a6b223c60aa1f7fe22c927000513e3de55b919c3fa4000c0d125d4b8c2582b06f8010c87ff81539196018de416068529a009f06b41e3ea7e1fcd8c,
0x9a717bb887d840a8754079c862aaee385019b7903d9121902d0e5c681f9c1d20ad0bac400076de4dcac8ff7cce1e45527800dc29fa03f887daddfa002cd490c9b12c5587fd7e003fa482623f722f8018e2516c83208bc352c8d1f24e232220b1f,
0xc35b0dd8abbc0478941e91e87c837e3864ec83404d5e52683799fd2025c4bf40dafaedb0011e6fda85fb7d97dd285d127001ff38df7944335858090037a07e8a8d88c655a61a004fc0c9645481c04218e85f949dc1bcadc2cb33265d7dfa448b3,
0xd74f1190bd6edee8a390d7c089b652c06fe20770561a6c803c99a85028e5f268f130b380016931beccfb4a7769b14d12580227ba574768b13e8f640075939b03ad0cb7d2d03100b9638f2c08791d7418ee5570987c8e20390c45a659e0728c3dc] Kq

private theorem rt8_7_200000_105_40p1:Band 8 7 200000000000000000 105 40 2671581 2674576:=
 wordBand 199965573615 [0xe7930e48cb51b428af11339892d210d8769577185a5d99d83e3215882239348103d4f8e001be847df8fbbd01fda8e9b26803eeb7841ece08b33b620001f75bc20f6704599db100000000000000000218f225408cd8d3f7f14d647259c2628cf8f] Kq

theorem rt8_7_200000_105_40:JointPlan 8 7 200000000000000000 105 40:=joined_of_band (rt8_7_200000_105_40p0.append rt8_7_200000_105_40p1) Kq
end Aster71.Contact.MidSeed.Rise
end
