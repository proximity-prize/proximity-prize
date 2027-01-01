import ProximityPrize.SubmissionLower.PayGrid18
import ProximityPrize.SubmissionLower.WideComplete18T3
import ProximityPrize.SubmissionLower.WideComplete18T8
import ProximityPrize.SubmissionLower.WideComplete18T15
import ProximityPrize.SubmissionLower.WideComplete18T4
import ProximityPrize.SubmissionLower.WideComplete18T9
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Window18
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Tests Layers Raw Census ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][CharP k 2130706433][CharP E 2130706433][Infinite E]
 {fam:Family}{ρ:K →+* k}{R H F G D:Form k}{S:Finset (Form k)}{s:Sides}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
variable{env:MidConcrete k fam (fieldJet E ρ fam)}
variable{A W:ℕ}
open Vector18
variable{b u n r t x d:ℕ}{alt:Bool}{T V:Finset (Form k)}
def quicker(b u:ℕ):Bool:=decide (b≤16∧4≤u∧u≤6)
theorem shorterPrices(b u:ℕ)(hb:b≤16)(hu:3≤u)(hv:u≤6)
  (hw:u≤3*b):nan6 b u 30≤3130*u:=by
 have hx:allN 3 6 (fun v=>everyN (fun c=>
   decide (v≤3*c→nan6 c v 30≤3130*v)) 17)=true:=by decide+kernel
 have hy:=allN.atIdx (a:=3) (w:=6) (f:=fun v=>everyN (fun c=>
   decide (v≤3*c→nan6 c v 30≤3130*v)) 17) hx hu hv
 have hk:=everyN.atIdx (n:=17) (f:=fun c=>decide (u≤3*c→nan6 c u 30≤3130*u))
  hy (i:=b) (by omega)
 exact(of_decide_eq_true hk) hw
def Early(E:Type)[Field E][Algebra (Polynomial k) E](ρ:K →+* k)
  (fam:Family)(D:Form k)(alt:Bool):=
 alt=true→ Prior (MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E) D) fam.labels
  (fieldJet E ρ fam) 144500 63000 2 4 30
theorem Representatives.early(r:Representatives fam jets R S)(pkt:Packet18 E ρ fam R env)
  (ha:alt=true→ quicker (nac3 S) (nab6 S)=true):
  Early E ρ fam (prod18 S) alt:=by
 intro he
 obtain⟨hb,hu,hv⟩:=of_decide_eq_true (ha he)
 have h₀:=naX5 S
 refine(r.prior (z:=30) pkt (Subset.refl S) ?_).narrow le_rfl le_rfl (by omega) hu le_rfl
 intro H hH
 have hd:H.totalDegree≤nac3 S:=single_le_sum (f:=totalDegree) (fun _ _=>Nat.zero_le _) hH
 have hi:Raw.index H≤nab6 S:=single_le_sum (f:=Raw.index) (fun _ _=>Nat.zero_le _) hH
 exact shorterPrices _ _ (hd.trans hb) (r.member H hH).2.2.1.1 (hi.trans hv) (index_le_degree H)
theorem coveredOutside(h:Cap18 E ρ fam F env)(a:Atom F H)
  (hw:naq7 fam jets F)(hf:¬Rich18 fam jets 400 H)
  (hp:Prior (toE (D*prod18 V)) fam.labels jets 144500 63000 r t 400)
  (ht:t≤3*r)(hx:Early E ρ fam D alt)(bill:honor alt t H.totalDegree (Raw.index H) n):
  (sites fam jets (D*prod18 V) H).card≤unit18*n:=by
 rcases bill with bill | ⟨he,hs,hg⟩
 · exact h.paidOut a hp ht hw hf (fun _=>hf) bill
 have hl:=card_le_card (sites_subset fam jets (D*prod18 V) H)
 by_cases hi:3∈(toE H).vars
 · rcases hg with hc|hr
   · exact hl.trans (h.allHits a hi hw hc)
   exact(card_le_card (ndk2 (dvd_mul_right D (prod18 V)))).trans
    (h.routed a (hx he) (by decide) hi hr)
 have h₂:=nb05 hi
 rw[base_degree,base_index] at h₂
 rcases (hits fam jets H).eq_empty_or_nonempty with hv|hv
 · exact hl.trans (by simp[hv])
 have i:Incidence fam jets (toE H) H.totalDegree (Raw.index H) (hits fam jets H):=
  ⟨a.typeCap,filter_subset _ _,hv,fun _ hz=>(mem_filter.mp hz).2⟩
 exact hl.trans ((h.plane a i hi).trans (Nat.mul_le_mul_left _ (hs h₂)))
theorem collected(wc:WideScan x)
  (hb:nac3 T≤277)(hu:nab6 T≤121)
  (pay:∀H∈T,(sites fam jets D H).card≤unit18*Vector18.grid x H.totalDegree (Raw.index H)):
  nat9 fam jets D T≤unit18*Vector18.grid x (nac3 T) (nab6 T):=by
 induction T using Finset.induction_on with
 | empty=>simp[nat9]
 | @insert G T hn ih=>
  have h₀:T⊆insert G T:=subset_insert ..
  have hg:=pay G (mem_insert_self ..)
  have hd:nac3 (insert G T)=G.totalDegree+nac3 T:=by
   rw[nac3,sum_insert hn,nac3]
  have hi:nab6 (insert G T)=Raw.index G+nab6 T:=by
   rw[nab6,sum_insert hn,nab6]
  rw[hd] at hb ⊢
  rw[hi] at hu ⊢
  rw[nat9,sum_insert hn]
  have hh:=ih (by omega) (by omega) (fun J hj=>pay J (h₀ hj))
  refine(Nat.add_le_add hg hh).trans ?_
  rw[←Nat.mul_add]
  exact Nat.mul_le_mul_left _ (wc.add hb hu)
theorem Tall.received{i:ℕ}(w:Tall alt i x)(hi:i≤t)
  (h:Cap18 E ρ fam F env)(hw:naq7 fam jets F)
  (hp:Prior (toE (D*prod18 V)) fam.labels jets 144500 63000 r t 400)
  (ht:t≤3*r)(hx:Early E ρ fam D alt)
  (ha:∀G∈T,Atom F G)(hf:∀G∈T, ¬Rich18 fam jets 400 G)
  (hb:nac3 T≤A)(hu:nab6 T≤W)(hA:A≤277)(hW:W≤121):
  nat9 fam jets (D*prod18 V) T≤unit18*Vector18.grid x A W:=by
 refine le_trans (collected w.checked (hb.trans hA) (hu.trans hW) ?_)
  (Nat.mul_le_mul_left _ (w.checked.mono hb hu hA hW))
 intro H hH
 have a:=ha H hH
 have hd:H.totalDegree≤nac3 T:=single_le_sum (f:=totalDegree) (fun _ _=>Nat.zero_le _) hH
 have hj:Raw.index H≤nab6 T:=single_le_sum (f:=Raw.index) (fun _ _=>Nat.zero_le _) hH
 exact coveredOutside h a hw (hf H hH) hp ht hx
  ((w.pay _ _ a.degree_pos a.positive (index_le_degree H)
   (hd.trans (hb.trans hA)) (hj.trans (hu.trans hW))).extend hi)
end Aster71.Contact.Window18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Window18
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Tests Layers Raw Census ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][CharP k 2130706433][CharP E 2130706433][Infinite E]
 {fam:Family}{ρ:K →+* k}{R H F G D:Form k}{S:Finset (Form k)}{s:Sides}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
variable{env:MidConcrete k fam (fieldJet E ρ fam)}
variable{A W:ℕ}
structure MenuPlan where
 low:ℕ→ℕ
 high:ℕ→ℕ
 slope:ℕ→ℕ→ℕ
 card:Bool→ℕ→ℕ
structure MenuPlan.Paid(g:MenuPlan):Prop where
 first:Room g.low 250
 last:Room g.high 400
 top:∀u,3≤u→u≤32→ g.high u≤113
 rate:PriceCap g.slope
 tail:∀a u,3≤u→u≤32 →
  ∃f t,(f=true→a=true)∧t≤u∧Tall f t (g.card a u)
def MenuPlan.permit(g:MenuPlan)(b u t s:ℕ):=
 s≤t∧StepSize s∧StepSize (t-s) ∧
  (s=0∨b+(s+2)/3≤g.low (u+s))
def MenuPlan.openLine(g:MenuPlan)(b u A W:ℕ)(t r:ℕ):=
 StepSize t∧t≤3*r∧t≤W∧r≤A∧u+t≤32∧b+r≤g.high (u+t)
def MenuPlan.rest(g:MenuPlan)(b u A W t r:ℕ):=
 Vector18.grid (g.card (quicker b u) (u+t)) (A-r) (W-t)
def MenuPlan.fee(g:MenuPlan)(b u A W q:ℕ):Prop:=
 A≤277∧W≤121∧ ∀t r s,
  g.openLine b u A W t r→ g.permit b u t s →
   q+firstLine g.slope r t s+g.rest b u A W t r≤264939
variable{b u t r s₀ q a w:ℕ}{T V:Finset (Form k)}{g:MenuPlan}
theorem MenuPlan.permitted(ok:g.Paid)(ht:Tight ρ fam E D F a w)
  (env:MidConcrete k fam jets)
  (p:Pack18 fam jets F T)(hp:Prior (toE D) fam.labels jets 144500 63000 b u 231)
  (hu:3≤u)(hu':u+nab6 V≤32)
  (hs:V⊆T)(hr:∀H∈V,Rich18 fam jets 400 H)
  {V₀:Finset (Form k)}(hz:V₀⊆V)(hy:∀H∈V₀,Rich18 fam jets 250 H):
  g.permit b u (nab6 V) (nab6 V₀):=by
 obtain⟨_,hi⟩:=na2L hz
 refine⟨by omega,leg hy (fun H hH=>p.atom H (hs (hz hH))),?_,?_⟩
 · rw[show nab6 V-nab6 V₀=nab6 (V \ V₀) by omega]
   exact leg (fun H hH=>hr H (mem_sdiff.mp hH).1)
    (fun H hH=>p.atom H (hs (mem_sdiff.mp hH).1))
 have h₁:=ht.join env p hp (by decide:231≤250) (hz.trans hs) hy
 have h₂:=ok.first.bound env h₁ (by omega) (by omega)
 have h₃:=naX5 V₀
 exact .inr (by omega)
theorem MenuPlan.budget[IsAlgClosed k](ok:g.Paid)(hrep:Representatives fam jets R S)
  (hpkt:Packet18 E ρ fam R env)
  (hp:Prior (toE (prod18 S)) fam.labels jets 144500 63000 (nac3 S) (nab6 S) 231)
  (hu:3≤nab6 S)(hb:g.fee (nac3 S) (nab6 S) A W q)
  (ht:Tight ρ fam E (prod18 S) F a w)
  (p:Pack18 fam jets F T)(h:Cap18 E ρ fam F env)(hw:naq7 fam jets F)
  (hd:nac3 T≤A)(hi:nab6 T≤W):
  unit18*q+(Raw.rest fam jets (prod18 S)).card≤unit18*264939+F.totalDegree:=by
 let V:=T.filter (Rich18 fam jets 400)
 let V₀:=V.filter (Rich18 fam jets 250)
 have hs:V⊆T:=filter_subset _ _
 have hz:V₀⊆V:=filter_subset _ _
 have hr (H) (hH:H∈V):=(mem_filter.mp hH).2
 have hy (H) (hH:H∈V₀):=(mem_filter.mp hH).2
 have ha (H) (hH:H∈V):=p.atom H (hs hH)
 have hf (H) (hH:H∈T \ V):¬Rich18 fam jets 400 H:=
  fun he=>(mem_sdiff.mp hH).2 (mem_filter.mpr ⟨(mem_sdiff.mp hH).1,he⟩)
 have hq (H) (hH:H∈V \ V₀):¬Rich18 fam jets 250 H:=
  fun he=>(mem_sdiff.mp hH).2 (mem_filter.mpr ⟨(mem_sdiff.mp hH).1,he⟩)
 have hp':=ht.join env p hp (by decide:231≤400) hs hr
 have hv:=naX5 V
 have hsum:=naX5 S
 have htu:nab6 S+nab6 V≤3*(nac3 S+nac3 V):=by omega
 have ht₀:3≤nab6 S+nab6 V:=by omega
 have ht₁:=env.toMidSetup.na6R hp' htu
 have hmax:=ok.last.bound env hp' ht₀ ht₁
 have hmax':=hmax.trans (ok.top _ ht₀ ht₁)
 have hd':=(na2L hs).1.trans_le hd
 have hi':=(na2L hs).2.trans_le hi
 have hh:=ht.split p hs
 have h₁:=chargeFirst h hw ha hr ok.rate (by omega) (by omega) hz hq
 have h₂:=MenuPlan.permitted ok ht env p hp hu ht₁ hs hr hz hy
 obtain⟨hA,hW,hbill⟩:=hb
 have h₃:=hbill (nab6 V) (nac3 V) (nab6 V₀)
  ⟨leg hr ha,hv,by omega,by omega,ht₁,hmax⟩ h₂
 obtain⟨flag,n,he,h₄,h₅⟩:=ok.tail (quicker (nac3 S) (nab6 S)) _ ht₀ ht₁
 have h₆:=h₅.received (A:=A-nac3 V) (W:=W-nab6 V)
  h₄ h hw hp' htu (hrep.early hpkt he)
  (fun G hG=>p.atom G (mem_sdiff.mp hG).1) hf (by omega) (by omega) (by omega) (by omega)
 unfold MenuPlan.rest at h₃
 have hc:=Nat.mul_le_mul_left unit18 h₃
 rw[Nat.mul_add,Nat.mul_add] at hc
 omega
theorem MenuPlan.breakdown(ok:g.Paid):Breakdown g.fee:=by
 intro k E _ _ _ _ _ _ _ _ ρ fam R F S T env A W q a w hne hrep hpkt hp hfee ht p h hw hd hi
 refine MenuPlan.budget ok hrep hpkt hp ?_ hfee ht p h hw hd hi
 obtain⟨H,hH⟩:=hne
 exact(hrep.member H hH).2.2.1.1.trans
  (single_le_sum (f:=Raw.index) (fun _ _=>Nat.zero_le _) hH)
end Aster71.Contact.Window18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Window18
open Tests Layers Vector18
variable{b u t s r n m q a w lo hi p:ℕ}{g:MenuPlan}
structure StableFees(g:MenuPlan):Prop where
 top:∀u,3≤u→u≤32→ g.high u≤113
 capped:∀r t,r≤113→t≤32→ g.slope r t≤3130
 rising:∀r s t,r≤ s→s≤113→t≤32→ g.slope r t≤g.slope s t
 steady:∀alt t,3≤t→t≤32→ WideScan (g.card alt t)
instance:Decidable (StepSize t):=by unfold StepSize;infer_instance
instance:Decidable (g.permit b u t s):=by unfold MenuPlan.permit;infer_instance
theorem StableFees.ceiling(h:StableFees g)(hr:r≤113)(ht:t≤32)(hs:s≤t):
  firstLine g.slope r t s≤3130*t:=by
 unfold firstLine
 split
 · omega
 have hq:=Nat.mul_le_mul_right (t-s) (h.capped (r-(s+2)/3) (t-s)
  (by omega) (by omega))
 omega
def passes(g:MenuPlan)(b u t hi cost:ℕ):=
 decide (cost+3130*t≤264939) ||
 if t≤4 then decide (hi≤2∧cost+3000*t≤264939) else
  everyN (fun s=>decide (g.permit b u t s →
   cost+firstLine g.slope hi t s≤264939)) (t+1)
theorem StableFees.passed(h:StableFees g)(ht:t≤32)(hr:r≤hi)
  (hh:hi≤113)(hp:g.permit b u t s)(hx:passes g b u t hi n):
  n+firstLine g.slope r t s≤264939:=by
 rw[passes,Bool.or_eq_true] at hx
 rcases hx with hx|hx
 · exact(Nat.add_le_add_left (h.ceiling (hr.trans hh) ht hp.1) n).trans (of_decide_eq_true hx)
 split at hx
 · rename_i h₄
   obtain⟨h₁,h₂⟩:=of_decide_eq_true hx
   rwa[firstLine,if_pos ⟨hr.trans h₁,h₄⟩]
 rename_i h₄
 have hs:=hp.1
 have he:=of_decide_eq_true (everyN.atIdx hx (i:=s) (by omega)) hp
 refine le_trans (Nat.add_le_add_left ?_ n) he
 unfold firstLine
 rw[if_neg (by omega),if_neg (by omega)]
 exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (h.rising _ _ _ (by omega)
  (by omega) (by omega))) _
def intervalOK(g:MenuPlan)(b u a w q t lo hi:ℕ):=
 decide (hi<lo) || passes g b u t hi (q+g.rest b u a w t lo)
theorem StableFees.use_interval(h:StableFees g)
  (hb:3≤u)(ha:a≤277)(hw:w≤121)
  (ht:u+t≤32)(hl:lo≤r)(hr:r≤hi)(hh:hi≤113)
  (hp:g.permit b u t s)(hx:intervalOK g b u a w q t lo hi):
  q+firstLine g.slope r t s+g.rest b u a w t r≤264939:=by
 rw[intervalOK,Bool.or_eq_true] at hx
 rcases hx with hx|hx
 · exact False.elim ((of_decide_eq_true hx).not_ge (hl.trans hr))
 have he:=h.passed (by omega) hr hh hp hx
 have hm:g.rest b u a w t r≤g.rest b u a w t lo:=
  (h.steady _ _ (by omega:3≤u+t) ht).mono (by omega) le_rfl (by omega) (by omega)
 omega
def sections(g:MenuPlan)(b u a w q t lo hi p:ℕ):=
 if p=0 then intervalOK g b u a w q t lo hi else
  let l:=min (p%128) hi
  let m:=min (p/128) hi
  intervalOK g b u a w q t lo l && intervalOK g b u a w q t (l+1) m &&
   intervalOK g b u a w q t (m+1) hi
theorem StableFees.full(h:StableFees g)
  (hb:3≤u)(ha:a≤277)(hw:w≤121)
  (ht:u+t≤32)(hl:lo≤r)(hr:r≤hi)(hh:hi≤113)
  (hp:g.permit b u t s)(hx:sections g b u a w q t lo hi p):
  q+firstLine g.slope r t s+g.rest b u a w t r≤264939:=by
 unfold sections at hx
 split at hx
 · exact h.use_interval hb ha hw ht hl hr hh hp hx
 dsimp only at hx
 rw[Bool.and_eq_true,Bool.and_eq_true] at hx
 rcases le_or_gt r (min (p%128) hi) with hr'|hl'
 · exact h.use_interval hb ha hw ht hl hr' ((min_le_right _ _).trans hh) hp hx.1.1
 rcases le_or_gt r (min (p/128) hi) with hr'|hl''
 · exact h.use_interval hb ha hw ht hl' hr' ((min_le_right _ _).trans hh) hp hx.1.2
 exact h.use_interval hb ha hw ht hl'' hr hh hp hx.2
def authenticate(g:MenuPlan)(b u a w q p:ℕ):=
 decide (3≤u∧a≤277∧w≤121) &&
  everyN (fun t=>let l:=g.high (u+t);       decide (¬StepSize t∨l<b) ||
    sections g b u a w q t ((t+2)/3) (min a (l-b)) ((p >>> (14*t))%16384))
   (min (32-u) w+1)
theorem StableFees.verified(h:StableFees g)(hx:authenticate g b u a w q p=true):
  g.fee b u a w q:=by
 rw[authenticate,Bool.and_eq_true] at hx
 obtain⟨hu,ha,hw⟩:=of_decide_eq_true hx.1
 refine⟨ha,hw,?_⟩
 intro t r s ht hp
 obtain⟨h₀,h₁,h₂,h₃,h₄,h₅⟩:=ht
 have hy:=everyN.atIdx hx.2 (i:=t) (by omega)
 rw[Bool.or_eq_true] at hy
 rcases hy with hy|hy
 · exact False.elim ((of_decide_eq_true hy).elim (fun he=>he h₀) (fun he=>by omega))
 exact h.full hu ha hw h₄ (by omega) (by omega)
  ((min_le_right _ _).trans ((Nat.sub_le ..).trans (h.top _ (by omega) h₄))) hp hy
end Aster71.Contact.Window18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Window18
open Tests Layers
def nc5I:ℕ:=271720638655661799474656482476322628517432496172716246595447904272384
theorem npA5:Room (depth nc5I) 250:=
 depthPass.valid (x:=nc5I) (z:=250) Kq
def na3a:ℕ:=382122852278068296656278931793757144558340451829921583030135238426624
theorem npA6:Room (depth na3a) 400:=
 depthPass.valid (x:=na3a) (z:=400) Kq
def chargeData:ℕ:=0xc3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac2dc12bf8bdebc3ba9b8fb74b5ab3fb25b0baf0ad6abcaa1a87a6ca52a38a1da039e995d93b91a5e7366196076003000c3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac2dc12bf8bdebc3ba9b8fb74b5ab3fb25b0baf0ad6abcaa1a87a6ca52a38a1da039e995d93b91a5e7366196076003000c3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac2dc12bf8bdebc3ba9b8fb74b5ab3fb25b0baf0ad6abcaa1a87a6ca52a38a1da039e995d93b91a5e7366196076003000c3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac2dc12bf8bdebc3ba9b8fb74b5ab3fb25b0baf0ad6abcaa1a87a6ca52a38a1da039e995d93b91a5e7366196076003000c3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac2dc12bf8bdebc3ba9b8fb74b5ab3fb25b0baf0ad6abcaa1a87a6ca52a38a1da039e995d93b91a5e7366196076003000c3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac2dc12bf8bdebc3ba9b8fb74b5ab3fb25b0baf0ad6abcaa1a87a6ca52a38a1da039e995d93b91a5e7366196076003000c3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac2dc12bf8bdebc3ba9b8fb74b5ab3fb25b0baf0ad6abcaa1a87a6ca52a38a1da039e995d93b91a5e7366196076003000c3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac2dc12bf8bdebc3ba9b8fb74b5ab3fb25b0baf0ad6abcaa1a87a6ca52a38a1da039e995d93b91a5e7366196076003000c3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac39bebbb6b9db84b6bb52b39b20b07aeead5abcaa3a8aa71a58a3fa26a0d9f49db9c29a999f99f99f99f99f97e95d93b91a5e7366196076003000c3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac2abdfb95b4ab45af7ab4ab4ab4ab4a5ea1fa079f09d89c09a999f99f99f99f99f99f99f99f99f99f99f99f99f99f97e95d93b91a5e7366196076003000c3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac0cbc5b7fb45b45b45b45af7ab4ab4ab4ab4a5ea089b399f99f99f99f99f99f99f99f99f99f99f99f99f99f99f99f99f99f97e95d93b91a5e7366196076003000c3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac22be0b9db5bb4ab4ab45b45b45b45af7ab4ab4ab4ab4a5ea089b399f99f99f99f99f99f99f99f99f99f99f99f99f99f99f99f99f99f97e95d93b91a5e7366196076003000c3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac23be4ba6b67b4ab4ab4ab4ab4ab45b45b45b45af7ab4ab4ab4ab4a5ea089b399f99f99f99f99f99f99f99f99f99f99f99f99f99f99f99f99f99f97e95d93b91a5e7366196076003000c3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac0ebd3b98b5eb4ab4ab4ab4ab4ab4ab4ab4ab45b45b45b45af7ab4ab4ab4ab4a5ea089b399f99f99f99f99f99f99f99f99f99f99f99f99f99f99f99f99f99f97e95d93b91a5e7366196076003000c3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac1bbe4badb76b4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab45b45b45b45af7ab4ab4ab4ab4a5ea089b399f99f99f99f99f99f99f99f99f99f99f99f99f99f99f99f99f99f97e95d93b91a5e7366196076003000c3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac0abd7ba4b71b4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab45b45b45b45af7ab4ab4ab4ab4a5ea089b397e97e97e9709709709709709709709519329148f58d68b889987a85b83d81e7ff5e7366196076003000c3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac0dbddbaeb7fb4fb4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab45b45b45b45af7ab4ab4ab4ab4a5ea089b397e97e97e9218d68ba89d88186584982d8117f47d87bc7a078476874b72f7136f75e7366196076003000c3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac17becbc0b94b69b4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab45b45b45b45af7ab4ab4ab4ab4a5ea089b395d9088b285d8077b278276874e73571b7016e86ce6b469b68166764e63461a6015e7366196076003000c3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac12be6bbbb8fb63b4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab45b45b45b45af7aa9a5ba0d9be9709228d48868377e979b74d6ff6b166364a63361c6045ed5d65bf5a859057956254b53451d505366196076003000c3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac27c00bd8bb1b89b62b4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab4ab03abca75a2e9e79a195a9138cc88583e7f87b176a7236dc69564f6085c157a54452f51a5054f14dc4c74b249e48947445f44b436366196076003000c3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac22bffbdbbb8b94b71b4eb2ab17b17b17b17b17b17b17b17b17b17b17b17b17b17b17b17b17b17b17b17b17b17b17b17b17b17b17b17b17b17b17b17b17b17b17b17ad8a98a58a199d999a95a91b8db89c85c81d7dd79d75e71e6df69f6606205e15a15615224e24a346344243041d40b3f93e73d43c23b039d38b379366196076003000c3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac3ac36c17bf7bd8bb9b99b7ab5ab3bb1cafcaddabda9ea7fa77a77a77a77a77a77a77a77a77a77a77a77a77a77a77a77a77a77a77a77a77a77a77a77a77a77a77a77a77a77a77a77a77a77a77a77a77a77a3ea069cd99595d9248ec8b487b84380b7d279a7627296f16b96806486105d759f56752e4f64be48544d4153dc3a436d35d34d33d32d31d30d2fd2ed2dd2cd2bd196076003000c25c09beebd3bb7b9cb80b65b4ab2eb13af7adcac1aa5a8aa6ea53a37a1ca019e59ca9ae99397e97e97e97e97e97e97e97e97e97e97e97e97e97e97e97e97e97e97e97e97e97e97e97e97e97e97e97e97e97e97e97e97e97e97e97e97e97e97e97e94d91b8ea8b98888578267f47c37927617306ff6cd69c66b63a6095d85a65755445134e24b147f44e41d3ec3bb38a3583272f62c52a129328627826b25d24f242234227196076003000a61a4aa32a1ba039ec9d49bd9a598e97795f9489309199018ea8d28bb8a389889889889889889889889889889889889889889889889889889889889889889889889889889889889889889889889889889889889889889889889889889886e8448197ef7c579b77174771d6f36c969f67564b6215f65cc5a257854e5244fa4d04a647c4524283fe3d43a937f35532b3012d72ad28325922f2051f11e61da1cf1c41b81ad1a21960760030008a389087c86885584182e81a8077f37e07cc7b97a579177e76a76a76a76a76a76a76a76a76a76a76a76a76a76a76a76a76a76a76a76a76a76a76a76a76a76a76a76a76a76a76a76a76a76a76a76a76a76a76a76a76a76a76a76a7477247016de6bb69867465162e60b5e85c55a257f55c5395164f34d04ad48a4674444213fd3da3b739437134e32b3082e52c229f27c2592362131f01cd1aa18616515c15314a14113812f1260760030006ec6dc6cd6bd6ad69e68e67e66f65f64f64063062762762762762762762762762762762762762762762762762762762762762762762762762762762762762762762762762762762762762762762762762762762762762760b5ef5d35b759b57e56254652a50e4f24d64b949d48146544942d4113f53d83bc3a038436834c3303142f72db2bf2a328726b24f2322161fa1de1c21a618a16e1511351190fd0ea0e30dc0d50ce0c707600300053e53252651a50e5034f74eb4df4d34d24d24d24d24d24d24d24d24d24d24d24d24d24d24d24d24d24d24d24d24d24d24d24d24d24d24d24d24d24d24d24d24d24d24d24d24d24d24d24d24d24d24d24d24d24d24bc4a749247c46745243d4274123fc3e73d23bd3a739237c36735233d3273122fd2e72d22bd2a729227d26725223c2272121fd1e71d21bc1a719217d16715213d1271120fd0e70d20bd0a709208908508007b07600300039c39438b38337b37336e36e36e36e36e36e36e36e36e36e36e36e36e36e36e36e36e36e36e36e36e36e36e36e36e36e36e36e36e36e36e36e36e36e36e36e36e36e36e36e36e36e36e36e36e36e36e36e35f3503413333243153072f82e92db2cc2bd2ae2a029128227426525624723922a21b20d1fe1ef1e11d21c31b51a619718817a16b15c14e13f1301211131040f50e60d80c90ba0ac09d08e08007106205404604304003d00300020c2082032022022022022022022022022022022022022022022022022022022022022022022022022022022022022022022022022022022022022022022022022022022022022022022022022021fa1f11e91e11d81d01c81bf1b71af1a619e19618d18517c17416c16315b15314a14213a1311291211181101070ff0f70ee0e60de0d50cd0c40bc0b40ab0a309b09208a08207907106906005805004703f03602e02601d01801700300009f09e09e09e09e09e09e09e09e09e09e09e09e09e09e09e09e09e09e09e09e09e09e09e09e09e09e09e09e09e09e09e09e09e09e09e09e09e09e09e09e09e09e09e09e09e09e09e09e09e09e09c09909709409208f08d08a08708508208007d07b07807607307106e06c06906606406105f05c05a05705505205004d04b04804604304103e03c03903703403102f02c02a02702502202001d01a01801501301000e00b009006004003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
theorem tp0:tierPass chargeData 0=true :=Kq
theorem tp1:tierPass chargeData 1=true :=Kq
theorem tp2:tierPass chargeData 2=true :=Kq
theorem tp3:tierPass chargeData 3=true :=Kq
theorem tp4:tierPass chargeData 4=true :=Kq
theorem tp5:tierPass chargeData 5=true :=Kq
theorem tp6:tierPass chargeData 6=true :=Kq
theorem tp7:tierPass chargeData 7=true :=Kq
theorem tp8:tierPass chargeData 8=true :=Kq
theorem tp9:tierPass chargeData 9=true :=Kq
theorem tp10:tierPass chargeData 10=true :=Kq
theorem tp11:tierPass chargeData 11=true :=Kq
theorem tp12:tierPass chargeData 12=true :=Kq
theorem tp13:tierPass chargeData 13=true :=Kq
theorem tp14:tierPass chargeData 14=true :=Kq
theorem tp15:tierPass chargeData 15=true :=Kq
theorem tp16:tierPass chargeData 16=true :=Kq
theorem tp17:tierPass chargeData 17=true :=Kq
theorem tp18:tierPass chargeData 18=true :=Kq
theorem tp19:tierPass chargeData 19=true :=Kq
theorem tp20:tierPass chargeData 20=true :=Kq
theorem tp21:tierPass chargeData 21=true :=Kq
theorem tp22:tierPass chargeData 22=true :=Kq
theorem tp23:tierPass chargeData 23=true :=Kq
theorem tp24:tierPass chargeData 24=true :=Kq
theorem tp25:tierPass chargeData 25=true :=Kq
theorem tp26:tierPass chargeData 26=true :=Kq
theorem tp27:tierPass chargeData 27=true :=Kq
theorem tp28:tierPass chargeData 28=true :=Kq
theorem tp29:tierPass chargeData 29=true :=Kq
theorem tp30:tierPass chargeData 30=true :=Kq
theorem tp31:tierPass chargeData 31=true :=Kq
theorem tp32:tierPass chargeData 32=true :=Kq
theorem chargeValid:PriceCap (slope chargeData):=by
 apply tierValid
 intro u hu
 interval_cases u
 · exact tp0
 · exact tp1
 · exact tp2
 · exact tp3
 · exact tp4
 · exact tp5
 · exact tp6
 · exact tp7
 · exact tp8
 · exact tp9
 · exact tp10
 · exact tp11
 · exact tp12
 · exact tp13
 · exact tp14
 · exact tp15
 · exact tp16
 · exact tp17
 · exact tp18
 · exact tp19
 · exact tp20
 · exact tp21
 · exact tp22
 · exact tp23
 · exact tp24
 · exact tp25
 · exact tp26
 · exact tp27
 · exact tp28
 · exact tp29
 · exact tp30
 · exact tp31
 · exact tp32
end Aster71.Contact.Window18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Window18
open Tests Layers Vector18
theorem allSteps(u:ℕ)(hu:u≤32):tierPass chargeData u=true:=by
 interval_cases u
 · exact tp0
 · exact tp1
 · exact tp2
 · exact tp3
 · exact tp4
 · exact tp5
 · exact tp6
 · exact tp7
 · exact tp8
 · exact tp9
 · exact tp10
 · exact tp11
 · exact tp12
 · exact tp13
 · exact tp14
 · exact tp15
 · exact tp16
 · exact tp17
 · exact tp18
 · exact tp19
 · exact tp20
 · exact tp21
 · exact tp22
 · exact tp23
 · exact tp24
 · exact tp25
 · exact tp26
 · exact tp27
 · exact tp28
 · exact tp29
 · exact tp30
 · exact tp31
 · exact tp32
theorem stepRise(r s t:ℕ)(h:r≤ s)(hs:s≤113)(ht:t≤32):
  slope chargeData r t≤ slope chargeData s t:=by
 induction s,h using Nat.le_induction with
 | base=>exact le_rfl
 | succ s _ ih=>exact(ih (by omega)).trans (slope_guard allSteps hs ht).1
theorem stepBound(r t:ℕ)(hr:r≤113)(ht:t≤32):
  slope chargeData r t≤3130:=by
 have h:slope chargeData 113 t≤ slope chargeData 113 32:=by
  generalize hy:32=u at ht ⊢
  have hx:u≤32:=hy.ge
  clear hy
  induction u,ht using Nat.le_induction with
  | base=>exact le_rfl
  | succ s _ ih=>
   exact(ih (by omega)).trans (slope_guard allSteps (by decide:113≤113) hx).2.1
 exact(stepRise r 113 t hr le_rfl ht).trans (h.trans (by decide+kernel))
theorem highBound(u:ℕ)(h:3≤u)(h':u≤32):depth na3a u≤113:=by
 have v:allN 3 32 (fun i=>decide (depth na3a i≤113))=true:=by decide+kernel
 exact of_decide_eq_true (allN.atIdx (a:=3) (w:=32)
  (f:=fun i=>decide (depth na3a i≤113)) v h h')
structure Wallet where
 m3:ℕ
 m4:ℕ
 m8:ℕ
 m9:ℕ
 m15:ℕ
def Wallet.pick(x:Wallet)(a:Bool)(u:ℕ):=
 if 15≤u then x.m15
 else if 8≤u then (if a then x.m9 else x.m8)
 else (if a then x.m4 else x.m3)
def Wallet.plan(x:Wallet):MenuPlan:=
 ⟨depth nc5I,depth na3a,slope chargeData,x.pick⟩
theorem Wallet.stable{x:Wallet}(h₀:WideScan x.m3)(h₁:WideScan x.m4)
  (h₂:WideScan x.m8)(h₃:WideScan x.m9)(h₄:WideScan x.m15):StableFees x.plan:=by
 refine⟨highBound,stepBound,stepRise,?_⟩
 intro a t ht hu
 change WideScan (x.pick a t)
 unfold pick
 split
 · exact h₄
 split
 · split
   · exact h₃
   exact h₂
 split
 · exact h₁
 exact h₀
theorem Wallet.real{x:Wallet}(h₀:Tall false 3 x.m3)(h₁:Tall true 3 x.m4)
  (h₂:Tall false 8 x.m8)(h₃:Tall true 8 x.m9)(h₄:Tall false 15 x.m15):
  x.plan.Paid:=by
 refine⟨npA5,npA6,highBound,chargeValid,?_⟩
 intro a t ht hu
 change ∃f i,(f=true→a=true)∧i≤t∧Tall f i (x.pick a t)
 unfold pick
 split
 · exact⟨false,15,by simp,by omega,h₄⟩
 split
 · split
   · exact⟨true,8,fun _=>by assumption,by omega,h₃⟩
   exact⟨false,8,by simp,by omega,h₂⟩
 split
 · exact⟨true,3,fun _=>by assumption,ht,h₁⟩
 exact⟨false,3,by simp,ht,h₀⟩
end Aster71.Contact.Window18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 40000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Window18
open Tests Layers Vector18
def wallet:Wallet:=⟨wide3,wide4,wide8,wide9,wide15⟩
def account:=wallet.plan
theorem stableAccount:StableFees account:=
 Wallet.stable (x:=wallet) wideOK3 wideOK4 wideOK8 wideOK9 nf4Z
abbrev Claim:=ℕ×ℕ×ℕ×ℕ×ℕ
def Redeemed(xs:List Claim):= ∀x∈xs,
 account.fee x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
theorem earned{xs:List Claim}{b u a w q:ℕ}(h:account.fee b u a w q)
  (e:Redeemed xs):Redeemed ((b,u,a,w,q)::xs):=by
 intro i hi
 rcases List.mem_cons.mp hi with rfl|hi
 · exact h
 exact e _ hi
theorem zeroDue:Redeemed []:=fun _ h=>False.elim (List.not_mem_nil h)
theorem together{xs ys:List Claim}(h:Redeemed xs)(g:Redeemed ys):Redeemed (xs++ys):=
 fun i hi=>(List.mem_append.mp hi).elim (h i) (g i)
end Aster71.Contact.Window18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 40000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Window18
open Tests Layers Vector18
theorem nul3:account.fee 11 13 82 36 137800:=
 stableAccount.verified (p:=0) (b:=11) (u:=13) (a:=82) (w:=36) (q:=137800) Kq
theorem nul4:account.fee 11 14 44 19 148400:=
 stableAccount.verified (p:=0) (b:=11) (u:=14) (a:=44) (w:=19) (q:=148400) Kq
theorem num7:account.fee 12 4 259 113 34297:=
 stableAccount.verified (p:=0) (b:=12) (u:=4) (a:=259) (w:=113) (q:=34297) Kq
theorem num8:account.fee 12 5 259 113 38000:=
 stableAccount.verified (p:=0) (b:=12) (u:=5) (a:=259) (w:=113) (q:=38000) Kq
theorem num9:account.fee 12 6 251 110 54600:=
 stableAccount.verified (p:=155992395625239317325025817482724411989269478083699274443245692848215980470939268703200477184) (b:=12) (u:=6) (a:=251) (w:=110) (q:=54600) Kq
theorem nun0:account.fee 12 7 231 101 54950:=
 stableAccount.verified (p:=0) (b:=12) (u:=7) (a:=231) (w:=101) (q:=54950) Kq
theorem nun1:account.fee 12 8 213 93 81200:=
 stableAccount.verified (p:=0) (b:=12) (u:=8) (a:=213) (w:=93) (q:=81200) Kq
theorem nun2:account.fee 12 9 181 79 95400:=
 stableAccount.verified (p:=0) (b:=12) (u:=9) (a:=181) (w:=79) (q:=95400) Kq
theorem num1:account.fee 12 10 172 75 106000:=
 stableAccount.verified (p:=0) (b:=12) (u:=10) (a:=172) (w:=75) (q:=106000) Kq
theorem num2:account.fee 12 11 142 62 116600:=
 stableAccount.verified (p:=0) (b:=12) (u:=11) (a:=142) (w:=62) (q:=116600) Kq
theorem num3:account.fee 12 12 117 51 127200:=
 stableAccount.verified (p:=0) (b:=12) (u:=12) (a:=117) (w:=51) (q:=127200) Kq
theorem num4:account.fee 12 13 101 44 137800:=
 stableAccount.verified (p:=0) (b:=12) (u:=13) (a:=101) (w:=44) (q:=137800) Kq
theorem num5:account.fee 12 14 62 27 148400:=
 stableAccount.verified (p:=0) (b:=12) (u:=14) (a:=62) (w:=27) (q:=148400) Kq
theorem num6:account.fee 12 15 57 25 159000:=
 stableAccount.verified (p:=0) (b:=12) (u:=15) (a:=57) (w:=25) (q:=159000) Kq
theorem nun9:account.fee 13 3 85 37 9861:=
 stableAccount.verified (p:=0) (b:=13) (u:=3) (a:=85) (w:=37) (q:=9861) Kq
theorem nuo0:account.fee 13 4 222 97 37726:=
 stableAccount.verified (p:=0) (b:=13) (u:=4) (a:=222) (w:=97) (q:=37726) Kq
theorem nuo1:account.fee 13 5 254 111 38000:=
 stableAccount.verified (p:=0) (b:=13) (u:=5) (a:=254) (w:=111) (q:=38000) Kq
theorem nuo2:account.fee 13 6 251 110 54600:=
 stableAccount.verified (p:=0) (b:=13) (u:=6) (a:=251) (w:=110) (q:=54600) Kq
theorem nuo3:account.fee 13 7 233 102 54950:=
 stableAccount.verified (p:=0) (b:=13) (u:=7) (a:=233) (w:=102) (q:=54950) Kq
theorem nuo4:account.fee 13 8 213 93 81200:=
 stableAccount.verified (p:=0) (b:=13) (u:=8) (a:=213) (w:=93) (q:=81200) Kq
theorem nuo5:account.fee 13 9 199 87 95400:=
 stableAccount.verified (p:=0) (b:=13) (u:=9) (a:=199) (w:=87) (q:=95400) Kq
theorem nun3:account.fee 13 10 172 75 106000:=
 stableAccount.verified (p:=0) (b:=13) (u:=10) (a:=172) (w:=75) (q:=106000) Kq
def neq4:List Claim:=[(11,13,82,36,137800),(11,14,44,19,148400),(12,4,259,113,34297),(12,5,259,113,38000),(12,6,251,110,54600),(12,7,231,101,54950),(12,8,213,93,81200),(12,9,181,79,95400),(12,10,172,75,106000),(12,11,142,62,116600),(12,12,117,51,127200),(12,13,101,44,137800),(12,14,62,27,148400),(12,15,57,25,159000),(13,3,85,37,9861),(13,4,222,97,37726),(13,5,254,111,38000),(13,6,251,110,54600),(13,7,233,102,54950),(13,8,213,93,81200),(13,9,199,87,95400),(13,10,172,75,106000)]
theorem nv7r:Redeemed neq4:=
 earned nul3 (earned nul4 (earned num7 (earned num8 (earned num9 (earned nun0 (earned nun1 (earned nun2 (earned num1 (earned num2 (earned num3 (earned num4 (earned num5 (earned num6 (earned nun9 (earned nuo0 (earned nuo1 (earned nuo2 (earned nuo3 (earned nuo4 (earned nuo5 (earned nun3 (zeroDue))))))))))))))))))))))
end Aster71.Contact.Window18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 40000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Window18
open Tests Layers Vector18
theorem nun4:account.fee 13 11 142 62 116600:=
 stableAccount.verified (p:=0) (b:=13) (u:=11) (a:=142) (w:=62) (q:=116600) Kq
theorem nun5:account.fee 13 12 117 51 127200:=
 stableAccount.verified (p:=0) (b:=13) (u:=12) (a:=117) (w:=51) (q:=127200) Kq
theorem nun6:account.fee 13 13 101 44 137800:=
 stableAccount.verified (p:=0) (b:=13) (u:=13) (a:=101) (w:=44) (q:=137800) Kq
theorem nun7:account.fee 13 14 76 33 148400:=
 stableAccount.verified (p:=0) (b:=13) (u:=14) (a:=76) (w:=33) (q:=148400) Kq
theorem nun8:account.fee 13 15 39 17 159000:=
 stableAccount.verified (p:=0) (b:=13) (u:=15) (a:=39) (w:=17) (q:=159000) Kq
theorem nup2:account.fee 14 3 46 20 10718:=
 stableAccount.verified (p:=0) (b:=14) (u:=3) (a:=46) (w:=20) (q:=10718) Kq
theorem nup3:account.fee 14 4 181 79 41156:=
 stableAccount.verified (p:=0) (b:=14) (u:=4) (a:=181) (w:=79) (q:=41156) Kq
theorem nup4:account.fee 14 5 250 109 38000:=
 stableAccount.verified (p:=0) (b:=14) (u:=5) (a:=250) (w:=109) (q:=38000) Kq
theorem nup5:account.fee 14 6 246 108 54600:=
 stableAccount.verified (p:=0) (b:=14) (u:=6) (a:=246) (w:=108) (q:=54600) Kq
theorem nup6:account.fee 14 7 239 105 54950:=
 stableAccount.verified (p:=0) (b:=14) (u:=7) (a:=239) (w:=105) (q:=54950) Kq
theorem nup7:account.fee 14 8 227 99 81200:=
 stableAccount.verified (p:=0) (b:=14) (u:=8) (a:=227) (w:=99) (q:=81200) Kq
theorem nup8:account.fee 14 9 199 87 95400:=
 stableAccount.verified (p:=0) (b:=14) (u:=9) (a:=199) (w:=87) (q:=95400) Kq
theorem nuo6:account.fee 14 10 172 75 106000:=
 stableAccount.verified (p:=0) (b:=14) (u:=10) (a:=172) (w:=75) (q:=106000) Kq
theorem nuo7:account.fee 14 11 142 62 116600:=
 stableAccount.verified (p:=0) (b:=14) (u:=11) (a:=142) (w:=62) (q:=116600) Kq
theorem nuo8:account.fee 14 12 117 51 127200:=
 stableAccount.verified (p:=0) (b:=14) (u:=12) (a:=117) (w:=51) (q:=127200) Kq
theorem nuo9:account.fee 14 13 101 44 137800:=
 stableAccount.verified (p:=0) (b:=14) (u:=13) (a:=101) (w:=44) (q:=137800) Kq
theorem nup0:account.fee 14 14 76 33 148400:=
 stableAccount.verified (p:=0) (b:=14) (u:=14) (a:=76) (w:=33) (q:=148400) Kq
theorem nup1:account.fee 14 15 39 17 159000:=
 stableAccount.verified (p:=0) (b:=14) (u:=15) (a:=39) (w:=17) (q:=159000) Kq
theorem nuq5:account.fee 15 4 149 65 44586:=
 stableAccount.verified (p:=0) (b:=15) (u:=4) (a:=149) (w:=65) (q:=44586) Kq
theorem nuq6:account.fee 15 5 227 99 59143:=
 stableAccount.verified (p:=0) (b:=15) (u:=5) (a:=227) (w:=99) (q:=59143) Kq
theorem nuq7:account.fee 15 6 247 108 54600:=
 stableAccount.verified (p:=0) (b:=15) (u:=6) (a:=247) (w:=108) (q:=54600) Kq
theorem nuq8:account.fee 15 7 235 103 54950:=
 stableAccount.verified (p:=0) (b:=15) (u:=7) (a:=235) (w:=103) (q:=54950) Kq
def neq5:List Claim:=[(13,11,142,62,116600),(13,12,117,51,127200),(13,13,101,44,137800),(13,14,76,33,148400),(13,15,39,17,159000),(14,3,46,20,10718),(14,4,181,79,41156),(14,5,250,109,38000),(14,6,246,108,54600),(14,7,239,105,54950),(14,8,227,99,81200),(14,9,199,87,95400),(14,10,172,75,106000),(14,11,142,62,116600),(14,12,117,51,127200),(14,13,101,44,137800),(14,14,76,33,148400),(14,15,39,17,159000),(15,4,149,65,44586),(15,5,227,99,59143),(15,6,247,108,54600),(15,7,235,103,54950)]
theorem nv7s:Redeemed neq5:=
 earned nun4 (earned nun5 (earned nun6 (earned nun7 (earned nun8 (earned nup2 (earned nup3 (earned nup4 (earned nup5 (earned nup6 (earned nup7 (earned nup8 (earned nuo6 (earned nuo7 (earned nuo8 (earned nuo9 (earned nup0 (earned nup1 (earned nuq5 (earned nuq6 (earned nuq7 (earned nuq8 (zeroDue))))))))))))))))))))))
end Aster71.Contact.Window18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 40000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Window18
open Tests Layers Vector18
theorem nuq9:account.fee 15 8 227 99 81200:=
 stableAccount.verified (p:=0) (b:=15) (u:=8) (a:=227) (w:=99) (q:=81200) Kq
theorem nur0:account.fee 15 9 213 93 95400:=
 stableAccount.verified (p:=0) (b:=15) (u:=9) (a:=213) (w:=93) (q:=95400) Kq
theorem nup9:account.fee 15 10 172 75 106000:=
 stableAccount.verified (p:=0) (b:=15) (u:=10) (a:=172) (w:=75) (q:=106000) Kq
theorem nuq0:account.fee 15 11 147 64 116600:=
 stableAccount.verified (p:=0) (b:=15) (u:=11) (a:=147) (w:=64) (q:=116600) Kq
theorem nuq1:account.fee 15 12 135 59 127200:=
 stableAccount.verified (p:=0) (b:=15) (u:=12) (a:=135) (w:=59) (q:=127200) Kq
theorem nuq2:account.fee 15 13 114 50 137800:=
 stableAccount.verified (p:=0) (b:=15) (u:=13) (a:=114) (w:=50) (q:=137800) Kq
theorem nuq3:account.fee 15 14 76 33 148400:=
 stableAccount.verified (p:=0) (b:=15) (u:=14) (a:=76) (w:=33) (q:=148400) Kq
theorem nuq4:account.fee 15 15 57 25 159000:=
 stableAccount.verified (p:=0) (b:=15) (u:=15) (a:=57) (w:=25) (q:=159000) Kq
theorem nur7:account.fee 16 4 98 43 48015:=
 stableAccount.verified (p:=0) (b:=16) (u:=4) (a:=98) (w:=43) (q:=48015) Kq
theorem nur8:account.fee 16 5 213 93 59143:=
 stableAccount.verified (p:=0) (b:=16) (u:=5) (a:=213) (w:=93) (q:=59143) Kq
theorem nur9:account.fee 16 6 243 106 54600:=
 stableAccount.verified (p:=0) (b:=16) (u:=6) (a:=243) (w:=106) (q:=54600) Kq
theorem nus0:account.fee 16 7 235 103 54950:=
 stableAccount.verified (p:=0) (b:=16) (u:=7) (a:=235) (w:=103) (q:=54950) Kq
theorem nus1:account.fee 16 8 227 99 89192:=
 stableAccount.verified (p:=0) (b:=16) (u:=8) (a:=227) (w:=99) (q:=89192) Kq
theorem nus2:account.fee 16 9 213 93 95400:=
 stableAccount.verified (p:=0) (b:=16) (u:=9) (a:=213) (w:=93) (q:=95400) Kq
theorem nur1:account.fee 16 10 190 83 106000:=
 stableAccount.verified (p:=0) (b:=16) (u:=10) (a:=190) (w:=83) (q:=106000) Kq
theorem nur2:account.fee 16 11 165 72 116600:=
 stableAccount.verified (p:=0) (b:=16) (u:=11) (a:=165) (w:=72) (q:=116600) Kq
theorem nur3:account.fee 16 12 140 61 127200:=
 stableAccount.verified (p:=0) (b:=16) (u:=12) (a:=140) (w:=61) (q:=127200) Kq
theorem nur4:account.fee 16 13 114 50 137800:=
 stableAccount.verified (p:=0) (b:=16) (u:=13) (a:=114) (w:=50) (q:=137800) Kq
theorem nur5:account.fee 16 14 94 41 148400:=
 stableAccount.verified (p:=0) (b:=16) (u:=14) (a:=94) (w:=41) (q:=148400) Kq
theorem nur6:account.fee 16 15 71 31 159000:=
 stableAccount.verified (p:=0) (b:=16) (u:=15) (a:=71) (w:=31) (q:=159000) Kq
theorem nut0:account.fee 17 4 44 19 51445:=
 stableAccount.verified (p:=0) (b:=17) (u:=4) (a:=44) (w:=19) (q:=51445) Kq
theorem nut1:account.fee 17 5 172 75 84000:=
 stableAccount.verified (p:=0) (b:=17) (u:=5) (a:=172) (w:=75) (q:=84000) Kq
def neq6:List Claim:=[(15,8,227,99,81200),(15,9,213,93,95400),(15,10,172,75,106000),(15,11,147,64,116600),(15,12,135,59,127200),(15,13,114,50,137800),(15,14,76,33,148400),(15,15,57,25,159000),(16,4,98,43,48015),(16,5,213,93,59143),(16,6,243,106,54600),(16,7,235,103,54950),(16,8,227,99,89192),(16,9,213,93,95400),(16,10,190,83,106000),(16,11,165,72,116600),(16,12,140,61,127200),(16,13,114,50,137800),(16,14,94,41,148400),(16,15,71,31,159000),(17,4,44,19,51445),(17,5,172,75,84000)]
theorem nv7t:Redeemed neq6:=
 earned nuq9 (earned nur0 (earned nup9 (earned nuq0 (earned nuq1 (earned nuq2 (earned nuq3 (earned nuq4 (earned nur7 (earned nur8 (earned nur9 (earned nus0 (earned nus1 (earned nus2 (earned nur1 (earned nur2 (earned nur3 (earned nur4 (earned nur5 (earned nur6 (earned nut0 (earned nut1 (zeroDue))))))))))))))))))))))
end Aster71.Contact.Window18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 40000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Window18
open Tests Layers Vector18
theorem nut2:account.fee 17 6 238 104 54600:=
 stableAccount.verified (p:=0) (b:=17) (u:=6) (a:=238) (w:=104) (q:=54600) Kq
theorem nut3:account.fee 17 7 236 103 54950:=
 stableAccount.verified (p:=0) (b:=17) (u:=7) (a:=236) (w:=103) (q:=54950) Kq
theorem nut4:account.fee 17 8 223 98 81200:=
 stableAccount.verified (p:=0) (b:=17) (u:=8) (a:=223) (w:=98) (q:=81200) Kq
theorem nut5:account.fee 17 9 213 93 95400:=
 stableAccount.verified (p:=0) (b:=17) (u:=9) (a:=213) (w:=93) (q:=95400) Kq
theorem nus3:account.fee 17 10 190 83 106000:=
 stableAccount.verified (p:=0) (b:=17) (u:=10) (a:=190) (w:=83) (q:=106000) Kq
theorem nus4:account.fee 17 11 165 72 116600:=
 stableAccount.verified (p:=0) (b:=17) (u:=11) (a:=165) (w:=72) (q:=116600) Kq
theorem nus5:account.fee 17 12 140 61 127200:=
 stableAccount.verified (p:=0) (b:=17) (u:=12) (a:=140) (w:=61) (q:=127200) Kq
theorem nus6:account.fee 17 13 114 50 137800:=
 stableAccount.verified (p:=0) (b:=17) (u:=13) (a:=114) (w:=50) (q:=137800) Kq
theorem nus7:account.fee 17 14 94 41 148400:=
 stableAccount.verified (p:=0) (b:=17) (u:=14) (a:=94) (w:=41) (q:=148400) Kq
theorem nus8:account.fee 17 15 71 31 159000:=
 stableAccount.verified (p:=0) (b:=17) (u:=15) (a:=71) (w:=31) (q:=159000) Kq
theorem nus9:account.fee 17 16 85 37 169600:=
 stableAccount.verified (p:=0) (b:=17) (u:=16) (a:=85) (w:=37) (q:=169600) Kq
theorem nuu3:account.fee 18 5 140 61 65286:=
 stableAccount.verified (p:=0) (b:=18) (u:=5) (a:=140) (w:=61) (q:=65286) Kq
theorem nuu4:account.fee 18 6 206 90 54600:=
 stableAccount.verified (p:=0) (b:=18) (u:=6) (a:=206) (w:=90) (q:=54600) Kq
theorem nuu5:account.fee 18 7 221 97 83097:=
 stableAccount.verified (p:=0) (b:=18) (u:=7) (a:=221) (w:=97) (q:=83097) Kq
theorem nuu6:account.fee 18 8 219 96 81200:=
 stableAccount.verified (p:=0) (b:=18) (u:=8) (a:=219) (w:=96) (q:=81200) Kq
theorem nuu7:account.fee 18 9 213 93 95400:=
 stableAccount.verified (p:=0) (b:=18) (u:=9) (a:=213) (w:=93) (q:=95400) Kq
theorem nut6:account.fee 18 10 204 89 106000:=
 stableAccount.verified (p:=0) (b:=18) (u:=10) (a:=204) (w:=89) (q:=106000) Kq
theorem nut7:account.fee 18 11 183 80 116600:=
 stableAccount.verified (p:=0) (b:=18) (u:=11) (a:=183) (w:=80) (q:=116600) Kq
theorem nut8:account.fee 18 12 158 69 127200:=
 stableAccount.verified (p:=0) (b:=18) (u:=12) (a:=158) (w:=69) (q:=127200) Kq
theorem nut9:account.fee 18 13 133 58 137800:=
 stableAccount.verified (p:=0) (b:=18) (u:=13) (a:=133) (w:=58) (q:=137800) Kq
theorem nuu0:account.fee 18 14 108 47 148400:=
 stableAccount.verified (p:=0) (b:=18) (u:=14) (a:=108) (w:=47) (q:=148400) Kq
theorem nuu1:account.fee 18 15 71 31 159000:=
 stableAccount.verified (p:=0) (b:=18) (u:=15) (a:=71) (w:=31) (q:=159000) Kq
def neq7:List Claim:=[(17,6,238,104,54600),(17,7,236,103,54950),(17,8,223,98,81200),(17,9,213,93,95400),(17,10,190,83,106000),(17,11,165,72,116600),(17,12,140,61,127200),(17,13,114,50,137800),(17,14,94,41,148400),(17,15,71,31,159000),(17,16,85,37,169600),(18,5,140,61,65286),(18,6,206,90,54600),(18,7,221,97,83097),(18,8,219,96,81200),(18,9,213,93,95400),(18,10,204,89,106000),(18,11,183,80,116600),(18,12,158,69,127200),(18,13,133,58,137800),(18,14,108,47,148400),(18,15,71,31,159000)]
theorem nv7u:Redeemed neq7:=
 earned nut2 (earned nut3 (earned nut4 (earned nut5 (earned nus3 (earned nus4 (earned nus5 (earned nus6 (earned nus7 (earned nus8 (earned nus9 (earned nuu3 (earned nuu4 (earned nuu5 (earned nuu6 (earned nuu7 (earned nut6 (earned nut7 (earned nut8 (earned nut9 (earned nuu0 (earned nuu1 (zeroDue))))))))))))))))))))))
end Aster71.Contact.Window18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 40000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Window18
open Tests Layers Vector18
theorem nuu2:account.fee 18 16 34 15 169600:=
 stableAccount.verified (p:=0) (b:=18) (u:=16) (a:=34) (w:=15) (q:=169600) Kq
theorem nuv5:account.fee 19 5 89 39 65286:=
 stableAccount.verified (p:=0) (b:=19) (u:=5) (a:=89) (w:=39) (q:=65286) Kq
theorem nuv6:account.fee 19 6 188 82 54600:=
 stableAccount.verified (p:=0) (b:=19) (u:=6) (a:=188) (w:=82) (q:=54600) Kq
theorem nuv7:account.fee 19 7 227 99 73445:=
 stableAccount.verified (p:=0) (b:=19) (u:=7) (a:=227) (w:=99) (q:=73445) Kq
theorem nuv8:account.fee 19 8 231 101 81267:=
 stableAccount.verified (p:=0) (b:=19) (u:=8) (a:=231) (w:=101) (q:=81267) Kq
theorem nuv9:account.fee 19 9 210 92 95400:=
 stableAccount.verified (p:=0) (b:=19) (u:=9) (a:=210) (w:=92) (q:=95400) Kq
theorem nuu8:account.fee 19 10 204 89 106000:=
 stableAccount.verified (p:=0) (b:=19) (u:=10) (a:=204) (w:=89) (q:=106000) Kq
theorem nuu9:account.fee 19 11 183 80 116600:=
 stableAccount.verified (p:=0) (b:=19) (u:=11) (a:=183) (w:=80) (q:=116600) Kq
theorem nuv0:account.fee 19 12 158 69 127200:=
 stableAccount.verified (p:=0) (b:=19) (u:=12) (a:=158) (w:=69) (q:=127200) Kq
theorem nuv1:account.fee 19 13 133 58 137800:=
 stableAccount.verified (p:=0) (b:=19) (u:=13) (a:=133) (w:=58) (q:=137800) Kq
theorem nuv2:account.fee 19 14 94 41 148400:=
 stableAccount.verified (p:=0) (b:=19) (u:=14) (a:=94) (w:=41) (q:=148400) Kq
theorem nuv3:account.fee 19 15 89 39 159000:=
 stableAccount.verified (p:=0) (b:=19) (u:=15) (a:=89) (w:=39) (q:=159000) Kq
theorem nuv4:account.fee 19 16 66 29 169600:=
 stableAccount.verified (p:=0) (b:=19) (u:=16) (a:=66) (w:=29) (q:=169600) Kq
theorem pays20x5:account.fee 20 5 48 21 65286:=
 stableAccount.verified (p:=0) (b:=20) (u:=5) (a:=48) (w:=21) (q:=65286) Kq
theorem pays20x6:account.fee 20 6 147 64 75886:=
 stableAccount.verified (p:=0) (b:=20) (u:=6) (a:=147) (w:=64) (q:=75886) Kq
theorem pays20x7:account.fee 20 7 208 91 86486:=
 stableAccount.verified (p:=0) (b:=20) (u:=7) (a:=208) (w:=91) (q:=86486) Kq
theorem pays20x8:account.fee 20 8 227 99 89192:=
 stableAccount.verified (p:=0) (b:=20) (u:=8) (a:=227) (w:=99) (q:=89192) Kq
theorem pays20x9:account.fee 20 9 222 97 95400:=
 stableAccount.verified (p:=0) (b:=20) (u:=9) (a:=222) (w:=97) (q:=95400) Kq
theorem pays20x10:account.fee 20 10 204 89 106000:=
 stableAccount.verified (p:=0) (b:=20) (u:=10) (a:=204) (w:=89) (q:=106000) Kq
theorem pays20x11:account.fee 20 11 183 80 116600:=
 stableAccount.verified (p:=0) (b:=20) (u:=11) (a:=183) (w:=80) (q:=116600) Kq
theorem pays20x12:account.fee 20 12 158 69 127200:=
 stableAccount.verified (p:=0) (b:=20) (u:=12) (a:=158) (w:=69) (q:=127200) Kq
theorem pays20x13:account.fee 20 13 133 58 137800:=
 stableAccount.verified (p:=0) (b:=20) (u:=13) (a:=133) (w:=58) (q:=137800) Kq
def neq8:List Claim:=[(18,16,34,15,169600),(19,5,89,39,65286),(19,6,188,82,54600),(19,7,227,99,73445),(19,8,231,101,81267),(19,9,210,92,95400),(19,10,204,89,106000),(19,11,183,80,116600),(19,12,158,69,127200),(19,13,133,58,137800),(19,14,94,41,148400),(19,15,89,39,159000),(19,16,66,29,169600),(20,5,48,21,65286),(20,6,147,64,75886),(20,7,208,91,86486),(20,8,227,99,89192),(20,9,222,97,95400),(20,10,204,89,106000),(20,11,183,80,116600),(20,12,158,69,127200),(20,13,133,58,137800)]
theorem nv7v:Redeemed neq8:=
 earned nuu2 (earned nuv5 (earned nuv6 (earned nuv7 (earned nuv8 (earned nuv9 (earned nuu8 (earned nuu9 (earned nuv0 (earned nuv1 (earned nuv2 (earned nuv3 (earned nuv4 (earned pays20x5 (earned pays20x6 (earned pays20x7 (earned pays20x8 (earned pays20x9 (earned pays20x10 (earned pays20x11 (earned pays20x12 (earned pays20x13 (zeroDue))))))))))))))))))))))
end Aster71.Contact.Window18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 40000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Window18
open Tests Layers Vector18
theorem nux5:account.fee 22 13 156 68 137800:=
 stableAccount.verified (p:=0) (b:=22) (u:=13) (a:=156) (w:=68) (q:=137800) Kq
theorem nux6:account.fee 22 14 126 55 148400:=
 stableAccount.verified (p:=0) (b:=22) (u:=14) (a:=126) (w:=55) (q:=148400) Kq
theorem nux7:account.fee 22 15 103 45 159000:=
 stableAccount.verified (p:=0) (b:=22) (u:=15) (a:=103) (w:=45) (q:=159000) Kq
theorem nux8:account.fee 22 16 85 37 169600:=
 stableAccount.verified (p:=0) (b:=22) (u:=16) (a:=85) (w:=37) (q:=169600) Kq
theorem nuz0:account.fee 23 6 41 18 75886:=
 stableAccount.verified (p:=0) (b:=23) (u:=6) (a:=41) (w:=18) (q:=75886) Kq
theorem nuz1:account.fee 23 7 135 59 86486:=
 stableAccount.verified (p:=0) (b:=23) (u:=7) (a:=135) (w:=59) (q:=86486) Kq
theorem nuz2:account.fee 23 8 190 83 97086:=
 stableAccount.verified (p:=0) (b:=23) (u:=8) (a:=190) (w:=83) (q:=97086) Kq
theorem nuz3:account.fee 23 9 208 91 107686:=
 stableAccount.verified (p:=0) (b:=23) (u:=9) (a:=208) (w:=91) (q:=107686) Kq
theorem nuy3:account.fee 23 10 208 91 118286:=
 stableAccount.verified (p:=0) (b:=23) (u:=10) (a:=208) (w:=91) (q:=118286) Kq
theorem nuy4:account.fee 23 11 192 84 126503:=
 stableAccount.verified (p:=0) (b:=23) (u:=11) (a:=192) (w:=84) (q:=126503) Kq
theorem nuy5:account.fee 23 12 176 77 127200:=
 stableAccount.verified (p:=0) (b:=23) (u:=12) (a:=176) (w:=77) (q:=127200) Kq
theorem nuy6:account.fee 23 13 156 68 137800:=
 stableAccount.verified (p:=0) (b:=23) (u:=13) (a:=156) (w:=68) (q:=137800) Kq
theorem nuy7:account.fee 23 14 149 65 148400:=
 stableAccount.verified (p:=0) (b:=23) (u:=14) (a:=149) (w:=65) (q:=148400) Kq
theorem nuy8:account.fee 23 15 121 53 159000:=
 stableAccount.verified (p:=0) (b:=23) (u:=15) (a:=121) (w:=53) (q:=159000) Kq
theorem nuy9:account.fee 23 16 85 37 169600:=
 stableAccount.verified (p:=0) (b:=23) (u:=16) (a:=85) (w:=37) (q:=169600) Kq
theorem nuA1:account.fee 24 7 103 45 86486:=
 stableAccount.verified (p:=0) (b:=24) (u:=7) (a:=103) (w:=45) (q:=86486) Kq
theorem nuA2:account.fee 24 8 172 75 97086:=
 stableAccount.verified (p:=0) (b:=24) (u:=8) (a:=172) (w:=75) (q:=97086) Kq
theorem nuA3:account.fee 24 9 190 83 107686:=
 stableAccount.verified (p:=0) (b:=24) (u:=9) (a:=190) (w:=83) (q:=107686) Kq
theorem nuz4:account.fee 24 10 204 89 118286:=
 stableAccount.verified (p:=0) (b:=24) (u:=10) (a:=204) (w:=89) (q:=118286) Kq
theorem nuz5:account.fee 24 11 188 82 132486:=
 stableAccount.verified (p:=0) (b:=24) (u:=11) (a:=188) (w:=82) (q:=132486) Kq
theorem nuz6:account.fee 24 12 176 77 127200:=
 stableAccount.verified (p:=0) (b:=24) (u:=12) (a:=176) (w:=77) (q:=127200) Kq
theorem nuz7:account.fee 24 13 174 76 137800:=
 stableAccount.verified (p:=0) (b:=24) (u:=13) (a:=174) (w:=76) (q:=137800) Kq
def neo3:List Claim:=[(22,13,156,68,137800),(22,14,126,55,148400),(22,15,103,45,159000),(22,16,85,37,169600),(23,6,41,18,75886),(23,7,135,59,86486),(23,8,190,83,97086),(23,9,208,91,107686),(23,10,208,91,118286),(23,11,192,84,126503),(23,12,176,77,127200),(23,13,156,68,137800),(23,14,149,65,148400),(23,15,121,53,159000),(23,16,85,37,169600),(24,7,103,45,86486),(24,8,172,75,97086),(24,9,190,83,107686),(24,10,204,89,118286),(24,11,188,82,132486),(24,12,176,77,127200),(24,13,174,76,137800)]
theorem nv66:Redeemed neo3:=
 earned nux5 (earned nux6 (earned nux7 (earned nux8 (earned nuz0 (earned nuz1 (earned nuz2 (earned nuz3 (earned nuy3 (earned nuy4 (earned nuy5 (earned nuy6 (earned nuy7 (earned nuy8 (earned nuy9 (earned nuA1 (earned nuA2 (earned nuA3 (earned nuz4 (earned nuz5 (earned nuz6 (earned nuz7 (zeroDue))))))))))))))))))))))
end Aster71.Contact.Window18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 40000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Window18
open Tests Layers Vector18
theorem nuz8:account.fee 24 14 149 65 148400:=
 stableAccount.verified (p:=0) (b:=24) (u:=14) (a:=149) (w:=65) (q:=148400) Kq
theorem nuz9:account.fee 24 15 121 53 159000:=
 stableAccount.verified (p:=0) (b:=24) (u:=15) (a:=121) (w:=53) (q:=159000) Kq
theorem nuA0:account.fee 24 16 98 43 169600:=
 stableAccount.verified (p:=0) (b:=24) (u:=16) (a:=98) (w:=43) (q:=169600) Kq
theorem nuB1:account.fee 25 7 71 31 86486:=
 stableAccount.verified (p:=0) (b:=25) (u:=7) (a:=71) (w:=31) (q:=86486) Kq
theorem nuB2:account.fee 25 8 149 65 97086:=
 stableAccount.verified (p:=0) (b:=25) (u:=8) (a:=149) (w:=65) (q:=97086) Kq
theorem nuB3:account.fee 25 9 190 83 107686:=
 stableAccount.verified (p:=0) (b:=25) (u:=9) (a:=190) (w:=83) (q:=107686) Kq
theorem nuA4:account.fee 25 10 199 87 118286:=
 stableAccount.verified (p:=0) (b:=25) (u:=10) (a:=199) (w:=87) (q:=118286) Kq
theorem nuA5:account.fee 25 11 202 88 129892:=
 stableAccount.verified (p:=6579193533503900162276150624988958570043697402584310637863632896000) (b:=25) (u:=11) (a:=202) (w:=88) (q:=129892) Kq
theorem nuA6:account.fee 25 12 185 81 135085:=
 stableAccount.verified (p:=0) (b:=25) (u:=12) (a:=185) (w:=81) (q:=135085) Kq
theorem nuA7:account.fee 25 13 174 76 137800:=
 stableAccount.verified (p:=0) (b:=25) (u:=13) (a:=174) (w:=76) (q:=137800) Kq
theorem nuA8:account.fee 25 14 149 65 148400:=
 stableAccount.verified (p:=0) (b:=25) (u:=14) (a:=149) (w:=65) (q:=148400) Kq
theorem nuA9:account.fee 25 15 144 63 159000:=
 stableAccount.verified (p:=0) (b:=25) (u:=15) (a:=144) (w:=63) (q:=159000) Kq
theorem nuB0:account.fee 25 16 117 51 165360:=
 stableAccount.verified (p:=0) (b:=25) (u:=16) (a:=117) (w:=51) (q:=165360) Kq
theorem nuC1:account.fee 26 7 30 13 86486:=
 stableAccount.verified (p:=0) (b:=26) (u:=7) (a:=30) (w:=13) (q:=86486) Kq
theorem nuC2:account.fee 26 8 117 51 97086:=
 stableAccount.verified (p:=0) (b:=26) (u:=8) (a:=117) (w:=51) (q:=97086) Kq
theorem nuC3:account.fee 26 9 176 77 107686:=
 stableAccount.verified (p:=0) (b:=26) (u:=9) (a:=176) (w:=77) (q:=107686) Kq
theorem nuB4:account.fee 26 10 199 87 118286:=
 stableAccount.verified (p:=0) (b:=26) (u:=10) (a:=199) (w:=87) (q:=118286) Kq
theorem nuB5:account.fee 26 11 197 86 132486:=
 stableAccount.verified (p:=0) (b:=26) (u:=11) (a:=197) (w:=86) (q:=132486) Kq
theorem nuB6:account.fee 26 12 181 79 151509:=
 stableAccount.verified (p:=0) (b:=26) (u:=12) (a:=181) (w:=79) (q:=151509) Kq
theorem nuB7:account.fee 26 13 174 76 153846:=
 stableAccount.verified (p:=0) (b:=26) (u:=13) (a:=174) (w:=76) (q:=153846) Kq
theorem nuB8:account.fee 26 14 167 73 148400:=
 stableAccount.verified (p:=0) (b:=26) (u:=14) (a:=167) (w:=73) (q:=148400) Kq
theorem nuB9:account.fee 26 15 144 63 159000:=
 stableAccount.verified (p:=0) (b:=26) (u:=15) (a:=144) (w:=63) (q:=159000) Kq
def neo4:List Claim:=[(24,14,149,65,148400),(24,15,121,53,159000),(24,16,98,43,169600),(25,7,71,31,86486),(25,8,149,65,97086),(25,9,190,83,107686),(25,10,199,87,118286),(25,11,202,88,129892),(25,12,185,81,135085),(25,13,174,76,137800),(25,14,149,65,148400),(25,15,144,63,159000),(25,16,117,51,165360),(26,7,30,13,86486),(26,8,117,51,97086),(26,9,176,77,107686),(26,10,199,87,118286),(26,11,197,86,132486),(26,12,181,79,151509),(26,13,174,76,153846),(26,14,167,73,148400),(26,15,144,63,159000)]
theorem nv67:Redeemed neo4:=
 earned nuz8 (earned nuz9 (earned nuA0 (earned nuB1 (earned nuB2 (earned nuB3 (earned nuA4 (earned nuA5 (earned nuA6 (earned nuA7 (earned nuA8 (earned nuA9 (earned nuB0 (earned nuC1 (earned nuC2 (earned nuC3 (earned nuB4 (earned nuB5 (earned nuB6 (earned nuB7 (earned nuB8 (earned nuB9 (zeroDue))))))))))))))))))))))
end Aster71.Contact.Window18
end
end
