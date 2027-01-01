import ProximityPrize.SubmissionLower.RevisedNorth055
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzScheme -/
noncomputable section
namespace Quartz72
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
namespace Pressure
section
structure Exact(A:I→Frame) (P:Panel) (q:I→ℕ):Prop where
 vanish:∀i,xVar^(q i)∣(A i).shift P
 exactOrder:∀i, ¬ xVar^(q i+1)∣(A i).shift P
structure Scheme where
 B:ℕ
 w:ℕ
 need:I→ℕ
namespace Scheme
variable(p:Scheme)
def regular:Prop:=4≤p.B∧1≤p.w
def fullFee:= ∑i,area p.B p.w (p.need i)
def subFee(q:I→ℕ):= ∑i,area (p.B-4) (p.w-1) (p.need i-q i)
end Scheme
variable{B w S h m n:ℕ}{P Q:Panel}
theorem strip_product₄(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)(hl:4≤B)
  (hw:1≤w)(hq:Q∈strip (B-4) (w-1) (S-degreeOf 3 P-B+(B-4)))
  (hs:degreeOf 3 P+B≤S):P*Q∈strip B w S:=by
 by_cases hn:Q=0
 · rw[hn,mul_zero];exact Submodule.zero_mem _
 obtain⟨h₀,h₁,h₃⟩:=strip_caps hq hn
 exact strip_of ((weightedTotalDegree_mul_le ..).trans
   (show jdeg P+jdeg Q≤B by omega))
  ((degreeOf_mul_le ..).trans (by omega)) ((degreeOf_mul_le ..).trans_lt (by omega))
namespace Frame
variable(A:Frame)
abbrev Small₄(P:Panel) (B w S m n:ℕ):=
 Local (B-4) (w-1) (S-degreeOf 3 P-B) (m-n)
def multiplier₄(P:Panel)(B w S m n:ℕ):(Small₄ P B w S m n→ L) →ₗ[L] Panel:=
 mix A.restore
theorem multiplier₄_room(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)(hl:4≤B)
  (hw:1≤w)(f:Small₄ P B w S m n→ L):
  P*A.multiplier₄ P B w S m n f∈strip B w S:=by
 rw[multiplier₄,mix_apply,Finset.mul_sum]
 refine Submodule.sum_mem _ fun i _=> ?_
 rw[mul_smul_comm]
 have hi:=i.hk
 exact Submodule.smul_mem _ _ (strip_product₄ hu hv hl hw
  (A.reverse.move_strip i.base_mem) (by omega))
theorem multiplier₄_test(h:xVar^n∣A.shift P)(hn:¬xVar^(n+1)∣A.shift P)
  {f:Small₄ P B w S m n→ L}
  (hz:trim m (A.shift (P*A.multiplier₄ P B w S m n f))=0):f=0:=by
 rw[map_mul,trim_zero] at hz
 have hd:=divide_product h hn hz
 simp only[multiplier₄,mix_apply,map_sum,map_smul,A.shift_restore] at hd
 exact funext (Slot.out_test hd)
end Frame
open Module
namespace Scheme
variable(p:Scheme)(P:Panel)(A:I→Frame)(q:I→ℕ)(S:ℕ)
abbrev Extra:=(i:I)→Frame.Small₄ P p.B p.w S (p.need i) (q i)→ L
abbrev Report:=(i:I)→hub p.B p.w (S+p.B) (p.need i)
theorem extra_rank:finrank L (p.Extra P q S)=(S-degreeOf 3 P-p.B)*p.subFee q:=by
 rw[finrank_pi_fintype,subFee,mul_sum]
 exact sum_congr rfl fun i _=>(finrank_pi L).trans (Slot.local_card ..)
theorem report_rank:finrank L (p.Report S)≤(S+p.B)*p.fullFee:=by
 let _:∀i:I,Module.Free L (hub p.B p.w (S+p.B) (p.need i)):=fun _=>by infer_instance
 rw[finrank_pi_fintype,fullFee,mul_sum]
 exact sum_le_sum fun i _=>hub_rank ..
end Scheme
end
/- QuartzOrderFour -/
section
variable{P:Panel}{d:Exp}{A:I→Frame}{q:I→ℕ}{f:Polynomial L}{z:L}
namespace Frame
variable(A:Frame)
theorem boundary_order₄{n:ℕ}(hu:jdeg P≤4)(hv:degreeOf 1 P=1)
  (hq:xVar^(n+1)∣A.shift P)(hd:d∈(A.move P).support)(hx:d 2=0):
  n≤d 0+d 1∧(d 1=1→n≤d 0)∧d 0+d 1≤4∧d 1≤1:=by
 have hs:=(A.move_slope P).trans hv.le
 rw[A.shift_scale] at hq
 obtain⟨h₀,h₁⟩:=scale_bottom hs hq hd
 rw[hx,zero_add] at h₀ h₁
 exact⟨h₀,h₁,(jdeg_index hd).trans ((A.move_jdeg P).trans hu),degreeOf_le_iff.mp hs _ hd⟩
theorem order_cap₄(hi:Irreducible P)(hu:jdeg P≤4)(hv:degreeOf 1 P=1):
  ¬xVar^6∣A.shift P:=by
 intro hh
 obtain⟨d,hd,hx⟩:=A.boundary hi hv
 have h:=A.boundary_order₄ (n:=5) hu hv hh hd hx
 omega
end Frame
theorem exists_profile₄(A:I→Frame)(hi:Irreducible P)(hu:jdeg P≤4)
  (hv:degreeOf 1 P=1):∃q:I→ℕ,(∀i,q i≤5)∧Exact A P q:=by
 have hh (i:I):∃n, ¬xVar^(n+1)∣(A i).shift P:=⟨5,(A i).order_cap₄ hi hu hv⟩
 refine⟨fun i=>Nat.find (hh i),fun i=>Nat.find_min' (hh i) ((A i).order_cap₄ hi hu hv),?_,
  fun i=>Nat.find_spec (hh i)⟩
 intro i
 cases he:Nat.find (hh i) with
 | zero=>rw[pow_zero];exact one_dvd _
 | succ n=>exact not_not.mp (Nat.find_min (hh i) (show n<Nat.find (hh i) by omega))
theorem tip_cap₄(hh:Exact A P q)(ha:Function.Injective fun i=>(A i).α)
  (hf:f.natDegree≤d₀)(hn:sample f z (tip P)≠0)
  (hx:degreeOf 0 (slope P)≤2)(hv:degreeOf 1 P≤1):
  cnt q 3≤ht P-3*d₀:=by
 have hz:jdeg (tip P)=0:=by
  apply Nat.eq_zero_of_le_zero
  refine jdeg_le.mpr fun d hd=> ?_
  change d∈(pderiv 0 (pderiv 0 (slope P))).support at hd
  have ht:d+Finsupp.single 0 1+Finsupp.single 0 1∈(slope P).support:=
   derivative_index (i:=0) (derivative_index (i:=0) hd)
  have h₀:=degreeOf_le_iff.mp hx _ ht
  have h₁:=degreeOf_le_iff.mp (slope_low hv).le _ ht
  simp at h₀ h₁
  omega
 refine le_trans ?_ (tip_ht P)
 unfold cnt
 rw[Finset.card_filter]
 apply degree_floor ha hf hn
 intro i
 split
 · rename_i hi
   exact(A i).contact_fixed ((A i).tip_dvd₃ hv
    ((pow_dvd_pow _ hi).trans (hh.vanish i))) hz
 · rw[pow_zero]
   exact one_dvd _
end
/- QuartzGateFour -/
section
namespace Scheme
variable(p:Scheme)(P:Panel)(A:I→Frame)(q:I→ℕ)(S h:ℕ)
abbrev Grid:=(box p.B p.w S h)×(p.Extra P q S)
def adjust(i:I):p.Grid P q S h →ₗ[L] Panel:=
 ((box p.B p.w S h).subtype.comp (LinearMap.fst L _ _)) -
  (LinearMap.mulLeft L P).comp
   (((A i).multiplier₄ P p.B p.w S (p.need i) (q i)).comp
    ((LinearMap.proj i).comp (LinearMap.snd L _ _)))
def gate(i:I):p.Grid P q S h →ₗ[L] Panel ⧸ curtain (p.need i):=
 (trim _).comp ((A i).shift.toLinearMap.comp (p.adjust P A q S h i))
theorem gate_value(i:I)(x:p.Grid P q S h):
  p.gate P A q S h i x =
   trim (p.need i) ((A i).shift
    (x.1.val-P*(A i).multiplier₄ P p.B p.w S (p.need i) (q i) (x.2 i))):=rfl
variable{p P q A S h}
theorem gate_room(hp:p.regular)(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (i:I)(x:p.Grid P q S h):
  p.gate P A q S h i x∈hub p.B p.w (S+p.B) (p.need i):=by
 rw[gate_value]
 exact(A i).shift_room (Submodule.sub_mem _ (box_strip x.1.property)
  ((A i).multiplier₄_room hu hv hp.1 hp.2 (x.2 i))) _
def gridMap(hp:p.regular)(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)(A:I→Frame)
  (q:I→ℕ)(S h:ℕ):p.Grid P q S h →ₗ[L] p.Report S:=
 LinearMap.pi fun i=>(p.gate P A q S h i).codRestrict _ (gate_room hp hu hv i)
theorem gate_zero{hp:p.regular}{hu:jdeg P≤4}{hv:degreeOf 1 P≤1}
  {x:p.Grid P q S h}(hx:gridMap hp hu hv A q S h x=0)(i:I):
  p.gate P A q S h i x=0:=congrArg Subtype.val (congrFun hx i)
theorem gate_test(hh:Exact A P q){hp:p.regular}{hu:jdeg P≤4}
  {hv:degreeOf 1 P≤1}(f:p.Extra P q S)
  (hx:gridMap hp hu hv A q S h (0,f)=0):f=0:=by
 funext i
 have he:=gate_zero hx i
 rw[gate_value] at he
 apply(A i).multiplier₄_test (hh.vanish i) (hh.exactOrder i)
 simpa only[Submodule.coe_zero,zero_sub,map_neg,neg_eq_zero] using he
end Scheme
open Module
variable{P Q:Panel}{B w S h E:ℕ}{p:Scheme}{A:I→Frame}{q:I→ℕ}
instance (p:Scheme) (S:ℕ):Module.Finite L (p.Report S):=by
 unfold Scheme.Report
 infer_instance
instance (P:Panel) (p:Scheme) (q:I→ℕ) (S:ℕ):Module.Finite L (p.Extra P q S):=by
 unfold Scheme.Extra
 infer_instance
theorem fit_rank₄(hu:jdeg P=4)(hv:degreeOf 1 P=1)
  (hc:(S-degreeOf 3 P)*layers (p.B-4) (p.w-1) (h-ht P)+(S+p.B)*p.fullFee <
   S*layers p.B p.w h+(S-degreeOf 3 P-p.B)*p.subFee q):
  (S-degreeOf 3 P)*layers (p.B-jdeg P) (p.w-degreeOf 1 P) (h-ht P) +
   finrank L (p.Report S)<S*layers p.B p.w h+finrank L (p.Extra P q S):=by
 rw[hu,hv,p.extra_rank]
 exact lt_of_le_of_lt (Nat.add_le_add_left (p.report_rank S) _) hc
theorem fit_grid₄(hp:p.regular)(hn:P≠0)(hu:jdeg P=4)(hv:degreeOf 1 P=1)
  (hh:Exact A P q)
  (hc:(S-degreeOf 3 P)*layers (p.B-4) (p.w-1) (h-ht P)+(S+p.B)*p.fullFee <
   S*layers p.B p.w h+(S-degreeOf 3 P-p.B)*p.subFee q):
  ∃Q:box p.B p.w S h, ∃f:p.Extra P q S,
   Scheme.gridMap hp hu.le hv.le A q S h (Q,f)=0∧ ¬P∣Q.val:=
 escape (B:=p.B) (w:=p.w) (S:=S) (h:=h)
  (M:=p.Extra P q S) (N:=p.Report S) (Scheme.gridMap hp hu.le hv.le A q S h) hn
  (Scheme.gate_test hh (hp:=hp) (hu:=hu.le) (hv:=hv.le)) (fit_rank₄ hu hv hc)
theorem quartic_ht(hu:jdeg P=4):4*d₀≤ht P:=by
 by_contra! he
 have hx:jdeg P≤3:=by
  refine jdeg_le.mpr fun d hd=> ?_
  have hm:=height_index hd
  unfold grade at hm
  unfold d₀ at *
  omega
 omega
def trained₄(A:I→Frame)(q:I→ℕ)(p:Scheme)(P Q:Panel):Prop:=
 ∀i, ∃M:Panel,xVar^(p.need i)∣(A i).shift (Q-P*M)
theorem train₄(hp:p.regular)(hn:P≠0)(hu:jdeg P=4)(hv:degreeOf 1 P=1)
  (hh:Exact A P q)
  (hc:(S-degreeOf 3 P)*layers (p.B-4) (p.w-1) (h-ht P)+(S+p.B)*p.fullFee <
   S*layers p.B p.w h+(S-degreeOf 3 P-p.B)*p.subFee q):
  ∃Q∈box p.B p.w S h, ¬P∣Q∧trained₄ A q p P Q:=by
 obtain⟨Q,f,hf,hnd⟩:=fit_grid₄ hp hn hu hv hh hc
 refine⟨Q,Q.property,hnd,fun i=> ?_⟩
 have hz:=Scheme.gate_zero (x:=(Q,f)) (hp:=hp) (hu:=hu.le) (hv:=hv.le) hf i
 rw[Scheme.gate_value,trim_zero] at hz
 exact⟨(A i).multiplier₄ P p.B p.w S (p.need i) (q i) (f i),hz⟩
end
/- QuartzReach -/
section
variable{P Q:Panel}{A:I→Frame}{q:I→ℕ}{p:Scheme}{B w h S E:ℕ}
 {f:K→ Polynomial L}{Γ:Finset K}
theorem cancel_degree₄(hu:jdeg P≤4)(hj:jdeg Q≤B)(hw:degreeOf 1 Q≤w):
  degreeOf 0 (cancel P Q w)≤B+3*w:=by
 refine(degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun d hd=> ?_)
 have h₀:=(bias_degree (i:=0) Dp P).trans ((degree0 P).trans hu)
 have h₁:=(slope_deg P).trans (show jdeg P-1≤3 by omega)
 refine(term_degree h₀ h₁ w d _).trans ?_
 have hc:=jdeg_le.mp hj d hd
 have he:=degreeOf_le_iff.mp hw d hd
 simp[uVar,zVar,xVar,degreeOf_X]
 clear * - hc he; omega
def Scheme.credit(p:Scheme)(A:I→Frame)(F:Polynomial L)(z:L):ℕ:=
 ∑i,if (A i).hit F z then p.need i else 0
theorem trained₄.zero(ht:trained₄ A q p P Q)
  (ha:Function.Injective fun i=>(A i).α)
  {F:Polynomial L}{z:L}(hf:F.natDegree≤d₀)(he:sample F z P=0)
  (hx:Pressure.ht Q<p.credit A F z):sample F z Q=0:=by
 by_contra hn
 apply hx.not_ge
 apply degree_floor ha hf hn
 intro i
 split
 · rename_i hh
   obtain⟨M,hM⟩:=ht i
   have hh':=(A i).contact_at hh hM
   rwa[map_sub,map_mul,he,zero_mul,sub_zero] at hh'
 · rw[pow_zero];exact one_dvd _
theorem GridData.reach(hg:GridData A f Γ)(hi:Irreducible P)
  (hu:jdeg P=4)(hv:degreeOf 1 P=1)(hh:Exact A P q)(hz:Solves f Γ P)
  (he:degreeOf 3 P≤E)(hp:p.regular)(hd:p.B+3*p.w≤448)
  (ht:∀z∈Γ,h≤p.credit A (f z) (label z))
  (hc:(S-degreeOf 3 P)*layers (p.B-4) (p.w-1) (h-Pressure.ht P)+(S+p.B)*p.fullFee <
   S*layers p.B p.w h+(S-degreeOf 3 P-p.B)*p.subFee q):
  let n:=p.B+3*p.w
  let c:=S+p.w*E+n
  10000*Γ.card≤10000*n+10000*c+89000*(n-1)*c:=by
 obtain⟨Q,hQ,hnd,hq⟩:=train₄ hp hi.ne_zero hu hv hh hc
 have hne:Q≠0:=fun hz=>hnd (hz ▸ dvd_zero _)
 obtain⟨h₀,h₁,hz',hx⟩:=box_caps hQ hne
 have he':=(cancel_seed P h₁).trans (Nat.add_le_add hz'.le (Nat.mul_le_mul_left _ he))
 have hn:2≤p.B+3*p.w:=by have:=hp.1;omega
 refine hg.values (Subset.refl _) (cancel_ne hi hv h₁ hnd) (cancel_low hv.le _ _)
  (cancel_degree₄ hu.le h₀ h₁) he' hn hd ?_
 intro z h
 exact cancel_zero h₁ (hz z h)
  (hq.zero hg.injective (hg.degree z h) (hz z h) (hx.trans_le (ht z h)))
end
/- QuartzEdgeFour -/
section
namespace Frame
variable(A:Frame){P:Panel}{d:Exp}{f:Polynomial L}{z:L}
theorem boundary_quartic(hu:jdeg P≤4)(hv:degreeOf 1 P=1)
  (hq:xVar^5∣A.shift P)(hd:d∈(A.move P).support)(hx:d 2=0):
  d 0=4∧d 1=0:=by
 have hh:=A.boundary_order₄ (n:=4) hu hv hq hd hx
 omega
theorem edge_ne₄(hi:Irreducible P)(hu:jdeg P≤4)(hv:degreeOf 1 P=1)
  (hq:xVar^5∣A.shift P):A.edge P≠0:=by
 obtain⟨d,hd,hx⟩:=A.boundary hi hv
 have hb:=A.boundary_quartic hu hv hq hd hx
 have hc:(A.edge P).coeff (d 3)=(A.move P).coeff d:=by
  have hh:d∈A.layer P:=mem_filter.mpr ⟨hd,hx⟩
  rw[edge,Polynomial.finsetSum_coeff,sum_eq_single_of_mem d hh,
   Polynomial.coeff_monomial_same]
  intro e he hne
  obtain⟨he,hy⟩:=mem_filter.mp he
  have hg:=A.boundary_quartic hu hv hq he hy
  apply Polynomial.coeff_monomial_of_ne
  intro heq
  apply hne
  ext i
  fin_cases i
  · exact hg.1.trans hb.1.symm
  · exact hg.2.trans hb.2.symm
  · exact hy.trans hx.symm
  · exact heq.symm
 intro hz
 rw[hz,Polynomial.coeff_zero] at hc
 exact mem_support_iff.mp hd hc.symm
theorem edge_eval₄(hu:jdeg P≤4)(hv:degreeOf 1 P=1)(hq:xVar^5∣A.shift P)
  (u v z:L):eval ![u,v,0,z] (A.move P)=u^4*(A.edge P).eval z:=by
 rw[eval_eq',edge,layer,Polynomial.eval_finsetSum,mul_sum,Finset.sum_filter]
 refine sum_congr rfl fun d hd=> ?_
 rw[Fin.prod_univ_four]
 by_cases hx:d 2=0
 · obtain⟨h₀,h₁⟩:=A.boundary_quartic hu hv hq hd hx
   simp[h₀,h₁,hx,Polynomial.eval_monomial]
   ring
 · simp[hx,zero_pow hx]
theorem edge_miss₄(hu:jdeg P≤4)(hv:degreeOf 1 P=1)(hq:xVar^5∣A.shift P)
  (hf:sample f z P=0)(hh:¬A.hit f z):(A.edge P).eval z=0:=by
 have he:=A.read_sample P f z
 rw[hf,Polynomial.eval_zero,reader,A.edge_eval₄ hu hv hq] at he
 exact(mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hh))
end Frame
end
/- QuartzLossFour -/
section
theorem charge_select{ι β:Type} [Fintype ι](Γ:Finset β)
  (q:ι→ℕ)(R:β→ι→ Prop) [∀z,DecidablePred (R z)] [∀i,DecidablePred fun z=>R z i]
  {m E:ℕ}(hb:∀i,(Γ.filter fun z=>R z i).card≤ if 5≤q i then E else 0):
  (m+1)*(Γ.filter fun z=>m<(univ.filter (R z)).card).card≤(univ.filter fun i=>5≤q i).card*E:=by
 let S:=Γ.filter fun z=>m<(univ.filter (R z)).card
 calc
  _= ∑_∈S,(m+1):=by rw[sum_const,smul_eq_mul,mul_comm]
  _≤ ∑z∈S,(univ.filter (R z)).card:=
   sum_le_sum fun z hz=>(mem_filter.mp hz).2
  _≤ ∑z∈Γ,(univ.filter (R z)).card:=
   sum_le_sum_of_subset (filter_subset ..)
  _= ∑i,(Γ.filter fun z=>R z i).card:=by
   simp only[Finset.card_filter]
   rw[sum_comm]
  _≤ ∑i:ι,if 5≤q i then E else 0:=sum_le_sum fun i _=>hb i
  _=_:=by rw[←sum_filter,sum_const,smul_eq_mul]
variable{A:I→Frame}{P:Panel}{q:I→ℕ}{f:K→ Polynomial L}
  {Γ:Finset K}{E:ℕ}
variable{μ m u:ℕ}
def lost₄(A:I→Frame)(f:Polynomial L)(z:L)(q:I→ℕ):=
 (univ.filter fun i=>5≤q i∧ ¬(A i).hit f z).card
def bad₄(μ:ℕ)(A:I→Frame)(q:I→ℕ)(f:K→ Polynomial L)(Γ:Finset K):=
 Γ.filter fun z=>μ<lost₄ A (f z) (label z) q
theorem bad₄_price(hh:Exact A P q)(hi:Irreducible P)(hu:jdeg P≤4)
  (hv:degreeOf 1 P=1)(he:degreeOf 3 P+4≤E)
  (hf:∀z∈Γ,sample (f z) (label z) P=0):
  (μ+1)*(bad₄ μ A q f Γ).card≤cnt q 5*E:=by
 let R (z:K) (i:I):=5≤q i∧ ¬(A i).hit (f z) (label z)
 have hbound (i:I):(Γ.filter fun z=>R z i).card≤ if 5≤q i then E else 0:=by
  by_cases hq:5≤q i
  · rw[ite_eq_left hq]
    have hc:=(pow_dvd_pow _ hq).trans (hh.vanish i)
    refine le_trans (Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
     ((A i).edge_ne₄ hi hu hv hc) label.injective.injOn ?_)
     (((A i).edge_degree P).trans ((Nat.add_le_add_left hu _).trans he))
    intro z hz
    obtain⟨hz,_,hm⟩:=mem_filter.mp hz
    exact(A i).edge_miss₄ hu hv hc (hf z hz) hm
  · simp[R,hq]
 exact charge_select Γ q R hbound
def boost(q:I→ℕ)(B w m u:ℕ):Scheme:=
 ⟨B,w,fun i=>m+if 5≤q i then u else 0⟩
theorem gain_generic{ι:Type} [Fintype ι](h:ι→ Prop)[DecidablePred h](q:ι→ℕ)
  (m u:ℕ):
  m*(univ.filter h).card+u*(univ.filter fun i=>5≤q i).card =
   (∑i,if h i then m+if 5≤q i then u else 0 else 0) +
    u*(univ.filter fun i=>5≤q i∧ ¬h i).card:=by
 rw[Finset.card_filter,Finset.card_filter,Finset.card_filter,mul_sum,mul_sum,mul_sum,
  ←sum_add_distrib,←sum_add_distrib]
 refine sum_congr rfl fun i _=> ?_
 by_cases hi:h i<;>by_cases hq:5≤q i<;>simp[hi,hq]
theorem gain_arith{x y z a b c:ℕ}(hh:x+y=z+a)(he:b≤x)(hc:a≤c)
  (hd:a≤y):b+(y-c)≤z:=by omega
theorem gain_abstract{ι:Type} [Fintype ι](h:ι→ Prop)[DecidablePred h](q:ι→ℕ)
  (hs:target≤(univ.filter h).card)
  (hl:(univ.filter fun i=>5≤q i∧ ¬h i).card≤μ)(m u:ℕ):
  m*target+u*((univ.filter fun i=>5≤q i).card-μ) ≤
   (∑i,if h i then m+if 5≤q i then u else 0 else 0):=by
 have hh:=gain_generic h q m u
 have he:=Nat.mul_le_mul_left m hs
 have hc:=Nat.mul_le_mul_left u hl
 rw[Nat.mul_sub]
 have hd:=Nat.mul_le_mul_left u
  (card_le_card (show(univ.filter fun i=>5≤q i∧ ¬h i) ⊆
   (univ.filter fun i=>5≤q i) from
   fun _ hi=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1⟩))
 exact gain_arith hh he hc hd
theorem gain_floor{f:Polynomial L}{z:L}(hs:target≤ score A f z)
  (hl:lost₄ A f z q≤μ)(B w m u:ℕ):
  m*target+u*(cnt q 5-μ)≤(boost q B w m u).credit A f z:=
 gain_abstract (fun i=>(A i).hit f z) q hs hl _ _
end
/- QuartzTipFive -/
section
variable{A:I→Frame}{P:Panel}{q:I→ℕ}{f:Polynomial L}{z:L}{μ:ℕ}
theorem Frame.tip_dvd₅(A:Frame)(hv:degreeOf 1 P≤1)(hq:xVar^5∣A.shift P):
  xVar^2∣A.shift (tip P):=by
 have hh:=divide_partial (i:=1) Dp hq
 rw[shift_slope] at hh
 have hu:=divide_partial (i:=0) Dp (divide_x (n:=4) hh)
 rw[shift_shape,flat hv,map_zero,add_zero] at hu
 have ht:=divide_partial (i:=0) Dp (divide_x (n:=3) hu)
 have hm:pderiv 1 (pderiv 0 (pderiv 1 P))=0:=
  pderiv_eq_zero_of_degreeOf_eq_zero (Nat.eq_zero_of_le_zero
   ((degreeOf_pderiv_le ..).trans (slope_low hv).le))
 rw[shift_shape,hm,map_zero,add_zero] at ht
 exact divide_x ht
def strength₄(A:I→Frame)(f:Polynomial L)(z:L)(q:I→ℕ)(i:I):=
 if (A i).hit f z then (if 3≤q i then 1 else 0)+(if 5≤q i then 1 else 0) else 0
theorem strength₄_generic{ι:Type} [Fintype ι](q:ι→ℕ)(h:ι→ Prop)
  [DecidablePred h]:
  (univ.filter fun i=>3≤q i).card+(univ.filter fun i=>5≤q i).card +
  (univ.filter h).card ≤
  (∑i,if h i then (if 3≤q i then 1 else 0)+(if 5≤q i then 1 else 0) else 0) +
  Fintype.card ι+(univ.filter fun i=>5≤q i∧ ¬h i).card:=by
 have ht:Fintype.card ι=(∑_:ι,1:ℕ):=by rw[sum_const,card_univ,smul_eq_mul,mul_one]
 rw[Finset.card_filter,Finset.card_filter,Finset.card_filter,Finset.card_filter,ht,
  ←sum_add_distrib,←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
 refine sum_le_sum fun i _=> ?_
 by_cases hi:h i <;>
  simp only[hi,not_true_eq_false,not_false_eq_true,and_false,and_true,↓reduceIte] <;>
  split_ifs<;>omega
theorem strength₄_sum(A:I→Frame)(f:Polynomial L)(z:L)(q:I→ℕ):
  cnt q 3+cnt q 5+score A f z≤(∑i,strength₄ A f z q i)+sites+lost₄ A f z q:=by
 have he:=strength₄_generic q (fun i=>(A i).hit f z)
 rw[IRSProfile.card_index] at he
 exact he
theorem tip_cap₅(hh:Exact A P q)(ha:Function.Injective fun i=>(A i).α)
  (hf:f.natDegree≤d₀)(hn:sample f z (tip P)≠0)
  (hv:degreeOf 1 P≤1)(hs:target≤ score A f z)(hl:lost₄ A f z q≤μ):
  cnt q 3+cnt q 5≤214920+μ+(ht P-4*d₀):=by
 have hu: ∑i,strength₄ A f z q i≤ht (tip P):=by
  apply degree_floor ha hf hn
  intro i
  by_cases hi:(A i).hit f z
  · refine(A i).contact_at hi ?_
    rw[strength₄,ite_eq_left hi]
    by_cases h₄:5≤q i
    · rw[ite_eq_left (show 3≤q i by omega),ite_eq_left h₄]
      exact(A i).tip_dvd₅ hv ((pow_dvd_pow _ h₄).trans (hh.vanish i))
    · rw[ite_eq_right h₄,add_zero]
      split
      · rename_i h₂
        exact(A i).tip_dvd₃ hv ((pow_dvd_pow _ h₂).trans (hh.vanish i))
      · rw[pow_zero];exact one_dvd _
  · rw[strength₄,ite_eq_right hi,pow_zero];exact one_dvd _
 have he:=strength₄_sum A f z q
 have hm:=hu.trans (tip_ht P)
 unfold d₀ sites target at *
 clear * - hs hl he hm; omega
end
/- QuartzCrown -/
section
def crown(P:Panel):=pderiv 0 (tip P)
variable{P:Panel}
theorem crown_fixed(hu:jdeg P≤4):jdeg (crown P)=0:=by
 have ht:=tip_deg P
 exact Nat.eq_zero_of_le_zero ((jdeg_partial 0 (.inl rfl) (tip P)).trans (by omega))
theorem crown_ht(P:Panel):ht (crown P)≤ht P-4*d₀:=by
 have ht:=tip_ht P
 exact(ht_partial 0 (.inl rfl) (tip P)).trans (by unfold d₀ at *;omega)
theorem crown_ne(hb:degreeOf 0 (slope P)=3):crown P≠0:=by
 have hh:∃d∈(slope P).support,d 0=3:=by
  by_contra! hn
  have hc:degreeOf 0 (slope P)≤2:=by
   refine degreeOf_le_iff.mpr fun d hd=> ?_
   have he:=hn d hd
   have hz:=le_degreeOf_of_mem_support 0 hd
   omega
  omega
 obtain⟨d,hd,h₀⟩:=hh
 let e:=vector 0 (d 1) (d 2) (d 3)
 have he:e+Finsupp.single 0 1+Finsupp.single 0 1+Finsupp.single 0 1=d:=by
  ext i
  fin_cases i<;>simp[e,h₀]
 have h₂:(2:L)≠0:=by
  change ((2:ℕ):L)≠0
  rw[Ne,CharP.cast_eq_zero_iff L K1.p]
  decide
 have h₃:(3:L)≠0:=by
  change ((3:ℕ):L)≠0
  rw[Ne,CharP.cast_eq_zero_iff L K1.p]
  decide
 intro hz
 have hc:(pderiv 0 (pderiv 0 (pderiv 0 (slope P)))).coeff e=0:=by
  change (crown P).coeff e=0
  rw[hz];rfl
 rw[coeff_pderiv,coeff_pderiv,coeff_pderiv,he] at hc
 have hh:e 0=0:=rfl
 norm_num[hh] at hc
 exact mem_support_iff.mp hd ((hc.resolve_right h₂).resolve_right h₃)
namespace Frame
variable(A:Frame)
theorem shift₄{P:Panel}(hv:pderiv 1 (pderiv 1 P)=0):
  pderiv 0 (pderiv 0 (pderiv 0 (pderiv 0 (A.shift P)))) =
   xVar^4*A.shift (pderiv 0 (pderiv 0 (pderiv 0 (pderiv 0 P)))) +
   4*xVar^3*A.shift (pderiv 0 (pderiv 0 (pderiv 0 (pderiv 1 P)))):=by
 have hx:pderiv 0 xVar=0:=by simp[xVar,pderiv_X]
 have hh:pderiv 0 (3:Panel)=0:=by
  have hc:(MvPolynomial.C (3:L):Panel)=3:=map_ofNat _ _
  rw[←hc,pderiv_C]
 rw[A.shift₃ hv,map_add,pderiv_mul,pderiv_pow,hx,pderiv_mul,pderiv_mul,pderiv_pow,hx,hh,
  shift_shape,shift_shape,pderiv_comm 1 0 (pderiv 0 (pderiv 0 P)),
  pderiv_comm 1 0 (pderiv 0 P),pderiv_comm 1 0 P,
  pderiv_comm 1 0 (pderiv 0 (pderiv 1 P)),pderiv_comm 1 0 (pderiv 1 P),hv,
  map_zero,map_zero,map_zero]
 ring
theorem crown_dvd(hv:degreeOf 1 P≤1)(hq:xVar^4∣A.shift P):
  xVar^1∣A.shift (crown P):=by
 have hh:=divide_partial (i:=0) Dp (divide_partial (i:=0) Dp
  (divide_partial (i:=0) Dp (divide_partial (i:=0) Dp hq)))
 rw[A.shift₄ (flat hv)] at hh
 have hu:=(dvd_add_right (dvd_mul_right _ _)).mp hh
 rw[mul_comm (4:Panel),mul_assoc] at hu
 have hc:(4:L)≠0:=by
  change ((4:ℕ):L)≠0
  rw[Ne,CharP.cast_eq_zero_iff L K1.p]
  decide
 refine divide_constant _ hc ?_
 rw[show(MvPolynomial.C (4:L):Panel)=4 from map_ofNat _ _]
 exact divide_cancel (m:=3) hu
end Frame
theorem crown_cap{A:I→Frame}{q:I→ℕ}{f:Polynomial L}{z:L}
  (hh:Exact A P q)(ha:Function.Injective fun i=>(A i).α)
  (hf:f.natDegree≤d₀)(hn:sample f z (crown P)≠0)
  (hu:jdeg P≤4)(hv:degreeOf 1 P≤1):
  cnt q 4≤ht P-4*d₀:=by
 refine le_trans ?_ (crown_ht P)
 unfold cnt
 rw[Finset.card_filter]
 apply degree_floor ha hf hn
 intro i
 split
 · rename_i hi
   exact(A i).contact_fixed ((A i).crown_dvd hv
    ((pow_dvd_pow _ hi).trans (hh.vanish i))) (crown_fixed hu)
 · rw[pow_zero]
   exact one_dvd _
end
/- QuartzAxisTri -/
section
variable{P:Panel}{A:Frame}
theorem sample_affine(hu:degreeOf 0 P≤1)(hv:degreeOf 1 P=0)
  (f:Polynomial L)(z:L):
  sample f z P=sample 0 z P+f*sample 0 z (pderiv 0 P):=by
 rw[P.as_sum,map_sum,map_sum,map_sum,map_sum,mul_sum,←sum_add_distrib]
 refine sum_congr rfl fun d hd=> ?_
 have h₀:=(le_degreeOf_of_mem_support 0 hd).trans hu
 have h₁:=Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 hd).trans hv.le)
 rw[pderiv_monomial,sample,sample,insert_monomial,insert_monomial,insert_monomial]
 rcases show d 0=0∨d 0=1 by omega with e|e<;>simp[e,h₁]
 ring
theorem tip_low(hv:degreeOf 1 P≤1):degreeOf 1 (tip P)=0:=
 Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le ..).trans
  ((degreeOf_pderiv_le ..).trans (slope_low hv).le))
theorem tip_affine(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)(f:Polynomial L)(z:L):
  sample f z (tip P)=sample 0 z (tip P)+f*sample 0 z (crown P):=
 sample_affine ((degree0 _).trans ((tip_deg P).trans (by omega))) (tip_low hv) _ _
def triangleRow(P:Panel)(u:L→ Polynomial L)(a b c:L):Polynomial L:=
 Polynomial.C (b-c)*(sample (u a) a (tip P)*sample 0 b (crown P)*sample 0 c (crown P))
def triangle(P:Panel)(a b c:L):Polynomial L:=
 triangleRow P 0 a b c+triangleRow P 0 b c a+triangleRow P 0 c a b
theorem triangle_change(A:Frame)(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)(a b c:L):
  triangle P a b c=triangleRow P (Polynomial.C ∘ A.c) a b c +
   triangleRow P (Polynomial.C ∘ A.c) b c a+triangleRow P (Polynomial.C ∘ A.c) c a b:=by
 simp only[triangle,triangleRow,Function.comp_apply,Pi.zero_apply ]
 rw[tip_affine hu hv (Polynomial.C _),tip_affine hu hv (Polynomial.C _),
  tip_affine hu hv (Polynomial.C _)]
 simp only[Frame.c,map_sub,map_add,map_mul]
 ring
theorem triangle_row_degree(P:Panel)(a b c:L):
  (triangleRow P 0 a b c).natDegree≤d₀+3*(ht P-4*d₀):=by
 refine(Polynomial.natDegree_C_mul_le ..).trans (Polynomial.natDegree_mul_le.trans ?_)
 refine(Nat.add_le_add (Polynomial.natDegree_mul_le.trans
  (Nat.add_le_add (sample_degree (f:=0) (by simp) a _) (sample_degree (f:=0) (by simp) b _)))
  (sample_degree (f:=0) (by simp) c _)).trans ?_
 have hc:=crown_ht P
 have ht:=tip_ht P
 unfold d₀ at *
 omega
theorem triangle_degree(P:Panel)(a b c:L):
  (triangle P a b c).natDegree≤d₀+3*(ht P-4*d₀):=
 Polynomial.natDegree_add_le_of_degree_le
  (Polynomial.natDegree_add_le_of_degree_le (triangle_row_degree ..)
   (triangle_row_degree ..)) (triangle_row_degree ..)
end
/- QuartzAxisCount -/
section
variable{P:Panel}{A:I→Frame}{q:I→ℕ}
def tripleOrder(n:ℕ):=((if 3≤n then 1 else 0)+(if 5≤n then 1 else 0)) +
 (if 4≤n then 1 else 0)+(if 4≤n then 1 else 0)
theorem Frame.triangle_local(A:Frame){n:ℕ}(hq:xVar^n∣A.shift P)
  (hu:jdeg P≤4)(hv:degreeOf 1 P≤1)(a b c:L):
  (Polynomial.X-Polynomial.C A.α)^(tripleOrder n) ∣
   triangleRow P (Polynomial.C ∘ A.c) a b c:=by
 have h₁:xVar^((if 3≤n then 1 else 0)+(if 5≤n then 1 else 0))∣A.shift (tip P):=by
  by_cases hh:5≤n
  · rw[ite_eq_left (show 3≤n by omega),ite_eq_left hh]
    exact A.tip_dvd₅ hv ((pow_dvd_pow _ hh).trans hq)
  rw[ite_eq_right hh,add_zero]
  split
  · rename_i ht
    exact A.tip_dvd₃ hv ((pow_dvd_pow _ ht).trans hq)
  · rw[pow_zero];exact one_dvd _
 have h₂:xVar^(if 4≤n then 1 else 0)∣A.shift (crown P):=by
  split
  · rename_i ht
    exact A.crown_dvd hv ((pow_dvd_pow _ ht).trans hq)
  · rw[pow_zero];exact one_dvd _
 rw[tripleOrder,pow_add,pow_add]
 refine dvd_mul_of_dvd_right (mul_dvd_mul (mul_dvd_mul ?_ ?_) ?_) _
 · exact A.contact_at Polynomial.eval_C h₁
 · exact A.contact_fixed h₂ (crown_fixed hu)
 · exact A.contact_fixed h₂ (crown_fixed hu)
theorem triangle_sum(q:I→ℕ):
  ∑i,tripleOrder (q i)=cnt q 3+cnt q 5+cnt q 4+cnt q 4:=by
 unfold tripleOrder cnt
 rw[sum_add_distrib,sum_add_distrib,sum_add_distrib]
 simp only[Finset.card_filter]
theorem divisibility_bound{R:Polynomial L}(ha:Function.Injective fun i=>(A i).α)
  (hn:R≠0)(m:I→ℕ)
  (hm:∀i,(Polynomial.X-Polynomial.C (A i).α)^(m i)∣R):
  ∑i,m i≤R.natDegree:=by
 let b (i:I):=(Polynomial.X-Polynomial.C (A i).α)^m i
 have hd:(∏i,b i)∣R:=
  Fintype.prod_dvd_of_coprime (fun i j hij=>
   (Polynomial.pairwise_coprime_X_sub_C ha hij).pow) hm
 have hd':=Polynomial.natDegree_le_of_dvd hd hn
 rw[Polynomial.natDegree_prod_of_monic _ _ (fun i _=>(Polynomial.monic_X_sub_C _).pow _)] at hd'
 simpa only[b,Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one] using hd'
theorem triangle_bound(hh:Exact A P q)(ha:Function.Injective fun i=>(A i).α)
  (hu:jdeg P≤4)(hv:degreeOf 1 P≤1){a b c:L}
  (hn:triangle P a b c≠0):
  cnt q 3+cnt q 5+cnt q 4+cnt q 4≤d₀+3*(ht P-4*d₀):=by
 rw[←triangle_sum]
 refine(divisibility_bound ha hn _ ?_).trans (triangle_degree ..)
 intro i
 rw[triangle_change (A i) hu hv]
 have ht:=(A i).triangle_local (hh.vanish i) hu hv
 exact dvd_add (dvd_add (ht ..) (ht ..)) (ht ..)
end
end Pressure
end Quartz72
end
/- QuartzWideNumbers -/
noncomputable section
namespace Quartz72
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
namespace Pressure
namespace Wide
def depth:ℕ:=76*target
theorem area_large:area 103 25 76=56901 :=Kq
theorem area₂:area 99 24 74=52075 :=Kq
theorem area₃:area 99 24 73=50525 :=Kq
theorem area₄:area 99 24 72=49000 :=Kq
theorem area₅:area 99 24 71=47500 :=Kq
theorem depth_large:layers 103 25 depth=14324810604 :=Kq
theorem depth_small:layers 99 24 (depth-4*d₀)=12738926250 :=Kq
theorem cols_small:cols 97 24=2150 :=Kq
end Wide
end Pressure
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
namespace Pressure
/- QuartzWideShape -/
section
namespace Wide
def plan:Scheme:=⟨103,25,fun _=>76⟩
theorem slide{B w L x:ℕ}(h:x+d₀*B≤L):
  layers B w (L-x)+cols B w*x=layers B w L:=by
 rw[layers,layers,cols,sum_mul,←sum_add_distrib]
 refine sum_congr rfl fun i hi=> ?_
 rw[←Nat.left_distrib]
 have hu:i≤B:=Nat.le_of_lt_succ (mem_range.mp hi)
 have hd:=Nat.mul_le_mul_left d₀ hu
 exact congrArg (fun r=>(min i w+1)*r) (by omega:L-x-d₀*i+x=L-d₀*i)
theorem depth_linear{x:ℕ}(hx:x≤268700):
  layers 99 24 (depth-(4*d₀+x))+2156*x≤12738926250:=by
 have he:=slide (B:=97) (w:=24) (L:=depth-4*d₀)
  (x:=x) (by unfold depth target d₀;omega)
 rw[cols_small,Nat.sub_sub] at he
 rw[←depth_small]
 have cut (y:ℕ):layers 99 24 y=layers 97 24 y +
   25*(y-d₀*98)+25*(y-d₀*99):=by
  unfold layers
  rw[sum_range_succ,sum_range_succ]
  rfl
 rw[cut,cut (depth-4*d₀)]
 unfold depth target d₀ at *
 omega
end Wide
end
/- QuartzAxisLayer -/
section
namespace Axis
variable{B w L₀ e x y H:ℕ}
theorem linear(h:d₀*B≤L₀):
  layers B w L₀+d₀*weights B w=cols B w*L₀:=by
 rw[layers,cols,weights,mul_sum,sum_mul,←sum_add_distrib]
 refine sum_congr rfl fun i hi=> ?_
 have hi':=(Nat.mul_le_mul_left d₀ (show i≤B from
  Nat.le_of_lt_succ (mem_range.mp hi))).trans h
 rw[←Nat.mul_assoc d₀,Nat.mul_comm (d₀*i),←Nat.left_distrib,Nat.sub_add_cancel hi']
theorem strip(h:d₀*B≤L₀)(he:e≤d₀):
  layers B w (L₀-e)+cols B w*e≤layers B w L₀+(w+1)*e:=by
 cases B with
 | zero=>
  simp only[layers,cols,zero_add,sum_range_one,min_eq_left (Nat.zero_le _),Nat.mul_zero,
   Nat.sub_zero,Nat.one_mul]
  exact Nat.add_le_add (Nat.sub_le ..) (Nat.le_mul_of_pos_left e (Nat.succ_pos _))
 | succ B=>
  have hs:=Wide.slide (w:=w) (B:=B) (x:=e) (L:=L₀)
   (by rw[Nat.mul_succ] at h;omega)
  have hb:=Nat.mul_le_mul_right e (Nat.add_le_add_right (min_le_right (B+1) w) 1)
  have hl:=Nat.mul_le_mul_left (min (B+1) w+1)
   (Nat.sub_le_sub_right (Nat.sub_le L₀ e) (d₀*(B+1)))
  unfold layers cols at *
  rw[sum_range_succ _ (B+1),sum_range_succ _ (B+1),sum_range_succ _ (B+1),Nat.add_mul _ _ e]
  omega
theorem cut(hb:4≤B)(hw:1≤w)(hd:d₀*B+x≤L₀)(hy:y≤d₀)
  (hh:4*d₀+x+y≤H):
  layers (B-4) (w-1) (L₀-H)+d₀*weights (B-4) (w-1) +
    cols (B-4) (w-1)*(4*d₀+x+y)≤cols (B-4) (w-1)*L₀+w*y:=by
 have hh':4*d₀+x≤L₀:=by unfold d₀ at *;omega
 have hd':d₀*(B-4)≤L₀-(4*d₀+x):=by
  rw[Nat.mul_sub]
  unfold d₀ at *
  omega
 have h₁:=strip (w:=w-1) hd' hy
 have h₂:=linear (w:=w-1) hd'
 have h₃:layers (B-4) (w-1) (L₀-H)≤layers (B-4) (w-1) (L₀-(4*d₀+x)-y):=by
  rw[Nat.sub_sub]
  exact layers_mono (Nat.sub_le_sub_left hh _)
 have he:cols (B-4) (w-1)*(L₀-(4*d₀+x))+cols (B-4) (w-1)*(4*d₀+x) =
   cols (B-4) (w-1)*L₀:=by rw[←Nat.left_distrib,Nat.sub_add_cancel hh']
 rw[Nat.sub_add_cancel hw] at h₁
 rw[Nat.mul_add _ _ y]
 omega
end Axis
end
end Pressure
end
end Quartz72
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzAxisPlate -/
noncomputable section
namespace Quartz72
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
section
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
namespace Pressure
namespace Axis
section
structure Plate where
 B:ℕ
 w:ℕ
 m:ℕ
 u:ℕ
 s:ℕ
 μ:ℕ
 lo:ℕ
 hi:ℕ
 C:ℕ
 H:ℕ
 c:ℕ
 t:ℕ
 f:ℕ
 e:ℕ
 F:ℕ
 v:ℕ
 y:ℕ
 p:ℕ
namespace Plate
variable(d:Plate)
def plan(q:I→ℕ):=boost q d.B d.w d.m d.u
def depth(k:ℕ):=d.m*target+d.u*(k-d.μ)
def jet:=d.B+3*d.w
def dropped:=(d.hi+d.μ)/(d.μ+1)
def total(k:ℕ):=sites*d.f+k*d.e
def small(k:ℕ):=sites*d.F+k*d.p
def Safe:Prop:=
 4≤d.B∧d.B≤200∧1≤d.w∧1≤d.s∧5≤d.u∧d.jet≤448 ∧
 d.f+d.e+d.F+d.p≤10000000 ∧
 (10000+89000*(d.jet-1))*(d.s+d.w)+10000*d.dropped≤10000*391970
def Match:Prop:=
 cols d.B d.w=d.C∧weights d.B d.w=d.H ∧
 cols (d.B-4) (d.w-1)=d.c∧weights (d.B-4) (d.w-1)=d.t ∧
 area d.B d.w d.m=d.f∧area d.B d.w (d.m+d.u)=d.f+d.e ∧
 area (d.B-4) (d.w-1) (d.m-2)=d.F ∧
 area (d.B-4) (d.w-1) (d.m-3)+d.v=d.F ∧
 area (d.B-4) (d.w-1) (d.m-4)+d.v+d.y=d.F ∧
 area (d.B-4) (d.w-1) (d.m+d.u-5)+d.v+d.y=d.F+d.p
def Budget(r a b k x δ h:ℕ):Prop:=
 d.s*(d.total k+d₀*d.H)+r*(d.c*h+d.w*(2*δ+(d₀*d.B+x-h))+a*d.v+b*d.y)+1000000 ≤
 d.s*(d.C*h)+r*(d.small k+d₀*d.t+d.c*(4*d₀+x+δ))
def Valid:Prop:=
 ∀(a b k x δ h:ℕ),
  d.lo≤k→k≤d.hi→a≤ sites→a+k≤214920+d.μ+x →
  b≤x+δ→a+k+2*b≤d₀+3*x+2*δ→x≤131073+k →
  (δ=0∨x=131073+k)→(325<k∨b≤100000∨136000≤x+δ)→d.m*target+d.u*k≤h+d.u*d.μ →
  d₀*d.B≤h∧d₀*d.B+x≤h+d₀∧d.Budget d.s a b k x δ h∧d.Budget (d.s-1) a b k x δ h
theorem fee_at(hm:d.Match)(i:ℕ):
  area d.B d.w (d.m+if 5≤ i then d.u else 0)=d.f+if 5≤ i then d.e else 0:=by
 split
 · exact hm.2.2.2.2.2.1
 · simp only[Nat.add_zero,hm.2.2.2.2.1]
theorem sub_at(hm:d.Match){i:ℕ}(hi:i≤5):
  d.F+(if 5≤ i then d.p else 0) ≤
   area (d.B-4) (d.w-1) (d.m+(if 5≤ i then d.u else 0)-i) +
   (if 3≤ i then d.v else 0)+(if 4≤ i then d.y else 0):=by
 obtain⟨_,_,_,_,_,_,h₂,h₃,h₄,h₅⟩:=hm
 by_cases h:i≤2
 · simp only[ite_eq_right (show ¬5≤ i by omega),
    ite_eq_right (show ¬3≤ i by omega),ite_eq_right (show ¬4≤ i by omega),
    Nat.add_zero,←h₂]
   exact Plan.area_mono (Nat.sub_le_sub_left h _)
 rcases show i=3∨i=4∨i=5 by omega with rfl|rfl|rfl
 · simpa using h₃.ge
 · simpa using h₄.ge
 · simpa using h₅.ge
theorem max_at(hs:d.Safe)(hm:d.Match){i:ℕ}(hi:i≤5):
  area d.B d.w (d.m+if 5≤ i then d.u else 0) +
   area (d.B-4) (d.w-1) (d.m+(if 5≤ i then d.u else 0)-i)≤10000000:=by
 have hu:=hs.2.2.2.2.1
 have hb:=hs.2.2.2.2.2.2.1
 have hh:=hm.2.2.2.2.2.2.2.2.2
 rw[d.fee_at hm]
 have hd:d.m+(if 5≤ i then d.u else 0)-i≤d.m+d.u-5:=by
  split<;>omega
 have ht:=Plan.area_mono (B:=d.B-4) (w:=d.w-1) hd
 exact(Nat.add_le_add (show d.f+(if 5≤ i then d.e else 0)≤d.f+d.e by split<;>omega) ht).trans (by omega)
end Plate
end
namespace Plate
section
variable(d:Plate)
/- QuartzAxisFee -/
section
theorem fee(hm:d.Match)(q:I→ℕ):
  (d.plan q).fullFee=d.total (cnt q 5):=by
 simp only[Scheme.fullFee,plan,boost,d.fee_at hm,sum_add_distrib,
  ←sum_filter,sum_const,smul_eq_mul,card_univ,IRSProfile.card_index]
 rfl
theorem sum_abstract{ι:Type} [Fintype ι](f g:ι→ℕ){M:ℕ}
  (h:∀i,f i+g i≤M):(∑i,f i)+(∑i,g i)≤Fintype.card ι*M:=by
 rw[←sum_add_distrib]
 refine(sum_le_sum (s:=univ) (fun i _=>h i)).trans ?_
 rw[sum_const,smul_eq_mul,card_univ]
theorem sum_generic{ι:Type} [Fintype ι](hi:Fintype.card ι=262144)(hs:d.Safe)(hm:d.Match){q:ι→ℕ}(hq:∀i,q i≤5):
  (∑i,area d.B d.w (d.m+if 5≤q i then d.u else 0)) +
  (∑i,area (d.B-4) (d.w-1) (d.m+(if 5≤q i then d.u else 0)-q i)) ≤
   262144*10000000:=by
 rw[←hi]
 exact sum_abstract _ _ (fun i=>d.max_at hs hm (hq i))
theorem sum_bound(hs:d.Safe)(hm:d.Match){q:I→ℕ}(hq:∀i,q i≤5):
  (d.plan q).fullFee+(d.plan q).subFee q≤262144*10000000:=by
 simp only[Scheme.fullFee,Scheme.subFee,plan,boost]
 exact d.sum_generic (by rw[IRSProfile.card_index]) hs hm hq
theorem fee_generic{ι:Type} [Fintype ι](hi:Fintype.card ι=sites)(hm:d.Match){q:ι→ℕ}
  (hq:∀i,q i≤5):
  sites*d.F+(univ.filter fun i=>5≤q i).card*d.p ≤
   (∑i,area (d.B-4) (d.w-1) (d.m+(if 5≤q i then d.u else 0)-q i)) +
   (univ.filter fun i=>3≤q i).card*d.v +
   (univ.filter fun i=>4≤q i).card*d.y:=by
 have hh:=sum_le_sum (s:=univ) fun i _=>d.sub_at hm (hq i)
 simp only[sum_add_distrib,←sum_filter,sum_const,smul_eq_mul,card_univ] at hh
 rw[hi] at hh
 exact hh
theorem fee_small(hm:d.Match){q:I→ℕ}(hq:∀i,q i≤5):
  d.small (cnt q 5)≤(d.plan q).subFee q+cnt q 3*d.v+cnt q 4*d.y:=by
 simp only[small,cnt,Scheme.subFee,plan,boost]
 exact d.fee_generic (by rw[IRSProfile.card_index]) hm hq
theorem trim{a b k H μ:ℕ}(ha:a≤ sites)(hb:b≤ sites)
  (hc:a+k≤214920+μ+H)(hd:a+k+b+b≤d₀+3*H)(hf:b≤H):
  ∃x δ:ℕ,x+δ≤H∧δ≤d₀ ∧
   a+k≤214920+μ+x∧b≤x+δ∧a+k+2*b≤d₀+3*x+2*δ∧x≤131073+k ∧
   (δ=0∨x=131073+k)∧min H 136000≤x+δ:=by
 unfold sites d₀ at *
 by_cases he:H≤131073+k
 · exact⟨H,0,by clear * - hc hd hf he; omega⟩
 · exact⟨131073+k,max b (min H 136000)-(131073+k),by clear * - ha hb hf he; omega⟩
end
/- QuartzAxisCheck -/
section
namespace Relax
theorem layer_floor(b w h:ℕ):
  cols b w*h≤layers b w h+d₀*weights b w:=by
 rw[layers,cols,weights,mul_sum,sum_mul,←sum_add_distrib]
 refine sum_le_sum fun i _=> ?_
 rw[←Nat.mul_assoc d₀,Nat.mul_comm (d₀*i),←Nat.left_distrib]
 exact Nat.mul_le_mul_left _ (by omega)
theorem column_exact{i h H:ℕ}(w:ℕ)(hh:d₀*i+H≤h):
  (min i w+1)*(h-H-d₀*i)+d₀*(i*(min i w+1))+(min i w+1)*H =
   (min i w+1)*h:=by
 rw[←Nat.mul_assoc d₀,Nat.mul_comm (d₀*i),←Nat.left_distrib,←Nat.left_distrib]
 congr 1
 omega
theorem column_top(b w h H:ℕ):
  (min b w+1)*(h-H-d₀*b)+d₀*(b*(min b w+1))+(min b w+1)*H ≤
   (min b w+1)*h+(w+1)*(d₀*b+H-h):=by
 rw[←Nat.mul_assoc d₀,Nat.mul_comm (d₀*b),←Nat.left_distrib,←Nat.left_distrib]
 have he:h-H-d₀*b+d₀*b+H=h+(d₀*b+H-h):=by omega
 rw[he,mul_add]
 exact Nat.add_le_add_left
  (Nat.mul_le_mul_right _ (Nat.add_le_add_right (min_le_right b w) _)) _
theorem layer_ceiling_one{b w h H:ℕ}(hh:d₀*b+H≤h+d₀):
  layers b w (h-H)+d₀*weights b w+cols b w*H ≤
   cols b w*h+(w+1)*(d₀*b+H-h):=by
 rw[layers,cols,weights,mul_sum,sum_mul,sum_mul,
  ←sum_add_distrib,←sum_add_distrib,sum_range_succ,sum_range_succ]
 conv_rhs=>rw[add_assoc]
 refine Nat.add_le_add (le_of_eq (sum_congr rfl fun i hi=>column_exact w ?_))
  (column_top ..)
 have hi':=Nat.mul_le_mul_left d₀ (mem_range.mp hi)
 rw[Nat.mul_succ] at hi'
 omega
/-- A second terminal column can be short when the requested height is small.
Its exact deficit is the excess of the first deficit over one degree step. -/
theorem layer_ceiling{b w h H:ℕ}(hh:d₀*b+H≤h+d₀+d₀):
  layers b w (h-H)+d₀*weights b w+cols b w*H ≤
   cols b w*h+(w+1)*((d₀*b+H-h)+(d₀*b+H-h-d₀)):=by
 cases b with
 | zero=>
  have ht:=column_top 0 w h H
  have ha:=Nat.zero_le ((w+1)*(d₀*0+H-h-d₀))
  simp only[layers,cols,weights,sum_range_succ,sum_range_zero,zero_add]
  linarith only[ht,ha]
 | succ b=>
  have hc:d₀*b+H≤h+d₀:=by
   rw[Nat.mul_succ] at hh
   omega
  have hl:=layer_ceiling_one (w:=w) hc
  have ht:=column_top (b+1) w h H
  have hs:d₀*(b+1)+H-h-d₀=d₀*b+H-h:=by
   rw[Nat.mul_succ]
   omega
  rw[hs]
  simp only[layers,cols,weights,sum_range_succ] at hl ⊢
  linarith only[hl,ht]
theorem layers_cut{b w h x H:ℕ}(hb:4≤b)(hw:1≤w)
  (hh:d₀*b+x≤h+d₀+d₀)(hx:4*d₀+x≤H):
  layers (b-4) (w-1) (h-H)+d₀*weights (b-4) (w-1) +
   cols (b-4) (w-1)*(4*d₀+x) ≤
    cols (b-4) (w-1)*h+w*((d₀*b+x-h)+(d₀*b+x-h-d₀)):=by
 have he:d₀*(b-4)+(4*d₀+x)=d₀*b+x:=by
  rw[←add_assoc,Nat.mul_comm 4,←Nat.mul_add,Nat.sub_add_cancel hb]
 have hl:=layer_ceiling (w:=w-1) (show d₀*(b-4)+(4*d₀+x)≤h+d₀+d₀ by rwa[he])
 rw[Nat.sub_add_cancel hw,he] at hl
 exact(Nat.add_le_add_right (Nat.add_le_add_right
  (layers_mono (Nat.sub_le_sub_left hx _)) _) _).trans hl
end Relax
theorem interior(hs:d.Safe)(hm:d.Match)
  {q:I→ℕ}(hq:∀i,q i≤5){H x δ h r:ℕ}
  (hd0:d₀*d.B≤h)(hd:d₀*d.B+x≤h+d₀)(hy:δ≤d₀)(hh:4*d₀+x+δ≤H)
  (hb:d.Budget r (cnt q 3) (cnt q 4) (cnt q 5) x δ h):
  d.s*(d.plan q).fullFee+r*layers (d.B-4) (d.w-1) (h-H)+1000000 ≤
  d.s*layers d.B d.w h+r*(d.plan q).subFee q:=by
 have hcut:=Relax.layers_cut hs.1 hs.2.2.1
  (show d₀*d.B+(x+δ)≤h+d₀+d₀ by omega) (show 4*d₀+(x+δ)≤H by omega)
 have hoff:(d₀*d.B+(x+δ)-h)+(d₀*d.B+(x+δ)-h-d₀)≤2*δ+(d₀*d.B+x-h):=by clear * - hd hy; omega
 have hc:=hcut.trans (Nat.add_le_add_left (Nat.mul_le_mul_left d.w hoff) _)
 rw[←Nat.add_assoc (4*d₀) x δ] at hc
 rw[hm.2.2.1,hm.2.2.2.1] at hc
 have hl:=linear (w:=d.w) hd0
 rw[hm.1,hm.2.1] at hl
 have hm':=d.fee_small hm hq
 rw[d.fee hm]
 unfold Budget at hb
 linarith only[hb,Nat.mul_le_mul_left r hc,Nat.mul_le_mul_left r hm',
  congrArg (d.s * ·) hl]
theorem combine{s E e L M F G B:ℕ}(hs:1≤ s)(hE:2130706434≤E)
  (he:e≤E)(hb:B≤200)(hf:F+G≤262144*10000000)
  (h₀:s*F+s*M+1000000≤ s*L+s*G)
  (h₁:s*F+(s-1)*M+1000000≤ s*L+(s-1)*G):
  (s*E-e)*M+(s*E+B)*F<s*E*L+(s*E-e-B)*G:=by
 have h₂:e≤ s*E:=he.trans (Nat.le_mul_of_pos_left E hs)
 have h₃:(s*E-e)*G≤(s*E-e-B)*G+B*G:=by
  rw[Nat.sub_mul (s*E-e) B G]
  omega
 have h₄:B*(F+G)<1000000*E:=
  (Nat.mul_le_mul hb hf).trans_lt (by omega)
 have h₅:=Nat.mul_le_mul_left (E-e) h₀
 have h₆:=Nat.mul_le_mul_left e h₁
 zify [hs,h₂,he] at h₅ h₆ h₃ h₄ ⊢
 linarith only[h₃,h₄,h₅,h₆]
theorem rate{E n s w m D R:ℕ}(hE:2130706434≤E)(hn:n≤448)
  (hc:(10000+89000*(n-1))*(s+w)+10000*m≤10000*391970)
  (hd:D≤ m*E)
  (hr:10000*R≤10000*n+10000*(s*E+w*E+n)+89000*(n-1)*(s*E+w*E+n)):
  D+R≤391972*E:=by
 have hl:=Nat.mul_le_mul_right E hc
 have hx:=Nat.mul_le_mul
  (show 10000+89000*(n-1)≤10000+89000*450 by omega) hn
 linarith only[hl,hr,hx,hn,hd,hE]
theorem rebate(a b:ℕ):a≤a-b+b:=by omega
theorem budget{q:I→ℕ}{E e H:ℕ}(hs:d.Safe)(hm:d.Match)(hv:d.Valid)
  (hq:∀i,q i≤5)(hl:d.lo≤cnt q 5)(hh:cnt q 5≤d.hi)
  (hE:2130706434≤E)(he:e≤E)(hH:4*d₀≤H)
  (hc:cnt q 3+cnt q 5≤214920+d.μ+(H-4*d₀))
  (ha:cnt q 3+cnt q 5+cnt q 4+cnt q 4≤d₀+3*(H-4*d₀))
  (hb:cnt q 4≤H-4*d₀)
  (hsplit:325<cnt q 5∨cnt q 4≤100000∨136000≤H-4*d₀):
  let h:=d.depth (cnt q 5)
  (d.s*E-e)*layers (d.B-4) (d.w-1) (h-H)+(d.s*E+d.B)*(d.plan q).fullFee <
   d.s*E*layers d.B d.w h+(d.s*E-e-d.B)*(d.plan q).subFee q:=by
 obtain⟨x,δ,hx,hδ,hh₁,hh₂,hh₃,hh₄,hh₅,hh₆⟩:=trim (cnt_le ..) (cnt_le ..) hc ha hb
 have hh':4*d₀+x+δ≤H:=by
  rw[Nat.add_assoc]
  exact(Nat.add_le_add (le_refl _) hx).trans (Nat.add_sub_of_le hH).le
 have he':d.m*target+d.u*cnt q 5≤d.depth (cnt q 5)+d.u*d.μ:=by
  unfold depth
  rw[Nat.mul_sub,Nat.add_assoc]
  exact Nat.add_le_add_left (rebate _ _) _
 obtain⟨hd0,hd,h₁,h₂⟩:=hv _ _ _ _ _ _ hl hh (cnt_le ..) hh₁ hh₂ hh₃ hh₄ hh₅ (by
  rcases hsplit with k | b | t
  · exact .inl k
  · exact .inr (.inl b)
  · exact .inr (.inr ((le_min t le_rfl).trans hh₆))) he'
 exact combine hs.2.2.2.1 hE he hs.2.1 (d.sum_bound hs hm hq)
  (d.interior hs hm hq hd0 hd hδ hh' h₁) (d.interior hs hm hq hd0 hd hδ hh' h₂)
end
end
/- QuartzAxisPrice -/
section
variable(d:Plate){A:I→Frame}{P:Panel}{q:I→ℕ}
 {f:K→ Polynomial L}{Γ:Finset K}{E:ℕ}
theorem gap{k:ℕ}(hk:k≤d.hi):k≤(d.μ+1)*d.dropped:=by
 have hh:=Nat.div_add_mod (d.hi+d.μ) (d.μ+1)
 have ht:(d.hi+d.μ)%(d.μ+1)<d.μ+1:=Nat.mod_lt (d.hi+d.μ) (Nat.succ_pos d.μ)
 unfold dropped
 omega
theorem discard(hh:Exact A P q)(hi:Irreducible P)(hu:jdeg P≤4)
  (hv:degreeOf 1 P=1)(he:degreeOf 3 P+4≤E)
  (hf:Solves f Γ P)(hk:cnt q 5≤d.hi):
  (bad₄ d.μ A q f Γ).card≤d.dropped*E:=by
 apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos d.μ)
 rw[←Nat.mul_assoc]
 exact(bad₄_price hh hi hu hv he hf).trans (Nat.mul_le_mul_right E (d.gap hk))
theorem simple(hs:d.Safe){D:ℕ}(hd:D≤d.dropped*E)(hE:2130706434≤E)
  (hg:GridData A f Γ)(hn:P≠0)(hv:degreeOf 1 P=0)
  (hu:jdeg P≤2)(he:degreeOf 3 P≤E)(hf:Solves f Γ P):
  D+Γ.card≤391972*E:=by
 refine rate hE hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.2 hd ?_
 have hn':2≤d.jet:=by
  have:=hs.1
  unfold jet
  omega
 have hw:E≤d.s*E+d.w*E:=
  (Nat.le_mul_of_pos_left _ hs.2.2.2.1).trans (Nat.le_add_right ..)
 have hc:=hg.values (Subset.refl _) hn hv ((degree0 _).trans hu) he
  (by decide) (by decide) hf
 exact hc.trans (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hn')
  (Nat.mul_le_mul_left _ (Nat.add_le_add hw hn'))) (Nat.mul_le_mul
   (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hn' _)) (Nat.add_le_add hw hn')))
theorem retained(hs:d.Safe)(hm:d.Match)(hv':d.Valid)
  (hq:∀i,q i≤5)(hl:d.lo≤cnt q 5)(hk:cnt q 5≤d.hi)
  (hE:2130706434≤E)(he:degreeOf 3 P+4≤E)
  (hg:GridData A f Γ)(hh:Exact A P q)(hi:Irreducible P)
  (hu:jdeg P=4)(hv:degreeOf 1 P=1)(hb:degreeOf 0 (slope P)=3)
  (hf:Solves f Γ P)(ha:cnt q 3+cnt q 5+cnt q 4+cnt q 4≤d₀+3*(ht P-4*d₀))
  (hsplit:325<cnt q 5∨cnt q 4≤100000∨136000≤ht P-4*d₀)
  (ht:∀z∈Γ,lost₄ A (f z) (label z) q≤d.μ)
  {D:ℕ}(hd:D≤d.dropped*E):
  D+Γ.card≤391972*E:=by
 have hs':degreeOf 3 (tip P)≤E:=
  (degreeOf_pderiv_le ..).trans ((degreeOf_pderiv_le ..).trans ((slope_seed P).trans (by omega)))
 by_cases h₁:Solves f Γ (crown P)
 · exact d.simple hs hd hE hg (crown_ne hb)
    (Nat.eq_zero_of_le_zero ((degree1 _).trans (crown_fixed hu.le).le))
    ((crown_fixed hu.le).le.trans (by decide)) ((degreeOf_pderiv_le ..).trans hs') h₁
 by_cases h₂:Solves f Γ (tip P)
 · have hn:tip P≠0:=fun hz=>crown_ne hb (by rw[crown,hz,map_zero])
   exact d.simple hs hd hE hg hn (tip_low hv.le)
    ((tip_deg P).trans (by omega)) hs' h₂
 unfold Solves at h₁ h₂
 push Not at h₁ h₂
 obtain⟨z,hz,h₁⟩:=h₁
 obtain⟨y,hy,h₂⟩:=h₂
 have hc:=tip_cap₅ hh hg.injective (hg.degree y hy) h₂ hv.le (hg.hits y hy) (ht y hy)
 have hl':=crown_cap hh hg.injective (hg.degree z hz) h₁ hu.le hv.le
 have hm':=d.budget hs hm hv' hq hl hk hE (show degreeOf 3 P≤E by omega)
  (quartic_ht hu) hc ha hl' hsplit
 apply rate hE hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.2 hd
 exact hg.reach hi hu hv hh hf (by omega:degreeOf 3 P≤E)
  (p:=d.plan q) ⟨hs.1,hs.2.2.1⟩ hs.2.2.2.2.2.1
  (fun z hz=>gain_floor (hg.hits z hz) (ht z hz) d.B d.w d.m d.u) hm'
theorem price(hs:d.Safe)(hm:d.Match)(hv':d.Valid)
  (hq:∀i,q i≤5)(hl:d.lo≤cnt q 5)(hk:cnt q 5≤d.hi)
  (hE:2130706434≤E)(he:degreeOf 3 P+4≤E)
  (hg:GridData A f Γ)(hh:Exact A P q)(hi:Irreducible P)
  (hu:jdeg P=4)(hv:degreeOf 1 P=1)(hb:degreeOf 0 (slope P)=3)
  (hf:Solves f Γ P)(ha:cnt q 3+cnt q 5+cnt q 4+cnt q 4≤d₀+3*(ht P-4*d₀))
  (hsplit:325<cnt q 5∨cnt q 4≤100000∨136000≤ht P-4*d₀):
  Γ.card≤391972*E:=by
 let Δ:=Γ.filter fun z=> ¬d.μ<lost₄ A (f z) (label z) q
 have hΔ:Δ⊆Γ:=filter_subset ..
 have ht:∀z∈Δ,lost₄ A (f z) (label z) q≤d.μ:=
  fun _ hz=>le_of_not_gt (mem_filter.mp hz).2
 have hc:=d.retained hs hm hv' hq hl hk hE he (hg.mono hΔ) hh hi hu hv hb
  (fun z hz=>hf z (hΔ hz)) ha hsplit ht (d.discard hh hi hu.le hv he hf hk)
 have hsize:(bad₄ d.μ A q f Γ).card+Δ.card=Γ.card:=card_filter_add_card_filter_not _
 exact hsize ▸ hc
end
end Plate
end Axis
end Pressure
end
section
set_option maxHeartbeats 4800000
set_option maxRecDepth 10000
namespace Pressure
namespace Axis
/- QuartzAxisNumOne -/
section
def panelOne:Plate:=⟨119,34,88,60,166,1,0,325,3605,243355,3383,220796,98382,191825,91470,2359,2327,176211⟩
theorem panelOne_safe:panelOne.Safe:=by unfold Plate.Safe;decide+kernel
theorem panelOne_match:panelOne.Match:=by unfold Plate.Match;decide+kernel
theorem panelOne_valid:panelOne.Valid:=by
 simp only[Plate.Valid,Plate.Budget,Plate.total,Plate.small,sites,d₀,target,panelOne]
 intro a b k x δ h hlo hhi ha hc hb hr hx hδ hc0 hh
 clear * - hlo hhi ha hc hb hr hx hc0 hh; omega
def panelMiddle:Plate:=⟨118,33,87,212,170,0,325,1350,3485,232730,3267,210859,93873,715412,87172,2275,2243,666985⟩
theorem panelMiddle_safe:panelMiddle.Safe:=by unfold Plate.Safe;decide+kernel
theorem panelMiddle_match:panelMiddle.Match:=by unfold Plate.Match;decide+kernel
theorem panelMiddle_valid:panelMiddle.Valid:=by
 simp only[Plate.Valid,Plate.Budget,Plate.total,Plate.small,sites,d₀,target,panelMiddle]
 intro a b k x δ h hlo hhi ha hc hb hr hx hδ hc0 hh
 clear * - hlo hhi ha hc hb hr hx hh; omega
end
/- QuartzAxisNumTwo -/
section
def panelTwo:Plate:=⟨92,27,67,200,191,0,1350,6500,2226,116508,2052,102807,45387,432447,41298,1402,1376,396297⟩
theorem panelTwo_safe:panelTwo.Safe:=by unfold Plate.Safe;decide+kernel
theorem panelTwo_match:panelTwo.Match:=by unfold Plate.Match;decide+kernel
theorem panelTwo_valid:panelTwo.Valid:=by
 simp only[Plate.Valid,Plate.Budget,Plate.total,Plate.small,sites,d₀,target,panelTwo]
 intro a b k x δ h hlo hhi ha hc hb hr hx hδ hc0 hh
 clear * - hlo hhi ha hc hb hr hx hh; omega
end
/- QuartzAxisNumThree -/
section
def panelThree:Plate:=⟨117,29,81,196,157,4,6500,18500,3105,203030,2900,183135,72950,584105,67280,1885,1856,542126⟩
theorem panelThree_safe:panelThree.Safe:=by unfold Plate.Safe;decide+kernel
theorem panelThree_match:panelThree.Match:=by unfold Plate.Match;decide+kernel
theorem panelThree_valid:panelThree.Valid:=by
 simp only[Plate.Valid,Plate.Budget,Plate.total,Plate.small,sites,d₀,target,panelThree]
 intro a b k x δ h hlo hhi ha hc hb hr hx hδ hc0 hh
 clear * - hlo hhi ha hc hb hr hx hh; omega
end
/- QuartzAxisNumFour -/
section
def panelFour:Plate:=⟨147,34,93,168,117,6,18500,47000,4585,374185,4335,344080,111335,711165,103802,2533,2499,666910⟩
theorem panelFour_safe:panelFour.Safe:=by unfold Plate.Safe;decide+kernel
theorem panelFour_match:panelFour.Match:=by unfold Plate.Match;decide+kernel
theorem panelFour_valid:panelFour.Valid:=by
 simp only[Plate.Valid,Plate.Budget,Plate.total,Plate.small,sites,d₀,target,panelFour]
 intro a b k x δ h hlo hhi ha hc hb hr hx hδ hc0 hh
 clear * - hlo hhi ha hc hb hr hx hh; omega
end
/- QuartzAxisNumFive -/
section
def panelFive:Plate:=⟨75,19,44,54,240,6,47000,262144,1330,55860,1197,47595,13910,60570,12084,627,608,52877⟩
theorem panelFive_safe:panelFive.Safe:=by unfold Plate.Safe;decide+kernel
theorem panelFive_match:panelFive.Match:=by unfold Plate.Match;decide+kernel
theorem panelFive_valid:panelFive.Valid:=by
 simp only[Plate.Valid,Plate.Budget,Plate.total,Plate.small,sites,d₀,target,panelFive]
 intro a b k x δ h hlo hhi ha hc hb hr hx hδ hc0 hh
 clear * - hlo hhi ha hc hb hr hx hh; omega
end
end Axis
end Pressure
end
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
/- QuartzAxisFinish -/
section
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
theorem choose{k:ℕ}(hk:k≤ sites):
  ∃d:Plate,d.Safe∧d.Match∧d.Valid∧d.lo≤k∧k≤d.hi:=by
 by_cases hp:k≤325
 · exact⟨panelOne,panelOne_safe,panelOne_match,panelOne_valid,
   (show 0≤k by omega),hp⟩
 by_cases h0:k≤1350
 · exact⟨panelMiddle,panelMiddle_safe,panelMiddle_match,panelMiddle_valid,
   (show 325≤k by omega),h0⟩
 by_cases h1:k≤6500
 · exact⟨panelTwo,panelTwo_safe,panelTwo_match,panelTwo_valid,
   (show 1350≤k by omega),h1⟩
 by_cases h2:k≤18500
 · exact⟨panelThree,panelThree_safe,panelThree_match,panelThree_valid,
   (show 6500≤k by omega),h2⟩
 by_cases h3:k≤47000
 · exact⟨panelFour,panelFour_safe,panelFour_match,panelFour_valid,
   (show 18500≤k by omega),h3⟩
 exact⟨panelFive,panelFive_safe,panelFive_match,panelFive_valid,
  (show 47000≤k by omega),hk⟩
end Axis
variable{A:I→Frame}{P:Panel}{q:I→ℕ}{f:K→ Polynomial L}
 {Γ:Finset K}{E:ℕ}
theorem GridData.ordered_far(hg:GridData A f Γ)(hi:Irreducible P)
  (hu:jdeg P=4)(hv:degreeOf 1 P=1)(hb:degreeOf 0 (slope P)=3)
  (he:degreeOf 3 P+4≤E)(hE:2130706434≤E)
  (hf:Solves f Γ P)(hq:∀i,q i≤5)(hh:Exact A P q)
  (ha:cnt q 3+cnt q 5+cnt q 4+cnt q 4≤d₀+3*(ht P-4*d₀))
  (hsplit:325<cnt q 5∨cnt q 4≤100000∨136000≤ht P-4*d₀):
  Γ.card≤391972*E:=by
 obtain⟨d,hs,hm,hy,hl,hk⟩:=Axis.choose (cnt_le q 5)
 exact d.price hs hm hy hq hl hk hE he hg hh hi hu hv hb hf ha hsplit
end Pressure
end
section
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
namespace Seven
/- QuartzAxisSeven -/
section
abbrev Spot(e:ℕ):=Fin 7×Fin (e+1)
variable{e:ℕ}
section Algebra
variable{R:Type} [CommRing R]
def jets(u v:R):Fin 7→R:= ![1,u,u^2,v,u*v,u^3,u^4]
def entry(e:ℕ)(u v z:R)(i:Spot e):=z^(i.2:ℕ)*jets u v i.1
def coef(P:Spot e→R)(z:R)(i:Fin 7):= ∑k:Fin (e+1),P (i,k)*z^(k:ℕ)
def value7(P:Spot e→R)(u v z:R):=
 coef P z 0+coef P z 1*u+coef P z 2*u^2+coef P z 3*v+coef P z 4*(u*v)+coef P z 5*u^3+coef P z 6*u^4
theorem entry_eq(P:Spot e→R)(u v z:R):
  ∑i,P i*entry e u v z i=value7 P u v z:=by
 rw[Fintype.sum_prod_type]
 have h (i:Fin 7):
   (∑k,P (i,k)*entry e u v z (i,k))=coef P z i*jets u v i:=by
  simp only[entry,coef,sum_mul,mul_assoc]
 simp_rw [h]
 rw[Fin.sum_univ_castSucc,Fin.sum_univ_six]
 change coef P z 0*1+_+_+_+_+_+_=_
 rw[mul_one]
 rfl
theorem entry_map{S:Type} [CommRing S](j:R →+* S)(u v z:R)(i:Spot e):
  j (entry e u v z i)=entry e (j u) (j v) (j z) i:=by
 have h (a:Fin 7):j (jets u v a)=jets (j u) (j v) a:=by
  fin_cases a<;>simp[jets]
 rw[entry,entry,map_mul,map_pow,h]
def center(P:Spot e→R)(y:R)(i:Spot e):=
 ![P (0,i.2)+P (1,i.2)*y+P (2,i.2)*y^2+P (5,i.2)*y^3+P (6,i.2)*y^4,
  P (1,i.2)+2*P (2,i.2)*y+3*P (5,i.2)*y^2+4*P (6,i.2)*y^3,P (2,i.2)+3*P (5,i.2)*y+6*P (6,i.2)*y^2,
  P (3,i.2)+P (4,i.2)*y,P (4,i.2),P (5,i.2)+4*P (6,i.2)*y,P (6,i.2)] i.1
theorem center_ne{P:Spot e→R}(hn:P≠0)(y:R):center P y≠0:=by
 intro hz
 apply hn
 funext i
 obtain⟨a,k⟩:=i
 have h₆:P (6,k)=0:=congrFun hz (6,k)
 have h₅:P (5,k)+4*P (6,k)*y=0:=congrFun hz (5,k)
 simp only[h₆,mul_zero,zero_mul,add_zero] at h₅
 have h₂:P (2,k)+3*P (5,k)*y+6*P (6,k)*y^2=0:=congrFun hz (2,k)
 simp only[h₅,h₆,mul_zero,zero_mul,add_zero] at h₂
 have h₄:P (4,k)=0:=congrFun hz (4,k)
 have h₁:P (1,k)+2*P (2,k)*y+3*P (5,k)*y^2+4*P (6,k)*y^3=0:=congrFun hz (1,k)
 have h₃:P (3,k)+P (4,k)*y=0:=congrFun hz (3,k)
 simp only[h₂,h₄,h₅,h₆,mul_zero,zero_mul,add_zero] at h₁ h₃
 have h₀:P (0,k)+P (1,k)*y+P (2,k)*y^2+P (5,k)*y^3+P (6,k)*y^4=0:=congrFun hz (0,k)
 simp only[h₁,h₂,h₅,h₆,zero_mul,add_zero] at h₀
 fin_cases a
 · exact h₀
 · exact h₁
 · exact h₂
 · exact h₃
 · exact h₄
 · exact h₅
 · exact h₆
theorem center_eq(P:Spot e→R)(y u v z:R):
  value7 (center P y) (u-y) v z=value7 P u v z:=by
 have h₀:coef (center P y) z 0=coef P z 0+coef P z 1*y+coef P z 2*y^2+coef P z 5*y^3+coef P z 6*y^4:=by
  simp only[coef,sum_mul,←sum_add_distrib]
  refine sum_congr rfl fun i _=> ?_
  change (P (0,i)+P (1,i)*y+P (2,i)*y^2+P (5,i)*y^3+P (6,i)*y^4)*z^(i:ℕ)=_
  ring
 have h₁:coef (center P y) z 1=coef P z 1+2*coef P z 2*y+3*coef P z 5*y^2+4*coef P z 6*y^3:=by
  simp only[coef,mul_sum,sum_mul,←sum_add_distrib]
  refine sum_congr rfl fun i _=> ?_
  change (P (1,i)+2*P (2,i)*y+3*P (5,i)*y^2+4*P (6,i)*y^3)*z^(i:ℕ)=_
  ring
 have h₃:coef (center P y) z 3=coef P z 3+coef P z 4*y:=by
  simp only[coef,sum_mul,←sum_add_distrib]
  refine sum_congr rfl fun i _=> ?_
  change (P (3,i)+P (4,i)*y)*z^(i:ℕ)=_
  ring
 have h₂:coef (center P y) z 2=coef P z 2+3*coef P z 5*y+6*coef P z 6*y^2:=by
  simp only[coef,mul_sum,sum_mul,←sum_add_distrib]
  refine sum_congr rfl fun i _=> ?_
  change (P (2,i)+3*P (5,i)*y+6*P (6,i)*y^2)*z^(i:ℕ)=_
  ring
 have h₅:coef (center P y) z 5=coef P z 5+4*coef P z 6*y:=by
  simp only[coef,mul_sum,sum_mul,←sum_add_distrib]
  refine sum_congr rfl fun i _=> ?_
  change (P (5,i)+4*P (6,i)*y)*z^(i:ℕ)=_
  ring
 have h₆:coef (center P y) z 6=coef P z 6:=rfl
 have h₄:coef (center P y) z 4=coef P z 4:=rfl
 rw[value7,value7,h₀,h₁,h₂,h₃,h₄,h₅,h₆]
 ring
end Algebra
theorem produce_primitive{κ:Type}(x y:L)
  (f:κ→ Polynomial L)(a:κ→ L)(P:Spot e→XField)
  (hn:P≠0)(h:∀z,value7 P
   (algebraMap (Polynomial L) XField (f z))
   (algebraMap (Polynomial L) XField (f z).derivative) (RatFunc.C (a z))=0):
  ∃Q:Spot e→ Polynomial L,(∃i,(Q i).eval x≠0) ∧
  ∀z,value7 Q (f z-Polynomial.C y) (f z).derivative (Polynomial.C (a z))=0:=by
 let M (z:κ):=entry e (f z-Polynomial.C y) (f z).derivative (Polynomial.C (a z))
 let P':=center P (RatFunc.C y)
 have hv (z:κ): ∑j,P' j*algebraMap (Polynomial L) XField (M z j)=0:=by
  simp only[M,P',entry_map,map_sub,RatFunc.algebraMap_C]
  rw[entry_eq,center_eq]
  exact h z
 obtain⟨Q,hQ,hw⟩:=normalize M x P' (center_ne hn _) hv
 refine⟨Q,hQ,fun z=> ?_⟩
 rw[←entry_eq]
 exact hw z
end
/- QuartzCastSeven -/
section
def jetsPair:Fin 7→ℕ×ℕ:= ![(0,0),(1,0),(2,0),(0,1),(1,1),(3,0),(4,0)]
def jetsSmall:Finset (ℕ×ℕ):={(0,0),(1,0),(2,0),(0,1),(1,1),(3,0),(4,0)}
variable{e:ℕ}{H:Law}
theorem jetsSmall_index(hx:jetDegree H≤4)(hl:degreeOf 0 (pderiv 1 H)≤1)(hv:degreeOf 1 H≤1):
  ∀d∈H.support,jetIndex d∈jetsSmall:=by
 intro d hd
 have h₀:=(jet_index hd).trans hx
 have h₁:=(le_degreeOf_of_mem_support 1 hd).trans hv
 have ht:d 1=1→d 0≤1:=by
  intro he
  let m:=d-Finsupp.single 1 1
  have hh:m+Finsupp.single 1 1=d:=by
   ext j
   by_cases hj:j=1
   · subst j
     simp[m,he]
   · simp[m,hj]
  have hₘ:m∈(pderiv 1 H).support:=by
   rw[MvPolynomial.mem_support_iff,coeff_pderiv,hh]
   simpa[m,he] using MvPolynomial.mem_support_iff.mp hd
  have hk:=(le_degreeOf_of_mem_support 0 hₘ).trans hl
  simpa[m] using hk
 simp only[jetsSmall,jetIndex,mem_insert,mem_singleton,Prod.mk.injEq]
 clear * - h₀ h₁ ht; omega
theorem jetsSmall_exists(d:ℕ×ℕ)(hd:d∈jetsSmall):∃i:Fin 7,jetsPair i=d:=by
 simp only[jetsSmall,mem_insert,mem_singleton] at hd
 rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact⟨0,rfl⟩
 · exact⟨1,rfl⟩
 · exact⟨2,rfl⟩
 · exact⟨3,rfl⟩
 · exact⟨4,rfl⟩
 · exact⟨5,rfl⟩
 · exact⟨6,rfl⟩
def entries(e:ℕ)(H:Law)(j:Spot e):=
 (slice H (jetsPair j.1).1 (jetsPair j.1).2).coeff j.2
theorem entries_ne(hn:H≠0)(hm:degreeOf 2 H<p)(he:seedDegree H≤e)
  (hx:jetDegree H≤4)(hl:degreeOf 0 (pderiv 1 H)≤1)(hv:degreeOf 1 H≤1):entries e H≠0:=by
 intro hz
 obtain⟨d,hd⟩:=support_nonempty.mpr hn
 obtain⟨i,hi⟩:=jetsSmall_exists _ (jetsSmall_index hx hl hv d hd)
 have hh:=slice_ne hm hd
 let P:=slice H (d 0) (d 1)
 have ht:P.natDegree<e+1:=Nat.lt_succ_of_le ((slice_degree ..).trans he)
 apply Polynomial.leadingCoeff_ne_zero.mpr hh
 have hv':entries e H (i,⟨P.natDegree,ht⟩)=0:=congrFun hz _
 simp only[entries,hi,jetIndex] at hv'
 exact hv'
theorem entries_coef(he:seedDegree H≤e)(i:Fin 7)(z:K):
  coef (entries e H) (seed z) i=atom H (jetsPair i).1 (jetsPair i).2 z:=by
 rw[atom,Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le ((slice_degree ..).trans he)),
  ←Fin.sum_univ_eq_sum_range]
 rfl
theorem entries_eval(he:seedDegree H≤e)(hx:jetDegree H≤4)(hl:degreeOf 0 (pderiv 1 H)≤1)(hv:degreeOf 1 H≤1)
  (u v:XField)(z:K):value7 (entries e H) u v (seed z) =
  eval ![u,v,seed z,seed (σ z)] H:=by
 rw[value7,eval_slices _ (jetsSmall_index hx hl hv)]
 simp only[entries_coef he,jetsSmall,sum_insert (by decide:(0,0) ∉
  ({(1,0),(2,0),(0,1),(1,1),(3,0),(4,0)}:Finset (ℕ×ℕ))),
  sum_insert (by decide:(1,0)∉({(2,0),(0,1),(1,1),(3,0),(4,0)}:Finset (ℕ×ℕ))),
  sum_insert (by decide:(2,0)∉({(0,1),(1,1),(3,0),(4,0)}:Finset (ℕ×ℕ))),
  sum_insert (by decide:(0,1)∉({(1,1),(3,0),(4,0)}:Finset (ℕ×ℕ))),
  sum_insert (by decide:(1,1)∉({(3,0),(4,0)}:Finset (ℕ×ℕ))),
  sum_insert (by decide:(3,0)∉({(4,0)}:Finset (ℕ×ℕ))),sum_singleton]
 change atom H 0 0 z+atom H 1 0 z*u+atom H 2 0 z*u^2 +
  atom H 0 1 z*v+atom H 1 1 z*(u*v)+atom H 3 0 z*u^3+atom H 4 0 z*u^4=_
 unfold atom
 ring
theorem entries_apply(he:seedDegree H≤e)(hx:jetDegree H≤4)(hl:degreeOf 0 (pderiv 1 H)≤1)(hv:degreeOf 1 H≤1)
  {g:Decoders}{z:K}(hz:eval (point g z) H=0):
  value7 (entries e H) (algebraMap (Polynomial L) XField (liftPoly (g z)))
   (algebraMap (Polynomial L) XField (liftPoly (g z)).derivative)
   (RatFunc.C (algebraMap K L z))=0:=by
 change value7 (entries e H) _ _ (seed z)=0
 have hh:(liftPoly (g z)).derivative=liftPoly (g z).derivative:=Polynomial.derivative_map ..
 rw[entries_eval he hx hl hv,hh]
 exact hz
end
end Seven
section
variable{B C D h m v e:ℕ}
/- QuartzRelay -/
section
structure Relay(e:ℕ) where
 base:Station 2 3 e
 pair:Wall
 nz:pair.coeff 0≠0
 band:Band 0 5 (2*e) pair
namespace Relay
variable(A:Relay e)
def covers(f:Polynomial L)(z:L):Prop:=
 A.base.covers f z∧(A.base.slope=false→f.eval A.base.x≠A.base.y →
  Polynomial.X^2∣pour (Polynomial.taylor A.base.x f) z A.pair)
def charge(m v j:ℕ):=if A.base.slope then 2*(m-j)
 else m+v-j+3*((v-j)%2)+5*((v-j)/2)
def block(m v j:ℕ):Wall:=
 if A.base.slope then Polynomial.C (A.base.G^(m-j))
 else Polynomial.C (offset A.base.y)^(m+v-j) *
  Polynomial.C A.base.G^((v-j)%2)*A.pair^((v-j)/2)
theorem block_ne(m v j:ℕ):(A.block m v j).coeff 0≠0:=by
 unfold block
 split
 · rw[Polynomial.coeff_C_zero];exact pow_ne_zero _ A.base.nz
 · simp only[Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_C]
   have hb:A.pair.eval 0≠0:=by rw[←Polynomial.coeff_zero_eq_eval_zero];exact A.nz
   exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (offset_ne A.base.y))
    (pow_ne_zero _ A.base.nz)) (pow_ne_zero _ hb)
theorem block_band(m v j:ℕ):
  Band 0 (A.charge m v j) (A.base.power m v j*e) (A.block m v j):=by
 have hd:=A.base.dx
 unfold charge block Station.power
 split
 · rename_i ht
   rw[ite_eq_left ht] at hd
   exact Band.C ((degreeOf_pow_le ..).trans
    ((Nat.mul_le_mul_left _ hd).trans_eq (Nat.mul_comm _ _)))
    ((degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ A.base.dz))
 · rename_i ht
   rw[ite_eq_right ht] at hd
   have hb:=(((Band.C (s:=0) (offset_deg₀ A.base.y) (offset_deg₁ A.base.y)).pow
    (m+v-j)).mul ((Band.C hd A.base.dz).pow ((v-j)%2))).mul (A.band.pow ((v-j)/2))
   refine hb.mono (by omega) ?_
   have he:=Nat.mod_add_div (v-j) 2
   rw[zero_mul,zero_add,Nat.mul_comm 2 e,Nat.mul_assoc, ←Nat.left_distrib,he,Nat.mul_comm]
def clause(B C D h m v j:ℕ):Clause (Series B C D h) where
 width:=A.base.width B j
 height:=C+1
 cols:=A.base.width B j-A.charge m v j
 rows:=C+1-A.base.power m v j*e
 factor:=(A.block m v j).coeff 0
 ne:=A.block_ne m v j
 horizontal:=by have:=(A.block_band m v j 0).1;omega
 vertical:=by have:=(A.block_band m v j 0).2;omega
 lhs:=row A.base.x A.base.base j
 shape:=(A.base.clause B C D h m v j).shape
def bill(B C D h m v:ℕ):=
 ∑j:Fin (A.base.orders m v),(A.clause B C D h m v j).cost
end Relay
end
/- QuartzTranslated -/
section
namespace Seven
variable{b:ℕ}
def translated(P:Mat b e)(y:L):Row:=
 ∑ij:Fin (b+1)×Fin (e+1),
  MvPolynomial.C (P ij.1 ij.2)*offset y^(ij.1:ℕ)*MvPolynomial.X 1^(ij.2:ℕ)
theorem translated_degree(P:Mat b e)(y:L):
  degreeOf 0 (translated P y)≤b∧degreeOf 1 (translated P y)≤e:=by
 have ht (j:Fin 2) (i:Fin (b+1)) (k:Fin (e+1)):
   degreeOf j (MvPolynomial.C (P i k)*offset y^(i:ℕ)*MvPolynomial.X 1^(k:ℕ)) ≤
    (i:ℕ)*degreeOf j (offset y)+(k:ℕ)*degreeOf j (MvPolynomial.X 1:Row):=by
  refine(degreeOf_mul_le ..).trans (Nat.add_le_add ?_ (degreeOf_pow_le ..))
  refine(degreeOf_mul_le ..).trans ?_
  rw[degreeOf_C,zero_add]
  exact degreeOf_pow_le ..
 constructor
 · refine(degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr ?_)
   rintro ⟨i,k⟩ _
   refine(ht 0 i k).trans ?_
   rw[degreeOf_X_of_ne (by decide),mul_zero,add_zero]
   exact(Nat.mul_le_mul_left _ (offset_deg₀ y)).trans
    (by rw[mul_one];exact Nat.le_of_lt_succ i.isLt)
 · refine(degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr ?_)
   rintro ⟨i,k⟩ _
   refine(ht 1 i k).trans ?_
   rw[Nat.eq_zero_of_le_zero (offset_deg₁ y),mul_zero,zero_add,degreeOf_X_self,mul_one]
   exact Nat.le_of_lt_succ k.isLt
theorem translated_ne{P:Mat b e}(hp:P≠0)(y:L):translated P y≠0:=by
 let T:Row →ₐ[L] Row:=bind₁ ![MvPolynomial.X 0+MvPolynomial.C y,MvPolynomial.X 1]
 have he:T (translated P y)=poly P:=by
  have ho:T (offset y)=MvPolynomial.X 0:=by
   simp[T,offset]
  have hx:T (MvPolynomial.X 1)=MvPolynomial.X 1:=by simp[T]
  have hc (a:L):T (MvPolynomial.C a)=MvPolynomial.C a:=bind₁_C_right ..
  rw[translated,poly,map_sum]
  refine sum_congr rfl fun ij _=> ?_
  rw[map_mul,map_mul,hc,map_pow,ho,map_pow,hx,C_mul_X_pow_eq_monomial,
   X_pow_eq_monomial,monomial_mul_monomial,mul_one]
  have eq:Finsupp.single (0:Fin 2) (ij.1:ℕ)+Finsupp.single 1 (ij.2:ℕ) =
    powers ((ij.1:ℕ),(ij.2:ℕ)):=by
   ext i
   fin_cases i<;>simp
  rw[eq]
 intro hz
 rw[hz,map_zero] at he
 exact poly_ne hp he.symm
theorem translated_fall(P:Mat b e)(y z:L)(u:Polynomial L):
  fall u z (translated P y)= ∑i:Fin (b+1),
   Polynomial.C (atZ (P i) z)*(u-Polynomial.C y)^(i:ℕ):=by
 have ho:fall u z (offset y)=u-Polynomial.C y:=by
  rw[offset,map_sub,fall,eval₂Hom_X',eval₂Hom_C]
  rfl
 have hx:fall u z (MvPolynomial.X 1)=Polynomial.C z:=by
  rw[fall,eval₂Hom_X']
  rfl
 have hc (a:L):fall u z (MvPolynomial.C a)=Polynomial.C a:=eval₂Hom_C ..
 rw[translated,map_sum,Fintype.sum_prod_type]
 refine sum_congr rfl fun i _=> ?_
 rw[atZ,map_sum,sum_mul]
 refine sum_congr rfl fun j _=> ?_
 rw[map_mul,map_mul,hc,map_pow,ho,map_pow,hx,map_mul,map_pow,mul_right_comm]
theorem translated_eval(P:Mat b e)(y z u:L):
  eval ![u,z] (translated P y)=form P (u-y) z:=by
 rw[translated,map_sum,Fintype.sum_prod_type,form]
 refine sum_congr rfl fun i _=> ?_
 rw[atZ,sum_mul]
 refine sum_congr rfl fun j _=> ?_
 simp only[map_mul,map_pow,offset,map_sub,eval_X,eval_C]
 exact mul_right_comm _ _ _
end Seven
end
end
/- QuartzLocalSeven -/
section
namespace Seven
variable{e:ℕ}
def sp(Q:Spot e→ Polynomial L)(x:L)(i:Fin 7):Vec e:=
 fun k=>(Q (i,k)).eval x
def spD(Q:Spot e→ Polynomial L)(x:L)(i:Fin 7):Vec e:=
 fun k=>(Q (i,k)).derivative.eval x
theorem coef_sp(Q:Spot e→ Polynomial L)(x z:L)(i:Fin 7):
  (coef Q (Polynomial.C z) i).eval x=atZ (sp Q x i) z:=by
 rw[coef,Polynomial.eval_finsetSum]
 simp only[Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,atZ,sp]
theorem coef_spD(Q:Spot e→ Polynomial L)(x z:L)(i:Fin 7):
  (coef Q (Polynomial.C z) i).derivative.eval x=atZ (spD Q x i) z:=by
 rw[coef,Polynomial.derivative_sum,Polynomial.eval_finsetSum]
 refine sum_congr rfl fun j _=> ?_
 rw[←map_pow,Polynomial.derivative_mul,Polynomial.derivative_C,mul_zero,add_zero,
  Polynomial.eval_mul,Polynomial.eval_C]
 rfl
variable{Q:Spot e→ Polynomial L}{f:Polynomial L}{x y z:L}
theorem hit₀(hh:f.eval x=y)
  (he:value7 Q (f-Polynomial.C y) f.derivative (Polynomial.C z)=0):
  form (b:=2) ![sp Q x 0,sp Q x 3,0] (f.derivative.eval x) z=0:=by
 have ha:(value7 Q (f-Polynomial.C y) f.derivative (Polynomial.C z)).eval x=0:=by
  rw[he,Polynomial.eval_zero]
 rw[form2,atZ_zero,zero_mul,add_zero]
 simpa only[value7,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_pow,
  Polynomial.eval_C,hh,sub_self,mul_zero,zero_mul,add_zero,zero_pow (by decide:2≠0),zero_pow (by decide:3≠0),zero_pow (by decide:4≠0),
  coef_sp] using ha
theorem hit₁(hh:f.eval x=y)(hd:sp Q x 3=0)
  (he:value7 Q (f-Polynomial.C y) f.derivative (Polynomial.C z)=0):
  form (b:=2) ![spD Q x 0,sp Q x 1+spD Q x 3,sp Q x 4] (f.derivative.eval x) z=0:=by
 have ha:(value7 Q (f-Polynomial.C y) f.derivative (Polynomial.C z)).derivative.eval x=0:=by
  rw[he,map_zero,Polynomial.eval_zero]
 rw[form2,atZ_add]
 simp only[value7,show ∀a:Polynomial L,a^4=a^3*a from fun a=>pow_succ a 3,
  show ∀a:Polynomial L,a^3=a^2*a from fun a=>pow_succ a 2,pow_two,map_add,Polynomial.derivative_mul,map_sub,Polynomial.derivative_C,
  Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_C,
  hh,sub_self,sub_zero,mul_zero,zero_mul,add_zero,zero_add,coef_spD,coef_sp,hd,atZ_zero] at ha
 linear_combination ha
def core(Q:Spot e→ Polynomial L)(x z u:L):L:=
 atZ (sp Q x 1) z+atZ (sp Q x 2) z*u+atZ (sp Q x 5) z*u^2+atZ (sp Q x 6) z*u^3
def tangentCore(Q:Spot e→ Polynomial L)(x z u:L):L:=
 atZ (sp Q x 2) z+2*atZ (sp Q x 5) z*u+3*atZ (sp Q x 6) z*u^2
def drift(Q:Spot e→ Polynomial L)(x z u:L):L:=
 atZ (spD Q x 1) z+atZ (spD Q x 2) z*u+atZ (spD Q x 5) z*u^2+atZ (spD Q x 6) z*u^3
def incl(Q:Spot e→ Polynomial L)(x z u:L):L:=
 atZ (spD Q x 3) z+atZ (spD Q x 4) z*u
theorem miss₀(hh:f.eval x≠y)(ha:sp Q x 0=0)(hd:sp Q x 3=0)
  (hr:sp Q x 4=0)
  (he:value7 Q (f-Polynomial.C y) f.derivative (Polynomial.C z)=0):
  core Q x z (f.eval x-y)=0:=by
 have hv:(value7 Q (f-Polynomial.C y) f.derivative (Polynomial.C z)).eval x=0:=by
  rw[he,Polynomial.eval_zero]
 simp only[value7,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_pow,
  Polynomial.eval_C,coef_sp,ha,hd,hr,atZ_zero,zero_mul,zero_add,add_zero] at hv
 apply mul_left_cancel₀ (sub_ne_zero.mpr hh)
 rw[mul_zero]
 unfold core
 linear_combination hv
theorem miss₁(hh:f.eval x≠y)(ha:sp Q x 0=0)(hd:sp Q x 3=0)
  (hr:sp Q x 4=0)(ha':spD Q x 0=0)
  (he:value7 Q (f-Polynomial.C y) f.derivative (Polynomial.C z)=0):
  (incl Q x z (f.eval x-y)+(f.eval x-y)*tangentCore Q x z (f.eval x-y)) *
   f.derivative.eval x+(f.eval x-y)*drift Q x z (f.eval x-y)=0:=by
 have h₀:=miss₀ hh ha hd hr he
 have h₁:(value7 Q (f-Polynomial.C y) f.derivative (Polynomial.C z)).derivative.eval x=0:=by
  rw[he,map_zero,Polynomial.eval_zero]
 simp only[value7,show ∀a:Polynomial L,a^4=a^3*a from fun a=>pow_succ a 3,
  show ∀a:Polynomial L,a^3=a^2*a from fun a=>pow_succ a 2,pow_two,map_add,
  Polynomial.derivative_mul,map_sub,Polynomial.derivative_C,Polynomial.eval_add,
  Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_C,sub_zero,mul_zero,
  zero_mul,add_zero,zero_add,coef_spD,coef_sp,ha',hd,hr,atZ_zero] at h₁
 unfold core at h₀
 unfold incl tangentCore drift
 linear_combination h₁-f.derivative.eval x*h₀
end Seven
end
section
variable{B C D h m v e:ℕ}
namespace Seven
variable(Q:Spot e→ Polynomial L)(x y z:L)
/- QuartzDim -/
section
def residual:Mat 3 e:= ![sp Q x 1,sp Q x 2,sp Q x 5,sp Q x 6]
def reduced:Mat 2 e:= ![sp Q x 2,sp Q x 5,sp Q x 6]
def trim:Mat 2 e:=
 ![0-(3:L)•sp Q x 1,0-(2:L)•sp Q x 2,0-sp Q x 5]
def direction:Mat 2 e:=
 ![spD Q x 3-(3:L)•sp Q x 1,spD Q x 4-(2:L)•sp Q x 2,0-sp Q x 5]
def increment:Mat 3 e:= ![spD Q x 1,spD Q x 2,spD Q x 5,spD Q x 6]
theorem form3(a b c d:Vec e)(u:L):
  form (b:=3) ![a,b,c,d] u z=atZ a z+atZ b z*u+atZ c z*u^2+atZ d z*u^3:=by
 rw[form,Fin.sum_univ_four]
 change atZ a z*u^0+atZ b z*u^1+atZ c z*u^2+atZ d z*u^3=_
 rw[pow_zero,mul_one,pow_one]
theorem residual_form(u:L):form (residual Q x) u z=core Q x z u:=
 form3 z _ _ _ _ _
theorem increment_form(u:L):form (increment Q x) u z=drift Q x z u:=
 form3 z _ _ _ _ _
theorem direction_form(u:L):
  form (direction Q x) u z=incl Q x z u+u*tangentCore Q x z u-3*core Q x z u:=by
 rw[direction,form2,atZ_sub,atZ_sub,atZ_sub,atZ_zero,atZ_smul,atZ_smul]
 unfold incl tangentCore core
 ring
theorem trim_form(u:L):
  form (trim Q x) u z=u*tangentCore Q x z u-3*core Q x z u:=by
 rw[trim,form2,atZ_sub,atZ_sub,atZ_sub,atZ_zero,atZ_smul,atZ_smul]
 unfold tangentCore core
 ring
theorem direction_ne(hne:sp Q x 1≠0)(he:sp Q x 1+spD Q x 3=0):
  direction Q x≠0:=by
 have hc:(4:L)≠0:=by
  change ((4:ℕ):L)≠0
  rw[Ne,CharP.cast_eq_zero_iff L K1.p]
  decide
 intro hz
 have hh:spD Q x 3-(3:L)•sp Q x 1=0:=congrFun hz 0
 apply hne
 funext i
 have h₀:sp Q x 1 i+spD Q x 3 i=0:=congrFun he i
 have h₁:spD Q x 3 i-3*sp Q x 1 i=0:=congrFun hh i
 exact(mul_eq_zero.mp (show(4:L)*sp Q x 1 i=0 by linear_combination h₀-h₁)).resolve_left hc
theorem derivative_form(u:Polynomial L):
  (fall u z (translated (residual Q x) y)).derivative.eval 0 =
   u.derivative.eval 0*tangentCore Q x z (u.eval 0-y):=by
 rw[translated_fall,Fin.sum_univ_four]
 change (Polynomial.C (atZ (sp Q x 1) z)*(u-Polynomial.C y)^0 +
  Polynomial.C (atZ (sp Q x 2) z)*(u-Polynomial.C y)^1 +
  Polynomial.C (atZ (sp Q x 5) z)*(u-Polynomial.C y)^2 +
  Polynomial.C (atZ (sp Q x 6) z)*(u-Polynomial.C y)^3).derivative.eval 0=_
 simp only[pow_zero,pow_one,pow_succ _ 2,pow_two,mul_one,map_add,Polynomial.derivative_mul,
  map_sub,Polynomial.derivative_C,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,
  Polynomial.eval_C,sub_zero,mul_zero,zero_mul,add_zero,zero_add]
 unfold tangentCore
 ring
end
/- QuartzRemainder -/
section
def second:Wall:=
 Polynomial.C (translated (direction Q x) y*translated (residual Q x) y)
 + Polynomial.X*Polynomial.C (translated (increment Q x) y*translated (trim Q x) y)
theorem second_band:Band 0 5 (2*e) (second Q x y):=by
 have h₁:=translated_degree (direction Q x) y
 have h₂:=translated_degree (residual Q x) y
 have h₃:=translated_degree (increment Q x) y
 have h₄:=translated_degree (trim Q x) y
 have hx:Band 0 0 0 Polynomial.X:=by
  intro j
  rw[Polynomial.coeff_X]
  split<;>simp
 have hh (R S:Row) (a b:ℕ) (hr:degreeOf 0 R≤a∧degreeOf 1 R≤e)
   (hs:degreeOf 0 S≤b∧degreeOf 1 S≤e)(hab:a+b=5):
   Band 0 5 (2*e) (Polynomial.C (R*S)):=
  Band.C ((degreeOf_mul_le ..).trans ((Nat.add_le_add hr.1 hs.1).trans_eq hab))
   ((degreeOf_mul_le ..).trans ((Nat.add_le_add hr.2 hs.2).trans_eq (two_mul e).symm))
 exact(hh _ _ _ _ h₁ h₂ rfl).add ((hx.mul (hh _ _ _ _ h₃ h₄ rfl)).mono
  (by omega) (by omega))
theorem second_ne(hne:sp Q x 1≠0)(he:sp Q x 1+spD Q x 3=0):
  (second Q x y).coeff 0≠0:=by
 have hr:residual Q x≠0:=fun hz=>hne (congrFun hz 0)
 rw[second,Polynomial.coeff_add,Polynomial.coeff_C_zero,Polynomial.coeff_X_mul_zero,add_zero]
 exact mul_ne_zero (translated_ne (direction_ne Q x hne he) y) (translated_ne hr y)
theorem double_root{p:Polynomial L}(h₀:p.eval 0=0)
  (h₁:p.derivative.eval 0=0):Polynomial.X^2∣p:=by
 rw[Polynomial.X_pow_dvd_iff]
 intro j hj
 interval_cases j
 · exact(Polynomial.coeff_zero_eq_eval_zero _).trans h₀
 · simpa using (Polynomial.taylor_coeff_one 0 p).trans h₁
theorem second_equations(u:Polynomial L)
  (hc:core Q x z (u.eval 0-y)=0)
  (hd:(incl Q x z (u.eval 0-y)+(u.eval 0-y)*tangentCore Q x z (u.eval 0-y)) *
   u.derivative.eval 0+(u.eval 0-y)*drift Q x z (u.eval 0-y)=0):
  Polynomial.X^2∣pour u z (second Q x y):=by
 rw[second,map_add,map_mul (pour u z),pour_X,pour_C,pour_C,map_mul (fall u z),map_mul (fall u z)]
 apply double_root
 · rw[Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_X,
    fall_base _ _ (translated (residual Q x) y),translated_eval,residual_form,hc,
    mul_zero,zero_mul,zero_add]
 · simp only[map_add,Polynomial.derivative_mul,Polynomial.derivative_X,one_mul,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,zero_mul,add_zero,
    fall_base,translated_eval,residual_form,hc,mul_zero,zero_add,derivative_form,
    direction_form,increment_form,trim_form,sub_zero]
   linear_combination tangentCore Q x z (u.eval 0-y)*hd
theorem second_miss{f:Polynomial L}(hh:f.eval x≠y)(ha:sp Q x 0=0)
  (hd:sp Q x 3=0)(hr:sp Q x 4=0)(ha':spD Q x 0=0)
  (he:value7 Q (f-Polynomial.C y) f.derivative (Polynomial.C z)=0):
  Polynomial.X^2∣pour (Polynomial.taylor x f) z (second Q x y):=by
 apply second_equations
 · rw[taylor_0]
   exact miss₀ hh ha hd hr he
 · have he':(Polynomial.taylor x f).derivative.eval 0=f.derivative.eval x:=by
    rw[←Polynomial.taylor_coeff_one,←Polynomial.taylor_coeff_one]
    simp
   rw[taylor_0,he']
   exact miss₁ hh ha hd hr ha' he
end
end Seven
end
/- QuartzChooseSeven -/
section
namespace Seven
variable{e:ℕ}{κ:Type}
def Allowed(f:κ→ Polynomial L)(a:κ→ L)(x y:L)(e:ℕ):Prop:=
 ∃A:Relay e,A.base.x=x∧A.base.y=y∧ ∀z,A.covers (f z) (a z)
variable{f:κ→ Polynomial L}{a:κ→ L}{x y:L}
theorem of_slope{P:Mat 2 e}(hn:P≠0)
  (hh:∀z,(f z).eval x=y→form P ((f z).derivative.eval x) (a z)=0):
  Allowed f a x y e:=by
 refine⟨⟨⟨x,y,true,poly P,poly_ne hn,(poly_deg P).1,(poly_deg P).2⟩,1,
  by simp,?_⟩,rfl,rfl,?_⟩
 · intro j
   rw[Polynomial.coeff_one]
   split<;>simp
 · intro z
   refine⟨?_,fun he=>by contradiction⟩
   intro hz
   change eval ![(f z).derivative.eval x,a z] (poly P)=0
   rw[poly_eval]
   exact hh z hz
theorem of_value{P:Mat 2 e}(hn:P≠0)
  (hh:∀z,(f z).eval x≠y→form P ((f z).eval x-y) (a z)=0):
  Allowed f a x y e:=by
 let G:=translated P y
 have hb:Band 0 2 e (Polynomial.C G):=
  Band.C (translated_degree P y).1 (translated_degree P y).2
 have hn':G≠0:=translated_ne hn y
 have hd₀:degreeOf 0 G≤3:=(translated_degree P y).1.trans (by decide)
 refine⟨⟨⟨x,y,false,G,hn',hd₀,(translated_degree P y).2⟩,(Polynomial.C G)^2,?_,
  (hb.pow 2).mono (by decide) (by omega)⟩,rfl,rfl,?_⟩
 · rw[←map_pow,Polynomial.coeff_C_zero]
   exact pow_ne_zero _ hn'
 · intro z
   have he (hz:(f z).eval x≠y):eval ![(f z).eval x,a z] G=0:=by
    unfold G
    rw[translated_eval]
    exact hh z hz
   refine⟨he,?_⟩
   intro _ hz
   change Polynomial.X^2∣pour (Polynomial.taylor x (f z)) (a z) ((Polynomial.C G)^2)
   rw[map_pow,pour_C]
   exact pow_dvd_pow_of_dvd (fall_dvd (by rw[taylor_0];exact he hz)) _
theorem allowed_of_primitive{Q:Spot e→ Polynomial L}
  (hn:∃i,(Q i).eval x≠0)
  (hq:∀z,value7 Q (f z-Polynomial.C y) (f z).derivative (Polynomial.C (a z))=0):
  Allowed f a x y e:=by
 by_contra hall
 have h₀:(![sp Q x 0,sp Q x 3,0]:Mat 2 e)=0:=by
  by_contra hn'
  exact hall (of_slope hn' fun z hz=>hit₀ hz (hq z))
 have ha:sp Q x 0=0:=congrFun h₀ 0
 have hd:sp Q x 3=0:=congrFun h₀ 1
 have h₁:(![spD Q x 0,sp Q x 1+spD Q x 3,sp Q x 4]:Mat 2 e)=0:=by
  by_contra hn'
  exact hall (of_slope hn' fun z hz=>hit₁ hz hd (hq z))
 have hr:sp Q x 4=0:=congrFun h₁ 2
 have ha':spD Q x 0=0:=congrFun h₁ 0
 have hb:sp Q x 1+spD Q x 3=0:=congrFun h₁ 1
 by_cases hne:sp Q x 1=0
 · have hn':reduced Q x≠0:=by
    intro he
    have h₂:sp Q x 2=0:=congrFun he 0
    have h₅:sp Q x 5=0:=congrFun he 1
    have h₆:sp Q x 6=0:=congrFun he 2
    obtain⟨⟨i,j⟩,hh⟩:=hn
    apply hh
    fin_cases i
    · exact congrFun ha j
    · exact congrFun hne j
    · exact congrFun h₂ j
    · exact congrFun hd j
    · exact congrFun hr j
    · exact congrFun h₅ j
    · exact congrFun h₆ j
   apply hall
   apply of_value hn'
   intro z hz
   have h₀:=miss₀ hz ha hd hr (hq z)
   rw[core,hne,atZ_zero] at h₀
   rw[reduced,form2]
   apply mul_left_cancel₀ (sub_ne_zero.mpr hz)
   rw[mul_zero]
   linear_combination h₀
 · apply hall
   have hn':residual Q x≠0:=fun he=>hne (congrFun he 0)
   refine⟨⟨⟨x,y,false,translated (residual Q x) y,translated_ne hn' y,
    (translated_degree _ _).1,(translated_degree _ _).2⟩,second Q x y,
    second_ne Q x y hne hb,second_band Q x y⟩,rfl,rfl,?_⟩
   intro z
   refine⟨?_,fun _ hz=>second_miss Q x y (a z) hz ha hd hr ha' (hq z)⟩
   intro hz
   change eval ![(f z).eval x,a z] (translated (residual Q x) y)=0
   rw[translated_eval,residual_form]
   exact miss₀ hz ha hd hr (hq z)
theorem allowed_of_value7{P:Spot e→XField}(hn:P≠0)
  (hp:∀z,value7 P (algebraMap (Polynomial L) XField (f z))
   (algebraMap (Polynomial L) XField (f z).derivative) (RatFunc.C (a z))=0)
  (x y:L):Allowed f a x y e:=by
 obtain⟨Q,hu,hw⟩:=produce_primitive x y f a P hn hp
 exact allowed_of_primitive hu hw
end Seven
end
end Sheet
end
end
end Quartz72
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzMatrix -/
noncomputable section
namespace Quartz72
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
section
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable{B C D h m v e:ℕ}
namespace Relay
section
variable(A:Relay e)
abbrev steps(m v:ℕ):=Fin (A.base.orders m v)
abbrev column(B C m v:ℕ) (j:ℕ):=
 ↥(rect (A.base.width B j-A.charge m v j) (C+1-A.base.power m v j*e))
abbrev filling(B C m v:ℕ):=(j:A.steps m v)→ A.column B C m v j
abbrev slots(B C m v:ℕ):=(j:A.steps m v)→ ↥(rect (A.base.width B j) (C+1))
def entry(m v j k:ℕ):Row:=
 (Polynomial.X^k*A.block m v k).coeff j
theorem entry_le(m v:ℕ){j k:ℕ}(hk:j<k):A.entry m v j k=0:=by
 rw[entry,Polynomial.coeff_X_pow_mul',ite_eq_right (Nat.not_le_of_lt hk)]
theorem entry_diag(m v j:ℕ):A.entry m v j j≠0:=by
 rw[entry,Polynomial.coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self]
 exact A.block_ne m v j
theorem entry_room(j k:ℕ)(p:A.column B C m v k):
  A.entry m v j k*p.val∈rect (A.base.width B j) (C+1):=by
 rcases lt_or_ge j k with hh|hh
 · rw[A.entry_le _ _ hh,zero_mul]
   exact Submodule.zero_mem _
 rw[entry,Polynomial.coeff_X_pow_mul',ite_eq_left hh]
 have hw:A.base.width B k≤A.base.width B j:=by
  unfold Station.width
  split<;>omega
 have hb:=A.block_band m v k (j-k)
 exact rect_mul p.property (by omega) (by omega)
def vector(b:A.filling B C m v)(j:A.steps m v):Row:=
 ∑k:A.steps m v,A.entry m v j k*(b k).val
theorem vector_room(b:A.filling B C m v)(j:A.steps m v):
  A.vector b j∈rect (A.base.width B j) (C+1):=
 Submodule.sum_mem _ (fun k _=>A.entry_room j k (b k))
theorem vector_ne(b:A.filling B C m v)(hb:∀j,A.vector b j=0):b=0:=by
 funext i
 induction i using WellFoundedLT.induction with
 | ind i ih=>
  apply Subtype.ext
  have hz:=hb i
  rw[vector,Finset.sum_eq_single i] at hz
  · exact(mul_eq_zero.mp hz).resolve_left (A.entry_diag _ _ _)
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with h₁|h₁
    · have hz':(b k).val=0:=congrArg Subtype.val (ih k h₁)
      rw[hz',mul_zero]
    · rw[A.entry_le _ _ h₁,zero_mul]
  · exact fun hh=>(hh (mem_univ i)).elim
def operator(B C D h m v:ℕ):Series B C D h×A.filling B C m v →ₗ[L] A.slots B C m v where
 toFun p j:=⟨row A.base.x A.base.base j p.1-A.vector p.2 j,
  Submodule.sub_mem _ ((A.base.clause B C D h m v j).shape p.1) (A.vector_room p.2 j)⟩
 map_add' p q:=by
  ext j:1
  apply Subtype.ext
  simp only[vector,Prod.fst_add,Prod.snd_add,Pi.add_apply,Submodule.coe_add,
   map_add,mul_add,sum_add_distrib]
  abel
 map_smul' a p:=by
  ext j:1
  apply Subtype.ext
  simp only[vector,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,Submodule.coe_smul,
   map_smul,RingHom.id_apply,smul_sub,mul_smul_comm,smul_sum]
def polynomial(b:A.filling B C m v):Wall:=
 ∑k:A.steps m v,Polynomial.X^(k:ℕ)*A.block m v k*Polynomial.C (b k).val
theorem polynomial_coeff(b:A.filling B C m v)(j:A.steps m v):
  (A.polynomial b).coeff j=A.vector b j:=by
 rw[polynomial,Polynomial.finsetSum_coeff]
 simp only[Polynomial.coeff_mul_C,vector,entry]
theorem room(B C D h m v:ℕ):
  finrank L (A.slots B C m v)≤A.bill B C D h m v+finrank L (A.filling B C m v):=by
 rw[finrank_pi_fintype,finrank_pi_fintype,bill,←sum_add_distrib]
 simp only[column,rect_finrank,Clause.cost,clause]
 exact sum_le_sum fun i _=>by omega
end
/- QuartzCombine -/
section
variable{ι:Type} [Fintype ι]{W:Type} [AddCommGroup W][Module L W][Module.Finite L W]
variable(A:ι→Relay e)
abbrev packing(B C m v:ℕ):=(i:ι)→(A i).filling B C m v
abbrev slice(B C m v:ℕ):=(i:ι)→(A i).slots B C m v
def combine(B C D h m v:ℕ):
  Series B C D h×packing A B C m v →ₗ[L] slice A B C m v:=
 LinearMap.pi fun i=>((A i).operator B C D h m v).comp
  ((LinearMap.fst L _ _).prod ((LinearMap.proj i).comp (LinearMap.snd L _ _)))
def satisfies(S:Relay e)(m v:ℕ)(Q:Series B C D h):=
 ∃b:S.filling B C m v,Polynomial.X^S.base.orders m v ∣
  site S.base.x S.base.base Q-S.polynomial b
theorem choose(m v:ℕ)(P:Series B C D h →ₗ[L] W)
  (hc:(∑i,(A i).bill B C D h m v)+finrank L W<finrank L (Series B C D h)):
  ∃Q:Series B C D h,Q≠0∧P Q=0∧ ∀i,(A i).satisfies m v Q:=by
 let F:=P.comp (LinearMap.fst L _ (packing A B C m v))
 let M:=(combine A B C D h m v).prod F
 have hd:finrank L (slice A B C m v×W) <
   finrank L (Series B C D h×packing A B C m v):=by
  rw[finrank_prod,finrank_prod,finrank_pi_fintype]
  conv_rhs=>rhs;rw[finrank_pi_fintype]
  refine lt_of_le_of_lt ?_ (Nat.add_lt_add_right hc _)
  rw[add_right_comm (∑i,(A i).bill B C D h m v),←sum_add_distrib]
  exact Nat.add_le_add_right (sum_le_sum fun i _=>(A i).room B C D h m v) _
 obtain⟨⟨Q,b⟩,hab,hn⟩:=Submodule.exists_mem_ne_zero_of_ne_bot
  (LinearMap.ker_ne_bot_of_finrank_lt (f:=M) hd)
 have ha:=congrArg Prod.fst (LinearMap.mem_ker.mp hab)
 have he (i:ι) (j:(A i).steps m v):
   row (A i).base.x (A i).base.base j Q=(A i).vector (b i) j:=by
  exact sub_eq_zero.mp (congrArg Subtype.val (congrFun (congrFun ha i) j))
 refine⟨Q,?_,congrArg Prod.snd (LinearMap.mem_ker.mp hab),?_⟩
 · intro hQ
   apply hn
   refine Prod.ext hQ ?_
   funext i
   exact(A i).vector_ne (b i) fun j=>by rw[←he,hQ,map_zero]
 · intro i
   refine⟨b i,Polynomial.X_pow_dvd_iff.mpr ?_⟩
   intro j hj
   rw[Polynomial.coeff_sub,sub_eq_zero]
   exact(he i ⟨j,hj⟩).trans ((A i).polynomial_coeff (b i) ⟨j,hj⟩).symm
end
/- QuartzRecover -/
section
variable{A:Relay e}{Q:Series B C D h}{f:Polynomial L}{z:L}
theorem recover(hq:A.satisfies m v Q)(u:Polynomial L)
  (hu:pour u z A.base.base=Polynomial.taylor A.base.x f)
  (d:ℕ)(hd:d≤A.base.orders m v)
  (hw:∀k,Polynomial.X^(d-k)∣pour u z (A.block m v k)):
  (Polynomial.X-Polynomial.C A.base.x)^d∣read Q f z:=by
 obtain⟨b,hb⟩:=hq
 have ht:=map_dvd (pour u z) hb
 rw[map_pow,pour_X,map_sub,pour_site Q u f z _ _ hu] at ht
 have ht':Polynomial.X^d∣pour u z (A.polynomial b):=by
  rw[polynomial,map_sum]
  refine Finset.dvd_sum fun k _=> ?_
  rw[map_mul,map_mul,map_pow,pour_X]
  apply dvd_mul_of_dvd_left
  have hp:=mul_dvd_mul (dvd_refl ((Polynomial.X:Polynomial L)^(k:ℕ))) (hw k)
  rw[←pow_add] at hp
  exact(pow_dvd_pow _ (by omega:d≤(k:ℕ)+(d-(k:ℕ)))).trans hp
 exact remove_taylor ((dvd_sub_left ht').mp ((pow_dvd_pow _ hd).trans ht))
theorem slope_hit(hs:A.base.slope=true)(ht:A.covers f z)
  (hq:A.satisfies m v Q)(hh:f.eval A.base.x=A.base.y):
  (Polynomial.X-Polynomial.C A.base.x)^m∣read Q f z:=by
 obtain⟨u,hu,hv⟩:=taylor_slope hh
 have hp:pour u z A.base.base=Polynomial.taylor A.base.x f:=by
  rw[Station.base,ite_eq_left hs,pour_tangent]
  exact hu
 have hc:Polynomial.X∣fall u z A.base.G:=by
  apply fall_dvd
  rw[hv]
  have he:=ht.1
  rw[Station.covers,ite_eq_left hs] at he
  exact he hh
 refine recover hq u hp m (Nat.le_add_right _ _) ?_
 intro k
 rw[block,ite_eq_left hs,pour_C,map_pow]
 exact pow_dvd_pow_of_dvd hc _
theorem value_hit(hs:A.base.slope=false)(hq:A.satisfies m v Q)
  (hh:f.eval A.base.x=A.base.y)(z:L):
  (Polynomial.X-Polynomial.C A.base.x)^(m+v)∣read Q f z:=by
 let u:=Polynomial.taylor A.base.x f
 have hp:pour u z A.base.base=Polynomial.taylor A.base.x f:=by
  simp only[Station.base,hs,Bool.false_eq_true,ite_false,pour_axis,u]
 have hc:Polynomial.X∣fall u z (offset A.base.y):=by
  apply fall_dvd
  rw[offset,map_sub,eval_X,eval_C]
  change u.eval 0-A.base.y=0
  exact sub_eq_zero.mpr ((taylor_0 _ _).trans hh)
 refine recover hq u hp (m+v) (by simp[Station.orders,Station.extra,hs]) ?_
 intro k
 simp only[block,hs,Bool.false_eq_true,ite_false,map_mul,map_pow,pour_C]
 exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hc _) _) _
theorem value_miss(hs:A.base.slope=false)(ht:A.covers f z)
  (hq:A.satisfies m v Q)(hh:f.eval A.base.x≠A.base.y):
  (Polynomial.X-Polynomial.C A.base.x)^v∣read Q f z:=by
 let u:=Polynomial.taylor A.base.x f
 have hp:pour u z A.base.base=Polynomial.taylor A.base.x f:=by
  simp only[Station.base,hs,Bool.false_eq_true,ite_false,pour_axis,u]
 have hc:Polynomial.X∣fall u z A.base.G:=by
  apply fall_dvd
  rw[show u.eval 0=f.eval A.base.x from taylor_0 ..]
  have he:=ht.1
  simp only[Station.covers,hs,Bool.false_eq_true,ite_false] at he
  exact he hh
 refine recover hq u hp v (by simp[Station.orders,Station.extra,hs]) ?_
 intro k
 simp only[block,hs,Bool.false_eq_true,ite_false,map_mul,map_pow,pour_C]
 rw[mul_assoc]
 apply dvd_mul_of_dvd_right
 have hd:=mul_dvd_mul (pow_dvd_pow_of_dvd hc ((v-k)%2))
  (pow_dvd_pow_of_dvd (ht.2 hs hh) ((v-k)/2))
 rw[←pow_mul,←pow_add,Nat.mod_add_div] at hd
 exact hd
theorem vanish(ht:A.covers f z)(hq:A.satisfies m v Q):
  (Polynomial.X-Polynomial.C A.base.x)^(A.base.contact m v f)∣read Q f z:=by
 unfold Station.contact Station.extra
 cases hs:A.base.slope<;>by_cases hh:f.eval A.base.x=A.base.y
 · simpa only[hh,ite_true,Bool.false_eq_true,ite_false] using value_hit hs hq hh z
 · simpa only[hh,ite_false,zero_add,Bool.false_eq_true] using value_miss hs ht hq hh
 · simpa only[hh,ite_true,add_zero] using slope_hit hs ht hq hh
 · simp[hh]
end
/- QuartzDouble -/
section
variable{w₁ w₂:ℕ}{ι:Type} [Fintype ι]
abbrev grid(A:ι→Relay e):ι→ Station 2 3 e:=fun i=>(A i).base
theorem read_poles{Q:Series B C D h}{P:Pole w₁}{R:Pole w₂}
  (A:ι→Relay e)(ha:Function.Injective fun i=>(A i).base.x)
  (hp:avoids P (grid A))(hr:avoids R (grid A))(hpr:IsCoprime P.divisor R.divisor)
  (f:Polynomial L)(z:L)(hf:f.natDegree≤D)
  (hw:∀i,(A i).covers f z)(hs:∀i,(A i).satisfies m v Q)
  (hw₁:P.works f z)(hw₂:R.works f z)
  (hx:P.project B C D h Q=0)(hy:R.project B C D h Q=0)
  (hc:h≤B*P.divisor.natDegree+B*R.divisor.natDegree + ∑i,(A i).base.contact m v f):
  read Q f z=0:=by
 let j (i:ι):=(A i).base.contact m v f
 let b (i:ι):=(Polynomial.X-Polynomial.C (A i).base.x)^j i
 have hd:(∏i,b i)∣read Q f z:=
  Fintype.prod_dvd_of_coprime (fun i k hik=>
   (Polynomial.pairwise_coprime_X_sub_C ha hik).pow) (fun i=>Relay.vanish (hw i) (hs i))
 have he:(∏i,b i).natDegree= ∑i,(A i).base.contact m v f:=by
  rw[Polynomial.natDegree_prod_of_monic _ _ (fun i _=>(Polynomial.monic_X_sub_C _).pow _)]
  simp only[b,j,Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one]
 have h₀:P.divisor^B*R.divisor^B∣read Q f z:=
  hpr.pow.mul_dvd (P.read_dvd hx hw₁) (R.read_dvd hy hw₂)
 have h₁:=((coprime_grid (B:=B) hp j).mul_left
  (coprime_grid (B:=B) hr j)).mul_dvd h₀ hd
 by_contra hn
 have hb: ∏i,b i≠0:=ne_zero_of_dvd_ne_zero hn hd
 have h₂:=Polynomial.natDegree_le_of_dvd h₁ hn
 change (P.divisor^B*R.divisor^B * ∏i,b i).natDegree≤_ at h₂
 rw[Polynomial.natDegree_mul (ne_zero_of_dvd_ne_zero hn h₀) hb,
  Polynomial.natDegree_mul (pow_ne_zero _ P.nz) (pow_ne_zero _ R.nz),
  Polynomial.natDegree_pow,Polynomial.natDegree_pow,he] at h₂
 exact(hc.trans h₂).not_gt ((Polynomial.natDegree_lt_iff_degree_lt hn).mpr (read_degree Q z hf))
theorem interpolation_poles(P:Pole w₁)(R:Pole w₂)
  (A:ι→Relay e)(ha:Function.Injective fun i=>(A i).base.x)
  (hp:avoids P (grid A))(hr:avoids R (grid A))(hpr:IsCoprime P.divisor R.divisor)
  (B C D m v a h:ℕ)
  (hh:h≤B*P.divisor.natDegree+B*R.divisor.natDegree+(a*m+residue (grid A)*v))
  (hd:(∑i,(A i).bill B C D h m v) +
   (Pole.size B C w₁ P.divisor.natDegree+Pole.size B C w₂ R.divisor.natDegree) <
   finrank L (Series B C D h)):
  ∃H:Law,H≠0∧H.degreeOf 0≤B∧H.degreeOf 1=0∧H.degreeOf 2=0 ∧
   H.degreeOf 3≤C∧ ∀(g:Decoders) (z:K),
    let f:=liftPoly (g z)
    let l:=algebraMap K L z
    f.natDegree≤D→a≤ score (grid A) f→(∀i,(A i).covers f l) →
    P.works f l→R.works f l→eval (Curve.scalarPoint g z) H=0:=by
 let M:=(P.project B C D h).prod (R.project B C D h)
 rw[←P.project_dim,←R.project_dim,←finrank_prod] at hd
 obtain⟨Q,hQ,hM,hs⟩:=Relay.choose A m v M hd
 obtain⟨h₀,h₁,h₂,h₃⟩:=law_degree Q
 refine⟨law Q,law_ne hQ,h₀,h₁,h₂,h₃,?_⟩
 intro g z f l hf hh' hw hw₁ hw₂
 rw[law_eval,read_poles A ha hp hr hpr f l hf hw hs hw₁ hw₂ (congrArg Prod.fst hM)
  (congrArg Prod.snd hM),map_zero]
 have hs':=contact_total (grid A) f m v
 unfold grid at hs'
 rw[hs']
 exact hh.trans (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_right _ hh') _) _)
end
/- QuartzDebit -/
section
open Station (orders extra width power)
variable(A:Relay e)
def fee₀(B m v:ℕ):=
 ∑j∈range (A.base.orders m v),(A.base.width B j-(A.base.width B j-A.charge m v j))
def fee₁(B m v:ℕ):=
 ∑j∈range (A.base.orders m v),(A.base.width B j-A.charge m v j)*A.base.power m v j
theorem bill_le(B C D h m v:ℕ):
  A.bill B C D h m v≤A.fee₀ B m v*(C+1)+A.fee₁ B m v*e:=by
 unfold bill fee₀ fee₁
 rw[sum_mul,sum_mul,←sum_add_distrib,←Fin.sum_univ_eq_sum_range]
 exact sum_le_sum fun j _=>cost_estimate (A.base.width B j) (C+1)
  (A.charge m v j) (A.base.power m v j) e
theorem nm9A(C D h:ℕ):
  (C+1)*(116*h)≤finrank L (Series 115 C D h)+(C+1)*(D*6670):=by
 rw[dimension,←Nat.mul_add]
 apply Nat.mul_le_mul_left
 have hs:(∑j:Fin (115+1),(j:ℕ))=6670:=by
  rw[Fin.sum_univ_eq_sum_range (fun j=>j)]
  decide
 have h₀:=sum_le_sum (s:=(univ:Finset (Fin (115+1))))
  (fun j _=>(show h≤h-D*(j:ℕ)+D*(j:ℕ) by omega))
 rw[sum_add_distrib,←mul_sum,hs,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h₀
 exact h₀
theorem nfi3(C w n:ℕ):
  Pole.size 115 C w n=(C+1)*6670*n+w*513590*n:=by
 have h₁:(∑i∈range 116,(115-i))=6670:=by decide
 have h₂:(∑i∈range 116,(115-i)^2)=513590:=by decide
 calc
  _= ∑i∈range 116,((C+1)*(115-i)*n+w*(115-i)^2*n):=by
   refine sum_congr rfl fun i _=> ?_
   ring
  _=_:=by rw[sum_add_distrib,←sum_mul,←sum_mul,←mul_sum,←mul_sum,h₁,h₂]
end
end Relay
end Sheet
/- QuartzAffineFlex -/
section
namespace Sheet
variable{B C D h m v e:ℕ}
namespace Relay
open Station (orders extra width power)
theorem flex_bill(A:Relay e)(D h:ℕ):
  A.bill 115 (325*e) D h 65 14 ≤
   1452*(325*e+1)+5313*e+(if A.base.slope≠true then 638015*e+1974 else 0):=by
 refine(A.bill_le ..).trans ?_
 cases hs:A.base.slope
 · have h₀:A.fee₀ 115 65 14=3426:=by
    simp only[fee₀,orders,extra,width,charge,hs,Bool.false_eq_true,ite_false]
    decide
   have h₁:A.fee₁ 115 65 14=1778:=by
    simp only[fee₁,orders,extra,width,charge,power,hs,Bool.false_eq_true,ite_false]
    decide
   rw[h₀,h₁,ite_eq_left Dp]
   omega
 · have h₀:A.fee₀ 115 65 14=1452:=by
    simp only[fee₀,orders,extra,width,charge,hs,ite_true]
    decide
   have h₁:A.fee₁ 115 65 14=5313:=by
    simp only[fee₁,orders,extra,width,charge,power,hs,ite_true]
    decide
   rw[h₀,h₁,ite_eq_right Dp,add_zero]
theorem flex_slack{e b D f:ℕ}(he:2130706434≤e)(hb:1014≤b)
  (hd:D≤131071+b)(hf:f≤262144):
  262144*(1452*(325*e+1)+5313*e)+f*(638015*e+1974) +
   (Pole.size 115 (325*e) 1 b+Pole.size 115 (325*e) p b)+(325*e+1)*(D*6670) <
   (325*e+1)*(116*(115*b+115*b+(178295*65+f*14))):=by
 rw[nfi3,nfi3]
 unfold Soft.Twist.p
 have hde:=Nat.mul_le_mul_right e hd
 have hfe:=Nat.mul_le_mul_right e hf
 have hbe:=Nat.mul_le_mul_left (b-1014) he
 rw[Nat.mul_sub_right_distrib,Nat.mul_sub_right_distrib] at hbe
 have hm₁:=Nat.mul_le_mul_right 2130706434 hb
 have hm₂:=Nat.mul_le_mul_right e hb
 have hprod:b*2130706434+1014*e≤b*e+1014*2130706434:=by omega
 linarith only[hd,hde,hf,hfe,hprod,he,hb]
def budgetHeight(b f:ℕ):=115*b+115*b+(178295*65+f*14)
theorem flex_budget(A:I→Relay e){b D:ℕ}(he:2130706434≤e)
  (hb:1014≤b)(hd:D≤131071+b):
  (∑i,(A i).bill 115 (325*e) D (budgetHeight b (residue (grid A))) 65 14) +
   (Pole.size 115 (325*e) 1 b+Pole.size 115 (325*e) p b) <
   finrank L (Series 115 (325*e) D (budgetHeight b (residue (grid A)))):=by
 have hw:residue (grid A)≤262144:=by
  unfold residue
  exact(card_filter_le _ _).trans (by rw[card_univ,IRSProfile.card_index])
 refine lt_of_le_of_lt (Nat.add_le_add_right (sum_le_sum fun i _=>
  flex_bill (A i) _ _) _) ?_
 rw[sum_add_distrib,sum_const,card_univ,IRSProfile.card_index,smul_eq_mul,
  ←sum_filter,sum_const,smul_eq_mul]
 exact Nat.lt_of_add_lt_add_right ((flex_slack he hb hd hw).trans_le (nm9A ..))
end Relay
end Sheet
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
open Sheet
variable{e:ℕ}
theorem Input.flex_station(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (A:I→Relay e)(he:2130706434≤e)
  (hx:∀i,(A i).base.x=anchor i)(hy:∀i,(A i).base.y=symbol r i)
  (hw:∀z∈Γ, ∀i,(A i).covers (liftPoly (g z)) (algebraMap K L z)):
  Γ.card≤330100*e+96:=by
 have hinj:Function.Injective (fun i=>(A i).base.x):=by
  exact(fun i j hij=>anch_injective ((hx i).symm.trans (hij.trans (hx j))))
 have hb:1014≤B.natDegree:=by
  have:=h.lower
  omega
 obtain⟨P,R,hP,hR,hpr,hu,hv,hz⟩:=posts h
 have hp:avoids P (Relay.grid A):=fun i=>by rw[hx];exact hu i
 have hr:avoids R (Relay.grid A):=fun i=>by rw[hx];exact hv i
 let D:=131071+B.natDegree-a
 let L₀:=Relay.budgetHeight B.natDegree (residue (Relay.grid A))
 obtain⟨H,hn,h₀,h₁,h₂,h₃,hh⟩:=Relay.interpolation_poles P R A hinj hp hr hpr 115 (325*e) D 65 14
  178295 L₀ (by rw[hP,hR];exact le_rfl)
  (by rw[hP,hR];exact Relay.flex_budget A he hb (Nat.sub_le ..))
 have he':∀z∈Γ,eval (Curve.scalarPoint g z) H=0:=by
  intro z hz'
  obtain⟨hw₁,hw₂⟩:=hz z (hΓ hz')
  apply hh g z _ _ (hw z hz') hw₁ hw₂
  · exact Polynomial.natDegree_map_le.trans (h.degree z (hΓ hz'))
  · rw[score_eq hx hy]
    exact h.hits z (hΓ hz')
 have:=h.scalar_small hΓ hn h₁ h₂ h₀ h₃ Dp Dp he'
 omega
open Sheet.Seven
theorem Input.quartic_flex(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  {H:Law}{e:ℕ}(hn:H≠0)(hv:degreeOf 1 H≤1)
  (hm:degreeOf 2 H<p)(hx:jetDegree H≤4)(hl:degreeOf 0 (pderiv 1 H)≤1)
  (he:seedDegree H≤e)(he₀:2130706434≤e)
  (hc:Counts g Γ H):Γ.card≤330100*e+96:=by
 let f (z:Γ):=liftPoly (g z)
 let l (z:Γ):=algebraMap K L z
 have ht (i:I):Seven.Allowed f l (anchor i) (symbol r i) e:=by
  exact Seven.allowed_of_value7 (f:=f) (a:=l) (Seven.entries_ne hn hm he hx hl hv)
   (fun z=>Seven.entries_apply he hx hl hv (hc z z.property)) _ _
 unfold Seven.Allowed at ht
 choose A hx hy hw using ht
 exact h.flex_station hΓ A he₀ hx hy fun z hz i=>hw i ⟨z,hz⟩
end
end
section
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
/- QuartzWeakFour -/
section
open Sheet Sheet.Seven
variable{P:Panel}{H:Law}{d:Exp}{E i j:ℕ}
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
theorem entries_four_ne(hn:H≠0)(hm:degreeOf 3 H=0)(he:seedDegree H≤E)
  (hx:jetDegree H≤4)(hl:degreeOf 0 (pderiv 1 H)≤1)(hv:degreeOf 1 H≤1):
  Seven.entries E H≠0:=by
 intro hz
 obtain⟨d,hd⟩:=support_nonempty.mpr hn
 obtain⟨i,hi⟩:=Seven.jetsSmall_exists _ (Seven.jetsSmall_index hx hl hv d hd)
 have hh:=slice_low_ne hm hd
 let Q:=slice H (d 0) (d 1)
 have ht:Q.natDegree<E+1:=Nat.lt_succ_of_le ((slice_degree ..).trans he)
 apply Polynomial.leadingCoeff_ne_zero.mpr hh
 have hv':Seven.entries E H (i,⟨Q.natDegree,ht⟩)=0:=congrFun hz _
 simp only[Seven.entries,hi,jetIndex] at hv'
 exact hv'
theorem weak_four(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (hn:H≠0)(hv:degreeOf 1 H≤1)(hm:degreeOf 3 H=0)
  (hx:jetDegree H≤4)(hl:degreeOf 0 (pderiv 1 H)≤1)
  (he:seedDegree H≤E)(hE:2130706434≤E)
  (hc:Counts g Γ H):Γ.card≤330100*E+96:=by
 let f (z:Γ):=liftPoly (g z)
 let l (z:Γ):=algebraMap K L z
 have ht (i:I):Seven.Allowed f l (anchor i) (symbol r i) E:=by
  exact Seven.allowed_of_value7 (f:=f) (a:=l) (entries_four_ne hn hm he hx hl hv)
   (fun z=>Seven.entries_apply he hx hl hv (hc z z.property)) _ _
 unfold Seven.Allowed at ht
 choose A hx hy hw using ht
 exact h.flex_station hΓ A hE hx hy fun z hz i=>hw i ⟨z,hz⟩
theorem raw_weak_four(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (hn:P≠0)(hv:degreeOf 1 P≤1)(hx:jdeg P≤4)(ht:Thin P)
  (he:degreeOf 3 P≤E)(hE:2130706434≤E)
  (hf:Solves (raw g) Γ P):Γ.card≤330100*E+96:=
 weak_four h hΓ (place_ne hn) ((place_deg₁ P).trans hv) (place_deg₃ P)
  ((place_jdeg P).trans hx) (place_slope ht) ((place_seed P).trans he) hE (place_count hf)
variable{J:Switch}{f:Decoders}
theorem Transfer.weak_four(ht:Transfer J f g t)(h:Input r g t B V F a w)
  (hE:2130706434≤E)(hΓ:Γ⊆t)
  (hn:P≠0)(hv:degreeOf 1 P=1)(hu:jdeg P≤4)
  (hl:degreeOf 0 (slope P)≤1)(he:degreeOf 3 P+4≤E)
  (hf:Solves (raw f) Γ P):Γ.card≤330100*E+96:=by
 have hb:=ht.toBase
 have hc:=hb.base_linear
 have hd:degreeOf 3 (J.map2.lift (jdeg P+degreeOf 1 P) P)≤E:=
  (hb.out_seed ht.degreeB ht.degreeF ht.degreeG _ P).trans
   ((Nat.add_le_add_left hu _).trans he)
 exact raw_weak_four h hΓ (hb.lift_ne hn le_rfl) ((hc.slope _ P).trans hv.le)
  ((hc.jet _ P).trans hu) (hc.thin _ (thin_of hv.le hl)) hd hE (ht.back hΓ hf)
end
/- QuartzFan -/
section
variable{P Q:Panel}{H:Law}{d:Exp}{n:ℕ}
def Fan(P:Panel)(n:ℕ):= ∀d∈P.support,d 1=0∨d 0+d 1≤n+1
theorem label_fan(hv:degreeOf 1 H≤1)(hl:degreeOf 0 (pderiv 1 H)≤n)
  (hhd:d∈(pack H).support):d 1=0∨d 0+d 1≤n+1:=by
 obtain⟨d,hd,rfl⟩:=reindex_index (H:=H) (f:=packExp) hhd
 rw[packExp0,packExp1]
 have h₁:=(le_degreeOf_of_mem_support 1 hd).trans hv
 have ht:d 1=1→d 0≤n:=by
  intro he
  let m:=d-Finsupp.single 1 1
  have hh:m+Finsupp.single 1 1=d:=by
   ext j
   by_cases hj:j=1
   · subst j
     simp[m,he]
   · simp[m,hj]
  have hₘ:m∈(pderiv 1 H).support:=by
   rw[MvPolynomial.mem_support_iff,coeff_pderiv,hh]
   simpa[m,he] using MvPolynomial.mem_support_iff.mp hd
  have hk:=(le_degreeOf_of_mem_support 0 hₘ).trans hl
  simpa[m] using hk
 omega
theorem clear_fan(hv:degreeOf 1 H≤1)(hl:degreeOf 0 (pderiv 1 H)≤n)
  (v:Exp→ Polynomial L):Fan (clearLaw (pack H) v) n:=by
 intro d hd
 obtain⟨e,he,hm⟩:=mem_biUnion.mp (support_sum hd)
 have he' (i:Fin 4) (hi:i≠2):d i≤e i:=by
  refine(le_degreeOf_of_mem_support i hm).trans ((degreeOf_mul_le ..).trans ?_)
  rw[xp_deg hi,zero_add,degreeOf_monomial_eq _ _ one_ne_zero]
 rcases label_fan hv hl he with hs|hs
 · exact Or.inl (Nat.eq_zero_of_le_zero ((he' 1 Dp).trans hs.le))
 · exact Or.inr ((Nat.add_le_add (he' 0 Dp) (he' 1 Dp)).trans hs)
theorem Fan.slope_degree(hp:Fan P n):degreeOf 0 (slope P)≤n:=by
 refine degreeOf_le_iff.mpr fun d hd=> ?_
 have ht:=hp (d+Finsupp.single 1 1) (derivative_index (i:=1) hd)
 simp at ht
 omega
theorem Fan.divide(hp:Fan (P*Q) n)(hv:degreeOf 1 Q=0)
  (hq:Q≠0):degreeOf 0 (slope P)≤n:=by
 have hh:=hp.slope_degree
 have he:slope (P*Q)=slope P*Q:=by
  rw[slope,slope,pderiv_mul,pderiv_eq_zero_of_degreeOf_eq_zero hv,mul_zero,add_zero]
 rw[he] at hh
 by_cases hz:slope P=0
 · simp[hz]
 rw[degreeOf_mul_eq hz hq] at hh
 omega
namespace Map2
variable{M:Map2}
theorem Linear.fan(h:M.Linear)(k:ℕ)(hp:Fan P n):Fan (M.lift k P) n:=by
 intro d hd
 obtain⟨e,he,hm⟩:=mem_biUnion.mp (support_sum hd)
 rcases hp e he with hh|hh
 · exact Or.inl (Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 hm).trans
    ((h.mono_slope ..).trans hh.le)))
 · exact Or.inr ((jdeg_index hm).trans ((h.mono_jet ..).trans hh))
end Map2
theorem clear_chosen(H:Law)(hc:degreeOf 2 H=0):
  ∃(v:Exp→ Polynomial L) (b:XField),b≠0∧embed (clearLaw H v)=MvPolynomial.C b*H:=by
 obtain⟨b,hb⟩:=IsLocalization.exist_integer_multiples
  (nonZeroDivisors (Polynomial L)) H.support (fun d=>H.coeff d)
 have hu (d:Exp):∃u:Polynomial L,d∈H.support →
   algebraMap (Polynomial L) XField u=algebraMap (Polynomial L) XField b.val*H.coeff d:=by
  by_cases hd:d∈H.support
  · have hm:∃u:Polynomial L,algebraMap (Polynomial L) XField u =
      algebraMap (Polynomial L) XField b.val*H.coeff d:=by
     rw[←Algebra.smul_def]
     exact hb d hd
    obtain⟨u,h⟩:=hm
    exact⟨u,fun _=>h⟩
  · exact⟨0,fun h=>(hd h).elim⟩
 choose v hv using hu
 exact⟨v,_,(map_ne_zero_iff _ (RatFunc.algebraMap_injective L)).mpr
  (nonZeroDivisors.ne_zero b.property),embed_clear hc hv⟩
end
/- QuartzFanShift -/
section
open Sheet
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{P:Panel}{H:Law}{J:Switch}{f:Decoders}{E n:ℕ}
theorem raw_quartic(hn:H≠0)(hm:degreeOf 2 H<p)
  (hx:jetDegree H≤4)(hv:degreeOf 1 H≤1)
  (hl:degreeOf 0 (pderiv 1 H)≤n)(he:seedDegree H≤E)
  (hc:Counts g Γ H):
  ∃P:Panel,P≠0∧jdeg P≤4∧degreeOf 1 P≤1∧Fan P n ∧
   degreeOf 3 P≤E∧Solves (raw g) Γ P:=by
 obtain⟨v,b,hb,h₀⟩:=clear_chosen (pack H) (pack_degree2 H)
 let P:=clearLaw (pack H) v
 have hp:P≠0:=by
  intro hz
  change embed P=_ at h₀
  rw[hz,map_zero] at h₀
  exact mul_ne_zero (C_ne_zero.mpr hb) (pack_ne hm hn) h₀.symm
 refine⟨P,hp,(clear_jdeg _ _).trans ((pack_jdeg H).trans hx),
  (clear_deg Dp _ _).trans ((pack_degree1 H).trans hv),clear_fan hv hl _,
  (clear_deg Dp _ _).trans ((pack_degree3 H).trans he),?_⟩
 intro z hz
 apply RatFunc.algebraMap_injective L
 change embed P=_ at h₀
 rw[raw,←embed_eval,map_zero,h₀,map_mul,lifted,pack_eval]
 exact mul_eq_zero_of_right _ (hc z hz)
theorem Transfer.shift₄(ht:Transfer J f g t)(hΓ:Γ⊆t)
  (hn:P≠0)(hv:degreeOf 1 P≤1)(hu:jdeg P≤4)(hl:Fan P n)(hz:degreeOf 3 P+9≤E)
  (hf:Solves (raw g) Γ P):
  ∃Q:Panel,Q≠0∧jdeg Q≤4∧degreeOf 1 Q≤1∧Fan Q n∧degreeOf 3 Q+4≤E ∧
   Solves (raw f) Γ Q:=by
 let Q:=J.rev.map2.lift 5 P
 have hx:jdeg P+degreeOf 1 P≤5:=by omega
 have he:=ht.toBase.revBase
 have hs:degreeOf 3 Q≤degreeOf 3 P+5:=
  ht.toBase.in_seed ht.degreeB ht.degreeF ht.degreeG hx
 refine⟨Q,he.lift_ne hn hx,(he.base_linear.jet _ _).trans hu,
  (he.base_linear.slope _ _).trans hv,he.base_linear.fan _ hl,by omega,?_⟩
 intro z hz
 have hh:=ht.toBase.fit_rev (ht.fit z (hΓ hz))
 exact(he.fit_spec hh).zero hx (hf z hz)
end
end Pressure
end
section
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
section
variable{B C D h m v e:ℕ}
/- QuartzBundle -/
section
structure Bundle(e:ℕ) where
 base:Station 2 3 e
 plain:base.slope=false
 cap:ℕ
 block₀:ℕ→ Wall
 span:ℕ→ℕ
 seedCost:ℕ→ℕ
 nz:∀k,(block₀ k).coeff 0≠0
 band:∀k,Band 0 (span k) (seedCost k*e) (block₀ k)
namespace Bundle
variable(A:Bundle e)
def covers(f:Polynomial L)(z:L):Prop:=
 f.eval A.base.x≠A.base.y→ ∀k,k≤A.cap →
  Polynomial.X^k∣pour (Polynomial.taylor A.base.x f) z (A.block₀ k)
def orders(m:ℕ):=m+A.cap
def term(m:ℕ)(f:Polynomial L):=(if f.eval A.base.x=A.base.y then m else 0)+A.cap
def charge(m j:ℕ):=m+A.cap-j+A.span (A.cap-j)
def power(_m j:ℕ):=A.seedCost (A.cap-j)
def block(m j:ℕ):Wall:=
 Polynomial.C (offset A.base.y)^(m+A.cap-j)*A.block₀ (A.cap-j)
theorem block_ne(m j:ℕ):(A.block m j).coeff 0≠0:=by
 have hn:=A.nz (A.cap-j)
 rw[Polynomial.coeff_zero_eq_eval_zero] at hn
 rw[block,Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_mul,
  Polynomial.eval_pow,Polynomial.eval_C]
 exact mul_ne_zero (pow_ne_zero _ (offset_ne A.base.y)) hn
theorem block_band(m j:ℕ):
  Band 0 (A.charge m j) (A.power m j*e) (A.block m j):=by
 have hb:=((Band.C (s:=0) (offset_deg₀ A.base.y) (offset_deg₁ A.base.y)).pow
   (m+A.cap-j)).mul (A.band (A.cap-j))
 refine hb.mono (by unfold charge;omega) ?_
 rw[zero_mul,zero_add]
 exact le_rfl
def clause(B C D h m j:ℕ):Clause (Series B C D h) where
 width:=A.base.width B j
 height:=C+1
 cols:=A.base.width B j-A.charge m j
 rows:=C+1-A.power m j*e
 factor:=(A.block m j).coeff 0
 ne:=A.block_ne m j
 horizontal:=by have:=(A.block_band m j 0).1;omega
 vertical:=by have:=(A.block_band m j 0).2;omega
 lhs:=row A.base.x A.base.base j
 shape:=(A.base.clause B C D h m A.cap j).shape
def bill(B C D h m:ℕ):=
 ∑j:Fin (A.orders m),(A.clause B C D h m j).cost
abbrev steps(m:ℕ):=Fin (A.orders m)
abbrev column(B C m:ℕ) (j:ℕ):=
 ↥(rect (A.base.width B j-A.charge m j) (C+1-A.power m j*e))
abbrev filling(B C m:ℕ):=(j:A.steps m)→ A.column B C m j
abbrev slots(B C m:ℕ):=(j:A.steps m)→ ↥(rect (A.base.width B j) (C+1))
def entry(m j k:ℕ):Row:=
 (Polynomial.X^k*A.block m k).coeff j
theorem entry_le(m:ℕ){j k:ℕ}(hk:j<k):A.entry m j k=0:=by
 rw[entry,Polynomial.coeff_X_pow_mul',ite_eq_right (Nat.not_le_of_lt hk)]
theorem entry_diag(m j:ℕ):A.entry m j j≠0:=by
 rw[entry,Polynomial.coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self]
 exact A.block_ne m j
theorem entry_room(j k:ℕ)(p:A.column B C m k):
  A.entry m j k*p.val∈rect (A.base.width B j) (C+1):=by
 rcases lt_or_ge j k with hh|hh
 · rw[A.entry_le _ hh,zero_mul]
   exact Submodule.zero_mem _
 rw[entry,Polynomial.coeff_X_pow_mul',ite_eq_left hh]
 have hw:A.base.width B k≤A.base.width B j:=by
  unfold Station.width
  split<;>omega
 have hb:=A.block_band m k (j-k)
 exact rect_mul p.property (by omega) (by omega)
def vector(b:A.filling B C m)(j:A.steps m):Row:=
 ∑k:A.steps m,A.entry m j k*(b k).val
theorem vector_room(b:A.filling B C m)(j:A.steps m):
  A.vector b j∈rect (A.base.width B j) (C+1):=
 Submodule.sum_mem _ (fun k _=>A.entry_room j k (b k))
theorem vector_ne(b:A.filling B C m)(hb:∀j,A.vector b j=0):b=0:=by
 funext i
 induction i using WellFoundedLT.induction with
 | ind i ih=>
  apply Subtype.ext
  have hz:=hb i
  rw[vector,Finset.sum_eq_single i] at hz
  · exact(mul_eq_zero.mp hz).resolve_left (A.entry_diag _ _)
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with h₁|h₁
    · have hz':(b k).val=0:=congrArg Subtype.val (ih k h₁)
      rw[hz',mul_zero]
    · rw[A.entry_le _ h₁,zero_mul]
  · exact fun hh=>(hh (mem_univ i)).elim
def operator(B C D h m:ℕ):Series B C D h×A.filling B C m →ₗ[L] A.slots B C m where
 toFun p j:=⟨row A.base.x A.base.base j p.1-A.vector p.2 j,
  Submodule.sub_mem _ ((A.base.clause B C D h m A.cap j).shape p.1) (A.vector_room p.2 j)⟩
 map_add' p q:=by
  ext j:1
  apply Subtype.ext
  simp only[vector,Prod.fst_add,Prod.snd_add,Pi.add_apply,Submodule.coe_add,
   map_add,mul_add,sum_add_distrib]
  abel
 map_smul' a p:=by
  ext j:1
  apply Subtype.ext
  simp only[vector,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,Submodule.coe_smul,
   map_smul,RingHom.id_apply,smul_sub,mul_smul_comm,smul_sum]
def polynomial(b:A.filling B C m):Wall:=
 ∑k:A.steps m,Polynomial.X^(k:ℕ)*A.block m k*Polynomial.C (b k).val
theorem polynomial_coeff(b:A.filling B C m)(j:A.steps m):
  (A.polynomial b).coeff j=A.vector b j:=by
 rw[polynomial,Polynomial.finsetSum_coeff]
 simp only[Polynomial.coeff_mul_C,vector,entry]
theorem room(B C D h m:ℕ):
  finrank L (A.slots B C m)≤A.bill B C D h m+finrank L (A.filling B C m):=by
 rw[finrank_pi_fintype,finrank_pi_fintype,bill,←sum_add_distrib]
 simp only[column,rect_finrank,Clause.cost,clause]
 exact sum_le_sum fun i _=>by omega
end Bundle
end
/- QuartzBundleRead -/
section
namespace Bundle
variable{ι:Type} [Fintype ι]{W:Type} [AddCommGroup W][Module L W][Module.Finite L W]
variable(A:ι→Bundle e)
abbrev packing(B C m:ℕ):=(i:ι)→(A i).filling B C m
abbrev slice(B C m:ℕ):=(i:ι)→(A i).slots B C m
def combine(B C D h m:ℕ):
  Series B C D h×packing A B C m →ₗ[L] slice A B C m:=
 LinearMap.pi fun i=>((A i).operator B C D h m).comp
  ((LinearMap.fst L _ _).prod ((LinearMap.proj i).comp (LinearMap.snd L _ _)))
def satisfies(S:Bundle e)(m:ℕ)(Q:Series B C D h):=
 ∃b:S.filling B C m,Polynomial.X^S.orders m ∣
  site S.base.x S.base.base Q-S.polynomial b
theorem choose(m:ℕ)(P:Series B C D h →ₗ[L] W)
  (hc:(∑i,(A i).bill B C D h m)+finrank L W<finrank L (Series B C D h)):
  ∃Q:Series B C D h,Q≠0∧P Q=0∧ ∀i,(A i).satisfies m Q:=by
 let F:=P.comp (LinearMap.fst L _ (packing A B C m))
 let M:=(combine A B C D h m).prod F
 have hd:finrank L (slice A B C m×W) <
   finrank L (Series B C D h×packing A B C m):=by
  rw[finrank_prod,finrank_prod,finrank_pi_fintype]
  conv_rhs=>rhs;rw[finrank_pi_fintype]
  refine lt_of_le_of_lt ?_ (Nat.add_lt_add_right hc _)
  rw[add_right_comm (∑i,(A i).bill B C D h m),←sum_add_distrib]
  exact Nat.add_le_add_right (sum_le_sum fun i _=>(A i).room B C D h m) _
 obtain⟨⟨Q,b⟩,hab,hn⟩:=Submodule.exists_mem_ne_zero_of_ne_bot
  (LinearMap.ker_ne_bot_of_finrank_lt (f:=M) hd)
 have ha:=congrArg Prod.fst (LinearMap.mem_ker.mp hab)
 have he (i:ι) (j:(A i).steps m):
   row (A i).base.x (A i).base.base j Q=(A i).vector (b i) j:=by
  exact sub_eq_zero.mp (congrArg Subtype.val (congrFun (congrFun ha i) j))
 refine⟨Q,?_,congrArg Prod.snd (LinearMap.mem_ker.mp hab),?_⟩
 · intro hQ
   apply hn
   refine Prod.ext hQ ?_
   funext i
   exact(A i).vector_ne (b i) fun j=>by rw[←he,hQ,map_zero]
 · intro i
   refine⟨b i,Polynomial.X_pow_dvd_iff.mpr ?_⟩
   intro j hj
   rw[Polynomial.coeff_sub,sub_eq_zero]
   exact(he i ⟨j,hj⟩).trans ((A i).polynomial_coeff (b i) ⟨j,hj⟩).symm
end Bundle
namespace Bundle
variable{A:Bundle e}{Q:Series B C D h}{f:Polynomial L}{z:L}
theorem recover(hq:A.satisfies m Q)(u:Polynomial L)
  (hu:pour u z A.base.base=Polynomial.taylor A.base.x f)
  (d:ℕ)(hd:d≤A.orders m)
  (hw:∀k,Polynomial.X^(d-k)∣pour u z (A.block m k)):
  (Polynomial.X-Polynomial.C A.base.x)^d∣read Q f z:=by
 obtain⟨b,hb⟩:=hq
 have ht:=map_dvd (pour u z) hb
 rw[map_pow,pour_X,map_sub,pour_site Q u f z _ _ hu] at ht
 have ht':Polynomial.X^d∣pour u z (A.polynomial b):=by
  rw[polynomial,map_sum]
  refine Finset.dvd_sum fun k _=> ?_
  rw[map_mul,map_mul,map_pow,pour_X]
  apply dvd_mul_of_dvd_left
  have hp:=mul_dvd_mul (dvd_refl ((Polynomial.X:Polynomial L)^(k:ℕ))) (hw k)
  rw[←pow_add] at hp
  exact(pow_dvd_pow _ (by omega:d≤(k:ℕ)+(d-(k:ℕ)))).trans hp
 exact remove_taylor ((dvd_sub_left ht').mp ((pow_dvd_pow _ hd).trans ht))
theorem value_hit(hs:A.base.slope=false)(hq:A.satisfies m Q)
  (hh:f.eval A.base.x=A.base.y)(z:L):
  (Polynomial.X-Polynomial.C A.base.x)^(m+A.cap)∣read Q f z:=by
 let u:=Polynomial.taylor A.base.x f
 have hp:pour u z A.base.base=Polynomial.taylor A.base.x f:=by
  simp only[Station.base,hs,Bool.false_eq_true,ite_false,pour_axis,u]
 have hc:Polynomial.X∣fall u z (offset A.base.y):=by
  apply fall_dvd
  rw[offset,map_sub,eval_X,eval_C]
  change u.eval 0-A.base.y=0
  exact sub_eq_zero.mpr ((taylor_0 _ _).trans hh)
 refine recover hq u hp (m+A.cap) le_rfl ?_
 intro k
 simp only[block,hs,Bool.false_eq_true,ite_false,map_mul,map_pow,pour_C]
 exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hc _) _
theorem vanish(ht:A.covers f z)(hq:A.satisfies m Q):
  (Polynomial.X-Polynomial.C A.base.x)^(A.term m f)∣read Q f z:=by
 unfold term
 split
 · exact value_hit A.plain hq ‹_› z
 · rename_i he
   rw[zero_add]
   have hp:pour (Polynomial.taylor A.base.x f) z A.base.base=Polynomial.taylor A.base.x f:=by
    simp only[Station.base,A.plain,Bool.false_eq_true,ite_false,pour_axis]
   refine recover hq _ hp _ (Nat.le_add_left ..) ?_
   intro k
   rw[block,map_mul]
   exact dvd_mul_of_dvd_right (ht he _ (Nat.sub_le ..)) _
end Bundle
end
end
/- QuartzBundlePost -/
section
variable{B C D h m e:ℕ}
namespace Bundle
variable{w₁ w₂:ℕ}{ι:Type} [Fintype ι]
abbrev grid(A:ι→Bundle e):ι→ Station 2 3 e:=fun i=>(A i).base
theorem read_poles{Q:Series B C D h}{P:Pole w₁}{R:Pole w₂}
  (A:ι→Bundle e)(ha:Function.Injective fun i=>(A i).base.x)
  (hp:avoids P (grid A))(hr:avoids R (grid A))(hpr:IsCoprime P.divisor R.divisor)
  (f:Polynomial L)(z:L)(hf:f.natDegree≤D)
  (hw:∀i,(A i).covers f z)(hs:∀i,(A i).satisfies m Q)
  (hw₁:P.works f z)(hw₂:R.works f z)
  (hx:P.project B C D h Q=0)(hy:R.project B C D h Q=0)
  (hc:h≤B*P.divisor.natDegree+B*R.divisor.natDegree + ∑i,(A i).term m f):
  read Q f z=0:=by
 let j (i:ι):=(A i).term m f
 let b (i:ι):=(Polynomial.X-Polynomial.C (A i).base.x)^j i
 have hd:(∏i,b i)∣read Q f z:=
  Fintype.prod_dvd_of_coprime (fun i k hik=>
   (Polynomial.pairwise_coprime_X_sub_C ha hik).pow) (fun i=>Bundle.vanish (hw i) (hs i))
 have he:(∏i,b i).natDegree= ∑i,(A i).term m f:=by
  rw[Polynomial.natDegree_prod_of_monic _ _ (fun i _=>(Polynomial.monic_X_sub_C _).pow _)]
  simp only[b,j,Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one]
 have h₀:P.divisor^B*R.divisor^B∣read Q f z:=
  hpr.pow.mul_dvd (P.read_dvd hx hw₁) (R.read_dvd hy hw₂)
 have h₁:=((coprime_grid (B:=B) hp j).mul_left
  (coprime_grid (B:=B) hr j)).mul_dvd h₀ hd
 by_contra hn
 have hb: ∏i,b i≠0:=ne_zero_of_dvd_ne_zero hn hd
 have h₂:=Polynomial.natDegree_le_of_dvd h₁ hn
 change (P.divisor^B*R.divisor^B * ∏i,b i).natDegree≤_ at h₂
 rw[Polynomial.natDegree_mul (ne_zero_of_dvd_ne_zero hn h₀) hb,
  Polynomial.natDegree_mul (pow_ne_zero _ P.nz) (pow_ne_zero _ R.nz),
  Polynomial.natDegree_pow,Polynomial.natDegree_pow,he] at h₂
 exact(hc.trans h₂).not_gt ((Polynomial.natDegree_lt_iff_degree_lt hn).mpr (read_degree Q z hf))
theorem interpolation_poles(P:Pole w₁)(R:Pole w₂)
  (A:ι→Bundle e)(ha:Function.Injective fun i=>(A i).base.x)
  (hp:avoids P (grid A))(hr:avoids R (grid A))(hpr:IsCoprime P.divisor R.divisor)
  (B C D m a h:ℕ)
  (hh:h≤B*P.divisor.natDegree+B*R.divisor.natDegree+(a*m+(∑i,(A i).cap)))
  (hd:(∑i,(A i).bill B C D h m) +
   (Pole.size B C w₁ P.divisor.natDegree+Pole.size B C w₂ R.divisor.natDegree) <
   finrank L (Series B C D h)):
  ∃H:Law,H≠0∧H.degreeOf 0≤B∧H.degreeOf 1=0∧H.degreeOf 2=0 ∧
   H.degreeOf 3≤C∧ ∀(g:Decoders) (z:K),
    let f:=liftPoly (g z)
    let l:=algebraMap K L z
    f.natDegree≤D→a≤ score (grid A) f→(∀i,(A i).covers f l) →
    P.works f l→R.works f l→eval (Curve.scalarPoint g z) H=0:=by
 let M:=(P.project B C D h).prod (R.project B C D h)
 rw[←P.project_dim,←R.project_dim,←finrank_prod] at hd
 obtain⟨Q,hQ,hM,hs⟩:=Bundle.choose A m M hd
 obtain⟨h₀,h₁,h₂,h₃⟩:=law_degree Q
 refine⟨law Q,law_ne hQ,h₀,h₁,h₂,h₃,?_⟩
 intro g z f l hf hh' hw hw₁ hw₂
 rw[law_eval,read_poles A ha hp hr hpr f l hf hw hs hw₁ hw₂ (congrArg Prod.fst hM)
  (congrArg Prod.snd hM),map_zero]
 simp only[term,sum_add_distrib,←sum_filter,sum_const,smul_eq_mul]
 exact hh.trans (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_right _ hh') _) _)
end Bundle
end
section
variable{B C D h m v e:ℕ}
namespace Bundle
/- QuartzBundleCost -/
section
variable(A:Bundle e)
def fee₀(B m:ℕ):=
 ∑j∈range (A.orders m),(A.base.width B j-(A.base.width B j-A.charge m j))
def fee₁(B m:ℕ):=
 ∑j∈range (A.orders m),(A.base.width B j-A.charge m j)*A.power m j
theorem bill_le(B C D h m:ℕ):
  A.bill B C D h m≤A.fee₀ B m*(C+1)+A.fee₁ B m*e:=by
 unfold bill fee₀ fee₁
 rw[sum_mul,sum_mul,←sum_add_distrib,←Fin.sum_univ_eq_sum_range]
 exact sum_le_sum fun j _=>cost_estimate (A.base.width B j) (C+1)
  (A.charge m j) (A.power m j) e
theorem ndq6(C D h:ℕ):
  (C+1)*(75*h)≤finrank L (Series 74 C D h)+(C+1)*(D*2775):=by
 rw[dimension,←Nat.mul_add]
 apply Nat.mul_le_mul_left
 have hs:(∑j:Fin (74+1),(j:ℕ))=2775:=by
  rw[Fin.sum_univ_eq_sum_range (fun j=>j)]
  decide
 have h₀:=sum_le_sum (s:=(univ:Finset (Fin (74+1))))
  (fun j _=>(show h≤h-D*(j:ℕ)+D*(j:ℕ) by omega))
 rw[sum_add_distrib,←mul_sum,hs,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h₀
 exact h₀
theorem size74(C w n:ℕ):
  Pole.size 74 C w n=(C+1)*2775*n+w*137825*n:=by
 have h₁:(∑i∈range 75,(74-i))=2775:=by decide
 have h₂:(∑i∈range 75,(74-i)^2)=137825:=by decide
 calc
  _= ∑i∈range 75,((C+1)*(74-i)*n+w*(74-i)^2*n):=by
   refine sum_congr rfl fun i _=> ?_
   ring
  _=_:=by rw[sum_add_distrib,←sum_mul,←sum_mul,←mul_sum,←mul_sum,h₁,h₂]
def bonus(d:ℕ):=if 4≤d then 24 else if 3≤d then 10 else 0
def spanAt(d k:ℕ):=
 if 4≤d then k/3+(if k%3=0 then 0 else 1) else 2*k
def powerAt(d k:ℕ):=
 if 4≤d then 6*(k/3)+(if k%3=2 then 3 else k%3) else k
structure Fits(d:ℕ):Prop where
 cap:A.cap=bonus d
 span:A.span=spanAt d
 power:A.seedCost=powerAt d
theorem local_bill(d:ℕ)(hf:A.Fits d)(D h:ℕ):
  A.bill 74 (400*e) D h 42 ≤
   903*(400*e+1)+(if 3≤d then 585*(400*e+1)+660*e else 0) +
    (if 4≤d then 831*(400*e+1)+5620*e else 0):=by
 refine(A.bill_le ..).trans ?_
 have hf₀:A.fee₀ 74 42=if 4≤d then 2319 else if 3≤d then 1488 else 903:=by
  simp only[fee₀,orders,Station.width,A.plain,Bool.false_eq_true,ite_false,
   charge,hf.cap,hf.span,bonus,spanAt]
  by_cases h4:4≤d
  · simp only[h4,ite_true];decide
  by_cases h3:3≤d<;>simp only[h4,h3,ite_false,ite_true]<;>decide
 have hf₁:A.fee₁ 74 42=if 4≤d then 6280 else if 3≤d then 660 else 0:=by
  simp only[fee₁,orders,Station.width,A.plain,Bool.false_eq_true,ite_false,
   charge,power,hf.cap,hf.span,hf.power,bonus,spanAt,powerAt]
  by_cases h4:4≤d
  · simp only[h4,ite_true];decide
  by_cases h3:3≤d<;>simp only[h4,h3,ite_false,ite_true]<;>decide
 rw[hf₀,hf₁]
 split_ifs<;>omega
end
/- QuartzBundleTest -/
section
variable{x y:L}{S:Polynomial L→ L→ Prop}{n d a k b:ℕ}
def Possible(x y:L)(e d:ℕ)(S:Polynomial L→ L→ Prop):Prop:=
 ∃A:Bundle e,A.base.x=x∧A.base.y=y∧A.Fits d ∧
  ∀f z,S f z→ A.covers f z
structure Test(x y:L) (S:Polynomial L→ L→ Prop) (n d b:ℕ) where
 w:Wall
 nz:w.coeff 0≠0
 bd:Band 0 d b w
 check:∀f z,S f z→f.eval x≠y →
  Polynomial.X^n∣pour (Polynomial.taylor x f) z w
namespace Test
def weaken(t:Test x y S n d b){d' b':ℕ}(hd:d≤d')(hb:b≤b'):
  Test x y S n d' b':=⟨t.w,t.nz,t.bd.mono hd hb,t.check⟩
def unit:Test x y S 0 0 0 where
 w:=Polynomial.C 1
 nz:=by simp
 bd:=Band.C (by simp) (by simp)
 check:=by intro f z _ _;rw[pow_zero];exact one_dvd _
def pow(t:Test x y S n d b)(k:ℕ):Test x y S (n*k) (d*k) (b*k) where
 w:=t.w^k
 nz:=by
  have hz:=t.nz
  rw[Polynomial.coeff_zero_eq_eval_zero] at hz
  rw[Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_pow]
  exact pow_ne_zero _ hz
 bd:=t.bd.pow k
 check:=by
  intro f z h hm
  rw[map_pow,pow_mul]
  exact pow_dvd_pow_of_dvd (t.check f z h hm) _
def mul{m u v:ℕ}(t:Test x y S n d b)(t':Test x y S m u v):
  Test x y S (n+m) (d+u) (b+v) where
 w:=t.w*t'.w
 nz:=by
  have hz:=t.nz
  have hz':=t'.nz
  rw[Polynomial.coeff_zero_eq_eval_zero] at hz hz'
  rw[Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_mul]
  exact mul_ne_zero hz hz'
 bd:=t.bd.mul t'.bd
 check:=by
  intro f z h hm
  rw[map_mul,pow_add]
  exact mul_dvd_mul (t.check f z h hm) (t'.check f z h hm)
end Test
theorem possible(T:∀k,Nonempty (Test x y S k (spanAt d k) (powerAt d k*e))):
  Possible x y e d S:=by
 let W (k:ℕ):=Classical.choice (T k)
 let base:Station 2 3 e:=⟨x,y,false,1,one_ne_zero,by simp,by simp⟩
 refine⟨⟨base,rfl,bonus d,fun k=>(W k).w,spanAt d,powerAt d,
  fun k=>(W k).nz,fun k=>(W k).bd⟩,rfl,rfl,⟨rfl,rfl,rfl⟩,?_⟩
 intro f z hf hm k hk
 have hc:=(W k).check f z hf hm
 exact hc
theorem possible_low(hx:d≤2):Possible x y e d S:=by
 let base:Station 2 3 e:=⟨x,y,false,1,one_ne_zero,by simp,by simp⟩
 refine⟨⟨base,rfl,bonus d,fun _=>Polynomial.C 1,spanAt d,powerAt d,
  fun k=>by simp,fun k=>Band.C (by simp) (by simp)⟩,rfl,rfl,⟨rfl,rfl,rfl⟩,?_⟩
 intro f z hf hm k hk
 change k≤bonus d at hk
 have hb:bonus d=0:=by unfold bonus;split_ifs<;>omega
 rw[show k=0 by omega,pow_zero]
 exact one_dvd _
theorem possible_three(t:Test x y S 1 2 e):Possible x y e 3 S:=by
 apply possible
 intro k
 have he:=t.pow k
 rw[one_mul,Nat.mul_comm e k] at he
 exact⟨he⟩
theorem possible_four(t:Test x y S 1 1 e)(u:Test x y S 2 1 (3*e))
  (v:Test x y S 3 1 (6*e)):Possible x y e 4 S:=by
 apply possible
 intro k
 have tr:Nonempty (Test x y S (k%3) (if k%3=0 then 0 else 1)
   ((if k%3=2 then 3 else k%3)*e)):=by
  rcases show k%3=0∨k%3=1∨k%3=2 by omega with h|h|h
  · simpa only[h,ite_true,zero_mul,show ¬ (0:ℕ)=2 by decide,ite_false] using
     (⟨Test.unit⟩:Nonempty (Test x y S 0 0 0))
  · simpa[h] using (⟨t⟩:Nonempty (Test x y S 1 1 e))
  · simpa[h] using (⟨u⟩:Nonempty (Test x y S 2 1 (3*e)))
 obtain⟨w⟩:=tr
 have ht:=(v.pow (k/3)).mul w
 rw[Nat.div_add_mod,one_mul,mul_assoc,Nat.mul_comm e (k/3),
   ←mul_assoc,←Nat.add_mul] at ht
 exact⟨ht⟩
end
end Bundle
end
end Sheet
end
end Quartz72
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzStamp -/
noncomputable section
namespace Quartz72
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
section
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable{B C D h m v e:ℕ}
namespace Stamp
def tint:Polynomial L →+* Row:=Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 1)
def dye:Polynomial L →+* Wall:=Polynomial.C.comp tint
theorem tint_C(a:L):tint (Polynomial.C a)=MvPolynomial.C a:=Polynomial.eval₂_C ..
theorem tint_X:tint Polynomial.X=MvPolynomial.X 1:=Polynomial.eval₂_X ..
theorem tint_ne{P:Polynomial L}(hn:P≠0):tint P≠0:=by
 let E:Row →+* Polynomial L:=MvPolynomial.eval₂Hom Polynomial.C ![0,Polynomial.X]
 have he:E.comp tint=RingHom.id (Polynomial L):=by
  apply Polynomial.ringHom_ext
  · intro a
    rw[RingHom.comp_apply,tint_C,RingHom.id_apply]
    exact MvPolynomial.eval₂Hom_C ..
  · rw[RingHom.comp_apply,tint_X,RingHom.id_apply]
    exact MvPolynomial.eval₂Hom_X' ..
 intro hz
 apply hn
 rw[←RingHom.id_apply (α:=Polynomial L) P,←he,RingHom.comp_apply,hz,map_zero]
theorem tint_degree(P:Polynomial L)(i:Fin 2):
  degreeOf i (tint P)≤P.natDegree*degreeOf i (MvPolynomial.X 1:Row):=by
 conv_lhs=>rw[P.as_sum_range_C_mul_X_pow,map_sum]
 refine(degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun d hd=> ?_)
 rw[map_mul,tint_C,map_pow,tint_X]
 refine(degreeOf_mul_le ..).trans ?_
 rw[degreeOf_C,zero_add]
 exact(degreeOf_pow_le ..).trans
  (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (mem_range.mp hd)))
theorem tint_zero(P:Polynomial L):degreeOf 0 (tint P)=0:=by
 have h:=tint_degree P 0
 rw[degreeOf_X_of_ne Dp,mul_zero] at h
 exact Nat.eq_zero_of_le_zero h
theorem dye_band{P:Polynomial L}{n:ℕ}(hd:P.natDegree≤n):
  Band 0 0 n (dye P):=by
 have h:=tint_degree P 1
 rw[degreeOf_X_self,mul_one] at h
 exact Band.C (tint_zero P).le (h.trans hd)
theorem dye_coeff(P:Polynomial L):(dye P).coeff 0=tint P:=Polynomial.coeff_C_zero
theorem dye_read(P u:Polynomial L)(z:L):
  pour u z (dye P)=Polynomial.C (P.eval z):=by
 rw[dye,RingHom.comp_apply,pour_C]
 have he:(fall u z).comp tint=Polynomial.C.comp (Polynomial.evalRingHom z):=by
  apply Polynomial.ringHom_ext
  · intro a
    rw[RingHom.comp_apply,tint_C,RingHom.comp_apply,Polynomial.coe_evalRingHom,
     Polynomial.eval_C]
    exact MvPolynomial.eval₂Hom_C ..
  · rw[RingHom.comp_apply,tint_X,RingHom.comp_apply,Polynomial.coe_evalRingHom,
     Polynomial.eval_X]
    exact MvPolynomial.eval₂Hom_X' ..
 exact DFunLike.congr_fun he P
theorem time_band:Band 0 0 0 Polynomial.X:=by
 intro j
 rw[Polynomial.coeff_X]
 split<;>simp
end Stamp
end Sheet
end
/- QuartzRigidData -/
section
open K1_14 (L liftPoly)
open scoped Classical Polynomial
namespace Rigid
open Polynomial
structure Data(R:Type) where
 k:R
 l:R
 a:R
 b:R
 c:R
 d:R
 e:R
 f:R
 g:R
 h:R
namespace Data
variable{R S:Type} [CommRing R][CommRing S]
def map(φ:R →+* S)(D:Data R):Data S:=
 ⟨φ D.k,φ D.l,φ D.a,φ D.b,φ D.c,φ D.d,φ D.e,φ D.f,φ D.g,φ D.h⟩
def alpha(D:Data R):=D.a*D.l^2-D.c*D.k*D.l-D.d*D.k^2
def beta(D:Data R):=
 5*D.alpha^2+2*(-D.a*D.l^2+(D.b+3*D.c)*D.k*D.l+4*D.d*D.k^2)*D.alpha +
  4*D.k*D.l*(D.e*D.l^3+D.f*D.k*D.l^2+D.g*D.k^2*D.l+D.h*D.k^3)
def lower(D:Data R)(u:R):=u^3*(D.l*u-D.k)
def first(D:Data R)(u v:R):= -D.a*u^2+D.c*u^3+D.d*u^4+D.k*u^2*v
def next(D:Data R)(u v:R):=
 D.e*u+D.f*u^2+D.g*u^3+D.h*u^4+(D.a*u+D.b*u^2)*v
def residual(D:Data R)(t u v:R):=D.lower u+t*D.first u v+t^2*D.next u v
def one(D:Data R)(U M:R):=D.l*U-D.k*M
def two(D:Data R)(T U M:R):=2*D.k*D.l*D.one U M-T*D.alpha*M
def three(D:Data R)(T U M:R):=6*D.k^2*D.l*D.two T U M+T^2*D.beta*M
theorem map_alpha(φ:R →+* S)(D:Data R):φ D.alpha=(D.map φ).alpha:=by
 simp only[alpha,map,map_sub,map_mul,map_pow]
theorem map_beta(φ:R →+* S)(D:Data R):φ D.beta=(D.map φ).beta:=by
 simp only[beta,map_alpha,map,map_add,map_mul,map_pow,map_neg,map_ofNat]
theorem map_one(φ:R →+* S)(D:Data R)(U M:R):
  φ (D.one U M)=(D.map φ).one (φ U) (φ M):=by
 simp only[one,map,map_sub,map_mul]
theorem map_two(φ:R →+* S)(D:Data R)(T U M:R):
  φ (D.two T U M)=(D.map φ).two (φ T) (φ U) (φ M):=by
 simp only[two,map_alpha,map_one,map,map_sub,map_mul,map_ofNat]
theorem map_three(φ:R →+* S)(D:Data R)(T U M:R):
  φ (D.three T U M)=(D.map φ).three (φ T) (φ U) (φ M):=by
 simp only[three,map_beta,map_two,map,map_add,map_mul,map_pow,map_ofNat]
end Data
end Rigid
end
section
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable{B C D h m v e:ℕ}
/- QuartzStampBand -/
section
open Rigid
variable{P Q:Wall}{u w n:ℕ}
theorem Band.sub(hp:Band 0 u v P)(hq:Band 0 u v Q):Band 0 u v (P-Q):=by
 intro j
 rw[Polynomial.coeff_sub]
 exact⟨(degreeOf_sub_le ..).trans (max_le (hp j).1 (hq j).1),
  (degreeOf_sub_le ..).trans (max_le (hp j).2 (hq j).2)⟩
theorem Band.neg(hp:Band 0 u v P):Band 0 u v (-P):=by
 intro j
 rw[Polynomial.coeff_neg,degreeOf_neg,degreeOf_neg]
 exact hp _
theorem Band.numeral(n:ℕ):Band 0 0 0 (n:Wall):=by
 rw[←map_natCast Polynomial.C,←map_natCast (MvPolynomial.C:L →+* Row)]
 exact Band.C (by rw[degreeOf_C]) (by rw[degreeOf_C])
namespace Stamp
structure Sized(D:Data Wall) (n:ℕ):Prop where
 k:Band 0 0 n D.k
 l:Band 0 0 n D.l
 a:Band 0 0 n D.a
 b:Band 0 0 n D.b
 c:Band 0 0 n D.c
 d:Band 0 0 n D.d
 e:Band 0 0 n D.e
 f:Band 0 0 n D.f
 g:Band 0 0 n D.g
 h:Band 0 0 n D.h
variable{D:Data Wall}
theorem Sized.alpha(hd:Sized D n):Band 0 0 (3*n) D.alpha:=by
 refine Band.sub (Band.sub ?_ ?_) ?_
 · exact(hd.a.mul (hd.l.pow 2)).mono le_rfl (by omega)
 · exact((hd.c.mul hd.k).mul hd.l).mono le_rfl (by omega)
 · exact(hd.d.mul (hd.k.pow 2)).mono le_rfl (by omega)
theorem Sized.beta(hd:Sized D n):Band 0 0 (6*n) D.beta:=by
 have h₂:Band 0 0 0 (2:Wall):=Band.numeral 2
 have h₃:Band 0 0 0 (3:Wall):=Band.numeral 3
 have h₄:Band 0 0 0 (4:Wall):=Band.numeral 4
 have h₅:Band 0 0 0 (5:Wall):=Band.numeral 5
 have hs:Band 0 0 (3*n)
   (-D.a*D.l^2+(D.b+3*D.c)*D.k*D.l+4*D.d*D.k^2):=by
  refine Band.add (Band.add ?_ ?_) ?_
  · exact(hd.a.neg.mul (hd.l.pow 2)).mono le_rfl (by omega)
  · exact(((hd.b.add ((h₃.mul hd.c).mono le_rfl (by omega))).mul hd.k).mul hd.l).mono
     le_rfl (by omega)
  · exact((h₄.mul hd.d).mul (hd.k.pow 2)).mono le_rfl (by omega)
 have ht:Band 0 0 (4*n)
   (D.e*D.l^3+D.f*D.k*D.l^2+D.g*D.k^2*D.l+D.h*D.k^3):=by
  refine Band.add (Band.add (Band.add ?_ ?_) ?_) ?_
  · exact(hd.e.mul (hd.l.pow 3)).mono le_rfl (by omega)
  · exact((hd.f.mul hd.k).mul (hd.l.pow 2)).mono le_rfl (by omega)
  · exact((hd.g.mul (hd.k.pow 2)).mul hd.l).mono le_rfl (by omega)
  · exact(hd.h.mul (hd.k.pow 3)).mono le_rfl (by omega)
 refine Band.add (Band.add ?_ ?_) ?_
 · exact(h₅.mul (hd.alpha.pow 2)).mono le_rfl (by omega)
 · exact((h₂.mul hs).mul hd.alpha).mono le_rfl (by omega)
 · exact(((h₄.mul hd.k).mul hd.l).mul ht).mono le_rfl (by omega)
variable{U M:Wall}
theorem Sized.one(hd:Sized D n)(hy:Band 0 1 1 U)(hm:Band 0 0 0 M):
  Band 0 1 (n+2) (D.one U M):=
 ((hd.l.mul hy).mono Dp (by omega)).sub ((hd.k.mul hm).mono Dp (by omega))
theorem Sized.two(hd:Sized D n)(hy:Band 0 1 1 U)(hm:Band 0 0 0 M):
  Band 0 1 (3*(n+2)) (D.two Polynomial.X U M):=by
 have h₂:Band 0 0 0 (2:Wall):=Band.numeral 2
 exact((((h₂.mul hd.k).mul hd.l).mul (hd.one hy hm)).mono Dp (by omega)).sub
  (((time_band.mul hd.alpha).mul hm).mono Dp (by omega))
theorem Sized.three(hd:Sized D n)(hy:Band 0 1 1 U)(hm:Band 0 0 0 M):
  Band 0 1 (6*(n+2)) (D.three Polynomial.X U M):=by
 have h₆:Band 0 0 0 (6:Wall):=Band.numeral 6
 exact((((h₆.mul (hd.k.pow 2)).mul hd.l).mul (hd.two hy hm)).mono Dp (by omega)).add
  ((((time_band.pow 2).mul hd.beta).mul hm).mono Dp (by omega))
end Stamp
end
/- QuartzStampForce -/
section
namespace Stamp
open Rigid
structure Ground(U M:Wall):Prop where
 up:Band 0 1 1 U
 down:Band 0 0 0 M
 level:degreeOf 0 (U.eval 0)=1
 nz:M.eval 0≠0
variable{U M:Wall}
theorem Ground.top(h:Ground U M):U.eval 0≠0:=by
 intro he
 have ht:=h.level
 rw[he,degreeOf_zero] at ht
 exact Nat.zero_ne_one ht
theorem Ground.bottom(h:Ground U M):degreeOf 0 (M.eval 0)=0:=by
 rw[←Polynomial.coeff_zero_eq_eval_zero]
 exact Nat.eq_zero_of_le_zero (h.down 0).1
theorem Ground.one_ne(h:Ground U M){a b:Polynomial L}(hn:a≠0∨b≠0):
  tint b*U.eval 0-tint a*M.eval 0≠0:=by
 intro he
 have ht:=sub_eq_zero.mp he
 by_cases hb:b=0
 · rw[hb,map_zero,zero_mul] at ht
   exact mul_ne_zero (tint_ne (hn.resolve_right (not_not.mpr hb))) h.nz ht.symm
 have hu:=congrArg (degreeOf 0) ht
 rw[degreeOf_mul_eq (tint_ne hb) h.top,tint_zero,h.level] at hu
 have hv:=degreeOf_mul_le 0 (tint a) (M.eval 0)
 rw[tint_zero,h.bottom] at hv
 omega
def quad{R:Type} [CommRing R](a b c U M:R):=c*U^2+(b*U*M+a*M^2)
theorem Ground.quad_ne(h:Ground U M){a b c:Polynomial L}
  (hn:a≠0∨b≠0∨c≠0):
  quad (tint a) (tint b) (tint c) (U.eval 0) (M.eval 0)≠0:=by
 have h₀:degreeOf 0 (tint a*M.eval 0^2)≤0:=by
  refine(degreeOf_mul_le ..).trans ?_
  rw[tint_zero,degreeOf_pow_eq _ _ _ h.nz,h.bottom]
 unfold quad
 by_cases hc:c=0
 · rw[hc,map_zero,zero_mul,zero_add]
   by_cases hb:b=0
   · rw[hb,map_zero,zero_mul,zero_mul,zero_add]
     exact mul_ne_zero (tint_ne (by tauto:a≠0)) (pow_ne_zero _ h.nz)
   have h₁:degreeOf 0 (tint b*U.eval 0*M.eval 0)=1:=by
    rw[degreeOf_mul_eq (mul_ne_zero (tint_ne hb) h.top) h.nz,
     degreeOf_mul_eq (tint_ne hb) h.top,h.bottom,h.level,tint_zero]
   intro hz
   have he:=degreeOf_add_eq_of_degreeOf_lt (h₀.trans_lt (show 0<degreeOf 0 (tint b*U.eval 0*M.eval 0) by rw[h₁];decide))
   rw[hz,degreeOf_zero,h₁] at he
   exact Nat.zero_ne_one he
 have h₁:degreeOf 0 (tint b*U.eval 0*M.eval 0)≤1:=by
  refine(degreeOf_mul_le ..).trans ((Nat.add_le_add (degreeOf_mul_le ..) le_rfl).trans ?_)
  rw[tint_zero,h.level,h.bottom]
 have h₂:degreeOf 0 (tint c*U.eval 0^2)=2:=by
  rw[degreeOf_mul_eq (tint_ne hc) (pow_ne_zero _ h.top),degreeOf_pow_eq _ _ _ h.top,
   tint_zero,h.level]
 intro hz
 have h₃:degreeOf 0 (tint b*U.eval 0*M.eval 0+tint a*M.eval 0^2)≤1:=
  (degreeOf_add_le ..).trans (max_le h₁ (h₀.trans Dp))
 have he:=degreeOf_add_eq_of_degreeOf_lt (h₃.trans_lt (show 1<degreeOf 0 (tint c*U.eval 0^2) by rw[h₂];decide))
 rw[hz,degreeOf_zero,h₂] at he
 exact(by decide:(0:ℕ)≠2) he
end Stamp
end
end Sheet
end
section
open K1_14 (L liftPoly)
open scoped Classical
namespace Rigid
open Polynomial
/- QuartzRigid -/
section
theorem double_nz:(2:L)≠0:=by
 change ((2:ℕ):L)≠0
 rw[Ne,CharP.cast_eq_zero_iff L K1.p]
 decide
theorem six_nz:(6:L)≠0:=by
 change ((6:ℕ):L)≠0
 rw[Ne,CharP.cast_eq_zero_iff L K1.p]
 decide
theorem deriv₁(u:Polynomial L):u.derivative.eval 0=u.coeff 1:=by
 rw[←coeff_zero_eq_eval_zero,coeff_derivative]
 simp
theorem deriv₂(u:Polynomial L):u.derivative.derivative.eval 0=u.coeff 2*2:=by
 rw[deriv₁,coeff_derivative]
 norm_num
theorem cut₃{u v w:Polynomial L}(hn:Polynomial.X^3∣u+Polynomial.X*v+Polynomial.X^2*w):
  u.eval 0=0∧u.derivative.eval 0+v.eval 0=0 ∧
   u.derivative.derivative.eval 0+2*v.derivative.eval 0+2*w.eval 0=0:=by
 have h₀:=X_pow_dvd_iff.mp hn 0 Dp
 have h₁:=X_pow_dvd_iff.mp hn 1 Dp
 have h₂:=X_pow_dvd_iff.mp hn 2 Dp
 rw[pow_two,mul_assoc Polynomial.X] at h₀ h₁ h₂
 simp only[coeff_add,coeff_X_mul,coeff_X_mul_zero,add_zero] at h₀ h₁ h₂
 rw[deriv₂,deriv₁,deriv₁,←coeff_zero_eq_eval_zero,←coeff_zero_eq_eval_zero,
  ←coeff_zero_eq_eval_zero]
 refine⟨?_,h₁,?_⟩
 · simpa using h₀
 · linear_combination 2*h₂
theorem join₃{u:Polynomial L}(h₀:u.eval 0=0)(h₁:u.derivative.eval 0=0)
  (h₂:u.derivative.derivative.eval 0=0):Polynomial.X^3∣u:=by
 rw[ X_pow_dvd_iff]
 intro j hj
 interval_cases j
 · exact(coeff_zero_eq_eval_zero _).trans h₀
 · exact(deriv₁ _).symm.trans h₁
 · rw[deriv₂] at h₂
   exact(mul_eq_zero.mp h₂).resolve_right double_nz
end
namespace Data
/- QuartzRigidJet -/
section
variable(D:Data L)(u:Polynomial L)
structure Step(D:Data L) (y w v:L):Prop where
 root:D.l*y=D.k
 slope:2*D.k*w-D.a+D.c*y+D.d*y^2=0
 second:3*D.k*y*v+10*D.k*w^2+2*(-D.a+(D.b+3*D.c)*y+4*D.d*y^2)*w +
  2*(D.e+D.f*y+D.g*y^2+D.h*y^3)=0
theorem firstJet(hy:u.eval 0≠0)(hs:D.l*u.eval 0=D.k)
  (h:((D.map C).lower u).derivative.eval 0+((D.map C).first u u.derivative).eval 0=0):
  2*D.k*u.derivative.eval 0-D.a+D.c*u.eval 0+D.d*(u.eval 0)^2=0:=by
 apply mul_left_cancel₀ (pow_ne_zero 2 hy)
 rw[mul_zero]
 simp only[lower,first,map,pow_succ,pow_zero,derivative_mul,derivative_C,
  map_sub,eval_mul,eval_add,eval_sub,eval_neg,eval_C,eval_zero,one_mul,
  zero_mul,zero_add] at h
 rw[←hs] at h ⊢
 linear_combination h
theorem secondJet(hy:u.eval 0≠0)(hs:D.l*u.eval 0=D.k)
  (h:((D.map C).lower u).derivative.derivative.eval 0 +
    2*((D.map C).first u u.derivative).derivative.eval 0 +
    2*((D.map C).next u u.derivative).eval 0=0):
  3*D.k*u.eval 0*u.derivative.derivative.eval 0+10*D.k*(u.derivative.eval 0)^2 +
  2*(-D.a+(D.b+3*D.c)*u.eval 0+4*D.d*(u.eval 0)^2)*u.derivative.eval 0 +
  2*(D.e+D.f*u.eval 0+D.g*(u.eval 0)^2+D.h*(u.eval 0)^3)=0:=by
 apply mul_left_cancel₀ hy
 rw[mul_zero]
 simp only[lower,first,next,map,pow_succ,pow_zero,derivative_mul,derivative_C,
  _root_.map_add,_root_.map_zero,_root_.map_sub,_root_.map_neg,eval_mul,eval_add,eval_sub,eval_neg,eval_C,eval_zero,
  one_mul,zero_mul,zero_add] at h
 rw[←hs] at h ⊢
 linear_combination h
theorem extract(hy:u.eval 0≠0)
  (h:Polynomial.X^3∣(D.map C).residual Polynomial.X u u.derivative):
  D.Step (u.eval 0) (u.derivative.eval 0) (u.derivative.derivative.eval 0):=by
 obtain⟨h₀,h₁,h₂⟩:=cut₃ h
 simp only[lower,map,eval_mul,eval_pow,eval_sub,eval_C] at h₀
 have hs:=sub_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_left (pow_ne_zero _ hy))
 exact⟨hs,D.firstJet u hy hs h₁,D.secondJet u hy hs h₂⟩
variable{D}{y w v:L}
theorem Step.alpha_eq(hs:D.Step y w v):D.alpha=2*D.k*D.l^2*w:=by
 have h:=hs.slope
 rw[alpha,←hs.root]
 rw[←hs.root] at h
 linear_combination-D.l^2*h
theorem Step.beta_eq(hs:D.Step y w v):
  12*D.k^3*D.l^3*v+2*D.beta=0:=by
 have h:=hs.second
 rw[beta,hs.alpha_eq,←hs.root]
 rw[←hs.root] at h
 linear_combination 4*(D.l*y)*D.l^4*h
end
/- QuartzRigidTest -/
section
variable{D:Data L}{u:Polynomial L}
theorem join₂{p:Polynomial L}(h₀:p.eval 0=0)(h₁:p.derivative.eval 0=0):
  Polynomial.X^2∣p:=by
 rw[ X_pow_dvd_iff]
 intro j hj
 interval_cases j
 · exact(coeff_zero_eq_eval_zero _).trans h₀
 · exact(deriv₁ _).symm.trans h₁
def TrueAt(D:Data L)(u:Polynomial L):=
 D.Step (u.eval 0) (u.derivative.eval 0) (u.derivative.derivative.eval 0)
theorem TrueAt.first(h:D.TrueAt u):Polynomial.X∣(D.map C).one u 1:=by
 rw[ X_dvd_iff,coeff_zero_eq_eval_zero]
 simp only[one,map,eval_sub,eval_mul,eval_C,eval_one,mul_one]
 exact sub_eq_zero.mpr (Step.root h)
theorem TrueAt.second(h:D.TrueAt u):Polynomial.X^2∣(D.map C).two Polynomial.X u 1:=by
 apply join₂
 · simp only[two,one,map,eval_sub,eval_mul,eval_C,eval_one,mul_one,
    eval_X,Step.root h,sub_self,mul_zero,zero_mul]
 · rw[two,←map_alpha]
   simp only[one,map,map_sub,derivative_mul,derivative_one,derivative_X,derivative_C,
    derivative_ofNat,eval_sub,eval_mul,eval_C,eval_zero,eval_one,eval_ofNat,
    mul_zero,zero_mul,one_mul,mul_one,zero_add,add_zero,sub_zero]
   rw[Step.alpha_eq h]
   ring
theorem TrueAt.third(h:D.TrueAt u):Polynomial.X^3∣(D.map C).three Polynomial.X u 1:=by
 let t:=(D.map C).two Polynomial.X u 1
 have h₀:t.eval 0=0:=by
  rw[←coeff_zero_eq_eval_zero]
  exact X_pow_dvd_iff.mp h.second 0 Dp
 have h₁:t.derivative.eval 0=0:=by
  rw[deriv₁]
  exact X_pow_dvd_iff.mp h.second 1 Dp
 have h₂:t.derivative.derivative.eval 0=2*D.k*D.l^2*u.derivative.derivative.eval 0:=by
  unfold t
  rw[two,←map_alpha]
  simp only[one,map,map_sub,map_add,map_zero,derivative_mul,derivative_one,derivative_X,
   derivative_C,derivative_ofNat,zero_mul,mul_zero,zero_add,add_zero,one_mul,mul_one,sub_zero,
   eval_mul,eval_C,eval_ofNat]
  ring
 rw[three,←map_beta]
 change Polynomial.X^3∣6*C D.k^2*C D.l*t+Polynomial.X^2*C D.beta*1
 apply join₃
 · simp[h₀]
 · simp[derivative_mul,h₀,h₁,pow_two]
 · simp only[pow_two,map_add,map_zero,derivative_mul,derivative_one,derivative_X,
    derivative_C,derivative_ofNat,zero_mul,mul_zero,zero_add,add_zero,one_mul,mul_one,
    eval_add,eval_mul,eval_C,eval_one,eval_ofNat,h₂]
   linear_combination Step.beta_eq h
theorem TrueAt.measures(h:D.TrueAt u)(M:Polynomial L):
  Polynomial.X^1∣(D.map C).one (M*u) M∧Polynomial.X^2∣(D.map C).two Polynomial.X (M*u) M ∧
   Polynomial.X^3∣(D.map C).three Polynomial.X (M*u) M:=by
 refine⟨?_,?_,?_⟩
 · rw[pow_one,show(D.map C).one (M*u) M=M*(D.map C).one u 1 by unfold one;ring]
   exact dvd_mul_of_dvd_right h.first _
 · rw[show(D.map C).two Polynomial.X (M*u) M=M*(D.map C).two Polynomial.X u 1 by unfold two one;ring]
   exact dvd_mul_of_dvd_right h.second _
 · rw[show(D.map C).three Polynomial.X (M*u) M=M*(D.map C).three Polynomial.X u 1 by unfold three two one;ring]
   exact dvd_mul_of_dvd_right h.third _
end
end Data
end Rigid
end
section
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
section
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
/- QuartzApex -/
section
theorem vector_ext{a b c t i j k r:ℕ}:
  vector a b c t=vector i j k r↔a=i∧b=j∧c=k∧t=r:=by
 constructor
 · intro h
   exact⟨DFunLike.congr_fun h 0,DFunLike.congr_fun h 1,
    DFunLike.congr_fun h 2,DFunLike.congr_fun h 3⟩
 · rintro ⟨rfl,rfl,rfl,rfl⟩
   rfl
theorem vector_repr(d:Exp):d=vector (d 0) (d 1) (d 2) (d 3):=by
 ext i
 fin_cases i<;>rfl
namespace Apex
variable{u x z i j k r:ℕ}{P:Panel}{d:Exp}
theorem scale₀(a:L):
  scale (monomial (vector u 0 x z) a)=monomial (vector u 0 (x+u) z) a:=by
 simp only[monomial4,map_mul,map_pow,scale_C,scale_u,scale_x,scale_z,map_one,
  vector₀,vector₁,vector₂,vector₃,pow_zero,pow_add,mul_pow]
 ring
theorem scale₁(a:L):
  scale (monomial (vector u 1 x z) a) =
   monomial (vector (u+1) 0 (x+u) z) a+monomial (vector u 1 (x+u+1) z) a:=by
 simp only[monomial4,map_mul,map_pow,scale_C,scale_u,scale_v,scale_x,scale_z,
  vector₀,vector₁,vector₂,vector₃,pow_zero,pow_add,pow_one,mul_pow]
 ring
theorem cvec(a b c t i j k r:ℕ)(e:L):
  (monomial (vector a b c t) e).coeff (vector i j k r) =
   if a=i∧b=j∧c=k∧t=r then e else 0:=by
 rw[coeff_monomial]
 split_ifs<;>first | rfl | simp_all only[vector_ext,not_true_eq_false]
theorem leading_one(hd:d 1≤1)(a:L)(i r:ℕ):
  (scale (monomial d a)).coeff (vector (i+1) 0 i r) =
   (monomial d a).coeff (vector i 1 0 r):=by
 rw[vector_repr d]
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with h|h
 · rw[h,scale₀,cvec,cvec]
   rw[ite_eq_right (show ¬(d 0=i+1∧0=0∧d 2+d 0=i∧d 3=r) by
    rintro ⟨h₀,_,h₂,_⟩;omega),ite_eq_right (show ¬(d 0=i∧0=1∧d 2=0∧d 3=r) from fun hc=>Nat.zero_ne_one hc.2.1)]
 · rw[h,scale₁,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,cvec,cvec,cvec]
   have he:(d 0+1=i+1∧0=0∧d 2+d 0=i∧d 3=r)↔
     (d 0=i∧1=1∧d 2=0∧d 3=r):=by
    constructor<;>rintro ⟨ha,_,hb,hc⟩<;>exact⟨by omega,rfl,by omega,hc⟩
   rw[ite_eq_right (show ¬(d 0=i+1∧1=0∧d 2+d 0+1=i∧d 3=r)
     from fun hc=>Nat.one_ne_zero hc.2.1),add_zero]
   split
   · rename_i hc;rw[ite_eq_left (he.mp hc)]
   · rename_i hc;rw[ite_eq_right (mt he.mpr hc)]
theorem border_one(hd:d 1≤1)(a:L)(i k r:ℕ):
  (scale (monomial d a)).coeff (vector (i+1) 0 (k+i+1) r) =
   (monomial d a).coeff (vector (i+1) 0 k r)+(monomial d a).coeff (vector i 1 (k+1) r):=by
 rw[vector_repr d]
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with h|h
 · rw[h,scale₀,cvec,cvec,cvec]
   have he:(d 0=i+1∧0=0∧d 2+d 0=k+i+1∧d 3=r)↔
     (d 0=i+1∧0=0∧d 2=k∧d 3=r):=by
    constructor<;>rintro ⟨ha,_,hb,hc⟩<;>exact⟨ha,rfl,by omega,hc⟩
   rw[ite_eq_right (show ¬(d 0=i∧0=1∧d 2=k+1∧d 3=r)
     from fun hc=>Nat.zero_ne_one hc.2.1),add_zero]
   split
   · rename_i hc;rw[ite_eq_left (he.mp hc)]
   · rename_i hc;rw[ite_eq_right (mt he.mpr hc)]
 · rw[h,scale₁,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,cvec,cvec,cvec,cvec]
   have he:(d 0+1=i+1∧0=0∧d 2+d 0=k+i+1∧d 3=r)↔
     (d 0=i∧1=1∧d 2=k+1∧d 3=r):=by
    constructor<;>rintro ⟨ha,_,hb,hc⟩<;>exact⟨by omega,rfl,by omega,hc⟩
   rw[ite_eq_right (show ¬(d 0=i+1∧1=0∧d 2+d 0+1=k+i+1∧d 3=r)
     from fun hc=>Nat.one_ne_zero hc.2.1),add_zero,
    ite_eq_right (show ¬(d 0=i+1∧1=0∧d 2=k∧d 3=r)
     from fun hc=>Nat.one_ne_zero hc.2.1),zero_add]
   split
   · rename_i hc;rw[ite_eq_left (he.mp hc)]
   · rename_i hc;rw[ite_eq_right (mt he.mpr hc)]
theorem lead(hv:degreeOf 1 P≤1)(hq:xVar^(i+1)∣scale P)(r:ℕ):
  P.coeff (vector i 1 0 r)=0:=by
 have h:(scale P).coeff (vector (i+1) 0 i r)=0:=by
  by_contra hn
  exact(Nat.not_succ_le_self i) (divide_iff.mp hq _ (mem_support_iff.mpr hn))
 refine Eq.trans ?_ h
 rw[P.as_sum,map_sum,coeff_sum,coeff_sum]
 exact sum_congr rfl fun d hd=>(leading_one (degreeOf_le_iff.mp hv _ hd) _ _ _).symm
theorem border(hv:degreeOf 1 P≤1)(hq:xVar^(k+i+2)∣scale P)(r:ℕ):
  P.coeff (vector (i+1) 0 k r)+P.coeff (vector i 1 (k+1) r)=0:=by
 have h:(scale P).coeff (vector (i+1) 0 (k+i+1) r)=0:=by
  by_contra hn
  exact(Nat.not_succ_le_self _) (divide_iff.mp hq _ (mem_support_iff.mpr hn))
 refine Eq.trans ?_ h
 rw[P.as_sum,map_sum,coeff_sum,coeff_sum,coeff_sum,←sum_add_distrib]
 exact sum_congr rfl fun d hd=>(border_one (degreeOf_le_iff.mp hv _ hd) _ _ _ _).symm
end Apex
end
namespace Apex
variable{i j k r u v:ℕ}{P:Panel}{d:Exp}
/- QuartzApexPlane -/
section
def face(P:Panel)(i j k:ℕ):Polynomial L:=
 ∑t∈range (degreeOf 3 P+1),Polynomial.monomial t (P.coeff (vector i j k t))
theorem face_degree(P:Panel)(i j k:ℕ):(face P i j k).natDegree≤degreeOf 3 P:=by
 refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun t ht=> ?_
 exact(Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ (mem_range.mp ht))
theorem face_coeff(P:Panel)(i j k t:ℕ):
  (face P i j k).coeff t=P.coeff (vector i j k t):=by
 rw[face,Polynomial.finsetSum_coeff,sum_eq_single t,Polynomial.coeff_monomial_same]
 · intro b _ hb
   exact Polynomial.coeff_monomial_of_ne _ (Ne.symm hb)
 · intro he
   rw[Polynomial.coeff_monomial_same]
   by_contra hn
   have hd:t≤degreeOf 3 P:=le_degreeOf_of_mem_support 3 (mem_support_iff.mpr hn)
   exact he (mem_range.mpr (Nat.lt_succ_of_le hd))
theorem face_ne(hd:d∈P.support):face P (d 0) (d 1) (d 2)≠0:=by
 intro hh
 have he:=face_coeff P (d 0) (d 1) (d 2) (d 3)
 rw[hh,Polynomial.coeff_zero,←vector_repr] at he
 exact mem_support_iff.mp hd he.symm
theorem face_zero(he:∀d∈P.support,d 0=i→d 1=j→d 2=k→False):
  face P i j k=0:=by
 ext t
 rw[face_coeff,Polynomial.coeff_zero]
 by_contra hn
 exact he _ (mem_support_iff.mpr hn) rfl rfl rfl
theorem lead_face(hv:degreeOf 1 P≤1)(hq:xVar^(i+1)∣scale P):
  face P i 1 0=0:=by
 ext t
 rw[face_coeff,Polynomial.coeff_zero]
 exact lead hv hq _
theorem border_face(hv:degreeOf 1 P≤1)(hq:xVar^(k+i+2)∣scale P):
  face P (i+1) 0 k= -face P i 1 (k+1):=by
 apply eq_neg_of_add_eq_zero_left
 ext t
 rw[Polynomial.coeff_add,face_coeff,face_coeff,Polynomial.coeff_zero]
 exact border hv hq _
def film(P:Panel)(n:ℕ):=
 ∑i∈range 5, ∑j∈range 2, ∑k∈range n,
  ∑t∈range (degreeOf 3 P+1),monomial (vector i j k t) (P.coeff (vector i j k t))
theorem film_coeff(P:Panel)(n i j k t:ℕ):
  (film P n).coeff (vector i j k t) =
   if i<5∧j<2∧k<n∧t<degreeOf 3 P+1 then P.coeff (vector i j k t) else 0:=by
 simp only[film,coeff_sum,cvec,ite_and,Finset.sum_ite_irrel,
  Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_range]
theorem truncate(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)(n:ℕ):
  xVar^n∣P-film P n:=by
 refine divide_iff.mpr fun d hd=> ?_
 by_contra! hk
 have h:=mem_support_iff.mp hd
 rw[coeff_sub,vector_repr d,film_coeff] at h
 split at h
 · exact h (sub_self _)
 · rename_i he
   rw[sub_zero,←vector_repr] at h
   have hd':=mem_support_iff.mpr h
   have h₀:=jdeg_le.mp hu d hd'
   have h₁:=degreeOf_le_iff.mp hv d hd'
   have h₂:=le_degreeOf_of_mem_support 3 hd'
   omega
theorem film_insert(P:Panel)(n:ℕ)(u v:Polynomial L)(z:L):
  insert u v z (film P n)= ∑i∈range 5, ∑j∈range 2, ∑k∈range n,
   Polynomial.C ((face P i j k).eval z)*(u^i*v^j*Polynomial.X^k):=by
 simp only[film,map_sum,insert_monomial,vector₀,vector₁,vector₂,vector₃,
  face,Polynomial.eval_finsetSum,Polynomial.eval_monomial,map_mul,map_pow,sum_mul]
 refine sum_congr rfl fun i _=>sum_congr rfl fun j _=>sum_congr rfl fun k _=>
  sum_congr rfl fun t _=> ?_
 ring
end
/- QuartzApexContact -/
section
theorem slope_index(hd:d∈P.support)(hh:d 1=1):
  d 0≤degreeOf 0 (slope P):=by
 let m:=d-Finsupp.single 1 1
 have hm:m+Finsupp.single 1 1=d:=by
  ext i
  by_cases hi:i=1
  · subst i;simp[m,hh]
  · simp[m,hi]
 have hm':m∈(slope P).support:=by
  rw[slope,mem_support_iff,coeff_pderiv,hm]
  simpa[m,hh] using mem_support_iff.mp hd
 simpa[m] using le_degreeOf_of_mem_support 0 hm'
theorem slope_move(A:Frame)(P:Panel):slope (A.move P)=A.move (slope P):=by
 unfold slope
 induction P using MvPolynomial.induction_on with
 | C a=>rw[A.move_C,pderiv_C,map_zero]
 | add P Q hp hq=>rw[map_add,map_add,map_add,map_add,hp,hq]
 | mul_X P i hp=>
  have hu:pderiv 1 (A.move (MvPolynomial.X i))=A.move (pderiv 1 (MvPolynomial.X i)):=by
   fin_cases i<;>simp[Frame.move_X,Frame.center,uVar,vVar,xVar,zVar,pderiv_X]
  rw[map_mul,pderiv_mul,pderiv_mul,hp,hu,map_add,map_mul,map_mul]
theorem slope_bound(A:Frame)(hv:degreeOf 1 P≤1)(hb:degreeOf 0 (slope P)≤2):
  degreeOf 0 (slope (A.move P))≤2:=by
 rw[slope_move]
 refine(degree0 _).trans ((A.move_jdeg _).trans (jdeg_le.mpr fun d hd=> ?_))
 have h₀:=degreeOf_le_iff.mp hb d hd
 have h₁:=degreeOf_le_iff.mp (slope_low hv).le d hd
 omega
theorem apex_order(A:Frame)(hi:Irreducible P)(hu:jdeg P≤4)
  (hv:degreeOf 1 P=1)(hb:degreeOf 0 (slope P)≤2):
  ¬ xVar^5∣A.shift P:=by
 intro hq
 obtain⟨d,hd,hx⟩:=A.boundary hi hv
 have hd':=A.boundary_order₄ (n:=4) hu hv hq hd hx
 have h₀:d 0=4:=by omega
 have h₁:d 1=0:=by omega
 have hs:=(A.move_slope P).trans hv.le
 have hz:face (A.move P) 3 1 1=0:=by
  refine face_zero fun j hj hj₀ hj₁ _=> ?_
  have hn:=(slope_index hj hj₁).trans (slope_bound A hv.le hb)
  omega
 rw[A.shift_scale] at hq
 have ht:=border_face (k:=0) (i:=3) hs hq
 rw[hz,neg_zero] at ht
 exact face_ne hd (by rw[h₀,h₁,hx];exact ht)
theorem vanish_high(hv:degreeOf 1 P≤1)(hq:xVar^(r+1)∣scale P)
  (hl:i+k<r):face P i j k=0:=by
 refine face_zero fun d hd hd₀ hd₁ hd₂=> ?_
 have hs:=scale_bottom hv hq hd
 have hh:=degreeOf_le_iff.mp hv _ hd
 omega
theorem vanish_slope(hb:degreeOf 0 (slope P)≤2)(hl:2< i):
  face P i 1 k=0:=by
 refine face_zero fun d hd hd₀ hd₁ _=> ?_
 exact hl.not_ge (hd₀ ▸ (slope_index hd hd₁).trans hb)
end
/- QuartzApexLocal -/
section
structure LocalData(P:Panel) (n:ℕ):Prop where
 jet:jdeg P≤4
 slope:degreeOf 1 P≤1
 low:degreeOf 0 (Pressure.slope P)≤2
 visible:∃d∈P.support,d 2=0
 order:xVar^n∣scale P
variable{n:ℕ}
theorem localData(A:Frame)(hi:Irreducible P)(hu:jdeg P≤4)
  (hv:degreeOf 1 P=1)(hb:degreeOf 0 (slope P)≤2)(hq:xVar^n∣A.shift P):
  LocalData (A.move P) n:=by
 rw[A.shift_scale] at hq
 exact⟨(A.move_jdeg P).trans hu,(A.move_slope P).trans hv.le,slope_bound A hv.le hb,
  A.boundary hi hv,hq⟩
theorem three_level(h:LocalData P 3)(hd:d∈P.support)(hx:d 2=0):
  d 1=0∧2≤d 0∧d 0≤4:=by
 have h₀:=jdeg_le.mp h.jet _ hd
 have h₁:=degreeOf_le_iff.mp h.slope _ hd
 have ht:=scale_bottom (n:=2) h.slope h.order hd
 have hv:d 1≠1:=by
  intro hv
  have ha:=(slope_index hd hv).trans h.low
  have hb:d 0=2:=by omega
  exact face_ne hd (by rw[hb,hv,hx];exact lead_face (i:=2) h.slope h.order)
 omega
theorem three_ne(h:LocalData P 3):
  face P 2 0 0≠0∨face P 3 0 0≠0∨face P 4 0 0≠0:=by
 obtain⟨d,hd,hx⟩:=h.visible
 obtain⟨hv,h₀,h₁⟩:=three_level h hd hx
 have hn:=face_ne hd
 rw[hv,hx] at hn
 rcases show d 0=2∨d 0=3∨d 0=4 by omega with he|he|he
 · exact Or.inl (he ▸ hn)
 · exact Or.inr (Or.inl (he ▸ hn))
 · exact Or.inr (Or.inr (he ▸ hn))
theorem four_ne(h:LocalData P 4):
  face P 2 1 1≠0∨face P 4 0 0≠0:=by
 have h':LocalData P 3:={h with order:=(pow_dvd_pow _ (by decide:3≤4)).trans h.order}
 have he:=border_face (i:=2) (k:=0) h.slope h.order
 have hh:=three_ne h'
 rw[vanish_high (r:=3) (i:=2) (k:=0) (j:=0) h.slope h.order Dp,
  he,neg_ne_zero] at hh
 exact hh.resolve_left (fun hh=>hh rfl)
theorem equation{u v:Polynomial L}{z:L}(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (hs:insert u v z P=0)(n:ℕ):
  Polynomial.X^n∣ ∑i∈range 5, ∑j∈range 2, ∑k∈range n,
   Polynomial.C ((face P i j k).eval z)*(u^i*v^j*Polynomial.X^k):=by
 have hx:=map_dvd (insert u v z) (truncate hu hv n)
 rw[map_pow,insert_X,map_sub,hs,zero_sub,dvd_neg] at hx
 rwa[film_insert] at hx
end
/- QuartzApexRead -/
section
open Rigid
variable{U:Polynomial L}{z:L}
theorem three_read(h:LocalData P 3)(hs:sample U z P=0)(hy:U.eval 0≠0):
  (face P 2 0 0).eval z+(face P 3 0 0).eval z*U.eval 0 +
   (face P 4 0 0).eval z*(U.eval 0)^2=0:=by
 have h000:face P 0 0 0=0:=vanish_high (r:=2) h.slope h.order Dp
 have h010:face P 0 1 0=0:=vanish_high (r:=2) h.slope h.order Dp
 have h100:face P 1 0 0=0:=vanish_high (r:=2) h.slope h.order Dp
 have h110:face P 1 1 0=0:=vanish_high (r:=2) h.slope h.order Dp
 have h210:face P 2 1 0=0:=lead_face (i:=2) h.slope h.order
 have h310:face P 3 1 0=0:=vanish_slope h.low Dp
 have h410:face P 4 1 0=0:=vanish_slope h.low Dp
 have he:=equation h.jet h.slope hs 1
 rw[pow_one,Polynomial.X_dvd_iff,Polynomial.coeff_zero_eq_eval_zero] at he
 simp only[sum_range_succ,range_zero,sum_empty,h000,h010,h100,h110,h210,h310,h410,Polynomial.eval_zero,
  map_zero,pow_zero,pow_one,one_mul,mul_one,zero_mul,add_zero,zero_add,Polynomial.eval_add,
  Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow] at he
 apply mul_left_cancel₀ (pow_ne_zero 2 hy)
 rw[mul_zero]
 linear_combination he
def table(P:Panel):Data (Polynomial L):=
 ⟨face P 2 1 1,face P 4 0 0,face P 1 1 2,face P 2 1 2,
  face P 3 0 1,face P 4 0 1,face P 1 0 2,face P 2 0 2,
  face P 3 0 2,face P 4 0 2⟩
theorem four_read(h:LocalData P 4)(hs:sample U z P=0):
  Polynomial.X^3∣(((table P).map (Polynomial.evalRingHom z)).map Polynomial.C).residual
   Polynomial.X U U.derivative:=by
 have h000:face P 0 0 0=0:=vanish_high (r:=3) h.slope h.order Dp
 have h001:face P 0 0 1=0:=vanish_high (r:=3) h.slope h.order Dp
 have h002:face P 0 0 2=0:=vanish_high (r:=3) h.slope h.order Dp
 have h010:face P 0 1 0=0:=vanish_high (r:=3) h.slope h.order Dp
 have h011:face P 0 1 1=0:=vanish_high (r:=3) h.slope h.order Dp
 have h012:face P 0 1 2=0:=vanish_high (r:=3) h.slope h.order Dp
 have h100:face P 1 0 0=0:=vanish_high (r:=3) h.slope h.order Dp
 have h101:face P 1 0 1=0:=vanish_high (r:=3) h.slope h.order Dp
 have h110:face P 1 1 0=0:=vanish_high (r:=3) h.slope h.order Dp
 have h111:face P 1 1 1=0:=vanish_high (r:=3) h.slope h.order Dp
 have h200:face P 2 0 0=0:=vanish_high (r:=3) h.slope h.order Dp
 have h210:face P 2 1 0=0:=vanish_high (r:=3) h.slope h.order Dp
 have h310:face P 3 1 0=0:=vanish_slope h.low Dp
 have h311:face P 3 1 1=0:=vanish_slope h.low Dp
 have h312:face P 3 1 2=0:=vanish_slope h.low Dp
 have h410:face P 4 1 0=0:=vanish_slope h.low Dp
 have h411:face P 4 1 1=0:=vanish_slope h.low Dp
 have h412:face P 4 1 2=0:=vanish_slope h.low Dp
 have h300:=border_face (i:=2) (k:=0) h.slope h.order
 have h201:=border_face (i:=1) (k:=1) h.slope h.order
 have he:=equation h.jet h.slope hs 3
 simp only[sum_range_succ,range_zero,sum_empty,h000,h001,h002,h010,h011,h012,h100,h101,h110,h111,h200,h210,h310,h311,h312,h410,h411,h412,h300,h201,
  Polynomial.eval_zero,map_zero,pow_zero,pow_one,one_mul,mul_one,zero_mul,add_zero,zero_add,
  Polynomial.eval_neg,map_neg] at he
 refine he.trans (dvd_of_eq ?_)
 simp only[Data.residual,Data.next,Data.first,Data.lower,Data.map,table,
  Polynomial.coe_evalRingHom]
 ring
end
end Apex
end Pressure
end
section
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable{B C D h m v e:ℕ}
namespace Stamp
open Rigid Pressure Pressure.Apex Bundle
variable{x y:L}{S:Polynomial L→ L→ Prop}{P:Panel}{U M:Wall}{n:ℕ}
/- QuartzStampSolve -/
section
def Samples(P:Panel)(x y:L)(U M:Wall)(S:Polynomial L→ L→ Prop):Prop:=
 ∀f z,S f z→f.eval x≠y→ ∃u:Polynomial L,u.eval 0≠0∧sample u z P=0 ∧
  pour (Polynomial.taylor x f) z U=pour (Polynomial.taylor x f) z M*u
theorem observe(D:Data (Polynomial L))(u:Polynomial L)(z:L):
  (D.map dye).map (pour u z)=(D.map (Polynomial.evalRingHom z)).map Polynomial.C:=by
 simp only[Data.map,dye_read,Polynomial.coe_evalRingHom]
theorem hidden{R:Polynomial L}(hn:R≠0)(hd:R.natDegree≤n)
  (hs:∀f z,S f z→f.eval x≠y→R.eval z=0):
  Possible x y (n+2) 4 S:=by
 let t:Test x y S 1 0 n:=⟨dye R,by rw[dye_coeff];exact tint_ne hn,
  dye_band hd,by
   intro f z hf hm
   rw[dye_read R,hs f z hf hm,map_zero]
   exact dvd_zero _⟩
 exact possible_four (t.weaken Dp (by omega))
  ((t.pow 2).weaken Dp (by omega))
  ((t.pow 3).weaken Dp (by omega))
theorem local_three(h:LocalData P 3)(hh:Samples P x y U M S)
  (hu:Ground U M)(he:degreeOf 3 P≤n):Possible x y (n+2) 3 S:=by
 let a:=face P 2 0 0
 let b:=face P 3 0 0
 let c:=face P 4 0 0
 refine possible_three ⟨quad (dye a) (dye b) (dye c) U M,?_,?_,?_⟩
 · rw[Polynomial.coeff_zero_eq_eval_zero,quad]
   simp only[Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    ←Polynomial.coeff_zero_eq_eval_zero,dye_coeff]
   simp only[Polynomial.coeff_zero_eq_eval_zero]
   exact hu.quad_ne (three_ne h)
 · have ha:=dye_band ((face_degree P 2 0 0).trans he)
   have hb:=dye_band ((face_degree P 3 0 0).trans he)
   have hc:=dye_band ((face_degree P 4 0 0).trans he)
   refine Band.add ?_ (Band.add ?_ ?_)
   · exact(hc.mul (hu.up.pow 2)).mono Dp (by omega)
   · exact((hb.mul hu.up).mul hu.down).mono Dp (by omega)
   · exact(ha.mul (hu.down.pow 2)).mono Dp (by omega)
 · intro f z hf hm
   obtain⟨u,hy,hs,hp⟩:=hh f z hf hm
   have ht:=three_read h hs hy
   rw[pow_one,Polynomial.X_dvd_iff,Polynomial.coeff_zero_eq_eval_zero]
   simp only[quad,map_add,map_mul,map_pow,dye_read,hp,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,a,b,c]
   linear_combination ((pour (Polynomial.taylor x f) z M).eval 0)^2*ht
theorem table_size(he:degreeOf 3 P≤n):Sized ((table P).map dye) n:=by
 constructor<;>exact dye_band ((face_degree P _ _ _).trans he)
end
/- QuartzStampFour -/
section
variable{D:Data (Polynomial L)}
theorem dye_value(R:Polynomial L):(dye R).eval 0=tint R:=by
 rw[←Polynomial.coeff_zero_eq_eval_zero,dye_coeff]
theorem Ground.nonempty(hu:Ground U M)(hk:D.k≠0)(hl:D.l≠0):
  let T:=D.map dye
  (T.one U M).coeff 0≠0∧(T.two Polynomial.X U M).coeff 0≠0 ∧
   (T.three Polynomial.X U M).coeff 0≠0:=by
 let T:=D.map dye
 have h₂:(2:Row)≠0:=by
  rw[←map_ofNat (MvPolynomial.C:L →+* Row) 2]
  exact MvPolynomial.C_ne_zero.mpr double_nz
 have h₆:(6:Row)≠0:=by
  rw[←map_ofNat (MvPolynomial.C:L →+* Row) 6]
  exact MvPolynomial.C_ne_zero.mpr six_nz
 have hn:(T.one U M).eval 0≠0:=by
  rw[Data.one,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_mul]
  rw[show T.l.eval 0=tint D.l from dye_value _,show T.k.eval 0=tint D.k from dye_value _]
  exact hu.one_ne (a:=D.k) (b:=D.l) (.inr hl)
 have hk':T.k.eval 0≠0:=by rw[show T.k.eval 0=tint D.k from dye_value _];exact tint_ne hk
 have hl':T.l.eval 0≠0:=by rw[show T.l.eval 0=tint D.l from dye_value _];exact tint_ne hl
 have hn':(T.two Polynomial.X U M).eval 0≠0:=by
  simp only[Data.two,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_X,
   zero_mul,sub_zero,Polynomial.eval_ofNat]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h₂ hk') hl') hn
 simp only[Polynomial.coeff_zero_eq_eval_zero]
 refine⟨hn,hn',?_⟩
 simp only[Data.three,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,
  Polynomial.eval_pow,Polynomial.eval_ofNat,zero_pow (by decide:2≠0),zero_mul,add_zero]
 exact mul_ne_zero (mul_ne_zero (mul_ne_zero h₆ (pow_ne_zero _ hk')) hl') hn'
theorem local_four(h:LocalData P 4)(hh:Samples P x y U M S)
  (hu:Ground U M)(he:degreeOf 3 P≤n):Possible x y (n+2) 4 S:=by
 let D:=table P
 have hd:D.k≠0∨D.l≠0:=four_ne h
 by_cases hk:D.k=0
 · refine hidden (hd.resolve_left (not_not.mpr hk)) ((face_degree P _ _ _).trans he) ?_
   intro f z hf hm
   obtain⟨u,hy,hs,_⟩:=hh f z hf hm
   have ht:=Data.extract _ u hy (four_read h hs)
   have hw:D.l.eval z*u.eval 0=D.k.eval z:=ht.root
   rw[hk,Polynomial.eval_zero] at hw
   exact(mul_eq_zero.mp hw).resolve_right hy
 by_cases hl:D.l=0
 · refine hidden hk ((face_degree P _ _ _).trans he) ?_
   intro f z hf hm
   obtain⟨u,hy,hs,_⟩:=hh f z hf hm
   have ht:=Data.extract _ u hy (four_read h hs)
   have hw:D.l.eval z*u.eval 0=D.k.eval z:=ht.root
   rw[hl,Polynomial.eval_zero,zero_mul] at hw
   exact hw.symm
 let T:=D.map dye
 have ht:Sized T n:=table_size he
 obtain⟨hn₁,hn₂,hn₃⟩:=hu.nonempty hk hl
 have read (f:Polynomial L) (z:L) (hf:S f z) (hm:f.eval x≠y):
   let ρ:=pour (Polynomial.taylor x f) z
   Polynomial.X^1∣ρ (T.one U M) ∧
   Polynomial.X^2∣ρ (T.two Polynomial.X U M) ∧
   Polynomial.X^3∣ρ (T.three Polynomial.X U M):=by
  obtain⟨u,hy,hs,hp⟩:=hh f z hf hm
  have hw:(D.map (Polynomial.evalRingHom z)).TrueAt u:=Data.extract _ u hy (four_read h hs)
  dsimp only
  rw[Data.map_one,Data.map_two,Data.map_three,hp,pour_X]
  unfold T
  rw[observe]
  exact hw.measures _
 exact possible_four
  ⟨T.one U M,hn₁,ht.one hu.up hu.down,fun f z hf hm=>(read f z hf hm).1⟩
  ⟨T.two Polynomial.X U M,hn₂,ht.two hu.up hu.down,fun f z hf hm=>(read f z hf hm).2.1⟩
  ⟨T.three Polynomial.X U M,hn₃,ht.three hu.up hu.down,fun f z hf hm=>(read f z hf hm).2.2⟩
end
end Stamp
end Sheet
end
section
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Sheet
namespace Germ
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{f:Decoders}{z:K}{A:Frame}
/- QuartzGerm -/
section
def post(A:Frame)(P:Polynomial K):Wall:=
 (Polynomial.taylor A.α (Sheet.lift P)).map MvPolynomial.C
def fixed(c:L):Wall:=Polynomial.C (MvPolynomial.C c)
def prefixF(A:Frame)(F:Decoders):Wall:=
 post A (F 0)+Sheet.label*post A (F 1-F 0)
def prefixR(A:Frame)(B V:Polynomial K)(w:K):Wall:=
 (Sheet.label-fixed (label w))*post A (V%B) -
  post A B*(fixed A.c₀+fixed A.c₁*Sheet.label)
def head(A:Frame)(B V:Polynomial K)(F:Decoders)(w:K):=
 prefixF A F*axis+prefixR A B V w
theorem post_band(A:Frame)(P:Polynomial K):Band 0 0 0 (post A P):=
 scalar_band _ _
theorem fixed_band(c:L):Band 0 0 0 (fixed c):=
 Band.C (by simp) (by simp)
theorem prefixF_band(A:Frame)(F:Decoders):Band 0 0 1 (prefixF A F):=by
 exact((post_band _ _).mono le_rfl Dp).add
  (((label_band (s:=0)).mul (post_band _ _)).mono le_rfl le_rfl)
theorem prefixR_band(A:Frame)(B V:Polynomial K)(w:K):
  Band 0 0 1 (prefixR A B V w):=by
 have hc (c:L):=(fixed_band c).mono le_rfl (by decide:0≤1)
 exact((label_band.sub (hc _)).mul (post_band _ _)).sub
  (((post_band _ _).mul ((hc _).add (((fixed_band _).mul label_band).mono le_rfl
   Dp))).mono le_rfl Dp)
theorem head_band(A:Frame)(B V:Polynomial K)(F:Decoders)(w:K):
  Band 0 1 1 (head A B V F w):=by
 exact(((prefixF_band _ _).mul axis_band).mono Dp le_rfl).add
  ((prefixR_band _ _ _ _).mono Dp le_rfl)
theorem pour_post(A:Frame)(P:Polynomial K)(u:Polynomial L)(z:L):
  pour u z (post A P)=Polynomial.taylor A.α (Sheet.lift P):=pour_scalar ..
theorem pour_fixed(c:L)(u:Polynomial L)(z:L):
  pour u z (fixed c)=Polynomial.C c:=by
 rw[fixed,pour_C,fall,eval₂Hom_C]
theorem pour_prefixF(A:Frame)(h:Input r g t B V F a w)(u:Polynomial L)(z:K):
  pour u (label z) (prefixF A F)=Polynomial.taylor A.α (Sheet.lift (F z)):=by
 rw[prefixF,map_add,map_mul,pour_label,pour_post,pour_post]
 conv_rhs=>rw[h.affine z,map_add,map_mul,lift_C,map_add,
  Polynomial.taylor_mul,Polynomial.taylor_C]
theorem pour_head(A:Frame)(h:Input r g t B V F a w)
  (ho:Output B V F g f w t)(hz:z∈t):
  pour (Polynomial.taylor A.α (raw g z)) (label z) (head A B V F w) =
   pour (Polynomial.taylor A.α (raw g z)) (label z) (post A B) *
    (Polynomial.taylor A.α (raw f z)-Polynomial.C (A.c (label z))):=by
 rw[head,map_add,map_mul,pour_axis,pour_prefixF A h,prefixR]
 simp only[map_sub,map_add,map_mul,pour_label,pour_fixed,pour_post,Frame.c]
 have he:=congrArg (fun G=>Polynomial.taylor A.α (Sheet.lift G)) (ho z hz)
 rw[map_mul Sheet.lift,map_add Sheet.lift,map_mul Sheet.lift,map_mul Sheet.lift,lift_C,
  Polynomial.taylor_mul,map_add,
  Polynomial.taylor_mul,Polynomial.taylor_mul,Polynomial.taylor_C,map_sub,map_sub] at he
 change _=_*(Polynomial.taylor A.α (Sheet.lift (f z))-_)
 rw[mul_sub,he]
 change _*Polynomial.taylor A.α (Sheet.lift (g z))+_=_
 unfold label
 ring
end
/- QuartzGermFit -/
section
theorem base_eval(T:Wall)(u:Polynomial L)(z:L):
  (pour u z T).eval 0=eval ![u.eval 0,z] (T.eval 0):=by
 induction T using Polynomial.induction_on' with
 | add P Q hP hQ=>
  rw[map_add,Polynomial.eval_add,Polynomial.eval_add,map_add,hP,hQ]
 | monomial n a=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,pour_X,pour_C,
   Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_C,fall_base]
  cases n with
  | zero=>simp
  | succ n=>simp
theorem post_nz(h:Input r g t B V F a w)(i:I):
  (post (frame r B V F w i) B).eval 0≠0:=by
 intro hz
 have he:=base_eval (post (frame r B V F w i) B) 0 0
 rw[hz,map_zero,pour_post,taylor_0] at he
 exact lift_clean h.sites i he
theorem prefixF_nz(h:Input r g t B V F a w)(i:I):
  (prefixF (frame r B V F w i) F).eval 0≠0:=by
 intro hz
 have he:=base_eval (prefixF (frame r B V F w i) F) 0 (label w)
 rw[hz,map_zero,pour_prefixF _ h,taylor_0] at he
 exact lift_clean (h.safe w h.anchor) i he
theorem first_level{T:Wall}(ht:Band 0 0 1 T):degreeOf 0 (T.eval 0)=0:=by
 rw[←Polynomial.coeff_zero_eq_eval_zero]
 exact Nat.eq_zero_of_le_zero (ht 0).1
theorem ground(h:Input r g t B V F a w)(i:I):
  let A:=frame r B V F w i
  Stamp.Ground (head A B V F w) (post A B):=by
 let A:=frame r B V F w i
 refine⟨head_band A B V F w,post_band A B,?_,post_nz h i⟩
 have ht:degreeOf 0 ((prefixF A F).eval 0*MvPolynomial.X 0)=1:=by
  rw[degreeOf_mul_eq (prefixF_nz h i) (X_ne_zero _),first_level (prefixF_band A F),
   degreeOf_X_self]
 have hb:degreeOf 0 ((prefixR A B V w).eval 0)<degreeOf 0 ((prefixF A F).eval 0 *
   MvPolynomial.X 0):=by rw[ht,first_level (prefixR_band A B V w)];decide
 rw[head,Polynomial.eval_add,Polynomial.eval_mul,axis,Polynomial.eval_C]
 exact(degreeOf_add_eq_of_degreeOf_lt hb).trans ht
def delta(A:Frame)(u:Polynomial L)(z:L):=
 Polynomial.taylor A.α u-Polynomial.C (A.c z)
theorem moved(A:Frame)(u:Polynomial L)(z:L)(P:Panel):
  sample (delta A u z) z (A.move P)=Polynomial.taylor A.α (sample u z P):=by
 induction P using MvPolynomial.induction_on with
 | C a=>rw[A.move_C,sample,insert_C,sample,insert_C,Polynomial.taylor_C]
 | add P Q hp hq=>rw[map_add,map_add,map_add,map_add,hp,hq]
 | mul_X P i hp=>
  rw[map_mul,map_mul,map_mul,Polynomial.taylor_mul,hp]
  congr 1
  fin_cases i
  · change sample _ _ (A.move uVar)=Polynomial.taylor _ (sample _ _ uVar)
    rw[A.move_u,map_add,sample,sample,insert_U,A.insert_center,insert_U,delta,sub_add_cancel]
  · change sample _ _ (A.move vVar)=Polynomial.taylor _ (sample _ _ vVar)
    rw[A.move_v,sample,sample,insert_V,insert_V,delta,map_sub,Polynomial.derivative_C,
     sub_zero,Polynomial.taylor_derivative]
  · change sample _ _ (A.move xVar)=Polynomial.taylor _ (sample _ _ xVar)
    rw[A.move_x,map_add,sample,sample,insert_X,insert_C,insert_X,Polynomial.taylor_X]
  · change sample _ _ (A.move zVar)=Polynomial.taylor _ (sample _ _ zVar)
    rw[A.move_z,sample,sample,insert_Z,insert_Z,Polynomial.taylor_C]
end
end Germ
end Pressure
end
end
end Quartz72
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzBundleBudget -/
noncomputable section
namespace Quartz72
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
section
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
section
namespace Sheet
variable{B C D h m v e:ℕ}
namespace Bundle
open Pressure (cnt)
variable(A:Bundle e)
theorem ner6(d:ℕ)(hf:A.Fits d)(D h:ℕ):
  A.bill 74 (519*e) D h 42 ≤
   903*(519*e+1)+(if 3≤d then 585*(519*e+1)+660*e else 0) +
    (if 4≤d then 831*(519*e+1)+5620*e else 0):=by
 refine(A.bill_le ..).trans ?_
 have hf₀:A.fee₀ 74 42=if 4≤d then 2319 else if 3≤d then 1488 else 903:=by
  simp only[fee₀,orders,Station.width,A.plain,Bool.false_eq_true,ite_false,
   charge,hf.cap,hf.span,bonus,spanAt]
  by_cases h4:4≤d
  · simp only[h4,ite_true];decide
  by_cases h3:3≤d<;>simp only[h4,h3,ite_false,ite_true]<;>decide
 have hf₁:A.fee₁ 74 42=if 4≤d then 6280 else if 3≤d then 660 else 0:=by
  simp only[fee₁,orders,Station.width,A.plain,Bool.false_eq_true,ite_false,
   charge,power,hf.cap,hf.span,hf.power,bonus,spanAt,powerAt]
  by_cases h4:4≤d
  · simp only[h4,ite_true];decide
  by_cases h3:3≤d<;>simp only[h4,h3,ite_false,ite_true]<;>decide
 rw[hf₀,hf₁]
 split_ifs<;>omega
theorem slack{e b D n r:ℕ}(he:10653532170≤e)(hb:1014≤b)
  (hd:D≤131071+b)
  (hc:19100000000≤84975*n+108041*r):
  262144*(903*(519*e+1))+n*(585*(519*e+1)+660*e)+r*(831*(519*e+1)+5620*e) +
   (Pole.size 74 (519*e) 1 b+Pole.size 74 (519*e) p b)+(519*e+1)*(D*2775) <
   (519*e+1)*(75*(74*b+74*b+(178295*42+(10*n+14*r)))):=by
 rw[size74,size74]
 unfold Soft.Twist.p
 have hde:=Nat.mul_le_mul_right e hd
 have hce:=Nat.mul_le_mul_right e hc
 have hbe:=Nat.mul_le_mul_left (b-1014) he
 rw[Nat.mul_sub_right_distrib,Nat.mul_sub_right_distrib] at hbe
 have hm₁:=Nat.mul_le_mul_right 10653532170 hb
 have hm₂:=Nat.mul_le_mul_right e hb
 have hprod:b*10653532170+1014*e≤b*e+1014*10653532170:=by omega
 linarith only[hd,hde,hc,hce,hprod,he,hb,Nat.zero_le n,Nat.zero_le r,Nat.zero_le (r*e),Nat.zero_le (n*e)]
def height(b:ℕ)(q:I→ℕ):=74*b+74*b+(178295*42+(10*cnt q 3+14*cnt q 4))
theorem sum_cap(A:I→Bundle e){q:I→ℕ}(hf:∀i,(A i).Fits (q i)):
  (∑i,(A i).cap)=10*cnt q 3+14*cnt q 4:=by
 have hu (i:I):(A i).cap =
   (if 3≤q i then 10 else 0)+(if 4≤q i then 14 else 0):=by
  rw[(hf i).cap,bonus]
  split_ifs<;>omega
 simp_rw [hu]
 rw[sum_add_distrib,←sum_filter,←sum_filter,sum_const,sum_const,smul_eq_mul,
  smul_eq_mul,Nat.mul_comm _ 10,Nat.mul_comm _ 14]
 rfl
theorem budget(A:I→Bundle e){q:I→ℕ}(hf:∀i,(A i).Fits (q i))
  {b D:ℕ}(he:10653532170≤e)(hb:1014≤b)(hd:D≤131071+b)
  (hc:19100000000≤84975*cnt q 3+108041*cnt q 4):
  (∑i,(A i).bill 74 (519*e) D (height b q) 42) +
   (Pole.size 74 (519*e) 1 b+Pole.size 74 (519*e) p b) <
   finrank L (Series 74 (519*e) D (height b q)):=by
 refine lt_of_le_of_lt (Nat.add_le_add_right (sum_le_sum fun i _=>
  ner6 (A i) (q i) (hf i) _ _) _) ?_
 rw[sum_add_distrib,sum_add_distrib,sum_const,card_univ,IRSProfile.card_index,smul_eq_mul,
  ←sum_filter,←sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul]
 exact Nat.lt_of_add_lt_add_right ((slack he hb hd hc).trans_le (ndq6 ..))
end Bundle
end Sheet
open Sheet
open Pressure (cnt)
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{e:ℕ}
theorem Input.bundle_station(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (A:I→Bundle e)(he:10653532170≤e){q:I→ℕ}
  (hf:∀i,(A i).Fits (q i))
  (hc:19100000000≤84975*cnt q 3+108041*cnt q 4)
  (hx:∀i,(A i).base.x=anchor i)(hy:∀i,(A i).base.y=symbol r i)
  (hw:∀z∈Γ, ∀i,(A i).covers (liftPoly (g z)) (algebraMap K L z)):
  Γ.card≤337714*e+74:=by
 have hinj:Function.Injective (fun i=>(A i).base.x):=by
  exact(fun i j hij=>anch_injective ((hx i).symm.trans (hij.trans (hx j))))
 have hb:1014≤B.natDegree:=by
  have:=h.lower
  omega
 obtain⟨P,R,hP,hR,hpr,hu,hv,hz⟩:=posts h
 have hp:avoids P (Bundle.grid A):=fun i=>by rw[hx];exact hu i
 have hr:avoids R (Bundle.grid A):=fun i=>by rw[hx];exact hv i
 let D:=131071+B.natDegree-a
 let L₀:=Bundle.height B.natDegree q
 obtain⟨H,hn,h₀,h₁,h₂,h₃,hh⟩:=Bundle.interpolation_poles P R A hinj hp hr hpr 74 (519*e) D 42
  178295 L₀ (by rw[hP,hR,Bundle.sum_cap A hf];exact le_rfl)
  (by rw[hP,hR];exact Bundle.budget A hf he hb (Nat.sub_le ..) hc)
 have he':∀z∈Γ,eval (Curve.scalarPoint g z) H=0:=by
  intro z hz'
  obtain⟨hw₁,hw₂⟩:=hz z (hΓ hz')
  apply hh g z _ _ (hw z hz') hw₁ hw₂
  · exact Polynomial.natDegree_map_le.trans (h.degree z (hΓ hz'))
  · rw[score_eq hx hy]
    exact h.hits z (hΓ hz')
 have:=h.scalar_small hΓ hn h₁ h₂ h₀ h₃ Dp Dp he'
 omega
end
/- QuartzBundleFlex -/
section
namespace Sheet
variable{B C D h m v e:ℕ}
namespace Bundle
open Pressure (cnt)
theorem flex_slack{e b D n r:ℕ}(he:2130706434≤e)(hb:1014≤b)
  (hd:D≤131071+b)
  (hc:19100000000≤84975*n+108041*r):
  262144*(903*(519*e+1))+n*(585*(519*e+1)+660*e)+r*(831*(519*e+1)+5620*e) +
   (Pole.size 74 (519*e) 1 b+Pole.size 74 (519*e) p b)+(519*e+1)*(D*2775) <
   (519*e+1)*(75*(74*b+74*b+(178295*42+(10*n+14*r)))):=by
 rw[size74,size74]
 unfold Soft.Twist.p
 have hde:=Nat.mul_le_mul_right e hd
 have hce:=Nat.mul_le_mul_right e hc
 have hbe:=Nat.mul_le_mul_left (b-1014) he
 rw[Nat.mul_sub_right_distrib,Nat.mul_sub_right_distrib] at hbe
 have hm₁:=Nat.mul_le_mul_right 2130706434 hb
 have hm₂:=Nat.mul_le_mul_right e hb
 have hprod:b*2130706434+1014*e≤b*e+1014*2130706434:=by omega
 linarith only[hd,hde,hc,hce,hprod,he,hb,Nat.zero_le n,Nat.zero_le r,Nat.zero_le (r*e),Nat.zero_le (n*e)]
theorem flex_budget(A:I→Bundle e){q:I→ℕ}(hf:∀i,(A i).Fits (q i))
  {b D:ℕ}(he:2130706434≤e)(hb:1014≤b)(hd:D≤131071+b)
  (hc:19100000000≤84975*cnt q 3+108041*cnt q 4):
  (∑i,(A i).bill 74 (519*e) D (height b q) 42) +
   (Pole.size 74 (519*e) 1 b+Pole.size 74 (519*e) p b) <
   finrank L (Series 74 (519*e) D (height b q)):=by
 refine lt_of_le_of_lt (Nat.add_le_add_right (sum_le_sum fun i _=>
  ner6 (A i) (q i) (hf i) _ _) _) ?_
 rw[sum_add_distrib,sum_add_distrib,sum_const,card_univ,IRSProfile.card_index,smul_eq_mul,
  ←sum_filter,←sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul]
 exact Nat.lt_of_add_lt_add_right ((flex_slack he hb hd hc).trans_le (ndq6 ..))
end Bundle
end Sheet
open Sheet
open Pressure (cnt)
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{e:ℕ}
theorem Input.bundle_flex(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (A:I→Bundle e)(he:2130706434≤e){q:I→ℕ}
  (hf:∀i,(A i).Fits (q i))
  (hc:19100000000≤84975*cnt q 3+108041*cnt q 4)
  (hx:∀i,(A i).base.x=anchor i)(hy:∀i,(A i).base.y=symbol r i)
  (hw:∀z∈Γ, ∀i,(A i).covers (liftPoly (g z)) (algebraMap K L z)):
  Γ.card≤337714*e+74:=by
 have hinj:Function.Injective (fun i=>(A i).base.x):=by
  exact(fun i j hij=>anch_injective ((hx i).symm.trans (hij.trans (hx j))))
 have hb:1014≤B.natDegree:=by
  have:=h.lower
  omega
 obtain⟨P,R,hP,hR,hpr,hu,hv,hz⟩:=posts h
 have hp:avoids P (Bundle.grid A):=fun i=>by rw[hx];exact hu i
 have hr:avoids R (Bundle.grid A):=fun i=>by rw[hx];exact hv i
 let D:=131071+B.natDegree-a
 let L₀:=Bundle.height B.natDegree q
 obtain⟨H,hn,h₀,h₁,h₂,h₃,hh⟩:=Bundle.interpolation_poles P R A hinj hp hr hpr 74 (519*e) D 42
  178295 L₀ (by rw[hP,hR,Bundle.sum_cap A hf];exact le_rfl)
  (by rw[hP,hR];exact Bundle.flex_budget A hf he hb (Nat.sub_le ..) hc)
 have he':∀z∈Γ,eval (Curve.scalarPoint g z) H=0:=by
  intro z hz'
  obtain⟨hw₁,hw₂⟩:=hz z (hΓ hz')
  apply hh g z _ _ (hw z hz') hw₁ hw₂
  · exact Polynomial.natDegree_map_le.trans (h.degree z (hΓ hz'))
  · rw[score_eq hx hy]
    exact h.hits z (hΓ hz')
 have:=h.scalar_small hΓ hn h₁ h₂ h₀ h₃ Dp Dp he'
 omega
end
end
section
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
/- QuartzGermBundle -/
section
open Sheet
namespace Germ
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{f:Decoders}{z:K}{A:Frame}
theorem delta_ne(ho:Output B V F g f w t)(h:Input r g t B V F a w)
  (hz:z∈t)(i:I)(hm:(raw g z).eval (anchor i)≠symbol r i):
  (delta (frame r B V F w i) (raw f z) (label z)).eval 0≠0:=by
 intro he
 rw[delta,Polynomial.eval_sub,Polynomial.eval_C,taylor_0,sub_eq_zero] at he
 let u:=P1.node i
 have hs:B.eval u≠0:=h.sites i
 have hf:(F z).eval u≠0:=h.safe z hz i
 change ((f z).map label).eval (label u) =
  label (((F 0).eval u*r i-w*(V%B).eval u)/B.eval u) +
   label (((F 1-F 0).eval u*r i+(V%B).eval u)/B.eval u)*label z at he
 rw[Polynomial.eval_map_apply,←map_mul,←map_add] at he
 have he':=label.injective he
 rw[div_mul_eq_mul_div,←add_div,eq_div_iff hs] at he'
 have hb:=congrArg (Polynomial.eval u) (ho z hz)
 rw[Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,
  Polynomial.eval_C] at hb
 apply hm
 change ((g z).map label).eval (label u)=label (r i)
 rw[Polynomial.eval_map_apply]
 apply congrArg label
 apply mul_left_cancel₀ hf
 have hm':(F z).eval u*r i =
   (F 0).eval u*r i+z*(F 1-F 0).eval u*r i:=by
  rw[h.affine z,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,add_mul]
 rw[hm']
 linear_combination he'-hb
def selected(g:Decoders)(Γ:Finset K)(u:Polynomial L)(x:L):Prop:=
 ∃z∈Γ,u=raw g z∧x=label z
variable{P:Panel}{q:I→ℕ}{E:ℕ}
theorem sample_match(ho:Output B V F g f w t)(h:Input r g t B V F a w)
  (hΓ:Γ⊆t)(hp:Solves (raw f) Γ P)(i:I):
  let A:=frame r B V F w i
  Stamp.Samples (A.move P) (anchor i) (symbol r i) (head A B V F w)
   (post A B) (selected g Γ):=by
 let A:=frame r B V F w i
 dsimp only
 rintro _ _ ⟨z,hz,rfl,rfl⟩ hm
 refine⟨delta A (raw f z) (label z),delta_ne ho h (hΓ hz) i hm,?_,pour_head A h ho (hΓ hz)⟩
 rw[moved,hp z hz,map_zero]
theorem possible(ho:Output B V F g f w t)(h:Input r g t B V F a w)
  (hΓ:Γ⊆t)(hp:Solves (raw f) Γ P)(hi:Irreducible P)
  (hu:jdeg P=4)(hv:degreeOf 1 P=1)(hb:degreeOf 0 (slope P)≤2)
  (he:degreeOf 3 P+4≤E)(hh:Exact (frame r B V F w) P q)(i:I):
  Bundle.Possible (anchor i) (symbol r i) (E+2) (q i) (selected g Γ):=by
 let A:=frame r B V F w i
 have ht:q i≤4:=by
  by_contra! hh'
  exact Apex.apex_order A hi hu.le hv hb ((pow_dvd_pow _ hh').trans (hh.vanish i))
 have hw:degreeOf 3 (A.move P)≤E:=(A.move_seed P).trans (by omega)
 have hg:=sample_match ho h hΓ hp i
 have hq:=hh.vanish i
 rcases show q i≤2∨q i=3∨q i=4 by omega with hlo|h3|h4
 · exact Bundle.possible_low hlo
 · rw[h3] at hq ⊢
   exact Stamp.local_three (Apex.localData A hi hu.le hv hb hq) hg (ground h i) hw
 · rw[h4] at hq ⊢
   exact Stamp.local_four (Apex.localData A hi hu.le hv hb hq) hg (ground h i) hw
theorem apply_bundle(ho:Output B V F g f w t)(h:Input r g t B V F a w)
  (hΓ:Γ⊆t)(hp:Solves (raw f) Γ P)(hi:Irreducible P)
  (hu:jdeg P=4)(hv:degreeOf 1 P=1)(hb:degreeOf 0 (slope P)≤2)
  (he:degreeOf 3 P+4≤E)(hE:2130706434≤E)
  (hh:Exact (frame r B V F w) P q)
  (hc:19100000000≤84975*cnt q 3+108041*cnt q 4):
  Γ.card≤337714*(E+2)+74:=by
 have ht:=possible ho h hΓ hp hi hu hv hb he hh
 unfold Bundle.Possible at ht
 choose A hx hy hf hw using ht
 exact h.bundle_flex hΓ A (by omega) hf hc hx hy
  fun z hz i=>hw i _ _ ⟨z,hz,rfl,rfl⟩
end Germ
end
namespace Wide
/- QuartzWideLocal -/
section
theorem local_lower{d:ℕ}(hd:d≤5):
  52075≤area 99 24 (76-d)+(if 3≤d then 1550 else 0) +
   (if 4≤d then 1525 else 0)+(if 5≤d then 1500 else 0):=by
 by_cases hv:d≤2
 · have h:area 99 24 74≤area 99 24 (76-d):=Plan.area_mono (by omega)
   rw[area₂] at h
   exact h.trans (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans
    (Nat.le_add_right _ _))
 rcases show d=3∨d=4∨d=5 by omega with rfl|rfl|rfl
 · rw[show 76-3=73 by decide,area₃];decide
 · rw[show 76-4=72 by decide,area₄];decide
 · rw[show 76-5=71 by decide,area₅];decide
end
/- QuartzWideTotal -/
section
theorem total_fee:plan.fullFee=14916255744:=by
 simp only[Scheme.fullFee,plan,area_large,sum_const,card_univ,IRSProfile.card_index,
  smul_eq_mul]
end
/- QuartzWide -/
section
theorem small_abstract{ι:Type} [Fintype ι](hi:Fintype.card ι=262144)
  {q:ι→ℕ}(hq:∀i,q i≤5):
  13651148800≤(∑i,area 99 24 (76-q i)) +
   ((univ.filter fun i=>3≤q i).card*1550+(univ.filter fun i=>4≤q i).card*1525 +
    (univ.filter fun i=>5≤q i).card*1500):=by
 have h:=sum_le_sum (s:=univ) fun i _=>local_lower (hq i)
 simp only[sum_add_distrib,←sum_filter,sum_const,smul_eq_mul,card_univ,hi] at h
 rw[←Nat.add_assoc,←Nat.add_assoc]
 exact h
theorem small_fee{q:I→ℕ}(hq:∀i,q i≤5):
  13651148800≤plan.subFee q+(cnt q 3*1550+cnt q 4*1525+cnt q 5*1500):=
 small_abstract (by rw[IRSProfile.card_index]) hq
end
end Wide
/- QuartzWideBound -/
section
namespace Wide
theorem comparison{E e u v:ℕ}(hE:2130706434≤E)(he:e≤E)
  (hb:u≤12738926250)(hs:u+594591134≤v):
  (189*E-e)*u+(189*E+103)*14916255744 <
  189*E*14324810604+(189*E-e-103)*v:=by
 have h:=Nat.mul_le_mul_left (189*E-e-103) hs
 rw[Nat.mul_add,Nat.sub_mul] at h
 have h':=Nat.mul_le_mul_right 594591134
  (show 188*E-103≤189*E-e-103 by omega)
 rw[Nat.sub_mul] at h'
 clear * - hE he hb h h'; omega
theorem bound{q:I→ℕ}{E e H:ℕ}(hE:2130706434≤E)(he:e≤E)
  (hq:∀i,q i≤5)(hh:4*d₀≤H)
  (hc:cnt q 3*1476+cnt q 4*1452+cnt q 5*1428 ≤
   204896*1476+2052*min (H-4*d₀) 268700):
  (189*E-e)*layers (plan.B-4) (plan.w-1) (depth-H)+(189*E+plan.B)*plan.fullFee <
   189*E*layers plan.B plan.w depth+(189*E-e-plan.B)*plan.subFee q:=by
 let x:=min (H-4*d₀) 268700
 have hd:=depth_linear (x:=x) (min_le_right ..)
 have ht:layers 99 24 (depth-H)≤layers 99 24 (depth-(4*d₀+x)):=
  layers_mono (Nat.sub_le_sub_left (by unfold x;omega) _)
 have ht':=small_fee hq
 have h₄:cnt q 4≤cnt q 3:=by
  unfold cnt
  apply card_le_card
  intro i hi
  simp only[mem_filter,mem_univ,true_and] at hi ⊢
  omega
 have h₅:cnt q 5≤cnt q 4:=by
  unfold cnt
  apply card_le_card
  intro i hi
  simp only[mem_filter,mem_univ,true_and] at hi ⊢
  omega
 change _≤204896*1476+2052*x at hc
 rw[total_fee,show plan.B=103 by rfl,show plan.w=25 by rfl,depth_large,
  show 103-4=99 by decide,show 25-1=24 by decide]
 exact comparison hE he (ht.trans (by omega)) (by clear * - hd ht ht' h₄ h₅ hc; omega)
theorem floor{A:I→Frame}{F:Polynomial L}{z:L}(hh:target≤ score A F z):
  depth≤plan.credit A F z:=by
 change depth≤ ∑i,if (A i).hit F z then 76 else 0
 rw[←sum_filter,sum_const,smul_eq_mul,Nat.mul_comm]
 exact Nat.mul_le_mul_left 76 hh
end Wide
theorem GridData.wide{A:I→Frame}{f:K→ Polynomial L}{Γ:Finset K}
  {E:ℕ}{P:Panel}{q:I→ℕ}
  (hg:GridData A f Γ)(hi:Irreducible P)(hu:jdeg P=4)
  (hv:degreeOf 1 P=1)(hh:Exact A P q)(hz:Solves f Γ P)
  (hE:2130706434≤E)(he:degreeOf 3 P≤E)
  (hq:∀i,q i≤5)
  (hc:cnt q 3*1476+cnt q 4*1452+cnt q 5*1428 ≤
   204896*1476+2052*min (ht P-4*d₀) 268700):
  Γ.card≤338085*E:=by
 have h:=hg.reach hi hu hv hh hz he (p:=Wide.plan) (by exact⟨by decide,by decide⟩)
  Dp (fun z hz=>Wide.floor (hg.hits z hz))
  (Wide.bound hE he hq (quartic_ht hu) hc)
 change 10000*Γ.card≤10000*178+10000*(189*E+25*E+178)+89000*177*(189*E+25*E+178) at h
 omega
end
section
open Sheet
/- QuartzGermTight -/
section
namespace Germ
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{f:Decoders}{z:K}{A:Frame}
theorem offset{n₃ n₄ n₅ H:ℕ}(h₃:n₃≤ sites)(h₄:n₄≤ sites)(h₅:n₅=0)
  (hh:n₃≤H-3*d₀)(ht:4*d₀≤H)
  (hc:¬19100000000≤84975*n₃+108041*n₄):
  n₃*1476+n₄*1452+n₅*1428≤204896*1476+2052*min (H-4*d₀) 268700:=by
 unfold sites at h₃ h₄
 unfold d₀ at *
 clear * - h₃ h₄ h₅ hh ht hc; omega
theorem tight{P:Panel}{E:ℕ}(ho:Output B V F g f w t)(h:Input r g t B V F a w)
  (hΓ:Γ⊆t)(hg:GridData (frame r B V F w) (raw f) Γ)
  (hp:Solves (raw f) Γ P)(hi:Irreducible P)
  (hu:jdeg P=4)(hv:degreeOf 1 P=1)(hb:degreeOf 0 (slope P)=2)
  (he:degreeOf 3 P+4≤E)(hE:2130706434≤E):
  Γ.card≤338085*E:=by
 obtain⟨q,hq,hh⟩:=exists_profile₄ (frame r B V F w) hi hu.le hv
 by_cases hc:19100000000≤84975*cnt q 3+108041*cnt q 4
 · have h₀:=apply_bundle ho h hΓ hp hi hu hv hb.le he hE hh hc
   omega
 by_cases h₁:Solves (raw f) Γ (tip P)
 · have hm:degreeOf 1 (tip P)=0:=Nat.eq_zero_of_le_zero
    ((degreeOf_pderiv_le ..).trans ((degreeOf_pderiv_le ..).trans (slope_low hv.le).le))
   have hz:degreeOf 3 (tip P)≤E:=
    (degreeOf_pderiv_le ..).trans ((degreeOf_pderiv_le ..).trans ((slope_seed P).trans (by omega)))
   have hl:degreeOf 0 (tip P)≤2:=(degree0 _).trans ((tip_deg P).trans (by omega))
   have ht:=hg.values (Subset.refl _) (tip_ne hb) hm hl hz le_rfl Dp h₁
   omega
 unfold Solves at h₁
 push Not at h₁
 obtain⟨y,hy,h₁⟩:=h₁
 have ht:=tip_cap₄ hh hg.injective (hg.degree y hy) h₁ hb.le hv.le
 have hm:cnt q 5=0:=by
  refine card_eq_zero.mpr (eq_empty_of_forall_notMem fun i hh'=> ?_)
  have hs:5≤q i:=(mem_filter.mp hh').2
  exact Apex.apex_order _ hi hu.le hv hb.le ((pow_dvd_pow _ hs).trans (hh.vanish i))
 exact hg.wide hi hu hv hh hp hE (by omega) hq
  (offset (cnt_le _ _) (cnt_le _ _) hm ht (quartic_ht hu) hc)
end Germ
end
/- QuartzFanBound -/
section
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{P:Panel}{H:Law}{f:Decoders}{E n J:ℕ}
def Last(r:I→K)(g:Decoders)(t:Finset K)(B V:Polynomial K)(F:Decoders)
  (w:K)(E n J:ℕ):Prop:=
 ∀{f:Decoders} {Γ:Finset K} {P:Panel},
  Output B V F g f w t→Γ⊆t→GridData (frame r B V F w) (raw f) Γ →
  Solves (raw f) Γ P→Irreducible P→jdeg P=4→degreeOf 1 P=1 →
  degreeOf 0 (slope P)=3→degreeOf 3 P+4≤E→3≤n →
  Γ.card≤J*E
theorem quartic_piece(ho:Output B V F g f w t)(h:Input r g t B V F a w)
  (hΓ:Γ⊆t)(hg:GridData (frame r B V F w) (raw f) Γ)
  (hp:Solves (raw f) Γ P)(hi:Irreducible P)
  (hu:jdeg P≤4)(hv:degreeOf 1 P=1)(hb:degreeOf 0 (slope P)≤n)
  (he:degreeOf 3 P+4≤E)(hE:2130706434≤E)
  (hJ:338085≤J)(hl:Last r g t B V F w E n J):
  Γ.card≤J*E:=by
 have ht:=bank_transfer h ho
 have hj:=Nat.mul_le_mul_right E hJ
 by_cases hu':jdeg P≤3
 · have hE':42614129160≤21*E:=by omega
   have hc:=hg.full hE' (fun hs=>ht.weakPrices h hE' (hs.trans hΓ))
    hi.ne_zero hv.le hu' (by omega) hp
   clear * - hE hj hc; omega
 have hu₄:jdeg P=4:=by omega
 by_cases hb₁:degreeOf 0 (slope P)≤1
 · have hc:=ht.weak_four h hE hΓ hi.ne_zero hv hu hb₁ he hp
   omega
 by_cases hb₂:degreeOf 0 (slope P)=2
 · exact(Germ.tight ho h hΓ hg hp hi hu₄ hv hb₂ he hE).trans hj
 have hz:degreeOf 0 (slope P)≤jdeg P-1:=slope_deg P
 exact hl ho hΓ hg hp hi hu₄ hv (by omega) he (by omega)
theorem quartic_grid(ho:Output B V F g f w t)(h:Input r g t B V F a w)
  (hΓ:Γ⊆t)(hg:GridData (frame r B V F w) (raw f) Γ)
  (hf:Solves (raw f) Γ P)(hn:P≠0)
  (hu:jdeg P≤4)(hv:degreeOf 1 P≤1)(hb:Fan P n)
  (he:degreeOf 3 P+4≤E)(hE:2130706434≤E)
  (hJ:338085≤J)(hl:Last r g t B V F w E n J):
  Γ.card≤(J+28)*E:=by
 rw[Nat.add_mul]
 by_cases hz:degreeOf 1 P=0
 · have hm:degreeOf 3 P≤E:=by omega
   have hc:=hg.values (Subset.refl _) hn hz ((degree0 P).trans hu) hm
    Dp Dp hf
   omega
 obtain⟨Q,⟨R,rfl⟩,hi,hQ⟩:=find_slope (show degreeOf 1 P=1 by omega)
 have hR:=right_ne_zero_of_mul hn
 have hj:jdeg Q+jdeg R≤4:=by
  rw[←show jdeg (Q*R)=jdeg Q+jdeg R from weightedTotalDegree_mul _ Q R hi.ne_zero hR]
  exact hu
 rw[degreeOf_mul_eq hi.ne_zero hR] at he hv
 have hzR:degreeOf 1 R=0:=by omega
 let Δ:=Γ.filter fun z=>sample (raw f z) (label z) Q=0
 let Ω:=Γ.filter fun z=> ¬sample (raw f z) (label z) Q=0
 have hΔ:Δ⊆Γ:=filter_subset ..
 have hΩ:Ω⊆Γ:=filter_subset ..
 have hΔ':Solves (raw f) Δ Q:=fun _ hz=>(mem_filter.mp hz).2
 have hΩ':Solves (raw f) Ω R:=by
  intro z hz
  have hs:=hf z (hΩ hz)
  rw[map_mul] at hs
  exact(mul_eq_zero.mp hs).resolve_left (mem_filter.mp hz).2
 have hr:=hg.values hΩ hR hzR ((degree0 R).trans (show jdeg R≤4 by omega))
  (show degreeOf 3 R≤E by omega) Dp Dp hΩ'
 have hsize:Δ.card+Ω.card=Γ.card:=card_filter_add_card_filter_not _
 have hc:=quartic_piece ho h (hΔ.trans hΓ) (hg.mono hΔ) hΔ' hi (by omega) hQ
  (hb.divide hzR hR) (by omega) hE hJ hl
 omega
end
end
namespace Axis
section
variable{A:I→Frame}{P:Panel}{q:I→ℕ}{f:K→ Polynomial L}
 {Γ:Finset K}{E:ℕ}
/- QuartzAxisCenter -/
section
structure Centered(P:Panel) where
 D:Polynomial L
 N:L→ Polynomial L
 nonzero:D≠0
 degD:D.natDegree≤2*(ht P-4*d₀)
 degN:∀z,(N z).natDegree≤d₀+2*(ht P-4*d₀)
 affine:∀z,N z=N 0+Polynomial.C z*(N 1-N 0)
 identity:∀z,D*sample 0 z (tip P)+N z*sample 0 z (crown P)=0
theorem mk_center(htri:∀a b c,triangle P a b c=0)
  {a b:L}(hab:a≠b)(ha:sample 0 a (crown P)≠0)
  (hb:sample 0 b (crown P)≠0):Nonempty (Centered P):=by
 let U (z:L):=sample 0 z (tip P)
 let S (z:L):=sample 0 z (crown P)
 let D:=Polynomial.C (b-a)*(S a*S b)
 let N (z:L):=Polynomial.C (z-b)*(U a*S b)+Polynomial.C (a-z)*(U b*S a)
 have hs (z:L):(S z).natDegree≤ht P-4*d₀:=
  (sample_degree (f:=0) (by simp) z _).trans (crown_ht P)
 have hu (z:L):(U z).natDegree≤ht P-3*d₀:=
  (sample_degree (f:=0) (by simp) z _).trans (tip_ht P)
 have hr (x y z:L):
   (Polynomial.C x*(U y*S z)).natDegree≤d₀+2*(ht P-4*d₀):=by
  refine(Polynomial.natDegree_C_mul_le ..).trans
   ((Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hu y) (hs z))).trans ?_)
  unfold d₀
  omega
 refine⟨⟨D,N,?_,?_,fun _=>Polynomial.natDegree_add_le_of_degree_le
  (hr ..) (hr ..),?_,?_⟩⟩
 · exact mul_ne_zero (Polynomial.C_ne_zero.mpr (sub_ne_zero.mpr hab.symm)) (mul_ne_zero ha hb)
 · rw[two_mul]
   exact(Polynomial.natDegree_C_mul_le ..).trans (Polynomial.natDegree_mul_le.trans
    (Nat.add_le_add (hs a) (hs b)))
 · intro z
   simp only[N,map_sub,map_zero,map_one]
   ring
 · intro z
   have he:=htri a b z
   change D*U z+N z*S z=0
   unfold D N U S
   simp only[triangle,triangleRow,Pi.zero_apply,map_sub] at he ⊢
   linear_combination -he
theorem Centered.line(W:Centered P)(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (u:Polynomial L)(z:L):
  W.D*sample u z (tip P)=(W.D*u-W.N z)*sample 0 z (crown P):=by
 rw[tip_affine hu hv]
 linear_combination W.identity z
end
/- QuartzAxisReduce -/
section
theorem center_or_small(hg:GridData A f Γ)(hu:jdeg P≤4)
  (hb:degreeOf 0 (slope P)=3)(he:degreeOf 3 P+4≤E)
  (hE:2130706434≤E)(ht:∀a b c,triangle P a b c=0):
  Γ.card≤11*E∨Nonempty (Centered P):=by
 let Δ:=Γ.filter fun z=>sample (f z) (label z) (crown P)=0
 let Ω:=Γ.filter fun z=> ¬sample (f z) (label z) (crown P)=0
 have hs:Δ⊆Γ:=filter_subset ..
 have hsize:Δ.card+Ω.card=Γ.card:=card_filter_add_card_filter_not _
 by_cases hm:1<Ω.card
 · obtain⟨a,ha,b,hb',hab⟩:=Finset.one_lt_card.mp hm
   have hn (z:K) (hz:z∈Ω):sample 0 (label z) (crown P)≠0:=by
    rw[sample_fixed (crown_fixed hu) 0 (f z)]
    exact(mem_filter.mp hz).2
   exact Or.inr (mk_center ht (label.injective.ne hab) (hn a ha) (hn b hb'))
 have hz:degreeOf 3 (crown P)≤E:=(degreeOf_pderiv_le ..).trans
  ((degreeOf_pderiv_le ..).trans ((degreeOf_pderiv_le ..).trans ((slope_seed P).trans (by omega))))
 have hc:=hg.values hs (crown_ne hb)
  (Nat.eq_zero_of_le_zero ((degree1 _).trans (crown_fixed hu).le))
  ((degree0 _).trans ((crown_fixed hu).le.trans (show 0≤2 by decide))) hz
  Dp Dp (fun _ h=>(mem_filter.mp h).2)
 left
 clear * - hE hsize hm hc; omega
open Sheet
variable{r:I→K}{g F:Decoders}{t:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
def CenterCase(r:I→K)(g:Decoders)(t:Finset K)(B V:Polynomial K)
  (F:Decoders)(w:K)(E:ℕ):Prop:=
 ∀{f:Decoders} {Γ:Finset K} {P:Panel} {q:I→ℕ},
  Output B V F g f w t→Γ⊆t→GridData (frame r B V F w) (raw f) Γ →
  Solves (raw f) Γ P→Irreducible P→jdeg P=4→degreeOf 1 P=1 →
  degreeOf 0 (slope P)=3→degreeOf 3 P+4≤E →
  (∀i,q i≤5)→Exact (frame r B V F w) P q→ Centered P →
  d₀+3*(ht P-4*d₀)<cnt q 3+cnt q 5+cnt q 4+cnt q 4 →
  Γ.card≤391972*E
end
end
/- QuartzAxisRoot -/
section
variable{P:Panel}{z:L}
structure Root(P:Panel) (z:L) where
 Q:Polynomial L
 N:Polynomial L
 R:Polynomial L
 q_ne:Q≠0
 r_ne:R≠0
 primitive:IsRelPrime Q N
 lead:R*Q=sample 0 z (crown P)
 low:R*N=sample 0 z (tip P)
 degQ:R.natDegree+Q.natDegree≤ht P-4*d₀
 degN:R.natDegree+N.natDegree≤d₀+(ht P-4*d₀)
theorem obtain_root(hs:sample 0 z (crown P)≠0):Nonempty (Root P z):=by
 obtain⟨Q,N,R,hcop,hq,hn⟩:=
  UniqueFactorizationMonoid.exists_reduced_factors _ hs (sample 0 z (tip P))
 have hu:=hs
 rw[←hq] at hu
 have hr:=left_ne_zero_of_mul hu
 have hQ:=right_ne_zero_of_mul hu
 have hd:R.natDegree+Q.natDegree≤ht P-4*d₀:=by
  rw[←Polynomial.natDegree_mul hr hQ,hq]
  exact(sample_degree (f:=0) (by simp) z _).trans (crown_ht P)
 refine⟨⟨Q,N,R,hQ,hr,hcop,hq,hn,hd,?_⟩⟩
 by_cases he:N=0
 · rw[he,Polynomial.natDegree_zero]
   omega
 rw[←Polynomial.natDegree_mul hr he,hn]
 exact(sample_degree (f:=0) (by simp) z _).trans ((tip_ht P).trans
  (by unfold d₀;omega))
namespace Root
variable(W:Root P z)(A:Frame)
def adjust(u:Polynomial L):=W.N+W.Q*u
def Good:=(W.adjust (Polynomial.C (A.c z))).eval A.α=0
theorem line(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)(u:Polynomial L):
  sample u z (tip P)=W.R*W.adjust u:=by
 rw[tip_affine hu hv,←W.lead,←W.low,adjust]
 ring
theorem good_ne(hg:W.Good A):W.Q.eval A.α≠0:=by
 intro hh
 rw[Good,adjust,Polynomial.eval_add,Polynomial.eval_mul,hh,zero_mul,add_zero] at hg
 exact Polynomial.not_isUnit_X_sub_C _ (W.primitive (Polynomial.dvd_iff_isRoot.mpr hh)
  (Polynomial.dvd_iff_isRoot.mpr hg))
theorem cross{n:ℕ}(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (ht:xVar^n∣A.shift (tip P)):
  (Polynomial.X-Polynomial.C A.α)^n∣W.R*W.adjust (Polynomial.C (A.c z)):=by
 rw[←W.line hu hv]
 exact A.contact_at Polynomial.eval_C ht
theorem irregular{n:ℕ}(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (ht:xVar^n∣A.shift (tip P))(hg:¬W.Good A):
  (Polynomial.X-Polynomial.C A.α)^n∣W.R:=by
 have hr:=(Polynomial.irreducible_X_sub_C A.α).coprime_iff_not_dvd.mpr
  (show ¬ Polynomial.X-Polynomial.C A.α∣W.adjust (Polynomial.C (A.c z)) from
   fun hd=>hg (Polynomial.dvd_iff_isRoot.mp hd))
 exact hr.pow_left.dvd_of_dvd_mul_right (W.cross A hu hv ht)
theorem trace₄(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (ht:xVar^4∣A.shift P):Polynomial.X-Polynomial.C A.α∣W.R:=by
 by_contra hh
 have hl:=W.cross A hu hv (A.tip_dvd₃ hv ((pow_dvd_pow _ (by decide:3≤4)).trans ht))
 have hc:(Polynomial.X-Polynomial.C A.α)^1∣W.R*W.Q:=by
  rw[W.lead]
  exact A.contact_fixed (A.crown_dvd hv ht) (crown_fixed hu)
 rw[pow_one] at hl hc
 have hr:=(Polynomial.irreducible_X_sub_C A.α).coprime_iff_not_dvd.mpr hh
 have hq:=hr.dvd_of_dvd_mul_left hc
 have ht':=hr.dvd_of_dvd_mul_left hl
 rw[adjust] at ht'
 have hn:=(dvd_add_left (dvd_mul_of_dvd_left hq _)).mp ht'
 exact Polynomial.not_isUnit_X_sub_C _ (W.primitive hq hn)
end Root
end
namespace Root
variable{P:Panel}{z:L}(W:Root P z)
/- QuartzAxisMoment -/
section
theorem cubic{Q:Panel}(hu:degreeOf 0 Q≤3)(hv:degreeOf 1 Q=0)
  (u:Polynomial L)(z:L):
  6*sample u z Q=6*sample 0 z Q+6*u*sample 0 z (pderiv 0 Q) +
   3*u^2*sample 0 z (pderiv 0 (pderiv 0 Q)) +
   u^3*sample 0 z (pderiv 0 (pderiv 0 (pderiv 0 Q))):=by
 rw[Q.as_sum]
 simp only[map_sum,mul_sum,←sum_add_distrib]
 refine sum_congr rfl fun d hd=> ?_
 have h₀:=(le_degreeOf_of_mem_support 0 hd).trans hu
 have h₁:=Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 hd).trans hv.le)
 simp only[pderiv_monomial,sample,insert_monomial]
 interval_cases he:d 0<;>simp[he,h₁,map_ofNat]<;>ring
theorem quad{Q:Panel}(hu:degreeOf 0 Q≤2)(hv:degreeOf 1 Q=0)
  (u:Polynomial L)(z:L):
  2*sample u z Q=2*sample 0 z Q+2*u*sample 0 z (pderiv 0 Q) +
   u^2*sample 0 z (pderiv 0 (pderiv 0 Q)):=by
 rw[Q.as_sum]
 simp only[map_sum,mul_sum,←sum_add_distrib]
 refine sum_congr rfl fun d hd=> ?_
 have h₀:=(le_degreeOf_of_mem_support 0 hd).trans hu
 have h₁:=Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 hd).trans hv.le)
 simp only[pderiv_monomial,sample,insert_monomial]
 interval_cases he:d 0<;>simp[he,h₁,map_ofNat]<;>ring
def I₀:=6*W.Q^2*sample 0 z (slope P)-6*W.Q*W.N*sample 0 z (mixed P) +
 2*W.R*W.N^3
theorem cubic_eq(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)(u:Polynomial L):
  6*sample u z (slope P)=6*sample 0 z (slope P) +
   6*u*sample 0 z (mixed P)+3*u^2*(W.R*W.N)+u^3*(W.R*W.Q):=by
 rw[W.low,W.lead]
 exact cubic ((slope_deg P).trans (by omega)) (slope_low hv) _ _
theorem moment_eq(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)(u:Polynomial L):
  W.I₀=W.Q^2*(6*sample u z (slope P))-W.adjust u *
   (6*W.Q*sample 0 z (mixed P)+W.R*(W.adjust u^2-3*W.N^2)):=by
 rw[W.cubic_eq hu hv]
 unfold I₀ adjust
 ring
theorem mixed_eq(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)(u:Polynomial L):
  2*sample u z (mixed P)=2*sample 0 z (mixed P) +
   2*u*(W.R*W.N)+u^2*(W.R*W.Q):=by
 rw[W.low,W.lead]
 exact quad ((degree0 _).trans ((mixed_deg P).trans (by omega)))
  (Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le ..).trans (slope_low hv).le)) _ _
end
/- QuartzAxisWeight -/
section
def test:=W.R^2*W.I₀
theorem test_ne(hi:W.I₀≠0):W.test≠0:=
 mul_ne_zero (pow_ne_zero _ W.r_ne) hi
theorem degree_test(hh:4*d₀≤ht P):
  W.test.natDegree≤3*d₀+3*(ht P-4*d₀):=by
 have ha:(sample 0 z (slope P)).natDegree≤ht P-d₀:=
  (sample_degree (f:=0) (by simp) z _).trans (ht_partial 1 (.inr rfl) P)
 have hb:(sample 0 z (mixed P)).natDegree≤ht P-2*d₀:=
  (sample_degree (f:=0) (by simp) z _).trans (mixed_ht P)
 have hd:=W.degQ
 have he:=W.degN
 have h₀:W.I₀.natDegree≤3*d₀+3*(ht P-4*d₀)-2*W.R.natDegree:=by
  refine Polynomial.natDegree_add_le_of_degree_le
   ((Polynomial.natDegree_sub_le ..).trans (max_le ?_ ?_)) ?_
  · refine Polynomial.natDegree_mul_le.trans (Nat.add_le_add
     (Polynomial.natDegree_mul_le) ha |>.trans ?_)
    rw[Polynomial.natDegree_pow]
    have:(6:Polynomial L).natDegree=0:=by simp
    unfold d₀ at *
    clear * - hh hd this; omega
  · have hn:(6*W.Q*W.N).natDegree ≤
      ((6:Polynomial L).natDegree+W.Q.natDegree)+W.N.natDegree:=
     Polynomial.natDegree_mul_le.trans (Nat.add_le_add_right Polynomial.natDegree_mul_le _)
    refine Polynomial.natDegree_mul_le.trans ((Nat.add_le_add hn hb).trans ?_)
    have:(6:Polynomial L).natDegree=0:=by simp
    unfold d₀ at *
    clear * - hh hd he this; omega
  · refine Polynomial.natDegree_mul_le.trans
     ((Nat.add_le_add_right Polynomial.natDegree_mul_le _).trans ?_)
    rw[Polynomial.natDegree_pow]
    have:(2:Polynomial L).natDegree=0:=by simp
    unfold d₀ at *
    clear * - he this; omega
 refine Polynomial.natDegree_mul_le.trans ?_
 rw[Polynomial.natDegree_pow]
 unfold d₀ at *
 omega
variable(A:Frame)
theorem right_lift{n:ℕ}(hg:W.Good A)(hn:1≤n):
  ∃u:Polynomial L,A.hit u z ∧
   (Polynomial.X-Polynomial.C A.α)^n∣W.adjust u:=by
 let T:=Polynomial.X-Polynomial.C A.α
 have hc:IsCoprime T W.Q:=(Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
  fun hd=>W.good_ne A hg (Polynomial.dvd_iff_isRoot.mp hd)
 have hh:IsCoprime (T^n) W.Q:=hc.pow_left
 obtain⟨a,b,hb⟩:=hh
 let u:= -b*W.N
 have hd:T^n∣W.adjust u:=by
  refine⟨a*W.N,?_⟩
  unfold adjust u
  linear_combination -W.N*hb
 refine⟨u,?_,hd⟩
 have hv:T∣W.adjust u:=by
  exact(show T∣T^n from by simpa using pow_dvd_pow T hn).trans hd
 have he:=Polynomial.dvd_iff_isRoot.mp hv
 have hnz:=W.good_ne A hg
 rw[Good,adjust,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C] at hg
 change (W.adjust u).eval A.α=0 at he
 rw[adjust,Polynomial.eval_add,Polynomial.eval_mul] at he
 exact mul_left_cancel₀ hnz (add_left_cancel (he.trans hg.symm))
theorem contact{n:ℕ}(hg:W.Good A)(hn:1≤n)
  (hu:jdeg P≤4)(hv:degreeOf 1 P≤1)(ht:xVar^(n+1)∣A.shift P):
  (Polynomial.X-Polynomial.C A.α)^n∣W.I₀:=by
 obtain⟨u,hs,hd⟩:=W.right_lift A hg hn
 have hm:=divide_partial (i:=1) Dp ht
 rw[Frame.shift_slope] at hm
 have hh:xVar^n∣A.shift (slope P):=divide_x hm
 rw[W.moment_eq hu hv u]
 exact dvd_sub (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
  (A.contact_at hs hh) _) _) (dvd_mul_of_dvd_left hd _)
end
/- QuartzAxisLocal -/
section
variable(A:Frame)
theorem vertical(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (hq:xVar^4∣A.shift P):Polynomial.X-Polynomial.C A.α∣W.I₀:=by
 let T:=Polynomial.X-Polynomial.C A.α
 let u:=Polynomial.C (A.c z)
 have hh:A.hit u z:=Polynomial.eval_C
 have hr:=W.trace₄ A hu hv hq
 have ht:=divide_partial (i:=1) Dp hq
 rw[Frame.shift_slope] at ht
 have ha:T^1∣sample u z (slope P):=
  A.contact_at hh ((pow_dvd_pow _ (by decide:1≤3)).trans (divide_x ht))
 have hb:T^1∣sample u z (mixed P):=
  A.contact_at hh ((pow_dvd_pow _ (by decide:1≤2)).trans (A.mixed_dvd₄ hv hq))
 rw[pow_one] at ha hb
 have hc:T∣2*sample 0 z (mixed P):=by
  have hd:T∣2*sample u z (mixed P):=dvd_mul_of_dvd_right hb _
  rw[W.mixed_eq hu hv] at hd
  have h₁:=dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hr W.N) (2*u)
  have h₂:=dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hr W.Q) (u^2)
  exact(dvd_add_left h₁).mp ((dvd_add_left h₂).mp hd)
 have he:T∣6*W.Q*sample 0 z (mixed P):=by
  rw[show 6*W.Q*sample 0 z (mixed P)=3*W.Q*(2*sample 0 z (mixed P)) by ring]
  exact dvd_mul_of_dvd_right hc _
 rw[W.moment_eq hu hv u]
 exact dvd_sub (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ha _) _)
  (dvd_mul_of_dvd_right (dvd_add he (dvd_mul_of_dvd_left hr _)) _)
theorem test₃(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (hq:xVar^3∣A.shift P):(Polynomial.X-Polynomial.C A.α)^2∣W.test:=by
 by_cases hg:W.Good A
 · exact dvd_mul_of_dvd_right (W.contact A hg (by decide:1≤2) hu hv hq) _
 · have hr:=W.irregular A hu hv (A.tip_dvd₃ hv hq) hg
   rw[pow_one] at hr
   exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hr _) _
theorem test₄(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (hq:xVar^4∣A.shift P):(Polynomial.X-Polynomial.C A.α)^3∣W.test:=by
 rw[pow_succ]
 exact mul_dvd_mul (pow_dvd_pow_of_dvd (W.trace₄ A hu hv hq) _) (W.vertical A hu hv hq)
theorem test₅(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (hq:xVar^5∣A.shift P):(Polynomial.X-Polynomial.C A.α)^5∣W.test:=by
 have h₄:=(pow_dvd_pow _ (by decide:4≤5)).trans hq
 by_cases hg:W.Good A
 · rw[show 5=2+3 by decide,pow_add]
   exact mul_dvd_mul (pow_dvd_pow_of_dvd (W.trace₄ A hu hv h₄) _)
    (W.contact A hg (by decide:1≤3) hu hv h₄)
 · have hr:=W.irregular A hu hv (A.tip_dvd₅ hv hq) hg
   rw[pow_succ,show 4=2*2 by decide,pow_mul]
   exact mul_dvd_mul (pow_dvd_pow_of_dvd hr _) (W.vertical A hu hv h₄)
end
/- QuartzAxisIndex -/
section
def units(n:ℕ):=(if 3≤n then 2 else 0)+(if 4≤n then 1 else 0) +
 (if 5≤n then 2 else 0)
theorem unit_sum{ι:Type} [Fintype ι](q:ι→ℕ):
  ∑i,units (q i)=2*(univ.filter fun i=>3≤q i).card +
   (univ.filter fun i=>4≤q i).card+2*(univ.filter fun i=>5≤q i).card:=by
 simp only[units,sum_add_distrib,←sum_filter,sum_const,smul_eq_mul,mul_one,mul_comm 2]
theorem index{A:I→Frame}{q:I→ℕ}
  (hh:Exact A P q)(ha:Function.Injective fun i=>(A i).α)
  (hu:jdeg P=4)(hv:degreeOf 1 P≤1)(hi:W.I₀≠0):
  2*cnt q 3+cnt q 4+2*cnt q 5≤3*d₀+3*(ht P-4*d₀):=by
 unfold cnt
 rw[←unit_sum]
 refine(divisibility_bound ha (W.test_ne hi) _ ?_).trans (W.degree_test (quartic_ht hu))
 intro i
 by_cases h₅:5≤q i
 · have he:units (q i)=5:=by unfold units;split_ifs<;>omega
   rw[he]
   exact W.test₅ (A i) hu.le hv ((pow_dvd_pow _ h₅).trans (hh.vanish i))
 by_cases h₄:4≤q i
 · have he:units (q i)=3:=by unfold units;split_ifs<;>omega
   rw[he]
   exact W.test₄ (A i) hu.le hv ((pow_dvd_pow _ h₄).trans (hh.vanish i))
 by_cases h₃:3≤q i
 · have he:units (q i)=2:=by unfold units;split_ifs<;>omega
   rw[he]
   exact W.test₃ (A i) hu.le hv ((pow_dvd_pow _ h₃).trans (hh.vanish i))
 · have he:units (q i)=0:=by unfold units;split_ifs<;>omega
   rw[he,pow_zero]
   exact one_dvd _
end
/- QuartzAxisPower -/
section
variable(A:Frame)
theorem identity(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)(u:Polynomial L):
  W.I₀=W.Q^2*(6*sample u z (slope P)) -
   (3*W.Q*W.adjust u)*(2*sample u z (mixed P))+W.R*(2*W.adjust u^3):=by
 rw[W.cubic_eq hu hv,W.mixed_eq hu hv]
 unfold I₀ adjust
 ring
theorem slope_contact{n:ℕ}(ht:xVar^(n+1)∣A.shift P):
  xVar^n∣A.shift (slope P):=by
 have hm:=divide_partial (i:=1) Dp ht
 rw[Frame.shift_slope] at hm
 exact divide_x hm
theorem mixed_contact{n:ℕ}(hv:degreeOf 1 P≤1)(ht:xVar^(n+1+1)∣A.shift P):
  xVar^n∣A.shift (mixed P):=by
 have hu:=divide_partial (i:=0) Dp (slope_contact A ht)
 change xVar^(n+1)∣pderiv 0 (A.shift (pderiv 1 P)) at hu
 rw[Frame.shift_shape,flat hv,map_zero,add_zero] at hu
 exact divide_x hu
theorem irregular_power{n:ℕ}(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (ht:xVar^(n+1+1)∣A.shift P)(hg:¬ W.Good A)(hi:W.I₀=0):
  (Polynomial.X-Polynomial.C A.α)^n∣W.R:=by
 let u:=Polynomial.C (A.c z)
 let T:=Polynomial.X-Polynomial.C A.α
 have hh:A.hit u z:=Polynomial.eval_C
 have hs:T^n∣sample u z (slope P):=
  A.contact_at hh ((pow_dvd_pow _ (Nat.le_succ n)).trans (slope_contact A ht))
 have hm:T^n∣sample u z (mixed P):=A.contact_at hh (mixed_contact A hv ht)
 have hr:T^n∣W.R*(2*W.adjust u^3):=by
  have hz:=W.identity hu hv u
  rw[hi] at hz
  exact(dvd_add_right (dvd_sub
   (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hs _) _)
   (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hm _) _))).mp
    (show T^n∣ _ from hz ▸ dvd_zero _)
 have hp:(2:L)≠0:=by
  change ((2:ℕ):L)≠0
  rw[Ne,CharP.cast_eq_zero_iff L K1.p]
  decide
 have hv':(2*W.adjust u^3).eval A.α≠0:=by
  rw[Polynomial.eval_mul,Polynomial.eval_pow,
   ←show Polynomial.C (2:L)=2 from map_ofNat _ _,Polynomial.eval_C]
  exact mul_ne_zero hp (pow_ne_zero _ hg)
 have hc:IsCoprime T (2*W.adjust u^3):=
  (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
   fun hd=>hv' (Polynomial.dvd_iff_isRoot.mp hd)
 exact hc.pow_left.dvd_of_dvd_mul_right hr
end
end Root
section
variable{P Q:Panel}{d:Exp}{e:ℕ}
/- QuartzAxisErase -/
section
def stem(P:Panel):=uVar*crown P-tip P
def project(P:Panel):Map2:=⟨crown P,stem P,0⟩
def erase(P Q:Panel):=(project P).lift 4 Q
theorem stem_fixed(hu:jdeg P≤4)(hv:degreeOf 1 P≤1):jdeg (stem P)=0:=by
 have hc:=crown_fixed hu
 have h₁:degreeOf 1 (stem P)=0:=by
  refine Nat.eq_zero_of_le_zero ((degreeOf_sub_le ..).trans
   (max_le ((degreeOf_mul_le ..).trans ?_) (tip_low hv).le))
  rw[uVar,degreeOf_X_of_ne Dp,zero_add]
  exact(degree1 _).trans hc.le
 have h₀:degreeOf 0 (stem P)≤1:=by
  refine(degreeOf_sub_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_)
   ((degree0 _).trans ((tip_deg P).trans (by omega))))
  rw[uVar,degreeOf_X_self]
  have:=(degree0 _).trans hc.le
  omega
 have hd:pderiv 0 (stem P)=0:=by
  have he:=pderiv_eq_zero_of_degreeOf_eq_zero
   (Nat.eq_zero_of_le_zero ((degree0 _).trans hc.le))
  rw[stem,map_sub,pderiv_mul,he]
  simp[crown,uVar]
 have hz:degreeOf 0 (stem P)=0:=by
  by_contra hn
  have hn':pderiv 0 (stem P)≠0:=by
   apply pderiv_ne_zero_of_natCast_ne_zero
   rw[show degreeOf 0 (stem P)=1 by omega,Nat.cast_one]
   exact one_ne_zero
  exact hn' hd
 apply Nat.eq_zero_of_le_zero
 refine jdeg_le.mpr fun d hd=> ?_
 have h₀':=(le_degreeOf_of_mem_support 0 hd).trans hz.le
 have h₁':=(le_degreeOf_of_mem_support 1 hd).trans h₁.le
 omega
theorem erase_mono(P:Panel)(a:L)(hv:d 1=0):
  (project P).mono 4 d a =
  MvPolynomial.C a*(stem P)^(d 0)*xVar^(d 2)*zVar^(d 3)*crown P^(4-d 0):=by
 simp only[Map2.mono,project,Pressure.index,hv,pow_zero,mul_one,mul_zero,Nat.add_zero]
theorem mono_divide(P:Panel)(a:L)(hv:d 1=0)(hu:d 0≤4):
  tip P∣crown P^4*monomial d a-(project P).mono 4 d a:=by
 have hp:tip P∣(uVar*crown P)^(d 0)-(stem P)^(d 0):=by
  refine dvd_trans ?_ (sub_dvd_pow_sub_pow ..)
  rw[stem,sub_sub_cancel]
 have hm:crown P^4=crown P^(d 0)*crown P^(4-d 0):=by
  rw[←pow_add,Nat.add_sub_of_le hu]
 rw[hm,monomial4,erase_mono _ _ hv,hv,pow_zero]
 convert dvd_mul_of_dvd_right hp
  (MvPolynomial.C a*xVar^(d 2)*zVar^(d 3)*crown P^(4-d 0)) using 1
 rw[mul_pow]
 ring
theorem erase_divide(P:Panel)(hu:degreeOf 0 Q≤4)(hv:degreeOf 1 Q=0):
  tip P∣crown P^4*Q-erase P Q:=by
 unfold erase Map2.lift
 conv_rhs=>lhs;rhs;rw[Q.as_sum]
 rw[mul_sum,←sum_sub_distrib]
 exact Finset.dvd_sum fun d hd=>mono_divide P _
  (Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp hv.le _ hd)) (degreeOf_le_iff.mp hu _ hd)
theorem erase_fixed(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)(Q:Panel):
  jdeg (erase P Q)=0:=by
 apply Nat.eq_zero_of_le_zero
 refine wt_sum _ _ _ fun d hd=>(Map2.mono_wt ..).trans ?_
 have hs:=stem_fixed hu hv
 have hc:=crown_fixed hu
 unfold jdeg at hs hc
 simp[project,hs,hc]
 right
 change jdeg (0:Panel)=0
 rw[←map_zero (MvPolynomial.C:L →+* Panel),jdeg,weightedTotalDegree_C]
end
/- QuartzAxisHeight -/
section
theorem crown_seed(P:Panel):degreeOf 3 (crown P)≤degreeOf 3 P:=
 (degreeOf_pderiv_le ..).trans ((degreeOf_pderiv_le ..).trans
  ((degreeOf_pderiv_le ..).trans (slope_seed P)))
theorem stem_seed(P:Panel):degreeOf 3 (stem P)≤degreeOf 3 P:=by
 refine(degreeOf_sub_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_)
  ((degreeOf_pderiv_le ..).trans ((degreeOf_pderiv_le ..).trans (slope_seed P))))
 rw[uVar,degreeOf_X_of_ne Dp,zero_add]
 exact crown_seed P
theorem erase_seed(P:Panel)(hu:degreeOf 0 Q≤4)(hv:degreeOf 1 Q=0)
  (he:degreeOf 3 Q≤degreeOf 3 P):degreeOf 3 (erase P Q)≤5*degreeOf 3 P:=by
 refine(degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun d hd=>
  (Map2.mono_deg _ 3 Dp ..).trans ?_)
 have hh:=Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp hv.le _ hd)
 simp only[project,Pressure.index,hh,Nat.mul_zero,Nat.zero_mul,Nat.add_zero,ite_true]
 have h₁:=Nat.mul_le_mul_left (d 0) (stem_seed P)
 have h₂:=Nat.mul_le_mul_left (4-d 0) (crown_seed P)
 have h₃:=(le_degreeOf_of_mem_support 3 hd).trans he
 have h₄:=congrArg (· * degreeOf 3 P) (Nat.add_sub_of_le (degreeOf_le_iff.mp hu _ hd))
 rw[Nat.add_mul] at h₄
 clear * - h₁ h₂ h₃ h₄; omega
theorem stem_weight(P:Panel):ht (stem P)≤d₀+(ht P-4*d₀):=by
 refine(wt_sub ..).trans (max_le ((weightedTotalDegree_mul_le ..).trans ?_) ?_)
 · rw[wt_var]
   exact Nat.add_le_add_left (crown_ht P) _
 · exact(tip_ht P).trans (by unfold d₀;omega)
theorem neg_weight(P:Panel)(hh:d₀≤ht P):ht (negBias P)≤ht P:=by
 refine(wt_sub ..).trans (max_le ((weightedTotalDegree_mul_le ..).trans ?_) le_rfl)
 rw[wt_var]
 exact(Nat.add_le_add_left (ht_partial 1 (.inr rfl) P) d₀).trans
  (by rw[Nat.add_sub_of_le hh])
theorem erase_ht(P:Panel)(hu:degreeOf 0 Q≤4)(hv:degreeOf 1 Q=0)
  (hh:ht Q≤ht P):ht (erase P Q)≤4*d₀+5*(ht P-4*d₀):=by
 refine wt_sum _ _ _ fun d hd=>(Map2.mono_wt ..).trans ?_
 have he:=Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp hv.le _ hd)
 simp only[project,Pressure.index,he,Nat.mul_zero,Nat.zero_mul,Nat.add_zero]
 have h₁:=Nat.mul_le_mul_left (d 0) (stem_weight P)
 have h₂:=Nat.mul_le_mul_left (4-d 0) (crown_ht P)
 have h₃:=(height_index hd).trans hh
 have h₄:=congrArg (· * (ht P-4*d₀)) (Nat.add_sub_of_le (degreeOf_le_iff.mp hu _ hd))
 rw[Nat.add_mul] at h₄
 rw[Nat.mul_add] at h₁
 rw[grade,he,add_zero,Nat.mul_comm d₀] at h₃
 change d 0*ht (stem P)+d 2*1+d 3*0+(4-d 0)*ht (crown P)≤_
 rw[Nat.mul_one,Nat.mul_zero,Nat.add_zero]
 unfold d₀ at *
 clear * - h₁ h₂ h₃ h₄; omega
end
end
end Axis
end Pressure
end
end Quartz72
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzAxisExist -/
noncomputable section
namespace Quartz72
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
namespace Pressure
namespace Axis
section
variable{P Q:Panel}{d:Exp}{E:ℕ}
theorem find_value(hv:degreeOf 0 P=1):
  ∃Q:Panel,Q∣P∧Irreducible Q∧degreeOf 0 Q=1:=by
 induction P using WfDvdMonoid.induction_on_irreducible with
 | zero=>simp at hv
 | unit u hu=>
  have he:=deg_dvd 0 (hu.dvd:u∣(1:Panel)) one_ne_zero
  simp[hv] at he
 | mul Q J hQ hJ ih=>
  rw[degreeOf_mul_eq hJ.ne_zero hQ] at hv
  by_cases he:degreeOf 0 J=1
  · exact⟨J,dvd_mul_right ..,hJ,he⟩
  obtain⟨R,hR,hi,hr⟩:=ih (by omega)
  exact⟨R,dvd_mul_of_dvd_right hR _,hi,hr⟩
theorem tip_exact(hu:jdeg P≤4)(hb:degreeOf 0 (slope P)=3):
  degreeOf 0 (tip P)=1:=by
 have hh:=(degree0 _).trans ((tip_deg P).trans (show jdeg P-3≤1 by omega))
 by_contra hn
 exact crown_ne hb (pderiv_eq_zero_of_degreeOf_eq_zero
  (show degreeOf 0 (tip P)=0 by omega))
theorem erase_ne(hi:Irreducible P)(hu:jdeg P≤4)
  (hv:degreeOf 1 P=1)(hb:degreeOf 0 (slope P)=3):
  erase P (slope P)≠0∨erase P (negBias P)≠0:=by
 by_contra! hn
 obtain⟨J,hj,hi',hd⟩:=find_value (tip_exact hu hb)
 have hlead:¬ J∣crown P:=by
  intro h
  have he:=(deg_dvd 0 h (crown_ne hb)).trans
   ((degree0 _).trans (crown_fixed hu).le)
  omega
 have step {Q:Panel} (hu':degreeOf 0 Q≤4) (hv':degreeOf 1 Q=0)
   (hz:erase P Q=0):J∣Q:=by
  have hf:=hj.trans (erase_divide P hu' hv')
  rw[hz,sub_zero] at hf
  exact(hi'.prime.dvd_or_dvd hf).resolve_left fun h=>
   hlead (hi'.prime.dvd_of_dvd_pow h)
 have h₁:=step (by omega) (slope_low hv.le) hn.1
 have h₂:=step ((bias_degree Dp P).trans ((degree0 _).trans hu))
  (bias_low hv.le) hn.2
 have hp:J∣P:=(dvd_sub_right (dvd_mul_of_dvd_right h₁ vVar)).mp h₂
 have hs:=(hi'.associated_of_dvd hi hp).symm.dvd
 have ht:=(deg_dvd 1 hs hi'.ne_zero).trans
  ((deg_dvd 1 hj (fun hz=>crown_ne hb (by rw[crown,hz,map_zero]))).trans (tip_low hv.le).le)
 omega
theorem choose_label{A:I→Frame}{f:K→ Polynomial L}{Γ:Finset K}
  (hg:GridData A f Γ)(hE:2130706434≤E)
  (he:degreeOf 3 P≤E)(hu:jdeg P≤4)(hv:degreeOf 1 P=1)
  (hb:degreeOf 0 (slope P)=3)(hi:Irreducible P):
  Γ.card≤60*E∨ ∃z:L,sample 0 z (crown P)≠0 ∧
   (sample 0 z (erase P (slope P))≠0∨sample 0 z (erase P (negBias P))≠0):=by
 have step {Q:Panel} (hu':degreeOf 0 Q≤4) (hv':degreeOf 1 Q=0)
   (he':degreeOf 3 Q≤degreeOf 3 P)(hz:erase P Q≠0):
   Γ.card≤60*E∨ ∃z:L,sample 0 z (crown P)≠0∧sample 0 z (erase P Q)≠0:=by
  let H:=crown P*erase P Q
  have hfix:jdeg H=0:=Nat.eq_zero_of_le_zero ((weightedTotalDegree_mul_le ..).trans
   (Nat.add_le_add (crown_fixed hu).le (erase_fixed hu hv.le Q).le))
  have hdeg:degreeOf 3 H≤6*E:=by
   have ht:=crown_seed P
   have hr:=erase_seed P hu' hv' he'
   exact(degreeOf_mul_le ..).trans (by omega)
  by_cases hs:Solves f Γ H
  · have hc:=hg.values (Subset.refl _) (mul_ne_zero (crown_ne hb) hz)
     (Nat.eq_zero_of_le_zero ((degree1 _).trans hfix.le))
     ((degree0 _).trans (hfix.le.trans (show 0≤2 by decide))) hdeg Dp Dp hs
    left
    omega
  unfold Solves at hs
  push Not at hs
  obtain⟨z,hz,hs⟩:=hs
  rw[sample_fixed hfix (f z) 0] at hs
  unfold H at hs
  rw[map_mul] at hs
  exact Or.inr ⟨label z,left_ne_zero_of_mul hs,right_ne_zero_of_mul hs⟩
 rcases erase_ne hi hu hv hb with ha|ha
 · rcases step (by omega) (slope_low hv.le) (slope_seed P) ha with hl|⟨z,hz,ht⟩
   · exact Or.inl hl
   exact Or.inr ⟨z,hz,.inl ht⟩
 · rcases step ((bias_degree Dp P).trans ((degree0 _).trans hu))
     (bias_low hv.le) (bias_degree Dp P) ha with hl|⟨z,hz,ht⟩
   · exact Or.inl hl
   exact Or.inr ⟨z,hz,.inr ht⟩
end
namespace Root
variable{P:Panel}{z:L}(W:Root P z)
/- QuartzAxisBridge -/
section
theorem six_ne:(6:Polynomial L)≠0:=by
 have hs:(6:L)≠0:=by
  change ((6:ℕ):L)≠0
  rw[Ne,CharP.cast_eq_zero_iff L K1.p]
  decide
 rw[←show Polynomial.C (6:L)=6 from map_ofNat _ _]
 exact Polynomial.C_ne_zero.mpr hs
theorem zero_of_adjust{R:Polynomial L}(h:∀u,W.adjust u∣R):R=0:=by
 by_contra hn
 let d:=R.natDegree+W.N.natDegree+1
 have hh:=Polynomial.natDegree_le_of_dvd (h (Polynomial.X^d)) hn
 have ht:W.N.natDegree<(W.Q*Polynomial.X^d).natDegree:=by
  rw[Polynomial.natDegree_mul W.q_ne (pow_ne_zero _ Polynomial.X_ne_zero),
   Polynomial.natDegree_X_pow]
  unfold d
  omega
 rw[adjust,Polynomial.natDegree_add_eq_right_of_natDegree_lt ht,
  Polynomial.natDegree_mul W.q_ne (pow_ne_zero _ Polynomial.X_ne_zero),
  Polynomial.natDegree_X_pow] at hh
 unfold d at hh
 omega
theorem residual{Q:Panel}(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (h₀:degreeOf 0 Q≤4)(h₁:degreeOf 1 Q=0)(u:Polynomial L):
  W.R*W.adjust u∣(W.R*W.Q)^4*sample u z Q-sample 0 z (erase P Q):=by
 have h:=map_dvd (sample u z) (erase_divide P h₀ h₁)
 rw[W.line hu hv,map_sub,map_mul,map_pow,sample_fixed (crown_fixed hu) u 0,
  ←W.lead,sample_fixed (erase_fixed hu hv Q) u 0] at h
 exact h
theorem slope_annihilate(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (hi:W.I₀=0):sample 0 z (erase P (slope P))=0:=by
 apply(mul_eq_zero.mp (show(6:Polynomial L)*sample 0 z (erase P (slope P))=0 from ?_)).resolve_left six_ne
 apply W.zero_of_adjust
 intro u
 have ht:=W.residual hu hv ((slope_deg P).trans (by omega)) (slope_low hv) u
 have hr:=dvd_trans (dvd_mul_left _ _) ht
 have ha:W.adjust u∣W.Q^2*(6*sample u z (slope P)):=by
  have hh:=W.moment_eq hu hv u
  rw[hi,eq_comm,sub_eq_zero] at hh
  rw[hh]
  exact dvd_mul_right ..
 have he:W.adjust u∣6*((W.R*W.Q)^4*sample u z (slope P)):=by
  rw[show 6*((W.R*W.Q)^4*sample u z (slope P)) =
   W.R^4*W.Q^2*(W.Q^2*(6*sample u z (slope P))) by ring]
  exact dvd_mul_of_dvd_right ha _
 have hz:=dvd_mul_of_dvd_right hr 6
 rw[mul_sub] at hz
 exact(dvd_sub_right he).mp hz
theorem fourth_factor{Q:Panel}
  (h₀:degreeOf 0 Q≤4)(h₁:degreeOf 1 Q=0):
  W.R^4∣sample 0 z (erase P Q):=by
 unfold erase Map2.lift
 rw[map_sum]
 refine Finset.dvd_sum fun d hd=> ?_
 have hx:=degreeOf_le_iff.mp h₀ _ hd
 have hz:=Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp h₁.le _ hd)
 have hh:sample 0 z (stem P)=W.R*(-W.N):=by
  rw[stem,map_sub,map_mul,sample,insert_U,zero_mul,zero_sub,mul_neg,W.low]
  rfl
 rw[erase_mono P _ hz,map_mul,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,hh,←W.lead]
 conv_lhs=>rw[←Nat.add_sub_of_le hx,pow_add]
 exact mul_dvd_mul (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
  (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (dvd_mul_right ..) _) _) _) _)
  (pow_dvd_pow_of_dvd (dvd_mul_right ..) _)
end
/- QuartzAxisResidue -/
section
variable(A:Frame)
theorem bias_good{n r:ℕ}(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (hi:W.I₀=0)(hg:W.Good A)(hn:1≤n)(ht:xVar^n∣A.shift P)
  (hr:(Polynomial.X-Polynomial.C A.α)^r∣W.R):
  (Polynomial.X-Polynomial.C A.α)^(n+4*r)∣sample 0 z (erase P (negBias P)):=by
 let T:=Polynomial.X-Polynomial.C A.α
 obtain⟨u,hh,hd⟩:=W.right_lift A hg (show 1≤n+4*r by omega)
 have hd':T^n∣W.adjust u:=(pow_dvd_pow _ (Nat.le_add_right ..)).trans hd
 have hs:T^n∣W.Q^2*6*sample u z (slope P):=by
  have hh':=W.moment_eq hu hv u
  rw[hi,eq_comm,sub_eq_zero] at hh'
  rw[mul_assoc,hh']
  exact dvd_mul_of_dvd_left hd' _
 have hc:IsCoprime T (W.Q^2*6):=by
  apply(Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
  intro h
  have he:=Polynomial.dvd_iff_isRoot.mp h
  change (W.Q^2*6).eval A.α=0 at he
  rw[Polynomial.eval_mul,Polynomial.eval_pow,
   ←show Polynomial.C (6:L)=6 from map_ofNat _ _,Polynomial.eval_C] at he
  have h6:(6:L)≠0:=by
   intro hh
   exact six_ne (by rw[←show Polynomial.C (6:L)=6 from map_ofNat _ _,hh,map_zero])
  exact mul_ne_zero (pow_ne_zero _ (W.good_ne A hg)) h6 he
 have ha:T^n∣sample u z (slope P):=hc.pow_left.dvd_of_dvd_mul_left hs
 have hb:T^n∣sample u z (negBias P):=by
  rw[negBias,map_sub,map_mul]
  exact dvd_sub (dvd_mul_of_dvd_right ha _) (A.contact_at hh ht)
 have hr':T^(n+4*r)∣(W.R*W.Q)^4*sample u z (negBias P):=by
  rw[add_comm n,Nat.mul_comm 4,pow_add,pow_mul]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd (dvd_mul_of_dvd_left hr _) _) hb
 have hu':=(bias_degree (by decide:(0:Fin 4)≠1) P).trans ((degree0 P).trans hu)
 have he:=W.residual hu hv hu' (bias_low hv) u
 exact(dvd_sub_right hr').mp ((dvd_mul_of_dvd_right hd _).trans he)
theorem bias_bad{r:ℕ}(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (hr:(Polynomial.X-Polynomial.C A.α)^r∣W.R):
  (Polynomial.X-Polynomial.C A.α)^(4*r)∣sample 0 z (erase P (negBias P)):=by
 rw[Nat.mul_comm,pow_mul]
 exact(pow_dvd_pow_of_dvd hr _).trans (W.fourth_factor
  ((bias_degree Dp P).trans ((degree0 _).trans hu)) (bias_low hv))
theorem bias₃(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (hi:W.I₀=0)(ht:xVar^3∣A.shift P):
  (Polynomial.X-Polynomial.C A.α)^3∣sample 0 z (erase P (negBias P)):=by
 by_cases hg:W.Good A
 · exact W.bias_good A (r:=0) hu hv hi hg Dp ht (by rw[pow_zero];exact one_dvd _)
 · have hr:=W.irregular A hu hv (A.tip_dvd₃ hv ht) hg
   exact(pow_dvd_pow _ (show 3≤4*1 by decide)).trans (W.bias_bad A hu hv hr)
theorem bias₄(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (hi:W.I₀=0)(ht:xVar^4∣A.shift P):
  (Polynomial.X-Polynomial.C A.α)^8∣sample 0 z (erase P (negBias P)):=by
 by_cases hg:W.Good A
 · exact W.bias_good A (r:=1) hu hv hi hg Dp ht (by rw[pow_one];exact W.trace₄ A hu hv ht)
 · exact W.bias_bad A (r:=2) hu hv (W.irregular_power A hu hv ht hg hi)
theorem bias₅(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (hi:W.I₀=0)(ht:xVar^5∣A.shift P):
  (Polynomial.X-Polynomial.C A.α)^9∣sample 0 z (erase P (negBias P)):=by
 by_cases hg:W.Good A
 · exact W.bias_good A (r:=1) hu hv hi hg Dp ht (by
    rw[pow_one]
    exact W.trace₄ A hu hv ((pow_dvd_pow _ (by decide:4≤5)).trans ht))
 · exact(pow_dvd_pow _ (show 9≤4*3 by decide)).trans
    (W.bias_bad A hu hv (W.irregular_power A hu hv ht hg hi))
end
/- QuartzAxisBias -/
section
def bend(n:ℕ):=(if 3≤n then 3 else 0)+(if 4≤n then 5 else 0) +
 (if 5≤n then 1 else 0)
theorem bend_sum{ι:Type} [Fintype ι](q:ι→ℕ):
  ∑i,bend (q i)=3*(univ.filter fun i=>3≤q i).card +
   5*(univ.filter fun i=>4≤q i).card+(univ.filter fun i=>5≤q i).card:=by
 simp only[bend,sum_add_distrib,←sum_filter,sum_const,smul_eq_mul,mul_one,mul_comm 3,mul_comm 5]
theorem bias_index{A:I→Frame}{q:I→ℕ}
  (hh:Exact A P q)(ha:Function.Injective fun i=>(A i).α)
  (hu:jdeg P=4)(hv:degreeOf 1 P≤1)(hi:W.I₀=0)
  (hn:sample 0 z (erase P (negBias P))≠0):
  3*cnt q 3+5*cnt q 4+cnt q 5≤4*d₀+5*(ht P-4*d₀):=by
 unfold cnt
 rw[←bend_sum]
 refine(divisibility_bound ha hn _ ?_).trans ((sample_degree (f:=0) (by simp) z _).trans
  (erase_ht P ((bias_degree Dp P).trans ((degree0 _).trans hu.le)) (bias_low hv)
   (neg_weight P (by have:=quartic_ht hu;unfold d₀ at *;omega))))
 intro i
 by_cases h₅:5≤q i
 · have he:bend (q i)=9:=by unfold bend;split_ifs<;>omega
   rw[he]
   exact W.bias₅ (A i) hu.le hv hi ((pow_dvd_pow _ h₅).trans (hh.vanish i))
 by_cases h₄:4≤q i
 · have he:bend (q i)=8:=by unfold bend;split_ifs<;>omega
   rw[he]
   exact W.bias₄ (A i) hu.le hv hi ((pow_dvd_pow _ h₄).trans (hh.vanish i))
 by_cases h₃:3≤q i
 · have he:bend (q i)=3:=by unfold bend;split_ifs<;>omega
   rw[he]
   exact W.bias₃ (A i) hu.le hv hi ((pow_dvd_pow _ h₃).trans (hh.vanish i))
 · have he:bend (q i)=0:=by unfold bend;split_ifs<;>omega
   rw[he,pow_zero]
   exact one_dvd _
end
end Root
end Axis
/- QuartzAxisSharp -/
section
namespace Wide
end Wide
theorem GridData.wide_sharp{A:I→Frame}{f:K→ Polynomial L}{Γ:Finset K}
  {E:ℕ}{P:Panel}{q:I→ℕ}
  (hg:GridData A f Γ)(hi:Irreducible P)(hu:jdeg P=4)
  (hv:degreeOf 1 P=1)(hh:Exact A P q)(hz:Solves f Γ P)
  (hE:2130706434≤E)(he:degreeOf 3 P≤E)
  (hq:∀i,q i≤5)
  (hc:cnt q 3*1476+cnt q 4*1452+cnt q 5*1428 ≤
   204896*1476+2052*min (ht P-4*d₀) 268700):
  Γ.card≤338085*E:=by
 exact hg.wide hi hu hv hh hz hE he hq hc
end
namespace Axis
/- QuartzAxisNarrow -/
section
variable{A:I→Frame}{P:Panel}{q:I→ℕ}{f:K→ Polynomial L}
  {Γ:Finset K}{E:ℕ}
theorem bias_cut{a b k x:ℕ}(hk:k≤b)(hb:b≤x)
  (ht:d₀+3*x<a+k+b+b)(hs:3*a+5*b+k≤4*d₀+5*x):
  a*1476+b*1452+k*1428≤204896*1476+2052*min x 268700:=by
 unfold d₀ at *
 clear * - hk hb ht hs; omega
theorem index_cut{a b k x:ℕ}(ha:a≤ sites)(hk:k≤b)(hb:b≤5903)
  (hs:2*a+b+2*k≤3*d₀+3*x):
  a*1476+b*1452+k*1428≤204896*1476+2052*min x 268700:=by
 unfold sites d₀ at *
 clear * - ha hk hb hs; omega
theorem index_or_price(hg:GridData A f Γ)(hi:Irreducible P)
  (hu:jdeg P=4)(hv:degreeOf 1 P=1)(hb:degreeOf 0 (slope P)=3)
  (he:degreeOf 3 P+4≤E)(hE:2130706434≤E)
  (hf:Solves f Γ P)(hq:∀i,q i≤5)(hh:Exact A P q)
  (ht:d₀+3*(Pressure.ht P-4*d₀)<cnt q 3+cnt q 5+cnt q 4+cnt q 4):
  Γ.card≤339972*E ∨
   (5903<cnt q 4∧cnt q 4≤Pressure.ht P-4*d₀ ∧
    2*cnt q 3+cnt q 4+2*cnt q 5≤3*d₀+3*(Pressure.ht P-4*d₀) ∧
    ∃(z:L) (W:Root P z),W.I₀≠0):=by
 rcases choose_label hg hE (show degreeOf 3 P≤E by omega) hu.le hv hb hi with hs|⟨z,hz,hn⟩
 · left
   omega
 obtain⟨W⟩:=obtain_root hz
 have hk:cnt q 5≤cnt q 4:=
  card_le_card fun i hil=>mem_filter.mpr ⟨mem_univ _,
   (show 4≤5 by decide).trans (mem_filter.mp hil).2⟩
 have hd:=crown_cap hh hg.injective (f:=0) (by simp) hz hu.le hv.le
 have hc:cnt q 3*1476+cnt q 4*1452+cnt q 5*1428 ≤
   204896*1476+2052*min (Pressure.ht P-4*d₀) 268700→Γ.card≤339972*E:=
  fun h=>(hg.wide_sharp hi hu hv hh hf hE (by omega) hq h).trans
   (Nat.mul_le_mul_right _ Dp)
 by_cases hi₀:W.I₀=0
 · have hne:=hn.resolve_left (not_not.mpr (W.slope_annihilate hu.le hv.le hi₀))
   exact Or.inl (hc (bias_cut hk hd ht (W.bias_index hh hg.injective hu hv.le hi₀ hne)))
 have hi':=W.index hh hg.injective hu hv.le hi₀
 by_cases hx:cnt q 4≤5903
 · exact Or.inl (hc (index_cut (cnt_le ..) hk hx hi'))
 exact Or.inr ⟨Nat.lt_of_not_ge hx,hd,hi',z,W,hi₀⟩
end
section
open Sheet
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{P:Panel}{q:I→ℕ}{z y:K}
/- QuartzAxisWedge -/
section
def datum(B V:Polynomial K)(w z:K):=
 Polynomial.C (label (z-w))*Sheet.lift (V%B)
def rawTip(B V:Polynomial K)(w:K)(P:Panel)(z:K):=
 Sheet.lift B*sample 0 (label z) (tip P)+datum B V w z*sample 0 (label z) (crown P)
def rawLead(F:Decoders)(P:Panel)(z:K):=
 Sheet.lift (F z)*sample 0 (label z) (crown P)
def wedge(B V:Polynomial K)(F:Decoders)(w:K)(P:Panel)(z y:K):=
 rawTip B V w P z*rawLead F P y-rawTip B V w P y*rawLead F P z
theorem rawTip_height(h:Input r g t B V F a w)(P:Panel)(z:K):
  (rawTip B V w P z).natDegree≤B.natDegree+d₀+(ht P-4*d₀):=by
 have hh:=h.width
 have hm:=Polynomial.natDegree_mod_lt V (show B.natDegree≠0 by omega)
 have hs:=(sample_degree (f:=0) (by simp) (label z) _).trans (crown_ht P)
 have hu:=(sample_degree (f:=0) (by simp) (label z) _).trans (tip_ht P)
 apply Polynomial.natDegree_add_le_of_degree_le
 · refine Polynomial.natDegree_mul_le.trans ?_
   rw[lift_degree]
   unfold d₀ at *
   omega
 · refine Polynomial.natDegree_mul_le.trans (Nat.add_le_add ?_ hs)
   exact(Polynomial.natDegree_C_mul_le ..).trans (by rw[lift_degree];omega)
theorem rawLead_height(h:Input r g t B V F a w)(P:Panel)(hz:z∈t):
  (rawLead F P z).natDegree≤a+(ht P-4*d₀):=by
 refine Polynomial.natDegree_mul_le.trans ?_
 rw[lift_degree,h.height z hz]
 exact Nat.add_le_add_left ((sample_degree (f:=0) (by simp) (label z) _).trans (crown_ht P)) _
theorem wedge_height(h:Input r g t B V F a w)(P:Panel)(hz:z∈t)(hy:y∈t):
  (wedge B V F w P z y).natDegree≤d₀+B.natDegree+a+2*(ht P-4*d₀):=by
 refine(Polynomial.natDegree_sub_le ..).trans (max_le ?_ ?_)
 · refine Polynomial.natDegree_mul_le.trans
    ((Nat.add_le_add (rawTip_height h P z) (rawLead_height h P hy)).trans ?_)
   omega
 · refine Polynomial.natDegree_mul_le.trans
    ((Nat.add_le_add (rawTip_height h P y) (rawLead_height h P hz)).trans ?_)
   omega
theorem touching(h:Input r g t B V F a w)(z:K)(i:I):
  Polynomial.X-Polynomial.C (frame r B V F w i).α ∣
   datum B V w z+Polynomial.C (label (r i))*Sheet.lift (F z) -
    Sheet.lift B*Polynomial.C ((frame r B V F w i).c (label z)):=by
 apply Polynomial.dvd_iff_isRoot.mpr
 change ((Polynomial.C (label (z-w))*(V%B).map label +
   Polynomial.C (label (r i))*(F z).map label-B.map label*Polynomial.C
    (label (((F 0).eval (P1.node i)*r i-w*(V%B).eval (P1.node i)) /
     B.eval (P1.node i))+label (((F 1-F 0).eval (P1.node i)*r i +
     (V%B).eval (P1.node i))/B.eval (P1.node i))*label z))).eval
   (label (P1.node i))=0
 rw[Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,
  Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_C,Polynomial.eval_C,
  Polynomial.eval_map_apply,Polynomial.eval_map_apply,Polynomial.eval_map_apply]
 have hs:B.eval (P1.node i)≠0:=h.sites i
 rw[←map_mul,←map_mul,←map_add,←map_mul,←map_add,←map_mul,←map_sub]
 suffices hh:(z-w)*(V%B).eval (P1.node i)+r i*(F z).eval (P1.node i) -
   B.eval (P1.node i)*(((F 0).eval (P1.node i)*r i-w*(V%B).eval (P1.node i)) /
    B.eval (P1.node i)+((F 1-F 0).eval (P1.node i)*r i+(V%B).eval (P1.node i)) /
     B.eval (P1.node i)*z)=0 by rw[hh,map_zero]
 rw[h.affine z,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C]
 field_simp
 ring
end
/- QuartzAxisRawCap -/
section
def rawOrder(n:ℕ):=
 ((if 3≤n then 1 else 0)+(if 5≤n then 1 else 0))+(if 4≤n then 1 else 0)
theorem rawLead_local(A:Frame){n:ℕ}(hq:xVar^n∣A.shift P)
  (hu:jdeg P≤4)(hv:degreeOf 1 P≤1)(l:L):
  (Polynomial.X-Polynomial.C A.α)^(if 4≤n then 1 else 0) ∣
   sample 0 l (crown P):=by
 split
 · rename_i ht
   exact A.contact_fixed (A.crown_dvd hv ((pow_dvd_pow _ ht).trans hq)) (crown_fixed hu)
 · rw[pow_zero]
   exact one_dvd _
theorem rawTip_local(h:Input r g t B V F a w)(i:I){n:ℕ}
  (hq:xVar^n∣(frame r B V F w i).shift P)
  (hu:jdeg P≤4)(hv:degreeOf 1 P≤1)(z:K):
  (Polynomial.X-Polynomial.C (frame r B V F w i).α)^
    ((if 3≤n then 1 else 0)+(if 5≤n then 1 else 0)) ∣
   rawTip B V w P z+Polynomial.C (label (r i))*rawLead F P z:=by
 let A:=frame r B V F w i
 have h₁:xVar^((if 3≤n then 1 else 0)+(if 5≤n then 1 else 0))∣A.shift (tip P):=by
  by_cases hh:5≤n
  · rw[ite_eq_left (show 3≤n by omega),ite_eq_left hh]
    exact A.tip_dvd₅ hv ((pow_dvd_pow _ hh).trans hq)
  rw[ite_eq_right hh,add_zero]
  split
  · rename_i ht
    exact A.tip_dvd₃ hv ((pow_dvd_pow _ ht).trans hq)
  · rw[pow_zero];exact one_dvd _
 have h₂:((if 3≤n then 1 else 0)+(if 5≤n then 1 else 0):ℕ) ≤
   1+(if 4≤n then 1 else 0):=by split_ifs<;>omega
 have he:rawTip B V w P z+Polynomial.C (label (r i))*rawLead F P z =
   Sheet.lift B*sample (Polynomial.C (A.c (label z))) (label z) (tip P) +
   (datum B V w z+Polynomial.C (label (r i))*Sheet.lift (F z) -
    Sheet.lift B*Polynomial.C (A.c (label z)))*sample 0 (label z) (crown P):=by
  rw[tip_affine hu hv]
  unfold rawTip rawLead
  ring
 rw[he]
 apply dvd_add
 · exact dvd_mul_of_dvd_right (A.contact_at Polynomial.eval_C h₁) _
 · refine(pow_dvd_pow _ h₂).trans ?_
   rw[pow_add,pow_one]
   exact mul_dvd_mul (touching h z i) (rawLead_local A hq hu hv _)
theorem wedge_local(h:Input r g t B V F a w)(i:I){n:ℕ}
  (hq:xVar^n∣(frame r B V F w i).shift P)
  (hu:jdeg P≤4)(hv:degreeOf 1 P≤1)(z y:K):
  (Polynomial.X-Polynomial.C (frame r B V F w i).α)^(rawOrder n) ∣
   wedge B V F w P z y:=by
 have he:wedge B V F w P z y =
   (rawTip B V w P z+Polynomial.C (label (r i))*rawLead F P z)*rawLead F P y -
   (rawTip B V w P y+Polynomial.C (label (r i))*rawLead F P y)*rawLead F P z:=by
  unfold wedge
  ring
 rw[he,rawOrder,pow_add]
 exact dvd_sub (mul_dvd_mul (rawTip_local h i hq hu hv z)
  (dvd_mul_of_dvd_right (rawLead_local _ hq hu hv _) _))
  (mul_dvd_mul (rawTip_local h i hq hu hv y)
  (dvd_mul_of_dvd_right (rawLead_local _ hq hu hv _) _))
theorem raw_sum(q:I→ℕ):
  ∑i,rawOrder (q i)=cnt q 3+cnt q 5+cnt q 4:=by
 unfold rawOrder cnt
 rw[sum_add_distrib,sum_add_distrib]
 simp only[Finset.card_filter]
theorem wedge_cap(h:Input r g t B V F a w)(hh:Exact (frame r B V F w) P q)
  (hu:jdeg P≤4)(hv:degreeOf 1 P≤1)(hz:z∈t)(hy:y∈t)
  (hn:wedge B V F w P z y≠0):
  cnt q 3+cnt q 5+cnt q 4≤d₀+B.natDegree+a+2*(ht P-4*d₀):=by
 rw[←raw_sum]
 refine(divisibility_bound (A:=frame r B V F w)
  ((algebraMap K L).injective.comp P1.node.injective) hn _ ?_).trans
   (wedge_height h P hz hy)
 intro i
 exact wedge_local h i (hh.vanish i) hu hv _ _
end
/- QuartzAxisFraction -/
section
structure Fraction(H T:Polynomial L) where
 J:Polynomial L
 R:Polynomial L
 clean:IsCoprime J R
 divides:J∣H
 cross:H*R=T*J
namespace Fraction
variable{H T U:Polynomial L}
theorem of_ne(h:H≠0)(T:Polynomial L):Nonempty (Fraction H T):=by
 obtain⟨J,R,G,hc,hj,hr⟩:=UniqueFactorizationMonoid.exists_reduced_factors _ h T
 refine⟨⟨J,R,hc.isCoprime,⟨G,?_⟩,?_⟩⟩
 · rw[mul_comm,hj]
 · rw[←hj,←hr]
   ring
theorem prime(W:Fraction H T)(U':Fraction H U)(hh:H≠0)
  {M A D:Polynomial L}(hM:IsCoprime H M)
  (he:H*(A*T-D*U)=M*(T*U)):
  IsCoprime W.J U'.J:=by
 have hx:M*(W.R*U'.R)=A*W.R*U'.J-D*U'.R*W.J:=by
  apply mul_left_cancel₀ (mul_ne_zero hh hh)
  calc
   (H*H)*(M*(W.R*U'.R))=M*((H*W.R)*(H*U'.R)):=by ring
   _=M*(T*U)*W.J*U'.J:=by rw[W.cross,U'.cross];ring
   _=H*(A*(T*W.J)*U'.J-D*(U*U'.J)*W.J):=by rw[←he];ring
   _=_:=by rw[←W.cross,←U'.cross];ring
 apply IsRelPrime.isCoprime
 intro p hp hq
 have h₁:=hM.of_isCoprime_of_dvd_left (hp.trans W.divides)
 have h₂:=W.clean.of_isCoprime_of_dvd_left hp
 have h₃:=U'.clean.of_isCoprime_of_dvd_left hq
 apply(h₁.mul_right (h₂.mul_right h₃)).isUnit_of_dvd
 rw[hx]
 exact dvd_sub (dvd_mul_of_dvd_right hq _) (dvd_mul_of_dvd_right hp _)
theorem many{ι:Type} [Fintype ι]{T:ι→ Polynomial L}(W:∀i,Fraction H (T i))
  (hh:H≠0)(hm:H.natDegree<Fintype.card ι)
  (hp:Pairwise fun i j=>IsCoprime (W i).J (W j).J):∃i,H∣T i:=by
 by_contra! he
 have hd:(∏i,(W i).J)∣H:=
  Fintype.prod_dvd_of_coprime hp (fun i=>(W i).divides)
 have hdeg:=Polynomial.natDegree_le_of_dvd hd hh
 have hn (i:ι):(W i).J≠0:=by
  intro hz
  have h:=(W i).divides
  rw[hz,zero_dvd_iff] at h
  exact hh h
 rw[Polynomial.natDegree_prod _ _ (fun i _=>hn i)] at hdeg
 have h₁ (i:ι):1≤(W i).J.natDegree:=by
  by_contra! hz
  have hu:IsUnit (W i).J:=by
   have hi:=Polynomial.eq_C_of_natDegree_eq_zero (show(W i).J.natDegree=0 by omega)
   have hn':=hn i
   rw[hi] at hn' ⊢
   exact(isUnit_iff_ne_zero.mpr (Polynomial.C_ne_zero.mp hn')).map Polynomial.C
  have hh':H∣T i*(W i).J:=⟨(W i).R,(W i).cross.symm⟩
  exact he i ((hu.dvd_mul_right).mp hh')
 have h₂:=(sum_le_sum (s:=univ) (fun i _=>h₁ i)).trans hdeg
 simpa using hm.not_ge (by simpa using h₂)
end Fraction
end
/- QuartzAxisPair -/
section
theorem datum_pair(h:Input r g t B V F a w)(hne:z≠y):
  IsCoprime (Sheet.lift B) (datum B V w z*Sheet.lift (F y) -
   datum B V w y*Sheet.lift (F z)):=by
 have hv:IsCoprime B (V%B):=by
  apply IsCoprime.of_add_mul_left_right (z:=V/B)
  rw[EuclideanDomain.mod_add_div]
  exact h.slope
 have hu:IsUnit (Polynomial.C (z-y)):=
  (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)).map Polynomial.C
 have hc:IsCoprime B (Polynomial.C (z-y)*(V%B)*F w):=
  (((isCoprime_zero_left.mpr hu).of_isCoprime_of_dvd_left (dvd_zero B)).mul_right hv).mul_right (h.clean w h.anchor)
 have he:datum B V w z*Sheet.lift (F y)-datum B V w y*Sheet.lift (F z) =
   Sheet.lift (Polynomial.C (z-y)*(V%B)*F w):=by
  change Polynomial.C (algebraMap K L (z-w))*Sheet.lift (V%B)*Sheet.lift (F y) -
   Polynomial.C (algebraMap K L (y-w))*Sheet.lift (V%B)*Sheet.lift (F z)=_
  rw[←lift_C,←lift_C,←map_mul,←map_mul,←map_mul,←map_mul,←map_sub]
  congr 1
  rw[h.affine y,h.affine z,h.affine w,map_sub,map_sub,map_sub]
  ring
 rw[he]
 exact hc.map Sheet.lift
theorem wedge_prime(h:Input r g t B V F a w)(hne:z≠y)
  (he:wedge B V F w P z y=0)
  (U:Root P (label z))(T:Root P (label y))
  (W:Fraction (Sheet.lift B) U.Q)(W':Fraction (Sheet.lift B) T.Q):
  IsCoprime W.J W'.J:=by
 have hn:Sheet.lift B≠0:=(map_ne_zero_iff _ lift_inj).mpr h.nonzero
 apply W.prime W' hn (datum_pair h hne) (A:=T.N*Sheet.lift (F z))
  (D:=U.N*Sheet.lift (F y))
 apply mul_left_cancel₀ (mul_ne_zero U.r_ne T.r_ne)
 unfold wedge rawTip rawLead at he
 rw[←U.low,←T.low,←U.lead,←T.lead] at he
 linear_combination -he
theorem wedge_divisor(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (hw:∀z∈t, ∀y∈t,wedge B V F w P z y=0)
  (hl:B.natDegree<Γ.card)(hm:∀z∈Γ,sample 0 (label z) (crown P)≠0):
  ∃(z:K) (_:z∈Γ) (W:Root P (label z)),Sheet.lift B∣W.Q:=by
 have hn:Sheet.lift B≠0:=(map_ne_zero_iff _ lift_inj).mpr h.nonzero
 let U:∀z:Γ,Root P (label z.val):=
  fun z=>Classical.choice (obtain_root (hm z.val z.property))
 let J:∀z:Γ,Fraction (Sheet.lift B) (U z).Q:=
  fun z=>Classical.choice (Fraction.of_ne hn _)
 have hp:Pairwise fun z y:Γ=>IsCoprime (J z).J (J y).J:=
  fun z y hne=>wedge_prime h (fun e=>hne (Subtype.ext e))
   (hw z.val (hΓ z.property) y.val (hΓ y.property)) (U z) (U y) (J z) (J y)
 obtain⟨z,hz⟩:=Fraction.many J hn (by rw[lift_degree,Fintype.card_coe];exact hl) hp
 exact⟨z.val,z.property,U z,hz⟩
end
/- QuartzAxisFixed -/
section
variable{E:ℕ}{f:K→ Polynomial L}
theorem Root.trace_cap{A:I→Frame}(W:Root P (label z))
  (hh:Exact A P q)(ha:Function.Injective fun i=>(A i).α)
  (hu:jdeg P≤4)(hv:degreeOf 1 P≤1):
  cnt q 4≤W.R.natDegree:=by
 have hs: ∑i,(if 4≤q i then 1 else 0)=cnt q 4:=by
  simp only[cnt,Finset.card_filter]
 rw[←hs]
 refine divisibility_bound ha W.r_ne _ ?_
 intro i
 split
 · rename_i hi
   rw[pow_one]
   exact W.trace₄ (A i) hu hv ((pow_dvd_pow _ hi).trans (hh.vanish i))
 · rw[pow_zero]
   exact one_dvd _
theorem fixed_cap(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (hg:GridData (frame r B V F w) f Γ)(hh:Exact (frame r B V F w) P q)
  (he:degreeOf 3 P≤E)(hE:2130706434≤E)
  (hu:jdeg P≤4)(hv:degreeOf 1 P≤1)(hb:degreeOf 0 (slope P)=3)
  (hw:∀z∈t, ∀y∈t,wedge B V F w P z y=0):
  Γ.card≤11*E∨cnt q 4+B.natDegree≤ht P-4*d₀:=by
 let Δ:=Γ.filter fun z=>sample (f z) (label z) (crown P)=0
 let Ω:=Γ.filter fun z=> ¬sample (f z) (label z) (crown P)=0
 have hs:Δ⊆Γ:=filter_subset ..
 have hsize:Δ.card+Ω.card=Γ.card:=card_filter_add_card_filter_not _
 by_cases hm:B.natDegree<Ω.card
 · have hn (z:K) (hz:z∈Ω):sample 0 (label z) (crown P)≠0:=by
    rw[sample_fixed (crown_fixed hu) 0 (f z)]
    exact(mem_filter.mp hz).2
   obtain⟨z,hz,W,hW⟩:=wedge_divisor h (Subset.trans (filter_subset ..) hΓ) hw hm hn
   have hd:=Polynomial.natDegree_le_of_dvd hW W.q_ne
   rw[lift_degree] at hd
   exact Or.inr ((Nat.add_le_add (W.trace_cap hh hg.injective hu hv) hd).trans W.degQ)
 have hz:degreeOf 3 (crown P)≤E:=(degreeOf_pderiv_le ..).trans
  ((degreeOf_pderiv_le ..).trans ((degreeOf_pderiv_le ..).trans ((slope_seed P).trans (by omega))))
 have hc:=hg.values hs (crown_ne hb)
  (Nat.eq_zero_of_le_zero ((degree1 _).trans (crown_fixed hu).le))
  ((degree0 _).trans ((crown_fixed hu).le.trans (show 0≤2 by decide))) hz
  Dp Dp (fun _ h=>(mem_filter.mp h).2)
 left
 have hc':=h.cap
 clear * - hE hsize hm hc hc'; omega
theorem moving_cut{m n k x:ℕ}
  (hh:m+k+n≤d₀+B.natDegree+a+2*x)
  (he:1476*(B.natDegree+a)+900*x≤1476*73825+24*n+48*k)
  (hn:n≤ sites)(hk:k≤ sites):
  m*1476+n*1452+k*1428≤204896*1476+2052*min x 268700:=by
 unfold d₀ sites at *
 clear * - hh he hn; omega
end
end
namespace Root
variable{P:Panel}{z:L}(W:Root P z)
/- QuartzAxisFlow -/
section
def velocity:=W.N*W.Q.derivative-W.Q*W.N.derivative
def flow:=
 W.R^4*(W.I₀*W.velocity)-6*sample 0 z (erase P (negBias P))
theorem degree_velocity:
  (W.R^2*W.velocity).natDegree≤d₀+2*(ht P-4*d₀):=by
 have hq:=W.degQ
 have hn:=W.degN
 have hs:W.velocity.natDegree≤W.N.natDegree+W.Q.natDegree:=by
  refine(Polynomial.natDegree_sub_le ..).trans (max_le ?_ ?_)
  · exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add_left
     ((Polynomial.natDegree_derivative_le _).trans (Nat.sub_le ..)) _)
  · rw[add_comm]
    exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add_left
     ((Polynomial.natDegree_derivative_le _).trans (Nat.sub_le ..)) _)
 refine Polynomial.natDegree_mul_le.trans ?_
 rw[Polynomial.natDegree_pow]
 omega
theorem degree_flow(hu:jdeg P=4)(hv:degreeOf 1 P≤1):
  W.flow.natDegree≤4*d₀+5*(ht P-4*d₀):=by
 have hh:=quartic_ht hu
 refine(Polynomial.natDegree_sub_le ..).trans (max_le ?_ ?_)
 · rw[show W.R^4*(W.I₀*W.velocity)=W.test*(W.R^2*W.velocity) by
    unfold test;ring]
   refine Polynomial.natDegree_mul_le.trans
    ((Nat.add_le_add (W.degree_test hh) W.degree_velocity).trans ?_)
   omega
 · have he:=(sample_degree (f:=0) (by simp) z _).trans
    (erase_ht P ((bias_degree Dp P).trans ((degree0 _).trans hu.le)) (bias_low hv)
     (neg_weight P (by unfold d₀ at *;omega)))
   refine Polynomial.natDegree_mul_le.trans ?_
   rw[show(6:Polynomial L).natDegree=0 by simp,zero_add]
   exact he
theorem approximate_velocity{u T:Polynomial L}{n:ℕ}(hd:T^(n+1)∣W.adjust u):
  T^n∣W.velocity-W.Q^2*u.derivative:=by
 have h₁:=(pow_dvd_pow _ (Nat.le_succ n)).trans hd
 have h₂:=Polynomial.pow_sub_one_dvd_derivative_of_pow_dvd hd
 rw[Nat.add_sub_cancel] at h₂
 rw[show W.velocity-W.Q^2*u.derivative =
   W.adjust u*W.Q.derivative-W.Q*(W.adjust u).derivative by
  unfold velocity adjust
  rw[Polynomial.derivative_add,Polynomial.derivative_mul]
  ring]
 exact dvd_sub (dvd_mul_of_dvd_left h₁ _) (dvd_mul_of_dvd_right h₂ _)
theorem approximate_flow{u T:Polynomial L}{n:ℕ}
  (hu:jdeg P≤4)(hv:degreeOf 1 P≤1)(hd:T^(n+1)∣W.adjust u)
  (hh:T^n∣sample u z P):
  T^n∣W.I₀*W.velocity-6*W.Q^4*sample u z (negBias P):=by
 have hq:T^n∣W.I₀-W.Q^2*(6*sample u z (slope P)):=by
  rw[W.moment_eq hu hv u,sub_right_comm,sub_self,zero_sub]
  exact dvd_neg.mpr (dvd_mul_of_dvd_left ((pow_dvd_pow _ (Nat.le_succ n)).trans hd) _)
 have he:sample u z (negBias P)=u.derivative*sample u z (slope P)-sample u z P:=by
  rw[negBias,map_sub,map_mul,show sample u z vVar=_ from insert_V u u.derivative z]
 rw[he]
 have hvel:=dvd_mul_of_dvd_right (W.approximate_velocity hd) W.I₀
 have hm:=dvd_mul_of_dvd_right hq (W.Q^2*u.derivative)
 have hp:=dvd_mul_of_dvd_right hh (6*W.Q^4)
 convert dvd_add (dvd_add hvel hm) hp using 1
 ring
end
/- QuartzAxisFlowLocal -/
section
variable(A:Frame)
theorem flow_good{n r:ℕ}(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (hg:W.Good A)(ht:xVar^n∣A.shift P)
  (hr:(Polynomial.X-Polynomial.C A.α)^r∣W.R):
  (Polynomial.X-Polynomial.C A.α)^(n+4*r)∣W.flow:=by
 let T:=Polynomial.X-Polynomial.C A.α
 obtain⟨u,hh,hd⟩:=W.right_lift A hg (show 1≤n+4*r+1 by omega)
 have h₁:T^(n+1)∣W.adjust u:=(pow_dvd_pow _ (by omega)).trans hd
 have h₂:T^(n+4*r)∣W.adjust u:=(pow_dvd_pow _ (Nat.le_succ _)).trans hd
 have h₃:T^(n+4*r)∣W.R^4*(W.I₀*W.velocity -
   6*W.Q^4*sample u z (negBias P)):=by
  rw[add_comm n,Nat.mul_comm 4,pow_add,pow_mul]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd hr _)
   (W.approximate_flow hu hv h₁ (A.contact_at hh ht))
 have he:=W.residual hu hv ((bias_degree Dp P).trans
  ((degree0 _).trans hu)) (bias_low hv) u
 have h₄:=dvd_mul_of_dvd_right ((dvd_mul_of_dvd_right h₂ _).trans he) 6
 unfold flow
 convert dvd_add h₃ h₄ using 1
 ring
theorem flow_bad{r:ℕ}(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (hr:(Polynomial.X-Polynomial.C A.α)^r∣W.R):
  (Polynomial.X-Polynomial.C A.α)^(4*r)∣W.flow:=by
 refine dvd_sub (dvd_mul_of_dvd_left ?_ _) (dvd_mul_of_dvd_right (W.bias_bad A hu hv hr) _)
 rw[Nat.mul_comm,pow_mul]
 exact pow_dvd_pow_of_dvd hr _
theorem flow₃(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (ht:xVar^3∣A.shift P):
  (Polynomial.X-Polynomial.C A.α)^3∣W.flow:=by
 by_cases hg:W.Good A
 · exact W.flow_good A (r:=0) hu hv hg ht (by rw[pow_zero];exact one_dvd _)
 · have hr:=W.irregular A hu hv (A.tip_dvd₃ hv ht) hg
   exact(pow_dvd_pow _ (show 3≤4*1 by decide)).trans (W.flow_bad A hu hv hr)
theorem flow₄(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (ht:xVar^4∣A.shift P):
  (Polynomial.X-Polynomial.C A.α)^4∣W.flow:=
 W.flow_bad A (r:=1) hu hv (by rw[pow_one];exact W.trace₄ A hu hv ht)
theorem flow₅(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (ht:xVar^5∣A.shift P):
  (Polynomial.X-Polynomial.C A.α)^8∣W.flow:=by
 by_cases hg:W.Good A
 · refine(pow_dvd_pow _ (show 8≤5+4*1 by decide)).trans
    (W.flow_good A hu hv hg ht ?_)
   rw[pow_one]
   exact W.trace₄ A hu hv ((pow_dvd_pow _ (by decide:4≤5)).trans ht)
 · exact W.flow_bad A (r:=2) hu hv (W.irregular A hu hv (A.tip_dvd₅ hv ht) hg)
end
/- QuartzAxisFlowCount -/
section
def charge(n:ℕ):=(if 3≤n then 3 else 0)+(if 4≤n then 1 else 0) +
 (if 5≤n then 4 else 0)
theorem charge_sum{ι:Type} [Fintype ι](q:ι→ℕ):
  ∑i,charge (q i)=3*(univ.filter fun i=>3≤q i).card +
   (univ.filter fun i=>4≤q i).card+4*(univ.filter fun i=>5≤q i).card:=by
 simp only[charge,sum_add_distrib,←sum_filter,sum_const,smul_eq_mul,mul_one,mul_comm 3,mul_comm 4]
theorem flow_index{A:I→Frame}{q:I→ℕ}
  (hh:Exact A P q)(ha:Function.Injective fun i=>(A i).α)
  (hu:jdeg P=4)(hv:degreeOf 1 P≤1)
  (hn:W.flow≠0):
  3*cnt q 3+cnt q 4+4*cnt q 5≤4*d₀+5*(ht P-4*d₀):=by
 unfold cnt
 rw[←charge_sum]
 refine(divisibility_bound ha hn _ ?_).trans (W.degree_flow hu hv)
 intro i
 by_cases h₅:5≤q i
 · have he:charge (q i)=8:=by unfold charge;split_ifs<;>omega
   rw[he]
   exact W.flow₅ (A i) hu.le hv ((pow_dvd_pow _ h₅).trans (hh.vanish i))
 by_cases h₄:4≤q i
 · have he:charge (q i)=4:=by unfold charge;split_ifs<;>omega
   rw[he]
   exact W.flow₄ (A i) hu.le hv ((pow_dvd_pow _ h₄).trans (hh.vanish i))
 by_cases h₃:3≤q i
 · have he:charge (q i)=3:=by unfold charge;split_ifs<;>omega
   rw[he]
   exact W.flow₃ (A i) hu.le hv ((pow_dvd_pow _ h₃).trans (hh.vanish i))
 · have he:charge (q i)=0:=by unfold charge;split_ifs<;>omega
   rw[he,pow_zero]
   exact one_dvd _
end
/- QuartzAxisStrong -/
section
theorem index_dvd(A:Frame){n:ℕ}(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (ht:xVar^(n+1+1)∣A.shift P)(hr:(Polynomial.X-Polynomial.C A.α)^n∣W.R):
  (Polynomial.X-Polynomial.C A.α)^n∣W.I₀:=by
 let u:=Polynomial.C (A.c z)
 let T:=Polynomial.X-Polynomial.C A.α
 have hh:A.hit u z:=Polynomial.eval_C
 have hs:T^n∣sample u z (slope P):=
  A.contact_at hh ((pow_dvd_pow _ (Nat.le_succ n)).trans (slope_contact A ht))
 have hm:T^n∣sample u z (mixed P):=A.contact_at hh (mixed_contact A hv ht)
 rw[W.identity hu hv u]
 exact dvd_add (dvd_sub
  (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hs _) _)
  (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hm _) _)) (dvd_mul_of_dvd_left hr _)
theorem test_six(A:Frame)(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (hq:xVar^5∣A.shift P):(Polynomial.X-Polynomial.C A.α)^6∣W.test:=by
 have h₄:=(pow_dvd_pow _ (by decide:4≤5)).trans hq
 by_cases hg:W.Good A
 · rw[show 6=2+4 by decide,pow_add]
   exact mul_dvd_mul (pow_dvd_pow_of_dvd (W.trace₄ A hu hv h₄) _)
    (W.contact A hg (by decide:1≤4) hu hv hq)
 · have hr:=W.irregular A hu hv (A.tip_dvd₅ hv hq) hg
   rw[show 6=2*2+2 by decide,pow_add,pow_mul]
   exact mul_dvd_mul (pow_dvd_pow_of_dvd hr _) (W.index_dvd A hu hv h₄ hr)
def stars(n:ℕ):=(if 3≤n then 2 else 0)+(if 4≤n then 1 else 0) +
 (if 5≤n then 3 else 0)
theorem star_sum{ι:Type} [Fintype ι](q:ι→ℕ):
  ∑i,stars (q i)=2*(univ.filter fun i=>3≤q i).card +
   (univ.filter fun i=>4≤q i).card+3*(univ.filter fun i=>5≤q i).card:=by
 simp only[stars,sum_add_distrib,←sum_filter,sum_const,smul_eq_mul,mul_one,mul_comm 2,mul_comm 3]
theorem strong_index{A:I→Frame}{q:I→ℕ}
  (hh:Exact A P q)(ha:Function.Injective fun i=>(A i).α)
  (hu:jdeg P=4)(hv:degreeOf 1 P≤1)(hi:W.I₀≠0):
  2*cnt q 3+cnt q 4+3*cnt q 5≤3*d₀+3*(ht P-4*d₀):=by
 unfold cnt
 rw[←star_sum]
 refine(divisibility_bound ha (W.test_ne hi) _ ?_).trans (W.degree_test (quartic_ht hu))
 intro i
 by_cases h₅:5≤q i
 · have he:stars (q i)=6:=by unfold stars;split_ifs<;>omega
   rw[he]
   exact W.test_six (A i) hu.le hv ((pow_dvd_pow _ h₅).trans (hh.vanish i))
 by_cases h₄:4≤q i
 · have he:stars (q i)=3:=by unfold stars;split_ifs<;>omega
   rw[he]
   exact W.test₄ (A i) hu.le hv ((pow_dvd_pow _ h₄).trans (hh.vanish i))
 by_cases h₃:3≤q i
 · have he:stars (q i)=2:=by unfold stars;split_ifs<;>omega
   rw[he]
   exact W.test₃ (A i) hu.le hv ((pow_dvd_pow _ h₃).trans (hh.vanish i))
 · have he:stars (q i)=0:=by unfold stars;split_ifs<;>omega
   rw[he,pow_zero]
   exact one_dvd _
end
end Root
end Axis
end Pressure
end Quartz72
end
/- QuartzAxisForcedPlan -/
noncomputable section
namespace Quartz72
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
section
set_option maxHeartbeats 4600000
set_option maxRecDepth 10000
namespace Pressure
namespace Axis
namespace Forced
open Plate
def rack:Plate:=⟨129,30,93,68,132,165,5903,262144,3565,255440,3345,232190,101711,216814,94550,2295,2265,199640⟩
def extra(d:Plate):=
 area (d.B-4) (d.w-1) (d.m+d.u-4)+d.v+d.y=d.F+d.p+d.c ∧
  d.f+d.e+d.F+d.p+d.c≤10000000
def account(d:Plate)(r a b k x h:ℕ):Prop:=
 d.s*(d.total b+d₀*d.H)+r*(d.c*h+a*d.v+b*d.y+k*d.c)+1000000 ≤
 d.s*(d.C*h)+r*(d.small b+b*d.c+d₀*d.t+d.c*(4*d₀+x))
def fits(d:Plate):Prop:=
 ∀(a b k x h:ℕ),d.lo≤b→ b≤d.hi→k≤b→a≤ sites →
  b≤x→x≤43693+2*b→2*a+b+3*k≤3*d₀+3*x →
  d.m*target+d.u*b≤h+d.u*d.μ →
  d₀*d.B+x≤h∧account d d.s a b k x h∧account d (d.s-1) a b k x h
theorem rack_safe:rack.Safe:=by unfold Plate.Safe;decide+kernel
theorem rack_match:rack.Match:=by unfold Plate.Match;decide+kernel
theorem rack_extra:extra rack:=by unfold extra;decide+kernel
theorem rack_fits:fits rack:=by
 simp only[fits,account,Plate.total,Plate.small,sites,d₀,target,rack]
 intro a b k x h hlo hhi hk ha hb hx hc hh
 clear * - hlo hhi ha hx hc hh; omega
end Forced
end Axis
end Pressure
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
namespace Pressure
namespace Axis
namespace Forced
open Plate
variable(d:Plate)
/- QuartzAxisForcedFee -/
section
def bump(q:I→ℕ)(i:I):=q i+1
theorem bump_eq(q:I→ℕ):cnt (bump q) 5=cnt q 4:=by
 simp only[cnt,bump,show 5=4+1 by decide,Nat.add_le_add_iff_right]
theorem low(hm:d.Match)(he:extra d){i:ℕ}(hi:i≤5):
  d.F+(if 4≤ i then d.p else 0)+(if 4≤ i then d.c else 0) ≤
   area (d.B-4) (d.w-1) (d.m+(if 4≤ i then d.u else 0)-i) +
   (if 3≤ i then d.v else 0)+(if 4≤ i then d.y else 0) +
   (if 5≤ i then d.c else 0):=by
 have hs:=d.sub_at hm hi
 by_cases hh:i<4
 · simpa only[ite_eq_right (show ¬4≤ i by omega),ite_eq_right (show ¬5≤ i by omega),
    Nat.add_zero] using hs
 rcases show i=4∨i=5 by omega with rfl|rfl
 · simpa using he.1.ge
 · simpa using Nat.add_le_add_right hs d.c
theorem top(hs:d.Safe)(hm:d.Match)(he:extra d){i:ℕ}(hi:i≤5):
  area d.B d.w (d.m+if 4≤ i then d.u else 0) +
   area (d.B-4) (d.w-1) (d.m+(if 4≤ i then d.u else 0)-i)≤10000000:=by
 by_cases hh:i=4
 · subst i
   simp only[le_refl,ite_true,hm.2.2.2.2.2.1]
   unfold extra at he
   omega
 simpa only[show(4≤ i)=(5≤ i) by apply propext;omega] using d.max_at hs hm hi
theorem total_generic{ι:Type} [Fintype ι](hi:Fintype.card ι=262144)(hs:d.Safe)(hm:d.Match)(he:extra d){q:ι→ℕ}(hq:∀i,q i≤5):
  (∑i,area d.B d.w (d.m+if 4≤q i then d.u else 0)) +
  (∑i,area (d.B-4) (d.w-1) (d.m+(if 4≤q i then d.u else 0)-q i)) ≤
   262144*10000000:=by
 rw[←hi]
 exact sum_abstract _ _ (fun i=>top d hs hm he (hq i))
theorem total_bound(hs:d.Safe)(hm:d.Match)(he:extra d){q:I→ℕ}(hq:∀i,q i≤5):
  (d.plan (bump q)).fullFee+(d.plan (bump q)).subFee q≤262144*10000000:=by
 simp only[Scheme.fullFee,Scheme.subFee,plan,boost,bump,show 5=4+1 by decide,Nat.add_le_add_iff_right]
 exact total_generic d (by rw[IRSProfile.card_index]) hs hm he hq
theorem slim_generic{ι:Type} [Fintype ι](hi:Fintype.card ι=sites)(hm:d.Match)(he:extra d){q:ι→ℕ}
  (hq:∀i,q i≤5):
  sites*d.F+(univ.filter fun i=>4≤q i).card*d.p +
   (univ.filter fun i=>4≤q i).card*d.c ≤
   (∑i,area (d.B-4) (d.w-1) (d.m+(if 4≤q i then d.u else 0)-q i)) +
   (univ.filter fun i=>3≤q i).card*d.v +
   (univ.filter fun i=>4≤q i).card*d.y+(univ.filter fun i=>5≤q i).card*d.c:=by
 have hh:=sum_le_sum (s:=univ) fun i _=>low d hm he (hq i)
 simp only[sum_add_distrib,←sum_filter,sum_const,smul_eq_mul,card_univ] at hh
 rw[hi] at hh
 exact hh
theorem slim(hm:d.Match)(he:extra d){q:I→ℕ}(hq:∀i,q i≤5):
  d.small (cnt q 4)+cnt q 4*d.c≤(d.plan (bump q)).subFee q+cnt q 3*d.v+cnt q 4*d.y+cnt q 5*d.c:=by
 simp only[small,cnt,Scheme.subFee,plan,boost,bump,show 5=4+1 by decide,Nat.add_le_add_iff_right]
 exact slim_generic d (by rw[IRSProfile.card_index]) hm he hq
end
/- QuartzAxisForcedCheck -/
section
theorem main(hs:d.Safe)(hm:d.Match)(he:extra d)
  {q:I→ℕ}(hq:∀i,q i≤5){H x h r:ℕ}
  (hd:d₀*d.B+x≤h)(hh:4*d₀+x≤H)
  (hb:account d r (cnt q 3) (cnt q 4) (cnt q 5) x h):
  d.s*(d.plan (bump q)).fullFee+r*layers (d.B-4) (d.w-1) (h-H)+1000000 ≤
  d.s*layers d.B d.w h+r*(d.plan (bump q)).subFee q:=by
 have hc:=cut hs.1 hs.2.2.1 hd (Nat.zero_le d₀) hh
 rw[hm.2.2.1,hm.2.2.2.1] at hc
 have hl:=linear (w:=d.w) ((Nat.le_add_right _ _).trans hd)
 rw[hm.1,hm.2.1] at hl
 have hm':=slim d hm he hq
 rw[d.fee hm,bump_eq]
 simp only[Nat.mul_zero,Nat.add_zero] at hc
 unfold account at hb
 linarith only[hb,Nat.mul_le_mul_left r hc,Nat.mul_le_mul_left r hm',
  congrArg (d.s * ·) hl]
theorem cut_x{a b k H:ℕ}(ha:a≤ sites)(hk:k≤b)(hb:b≤H)
  (hi:2*a+b+3*k≤3*d₀+3*H):
  ∃x,x≤H∧b≤x∧x≤43693+2*b∧2*a+b+3*k≤3*d₀+3*x:=by
 refine⟨min H (43693+2*b),?_⟩
 unfold sites d₀ at *
 clear * - ha hk hb hi; omega
theorem budget{q:I→ℕ}{E e H:ℕ}(hs:d.Safe)(hm:d.Match)(he:extra d)
  (hv:fits d)(hq:∀i,q i≤5)(hl:d.lo≤cnt q 4)(hh:cnt q 4≤d.hi)
  (hE:2130706434≤E)(he':e≤E)(hH:4*d₀≤H)
  (ha:2*cnt q 3+cnt q 4+3*cnt q 5≤3*d₀+3*(H-4*d₀))
  (hb:cnt q 4≤H-4*d₀):
  let h:=d.depth (cnt q 4)
  (d.s*E-e)*layers (d.B-4) (d.w-1) (h-H)+(d.s*E+d.B)*(d.plan (bump q)).fullFee <
   d.s*E*layers d.B d.w h+(d.s*E-e-d.B)*(d.plan (bump q)).subFee q:=by
 have hk:cnt q 5≤cnt q 4:=
  card_le_card fun i hil=>mem_filter.mpr ⟨mem_univ _,
   (show 4≤5 by decide).trans (mem_filter.mp hil).2⟩
 obtain⟨x,hx,hb',hc,ha'⟩:=cut_x (cnt_le ..) hk hb ha
 have hh':4*d₀+x≤H:=by omega
 have hh'':d.m*target+d.u*cnt q 4≤d.depth (cnt q 4)+d.u*d.μ:=by
  unfold Plate.depth
  rw[Nat.mul_sub,Nat.add_assoc]
  exact Nat.add_le_add_left (rebate _ _) _
 obtain⟨hd,h₁,h₂⟩:=hv _ _ _ _ _ hl hh hk (cnt_le ..) hb' hc ha' hh''
 exact combine hs.2.2.2.1 hE he' hs.2.1 (total_bound d hs hm he hq)
  (main d hs hm he hq hd hh' h₁) (main d hs hm he hq hd hh' h₂)
end
end Forced
end Axis
end Pressure
end
end Quartz72
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzAxisForcedPrice -/
noncomputable section
namespace Quartz72
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
namespace Pressure
namespace Axis
namespace Forced
open Plate
variable{A:I→Frame}{P:Panel}{q:I→ℕ}
 {f:K→ Polynomial L}{Γ:Finset K}{E:ℕ}
section
def Sparse(A:I→Frame)(f:K→ Polynomial L)(Γ:Finset K)(q:I→ℕ)(E:ℕ):=
 ∀i,4≤q i→(Γ.filter fun z=> ¬(A i).hit (f z) (label z)).card≤2*E
theorem discard(h:Sparse A f Γ q E):
  (bad₄ rack.μ A (bump q) f Γ).card≤3200*E:=by
 let R (z:K) (i:I):=5≤bump q i∧ ¬(A i).hit (f z) (label z)
 have hb (i:I):(Γ.filter fun z=>R z i).card ≤
   if 5≤bump q i then 2*E else 0:=by
  by_cases hi:5≤bump q i
  · have he:4≤q i:=by unfold bump at hi;omega
    simpa only[R,hi,true_and,ite_true] using h i he
  · simp[R,hi]
 have hc:(rack.μ+1)*(bad₄ rack.μ A (bump q) f Γ).card≤cnt (bump q) 5*(2*E):=
  charge_select Γ (bump q) R hb
 have hd:=hc.trans (Nat.mul_le_mul_right _ (cnt_le ..))
 simp only[rack,sites] at hd ⊢
 omega
theorem result_safe:(10000+89000*(rack.jet-1))*(rack.s+rack.w)+10000*3700 ≤
  10000*391970:=by decide
theorem price(hg:GridData A f Γ)(hh:Exact A P q)(hi:Irreducible P)
  (hu:jdeg P=4)(hv:degreeOf 1 P=1)(he:degreeOf 3 P≤E)
  (hE:2130706434≤E)(hq:∀i,q i≤5)
  (hf:Solves f Γ P)(hm:Sparse A f Γ q E)
  (hl:5903≤cnt q 4)(hb:cnt q 4≤ht P-4*d₀)
  (ha:2*cnt q 3+cnt q 4+3*cnt q 5≤3*d₀+3*(ht P-4*d₀))
  {D:ℕ}(hd:D≤500*E):
  D+Γ.card≤391972*E:=by
 let Δ:=Γ.filter fun z=> ¬rack.μ<lost₄ A (f z) (label z) (bump q)
 have hΔ:Δ⊆Γ:=filter_subset ..
 have hs:(bad₄ rack.μ A (bump q) f Γ).card+Δ.card=Γ.card:=
  card_filter_add_card_filter_not _
 have hm':=budget rack rack_safe rack_match rack_extra rack_fits hq hl
  (cnt_le ..) hE he (quartic_ht hu) ha hb
 have hδ:D+(bad₄ rack.μ A (bump q) f Γ).card≤3700*E:=
  (Nat.add_le_add hd (discard hm)).trans (by omega)
 rw[←hs,←add_assoc]
 have hr:=rate (R:=Δ.card) hE rack_safe.2.2.2.2.2.1 result_safe hδ
 refine hr ((hg.mono hΔ).reach hi hu hv hh (fun z hz=>hf z (hΔ hz)) he
  (p:=rack.plan (bump q)) ⟨rack_safe.1,rack_safe.2.2.1⟩ rack_safe.2.2.2.2.2.1 ?_ hm')
 intro z hz
 have hl':lost₄ A (f z) (label z) (bump q)≤rack.μ:=le_of_not_gt (mem_filter.mp hz).2
 have hc:=gain_floor (hg.hits z (hΔ hz)) hl' rack.B rack.w rack.m rack.u
 rw[bump_eq] at hc
 exact hc
end
/- QuartzAxisForcedLimit -/
section
def Frequent(A:I→Frame)(f:K→ Polynomial L)(Γ:Finset K)(q:I→ℕ)(E:ℕ):=
 ∀Δ:Finset K,Δ⊆Γ→Γ.card≤Δ.card+500*E →
  ∃i,4≤q i∧2*E<(Δ.filter fun z=> ¬(A i).hit (f z) (label z)).card
theorem price_or_frequent(hg:GridData A f Γ)(hh:Exact A P q)(hi:Irreducible P)
  (hu:jdeg P=4)(hv:degreeOf 1 P=1)(he:degreeOf 3 P≤E)
  (hE:2130706434≤E)(hq:∀i,q i≤5)(hf:Solves f Γ P)
  (hl:5903≤cnt q 4)(hb:cnt q 4≤ht P-4*d₀)
  (hz:∃(z:L)(W:Root P z),W.I₀≠0):
  Γ.card≤391972*E ∨
   2*cnt q 3+cnt q 4+3*cnt q 5≤3*d₀+3*(ht P-4*d₀)∧Frequent A f Γ q E:=by
 obtain⟨z,W,hz⟩:=hz
 have ha:=W.strong_index hh hg.injective hu hv.le hz
 by_cases hc:Γ.card≤391972*E
 · exact Or.inl hc
 refine Or.inr ⟨ha,?_⟩
 intro Δ hΔ hs
 by_contra! hm
 have hh':=price (hg.mono hΔ) hh hi hu hv he hE hq (fun z hz=>hf z (hΔ hz))
  hm hl hb ha (D:=Γ.card-Δ.card) (by omega)
 omega
theorem flow_limit{a b k x:ℕ}(hk:k≤b)(hb:b≤x)
  (ht:204896*1476+2052*min x 268700<a*1476+b*1452+k*1428)
  (hf:3*a+b+4*k≤4*d₀+5*x):
  32000<x:=by
 unfold d₀ at *
 clear * - hb ht hf; omega
end
end Forced
/- QuartzAxisDifference -/
section
namespace Root
variable{P:Panel}{z:L}(W:Root P z)
theorem difference{u T:Polynomial L}{n:ℕ}
  (hu:jdeg P≤4)(hv:degreeOf 1 P≤1)(hd:T^(n+1)∣W.adjust u):
  T^n∣W.I₀*W.velocity-6*W.Q^4*sample u z (negBias P) -
   6*W.Q^4*sample u z P:=by
 have hq:T^n∣W.I₀-W.Q^2*(6*sample u z (slope P)):=by
  rw[W.moment_eq hu hv u,sub_right_comm,sub_self,zero_sub]
  exact dvd_neg.mpr (dvd_mul_of_dvd_left ((pow_dvd_pow _ (Nat.le_succ n)).trans hd) _)
 have he:sample u z (negBias P)=u.derivative*sample u z (slope P)-sample u z P:=by
  rw[negBias,map_sub,map_mul,show sample u z vVar=_ from insert_V u u.derivative z]
 rw[he]
 have hvel:=dvd_mul_of_dvd_right (W.approximate_velocity hd) W.I₀
 have hm:=dvd_mul_of_dvd_right hq (W.Q^2*u.derivative)
 convert dvd_add hvel hm using 1
 ring
theorem residue{u T:Polynomial L}{n:ℕ}
  (hu:jdeg P≤4)(hv:degreeOf 1 P≤1)(hd:T^(n+1)∣W.adjust u):
  T^n∣W.flow-6*(W.R*W.Q)^4*sample u z P:=by
 have he:=W.residual hu hv ((bias_degree Dp P).trans
  ((degree0 _).trans hu)) (bias_low hv) u
 have h₁:=dvd_mul_of_dvd_right ((dvd_mul_of_dvd_right
  ((pow_dvd_pow _ (Nat.le_succ n)).trans hd) _).trans he) 6
 have h₂:=dvd_mul_of_dvd_right (W.difference hu hv hd) (W.R^4)
 unfold flow
 convert dvd_add h₁ h₂ using 1
 ring
theorem lift_at{α:L}(hq:W.Q.eval α≠0)(n:ℕ):
  ∃u,(Polynomial.X-Polynomial.C α)^n∣W.adjust u:=by
 let T:=Polynomial.X-Polynomial.C α
 have hc:IsCoprime T W.Q:=(Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
  fun hd=>hq (Polynomial.dvd_iff_isRoot.mp hd)
 have hh:IsCoprime (T^n) W.Q:=hc.pow_left
 obtain⟨a,b,hb⟩:=hh
 refine⟨-b*W.N,a*W.N,?_⟩
 unfold adjust
 linear_combination -W.N*hb
theorem lift_flow{α:L}(hq:W.Q.eval α≠0)(hu:jdeg P≤4)
  (hv:degreeOf 1 P≤1)(hf:W.flow=0)(n:ℕ):
  ∃u,(Polynomial.X-Polynomial.C α)^n∣W.adjust u ∧
   (Polynomial.X-Polynomial.C α)^n∣sample u z P:=by
 let T:=Polynomial.X-Polynomial.C α
 let D:=6*(W.R*W.Q)^4
 have hd:D≠0:=mul_ne_zero six_ne (pow_ne_zero _ (mul_ne_zero W.r_ne W.q_ne))
 let m:=Polynomial.rootMultiplicity α D
 obtain⟨u,hu'⟩:=W.lift_at hq (m+n+1)
 refine⟨u,(pow_dvd_pow _ (show n≤ m+n+1 by omega)).trans hu',?_⟩
 by_cases hz:sample u z P=0
 · rw[hz]
   exact dvd_zero _
 have hc:=W.residue hu hv hu'
 rw[hf,zero_sub,dvd_neg] at hc
 have h:=(Polynomial.le_rootMultiplicity_iff (mul_ne_zero hd hz)).mpr hc
 rw[Polynomial.rootMultiplicity_mul (mul_ne_zero hd hz)] at h
 exact(Polynomial.le_rootMultiplicity_iff hz).mp (Nat.le_of_add_le_add_left h)
end Root
end
/- QuartzAxisBlend -/
section
section
variable{R:Type} [CommRing R]
def blend(n q x₀ x₁ x₂ x₃ x₄:R):=
 (n-q)*(n-2*q)*(n-3*q)*(n-4*q)*x₀ -
 4*n*(n-2*q)*(n-3*q)*(n-4*q)*x₁ +
 6*n*(n-q)*(n-3*q)*(n-4*q)*x₂ -
 4*n*(n-q)*(n-2*q)*(n-4*q)*x₃ +
 n*(n-q)*(n-2*q)*(n-3*q)*x₄
theorem blend_mono(n q a:R){i:ℕ}(hi:i≤4):
  blend n q (a*0^i) (a*1^i) (a*2^i) (a*3^i) (a*4^i) =
   24*a*n^i*q^(4-i):=by
 unfold blend
 interval_cases i<;>norm_num<;>ring
theorem blend_line(n q c b k:R):
  let f:=fun t=>(t-c)^3*(k-b*(t-c))
  blend n q (f 0) (f 1) (f 2) (f 3) (f 4) =
   24*(n-c*q)^3*(k*q-b*(n-c*q)):=by
 dsimp[blend]
 ring
theorem blend_map{S:Type} [CommRing S](φ:R →+* S)(n q x₀ x₁ x₂ x₃ x₄:R):
  φ (blend n q x₀ x₁ x₂ x₃ x₄)=blend (φ n) (φ q)
   (φ x₀) (φ x₁) (φ x₂) (φ x₃) (φ x₄):=by simp only[blend,map_sub,map_add,map_mul,map_ofNat]
end
theorem blend_term(n q r a:Polynomial L){i:ℕ}(hi:i≤4):
  24*(a*(r*n)^i*(r*q)^(4-i)) =
   r^4*blend n q (a*0^i) (a*1^i) (a*2^i) (a*3^i) (a*4^i):=by
 rw[blend_mono n q a hi,mul_pow,mul_pow]
 have h:r^4=r^i*r^(4-i):=by rw[←pow_add,Nat.add_sub_of_le hi]
 rw[h]
 ring
end
/- QuartzAxisBlendErase -/
section
namespace Root
variable{P:Panel}{z:L}(W:Root P z)
theorem blend_erase{Q:Panel}(hu:degreeOf 0 Q≤4)(hv:degreeOf 1 Q=0):
  24*sample 0 z (erase P Q)=W.R^4 *
   blend (-W.N) W.Q (insert 0 0 z Q) (insert 1 0 z Q) (insert 2 0 z Q)
    (insert 3 0 z Q) (insert 4 0 z Q):=by
 conv_rhs=>rw[Q.as_sum]
 unfold erase Map2.lift
 simp only[map_sum,blend,mul_sum,←sum_add_distrib,←sum_sub_distrib]
 refine sum_congr rfl fun d hd=> ?_
 have hx:=degreeOf_le_iff.mp hu _ hd
 have hz:=Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp hv.le _ hd)
 have hh:sample 0 z (stem P)=W.R*(-W.N):=by
  rw[stem,map_sub,map_mul,sample,insert_U,zero_mul,zero_sub,mul_neg,W.low]
  rfl
 have he (u:Polynomial L):
   insert u 0 z (monomial d (Q.coeff d)) =
    (Polynomial.C (Q.coeff d)*Polynomial.X^(d 2)*Polynomial.C z^(d 3))*u^(d 0):=by
  rw[insert_monomial,hz,pow_zero]
  ring
 rw[erase_mono P _ hz,map_mul,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,hh,←W.lead]
 simp only[he]
 have ht:sample 0 z (MvPolynomial.C (Q.coeff d))=_:=insert_C 0 (Polynomial.derivative 0) z (Q.coeff d)
 have hu':sample 0 z xVar=Polynomial.X:=insert_X ..
 have hv':sample 0 z zVar=Polynomial.C z:=insert_Z ..
 rw[ht,hu',hv']
 refine Eq.trans ?_ (blend_term (-W.N) W.Q W.R
  (Polynomial.C (Q.coeff d)*Polynomial.X^(d 2)*Polynomial.C z^(d 3)) hx)
 ring
def read(W:Root P z)(Q:Panel):=
 blend (-W.N) W.Q (insert 0 0 z Q) (insert 1 0 z Q) (insert 2 0 z Q)
  (insert 3 0 z Q) (insert 4 0 z Q)
theorem read_flow(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (hf:W.flow=0):
  24*(W.I₀*W.velocity)=6*W.read (negBias P):=by
 have he:=W.blend_erase
  ((bias_degree (by decide:(0:Fin 4)≠1) P).trans ((degree0 _).trans hu)) (bias_low hv)
 change _=W.R^4*W.read _ at he
 apply mul_left_cancel₀ (pow_ne_zero 4 W.r_ne)
 unfold flow at hf
 linear_combination 24*hf+6*he
end Root
end
section
open Apex
namespace Flank
variable{P:Panel}{z:L}{A:Frame}
/- QuartzAxisFlank -/
section
structure Ready(P:Panel):Prop where
 jet:jdeg P≤4
 slope:degreeOf 1 P≤1
 visible:∃d∈P.support,d 2=0
 order:xVar^4∣scale P
theorem ready(hi:Irreducible P)(hu:jdeg P≤4)(hv:degreeOf 1 P=1)
  (ht:xVar^4∣A.shift P):Ready (A.move P):=by
 rw[A.shift_scale] at ht
 exact⟨(A.move_jdeg P).trans hu,(A.move_slope P).trans hv.le,A.boundary hi hv,ht⟩
def line(P:Panel):=face P 2 1 1
def top(P:Panel):=face P 4 0 0
def turn(P:Panel):=face P 3 1 1
theorem Ready.nonempty(h:Ready P):line P≠0∨top P≠0:=by
 obtain⟨d,hd,hx⟩:=h.visible
 have h₀:=jdeg_le.mp h.jet _ hd
 have h₁:=degreeOf_le_iff.mp h.slope _ hd
 have ht:=scale_bottom (n:=3) h.slope h.order hd
 have hv:d 1=0:=by
  by_contra! hn
  have he:d 1=1:=by omega
  have hb:d 0=3:=by omega
  exact face_ne hd (by rw[hb,he,hx];exact lead_face (i:=3) h.slope h.order)
 have hne:=face_ne hd
 rw[hv,hx] at hne
 rcases show d 0=3∨d 0=4 by omega with he|he
 · left
   rw[he,border_face (i:=2) (k:=0) h.slope h.order,neg_ne_zero] at hne
   exact hne
 · rw[he] at hne
   exact Or.inr hne
def lower(P:Panel)(z:L)(u:Polynomial L):=
 u^3*(Polynomial.C ((top P).eval z)*u-Polynomial.C ((line P).eval z))
def small(P:Panel)(z:L)(u:Polynomial L):=
 Polynomial.C ((face P 2 0 1).eval z)*u^2 +
 Polynomial.C ((face P 3 0 1).eval z)*u^3 +
 Polynomial.C ((face P 4 0 1).eval z)*u^4
def ramp(P:Panel)(z:L)(u:Polynomial L):=
 u^2*(Polynomial.C ((line P).eval z)+Polynomial.C ((turn P).eval z)*u)
theorem Ready.film_two(h:Ready P)(u v:Polynomial L)(z:L):
  insert u v z (film P 2) =
   lower P z u+Polynomial.X*(small P z u+ramp P z u*v):=by
 have h000:face P 0 0 0=0:=vanish_high (r:=3) h.slope h.order Dp
 have h001:face P 0 0 1=0:=vanish_high (r:=3) h.slope h.order Dp
 have h010:face P 0 1 0=0:=vanish_high (r:=3) h.slope h.order Dp
 have h011:face P 0 1 1=0:=vanish_high (r:=3) h.slope h.order Dp
 have h100:face P 1 0 0=0:=vanish_high (r:=3) h.slope h.order Dp
 have h101:face P 1 0 1=0:=vanish_high (r:=3) h.slope h.order Dp
 have h110:face P 1 1 0=0:=vanish_high (r:=3) h.slope h.order Dp
 have h111:face P 1 1 1=0:=vanish_high (r:=3) h.slope h.order Dp
 have h200:face P 2 0 0=0:=vanish_high (r:=3) h.slope h.order Dp
 have h210:face P 2 1 0=0:=vanish_high (r:=3) h.slope h.order Dp
 have h310:face P 3 1 0=0:=lead_face (i:=3) h.slope h.order
 have h41 (i:ℕ):face P 4 1 i=0:=by
  refine face_zero fun d hd h₀ h₁ _=> ?_
  have ht:=jdeg_le.mp h.jet d hd
  omega
 have h300:=border_face (i:=2) (k:=0) h.slope h.order
 rw[film_insert]
 simp only[sum_range_succ,range_zero,sum_empty,h000,h001,h010,h011,h100,h101,h110,h111,
  h200,h210,h310,h41,h300,Polynomial.eval_zero,map_zero,pow_zero,pow_one,one_mul,mul_one,
  zero_mul,add_zero,zero_add,Polynomial.eval_neg,map_neg]
 unfold lower top small ramp line turn
 ring
theorem Ready.form(h:Ready P):
  ∃Q:Panel, ∀(u v:Polynomial L) (z:L),insert u v z P =
   lower P z u+Polynomial.X*(small P z u+ramp P z u*v) +
   Polynomial.X^2*insert u v z Q:=by
 obtain⟨Q,hQ⟩:=truncate h.jet h.slope 2
 refine⟨Q,fun u v z=> ?_⟩
 have he:=congrArg (insert u v z) hQ
 rw[map_sub,h.film_two,map_mul,map_pow,insert_X] at he
 rw[sub_eq_iff_eq_add'.mp he]
end
/- QuartzAxisFlankRead -/
section
open Germ Sheet
theorem Ready.value(h:Ready P)(u v:Polynomial L)(z:L):
  (insert u v z P).eval 0 =
   (u.eval 0)^3*((top P).eval z*u.eval 0-(line P).eval z):=by
 obtain⟨Q,hQ⟩:=h.form
 rw[hQ]
 simp[lower]
theorem delta_zero(A:Frame)(u:Polynomial L)(z:L):
  (delta A u z).eval 0=u.eval A.α-A.c z:=by
 rw[delta,Polynomial.eval_sub,taylor_0,Polynomial.eval_C]
theorem value(h:Ready (A.move P))(u:Polynomial L)(z:L):
  (sample u z P).eval A.α =
   (u.eval A.α-A.c z)^3*((top (A.move P)).eval z*(u.eval A.α-A.c z) -
    (line (A.move P)).eval z):=by
 rw[←taylor_0,←moved,sample,h.value,delta_zero]
theorem neg_value(h:Ready (A.move P))(u z:L):
  (insert (Polynomial.C u) 0 z (negBias P)).eval A.α =
   (u-A.c z)^3*((line (A.move P)).eval z-(top (A.move P)).eval z*(u-A.c z)):=by
 have hv:=value h (Polynomial.C u) z
 rw[sample,Polynomial.derivative_C,Polynomial.eval_C] at hv
 rw[negBias,map_sub,map_mul,insert_V,zero_mul,zero_sub,Polynomial.eval_neg,hv]
 ring
theorem residual_root(h:Ready (A.move P)){u:Polynomial L}
  (hs:sample u z P=0)(hm:¬A.hit u z):
  (top (A.move P)).eval z*(u.eval A.α-A.c z)=(line (A.move P)).eval z:=by
 have hh:=value h u z
 rw[hs,Polynomial.eval_zero,eq_comm] at hh
 exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hm)))
theorem first_coefficient(h:Ready P)(u v:Polynomial L)(z:L):
  (insert u v z P).coeff 1 =
   (lower P z u).coeff 1+(small P z u).eval 0 +
    (u.eval 0)^2*((line P).eval z+(turn P).eval z*u.eval 0)*v.eval 0:=by
 obtain⟨Q,hQ⟩:=h.form
 rw[hQ,Polynomial.coeff_add,Polynomial.coeff_add,Polynomial.coeff_X_mul,
  Polynomial.coeff_X_pow_mul',Polynomial.coeff_zero_eq_eval_zero]
 simp[ramp,add_assoc]
end
end Flank
end
/- QuartzAxisFlankBias -/
section
namespace Root
variable{P:Panel}{z:L}(W:Root P z)
open Flank
theorem read_at{A:Frame}(h:Ready (A.move P)):
  (W.read (negBias P)).eval A.α =
   24*(-W.N.eval A.α-A.c z*W.Q.eval A.α)^3*
    ((Flank.line (A.move P)).eval z*W.Q.eval A.α -
    (top (A.move P)).eval z*(-W.N.eval A.α-A.c z*W.Q.eval A.α)):=by
 change Polynomial.evalRingHom A.α _=_
 rw[read,blend_map]
 simp only[Polynomial.coe_evalRingHom,Polynomial.eval_neg]
 have ht (u:L):=neg_value h u z
 have h₀:=ht 0
 have h₁:=ht 1
 have h₂:=ht 2
 have h₃:=ht 3
 have h₄:=ht 4
 rw[map_zero] at h₀
 rw[map_one] at h₁
 rw[map_ofNat] at h₂ h₃ h₄
 rw[h₀,h₁,h₂,h₃,h₄]
 exact blend_line _ _ _ _ _
theorem at_flow{A:Frame}(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (ht:xVar^4∣A.shift P)(h:Ready (A.move P))(hf:W.flow=0):
  W.Good A∨(Flank.line (A.move P)).eval z*W.Q.eval A.α =
   (top (A.move P)).eval z*(-W.N.eval A.α-A.c z*W.Q.eval A.α):=by
 have h₀:W.I₀.eval A.α=0:=Polynomial.dvd_iff_isRoot.mp (W.vertical A hu hv ht)
 have he:=congrArg (Polynomial.eval A.α) (W.read_flow hu hv hf)
 have h₆:(6:L)≠0:=by
  change ((6:ℕ):L)≠0
  rw[Ne,CharP.cast_eq_zero_iff L K1.p]
  decide
 have h₂₄:(24:L)≠0:=by
  change ((24:ℕ):L)≠0
  rw[Ne,CharP.cast_eq_zero_iff L K1.p]
  decide
 rw[Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_mul,h₀,zero_mul,mul_zero,
  ←show Polynomial.C (6:L)=6 from map_ofNat _ _,Polynomial.eval_C,W.read_at h,eq_comm] at he
 by_cases hg:W.Good A
 · exact Or.inl hg
 have hn: -W.N.eval A.α-A.c z*W.Q.eval A.α≠0:=by
  unfold Good adjust at hg
  rw[Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,mul_comm] at hg
  rw[←neg_add']
  exact neg_ne_zero.mpr hg
 exact Or.inr (sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left h₆)).resolve_left
  (mul_ne_zero h₂₄ (pow_ne_zero _ hn))))
end Root
end
section
open Apex
namespace Flank
variable{P:Panel}{z:L}{A:Frame}
/- QuartzAxisFlankSlope -/
section
open Germ Sheet
theorem slope_as_sub(hv:degreeOf 1 P≤1)(u:Polynomial L)(z:L):
  sample u z (slope P)=insert u 1 z P-insert u 0 z P:=by
 rw[P.as_sum,slope,map_sum,map_sum,map_sum,map_sum,←sum_sub_distrib]
 refine sum_congr rfl fun d hd=> ?_
 have h:=degreeOf_le_iff.mp hv d hd
 rw[pderiv_monomial,sample,insert_monomial,insert_monomial,insert_monomial]
 rcases show d 1=0∨d 1=1 by omega with he|he<;>simp[he]
theorem slope_derivative(h:Ready (A.move P))(u:Polynomial L)(z:L):
  (sample u z (slope P)).derivative.eval A.α =
   (u.eval A.α-A.c z)^2*((line (A.move P)).eval z +
    (turn (A.move P)).eval z*(u.eval A.α-A.c z)):=by
 rw[←taylor_0,Polynomial.taylor_derivative,←moved,←slope_move,Rigid.deriv₁,
  slope_as_sub h.slope,Polynomial.coeff_sub,first_coefficient h,first_coefficient h,
  Polynomial.eval_one,Polynomial.eval_zero,delta_zero]
 ring
theorem tip_as_sub(W:Root P z)(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (u:Polynomial L):
  sample u z (tip P)=sample (u+1) z (slope P)+sample (u-1) z (slope P) -
   2*sample u z (slope P):=by
 apply mul_left_cancel₀ Root.six_ne
 rw[W.line hu hv]
 unfold Root.adjust
 linear_combination -(W.cubic_eq hu hv (u+1))-(W.cubic_eq hu hv (u-1)) +
  2*(W.cubic_eq hu hv u)
theorem tip_derivative(W:Root P z)(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (h:Ready (A.move P))(u:Polynomial L):
  (sample u z (tip P)).derivative.eval A.α =
   2*(line (A.move P)).eval z+6*(turn (A.move P)).eval z*(u.eval A.α-A.c z):=by
 rw[tip_as_sub W hu hv,two_mul,Polynomial.derivative_sub,Polynomial.derivative_add,
  Polynomial.derivative_add,Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_add,
  slope_derivative h,slope_derivative h,slope_derivative h,
  Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_one]
 ring
theorem overlap(W:Root P z)(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (ht:xVar^4∣A.shift P)(h:Ready (A.move P))
  {u:Polynomial L}(he:(W.adjust u).eval A.α=0):
  (line (A.move P)).eval z+3*(turn (A.move P)).eval z*(u.eval A.α-A.c z)=0:=by
 have hr:W.R.eval A.α=0:=Polynomial.dvd_iff_isRoot.mp (W.trace₄ A hu hv ht)
 have hh:=tip_derivative W hu hv h u
 rw[W.line hu hv,Polynomial.derivative_mul,Polynomial.eval_add,Polynomial.eval_mul,
  Polynomial.eval_mul,hr,he,mul_zero,zero_mul,add_zero] at hh
 apply mul_left_cancel₀ Rigid.double_nz
 linear_combination -hh
end
/- QuartzAxisFlankMiss -/
section
theorem miss_contact(W:Root P z)(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (ht:xVar^4∣A.shift P)(h:Ready (A.move P))(hf:W.flow=0)
  {u:Polynomial L}(hs:sample u z P=0)(hm:¬ A.hit u z)
  (hn:(line (A.move P)).eval z≠0):
  (W.adjust u).eval A.α=0∧W.Q.eval A.α≠0:=by
 have hl:=residual_root h hs hm
 have hne:=left_ne_zero_of_mul (hl.trans_ne hn)
 rcases W.at_flow hu hv ht h hf with he|he
 · have hh:=overlap W hu hv ht h (u:=Polynomial.C (A.c z)) he
   rw[Polynomial.eval_C,sub_self,mul_zero,add_zero] at hh
   exact(hn hh).elim
 have ha:(W.adjust u).eval A.α=0:=by
  apply mul_left_cancel₀ hne
  rw[Root.adjust,Polynomial.eval_add,Polynomial.eval_mul]
  linear_combination he+W.Q.eval A.α*hl
 refine⟨ha,?_⟩
 intro hz
 rw[Root.adjust,Polynomial.eval_add,Polynomial.eval_mul,hz,zero_mul,add_zero] at ha
 exact Polynomial.not_isUnit_X_sub_C _ (W.primitive
  (Polynomial.dvd_iff_isRoot.mpr hz) (Polynomial.dvd_iff_isRoot.mpr ha))
theorem miss_factor(h:Ready (A.move P)){u:Polynomial L}
  (hs:sample u z P=0)(hm:¬ A.hit u z)
  (hn:(line (A.move P)).eval z≠0)
  (hl:(line (A.move P)).eval z+3*(turn (A.move P)).eval z*(u.eval A.α-A.c z)=0):
  (top (A.move P)).eval z= -(3*(turn (A.move P)).eval z):=by
 have h₁:=residual_root h hs hm
 have h₂:=right_ne_zero_of_mul (h₁.trans_ne hn)
 apply mul_right_cancel₀ h₂
 linear_combination h₁+hl
end
section
variable{u v d:Polynomial L}{n:ℕ}
/- QuartzAxisFlankDiff -/
section
theorem sub_product{a b c e:Polynomial L}(h₁:d∣a-b)(h₂:d∣c-e):
  d∣a*c-b*e:=by
 rw[show a*c-b*e=(a-b)*c+b*(c-e) by ring]
 exact dvd_add (dvd_mul_of_dvd_left h₁ _) (dvd_mul_of_dvd_right h₂ _)
theorem sample_congr(hu:d∣u-v)(hv:d∣u.derivative-v.derivative)
  (Q:Panel)(z:L):
  d∣sample u z Q-sample v z Q:=by
 induction Q using MvPolynomial.induction_on with
 | C a=>rw[sample,sample,insert_C,insert_C,sub_self];exact dvd_zero _
 | add P Q hP hQ=>
  rw[map_add,map_add,add_sub_add_comm]
  exact dvd_add hP hQ
 | mul_X P i hP=>
  rw[map_mul,map_mul]
  apply sub_product hP
  fin_cases i
  · change d∣sample u z uVar-sample v z uVar
    rw[sample,sample,insert_U,insert_U]
    exact hu
  · change d∣sample u z vVar-sample v z vVar
    rw[sample,sample,insert_V,insert_V]
    exact hv
  · change d∣sample u z xVar-sample v z xVar
    rw[sample,sample,insert_X,insert_X,sub_self]
    exact dvd_zero _
  · change d∣sample u z zVar-sample v z zVar
    rw[sample,sample,insert_Z,insert_Z,sub_self]
    exact dvd_zero _
theorem small_congr(hu:d∣u-v)(P:Panel)(z:L):
  d∣small P z u-small P z v:=by
 unfold small
 rw[add_sub_add_comm,add_sub_add_comm]
 have hp (a:Polynomial L) (i:ℕ):d∣a*u^i-a*v^i:=by
  rw[←mul_sub]
  exact dvd_mul_of_dvd_right (hu.trans (sub_dvd_pow_sub_pow ..)) _
 exact dvd_add (dvd_add (hp ..) (hp ..)) (hp ..)
theorem ramp_congr(hu:d∣u-v)(P:Panel)(z:L):
  d∣ramp P z u-ramp P z v:=by
 unfold ramp
 apply sub_product (hu.trans (sub_dvd_pow_sub_pow ..))
 rw[add_sub_add_left_eq_sub,←mul_sub]
 exact dvd_mul_of_dvd_right hu _
def difference(P:Panel)(z:L)(u v:Polynomial L):=
 u^3*Polynomial.C ((top P).eval z) +
  (u^2+u*v+v^2)*(Polynomial.C ((top P).eval z)*v-Polynomial.C ((line P).eval z))
theorem lower_diff(P:Panel)(z:L)(u v:Polynomial L):
  lower P z u-lower P z v=(u-v)*difference P z u v:=by
 unfold lower difference
 ring
def leading(n:ℕ)(d:Polynomial L):=
 Polynomial.C ((n:L)+1)*d+Polynomial.X*d.derivative
theorem derivative_diff(hu:u-v=Polynomial.X^(n+1)*d):
  u.derivative-v.derivative=Polynomial.X^n*leading n d:=by
 rw[←Polynomial.derivative_sub,hu,Polynomial.derivative_mul,
  Polynomial.derivative_pow_succ,Polynomial.derivative_X,pow_succ]
 unfold leading
 ring
end
/- QuartzAxisFlankOrder -/
section
theorem principal(h:Ready P)(hu:u-v=Polynomial.X^(n+1)*d)
  (hs:Polynomial.X^(n+1+1)∣sample u z P)
  (ht:Polynomial.X^(n+1+1)∣sample v z P):
  Polynomial.X∣d*difference P z u v+ramp P z u*leading n d:=by
 obtain⟨Q,hQ⟩:=h.form
 have hd:Polynomial.X^(n+1)∣u-v:=⟨d,hu⟩
 have hh:=derivative_diff hu
 have hd':Polynomial.X^n∣u.derivative-v.derivative:=⟨_,hh⟩
 have hh':=sample_congr ((pow_dvd_pow _ (Nat.le_succ _)).trans hd) hd' Q z
 have h₁:Polynomial.X^(n+1+1)∣Polynomial.X *
   ((small P z u-small P z v)+(ramp P z u-ramp P z v)*v.derivative):=by
  rw[pow_succ']
  exact mul_dvd_mul dvd_rfl (dvd_add (small_congr hd ..)
   (dvd_mul_of_dvd_left (ramp_congr hd ..) _))
 have h₂:Polynomial.X^(n+1+1)∣Polynomial.X^2*(sample u z Q-sample v z Q):=by
  rw[show n+1+1=2+n by omega,pow_add]
  exact mul_dvd_mul dvd_rfl hh'
 have h₃:=dvd_sub (dvd_sub (dvd_sub hs ht) h₁) h₂
 have he:(sample u z P-sample v z P -
   Polynomial.X*((small P z u-small P z v)+(ramp P z u-ramp P z v)*v.derivative)) -
   Polynomial.X^2*(sample u z Q-sample v z Q) =
   Polynomial.X^(n+1)*(d*difference P z u v+ramp P z u*leading n d):=by
  simp only[sample]
  rw[hQ u u.derivative,hQ v v.derivative]
  rw[pow_succ]
  linear_combination lower_diff P z u v+difference P z u v*hu +
   Polynomial.X*ramp P z u*hh
 rw[he,pow_succ _ (n+1)] at h₃
 exact(mul_dvd_mul_iff_left (pow_ne_zero _ Polynomial.X_ne_zero)).mp h₃
end
/- QuartzAxisFlankSolve -/
section
theorem obstruction(h:Ready P)(hu:u-v=Polynomial.X^(n+1)*d)
  (hs:Polynomial.X^(n+1+1)∣sample u z P)
  (ht:Polynomial.X^(n+1+1)∣sample v z P)
  (hy:u.eval 0≠0)(hd:d.eval 0≠0)
  (hl:(top P).eval z*u.eval 0=(line P).eval z):
  u.eval 0*(top P).eval z+((line P).eval z+(turn P).eval z*u.eval 0)*
   ((n:L)+1)=0:=by
 have he:u.eval 0=v.eval 0:=by
  have ht:=congrArg (Polynomial.eval 0) hu
  apply sub_eq_zero.mp
  simpa using ht
 have hh:=Polynomial.X_dvd_iff.mp (principal h hu hs ht)
 rw[Polynomial.coeff_zero_eq_eval_zero] at hh
 simp only[difference,ramp,leading,Polynomial.eval_add,Polynomial.eval_mul,
  Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_C,Polynomial.eval_X,←he,
  hl,sub_self,mul_zero,zero_mul,add_zero] at hh
 apply mul_left_cancel₀ (mul_ne_zero hd (pow_ne_zero 2 hy))
 linear_combination hh
theorem conflict(h:Ready P)(hu:u-v=Polynomial.X^(n+1)*d)
  (hs:Polynomial.X^(n+1+1)∣sample u z P)
  (ht:Polynomial.X^(n+1+1)∣sample v z P)
  (hy:u.eval 0≠0)(hd:d.eval 0≠0)
  (hl:(top P).eval z*u.eval 0=(line P).eval z)
  (ha:(line P).eval z+3*(turn P).eval z*u.eval 0=0)
  (hn:(line P).eval z≠0)(hp:2*n+5<K1.p):False:=by
 have he:=obstruction h hu hs ht hy hd hl
 have hc:((2*n+5:ℕ):L)≠0:=by
  rw[Ne,CharP.cast_eq_zero_iff L K1.p]
  exact Nat.not_dvd_of_pos_of_lt (by omega) hp
 apply mul_ne_zero hc hn
 push_cast
 linear_combination 3*he-3*hl-((n:L)+1)*ha
end
end
end Flank
end
namespace Root
variable{P:Panel}{z:L}(W:Root P z)
open Flank Germ Sheet
/- QuartzAxisOrderCompare -/
section
theorem strict_degree{u:Polynomial L}(hu:u.natDegree≤d₀)
  (hn:W.adjust u≠0)(α:L):
  Polynomial.rootMultiplicity α (W.adjust u)≤d₀+(ht P-4*d₀):=by
 have hh:=Polynomial.natDegree_le_of_dvd (Polynomial.pow_rootMultiplicity_dvd _ α) hn
 rw[Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one] at hh
 have hq:=W.degQ
 have hd:=W.degN
 exact hh.trans (Polynomial.natDegree_add_le_of_degree_le (by omega)
  (Polynomial.natDegree_mul_le.trans (by omega)))
theorem translate{u:Polynomial L}{α:L}{n:ℕ}
  (hd:(Polynomial.X-Polynomial.C α)^n∣u):
  Polynomial.X^n∣Polynomial.taylor α u:=by
 obtain⟨v,rfl⟩:=hd
 rw[Polynomial.taylor_mul,Polynomial.taylor_pow,Polynomial.taylor_X_sub_C]
 exact dvd_mul_right ..
theorem compare{A:Frame}{u v:Polynomial L}{n:ℕ}
  (hq:W.Q.eval A.α≠0)(hn:W.adjust u≠0)
  (hh:Polynomial.rootMultiplicity A.α (W.adjust u)=n)
  (hv:(Polynomial.X-Polynomial.C A.α)^(n+1)∣W.adjust v):
  ∃d:Polynomial L,delta A u z-delta A v z=Polynomial.X^n*d∧d.eval 0≠0:=by
 let T:=Polynomial.X-Polynomial.C A.α
 have hu:T^n∣W.adjust u:=(Polynomial.le_rootMultiplicity_iff hn).mp hh.ge
 have hm:W.adjust u-W.adjust v=W.Q*(u-v):=by
  unfold adjust
  ring
 have he:delta A u z-delta A v z=Polynomial.taylor A.α (u-v):=by
  rw[delta,delta,sub_sub_sub_cancel_right,map_sub]
 have hc:IsCoprime T W.Q:=(Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
  fun hd=>hq (Polynomial.dvd_iff_isRoot.mp hd)
 have hd:=dvd_sub hu ((pow_dvd_pow _ (Nat.le_succ _)).trans hv)
 rw[hm] at hd
 obtain⟨d,hd⟩:=translate (hc.pow_left.dvd_of_dvd_mul_left hd)
 refine⟨d,he.trans hd,?_⟩
 intro hz
 have hj:Polynomial.X∣d:=Polynomial.X_dvd_iff.mpr
  (by rw[Polynomial.coeff_zero_eq_eval_zero];exact hz)
 have h₁:T^(n+1)∣u-v:=by
  apply remove_taylor
  rw[hd,pow_succ]
  exact mul_dvd_mul dvd_rfl hj
 have h₂:T^(n+1)∣W.adjust u:=by
  apply(dvd_sub_left hv).mp
  rw[hm]
  exact dvd_mul_of_dvd_right h₁ _
 have h₃:=(Polynomial.le_rootMultiplicity_iff hn).mpr h₂
 omega
end
/- QuartzAxisUnique -/
section
theorem unique{A:Frame}(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (hx:ht P-4*d₀≤305835)
  (ht:xVar^4∣A.shift P)(h:Ready (A.move P))(hf:W.flow=0)
  {u:Polynomial L}(hd:u.natDegree≤d₀)(hs:sample u z P=0)
  (hm:¬ A.hit u z)(hn:(Flank.line (A.move P)).eval z≠0):
  W.adjust u=0:=by
 obtain⟨hc,hq⟩:=miss_contact W hu hv ht h hf hs hm hn
 have ha:=overlap W hu hv ht h hc
 have hl:=residual_root h hs hm
 by_contra he
 have hh:1≤Polynomial.rootMultiplicity A.α (W.adjust u):=by
  rw[Polynomial.le_rootMultiplicity_iff he,pow_one]
  exact Polynomial.dvd_iff_isRoot.mpr hc
 obtain⟨n,hn'⟩:∃n,Polynomial.rootMultiplicity A.α (W.adjust u)=n+1:=
  ⟨Polynomial.rootMultiplicity A.α (W.adjust u)-1,by omega⟩
 obtain⟨v,hv',ht'⟩:=W.lift_flow hq hu hv hf (n+1+1)
 obtain⟨d,hδ,hd'⟩:=W.compare (A:=A) hq he hn' hv'
 refine conflict h hδ ?_ ?_ ?_ hd' ?_ ?_ hn ?_
 · rw[moved,hs,map_zero]
   exact dvd_zero _
 · rw[moved]
   exact translate ht'
 · rw[delta_zero]
   exact sub_ne_zero.mpr hm
 · rw[delta_zero]
   exact hl
 · rw[delta_zero]
   exact ha
 · have hn'':=W.strict_degree hd he A.α
   change _<2130706433
   unfold d₀ at *
   omega
theorem same{A:Frame}(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (hx:ht P-4*d₀≤305835)(ht:xVar^4∣A.shift P)
  (h:Ready (A.move P))(hf:W.flow=0)
  {u:Polynomial L}(hd:u.natDegree≤d₀)(hs:sample u z P=0)
  (hm:¬ A.hit u z)(hn:(Flank.line (A.move P)).eval z≠0):
  sample u z (tip P)=0:=by
 rw[W.line hu hv,W.unique hu hv hx ht h hf hd hs hm hn,mul_zero]
end
end Root
namespace Forced
open Plate
variable{A:I→Frame}{P:Panel}{q:I→ℕ}
 {f:K→ Polynomial L}{Γ:Finset K}{E:ℕ}
/- QuartzAxisFrequent -/
section
theorem large(hg:GridData A f Γ)(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (hb:degreeOf 0 (slope P)=3)(he:degreeOf 3 P≤E)
  (hE:2130706434≤E):
  ∃Δ⊆Γ,Γ.card≤Δ.card+500*E ∧
   ∀z∈Δ,sample 0 (label z) (crown P)≠0∧sample (f z) (label z) (tip P)≠0:=by
 let Q:=crown P*tip P
 let Δ:=Γ.filter fun z=> ¬ sample (f z) (label z) Q=0
 let Ω:=Γ.filter fun z=>sample (f z) (label z) Q=0
 have hs:Ω⊆Γ:=filter_subset ..
 have hsize:Ω.card+Δ.card=Γ.card:=card_filter_add_card_filter_not _
 have ht:tip P≠0:=fun hz=>crown_ne hb (by rw[crown,hz,map_zero])
 have h₀:degreeOf 0 Q≤2:=by
  refine(degreeOf_mul_le ..).trans ?_
  have hh:=(degree0 _).trans (crown_fixed hu).le
  have h₁:=tip_exact hu hb
  omega
 have h₁:degreeOf 1 Q=0:=by
  apply Nat.eq_zero_of_le_zero
  refine(degreeOf_mul_le ..).trans ?_
  have hh:=(degree1 _).trans (crown_fixed hu).le
  rw[tip_low hv]
  omega
 have h₂:degreeOf 3 Q≤2*E:=by
  have hh:=crown_seed P
  have hn:degreeOf 3 (tip P)≤E:=(degreeOf_pderiv_le ..).trans
   ((degreeOf_pderiv_le ..).trans ((slope_seed P).trans he))
  exact(degreeOf_mul_le ..).trans (by omega)
 have hc:=hg.values hs (mul_ne_zero (crown_ne hb) ht) h₁ h₀ h₂
  Dp Dp (fun _ h=>(mem_filter.mp h).2)
 refine⟨Δ,filter_subset ..,by omega,?_⟩
 intro z hz
 have ha:=(mem_filter.mp hz).2
 change sample (f z) (label z) (crown P*tip P)≠0 at ha
 rw[map_mul,sample_fixed (crown_fixed hu) (f z) 0] at ha
 exact⟨left_ne_zero_of_mul ha,right_ne_zero_of_mul ha⟩
open Flank
theorem line_at{Δ:Finset K}(P:Panel)(hu:jdeg P≤4)
  (he:degreeOf 3 P+4≤E)(hf:Solves f Δ P)
  (i:I)(h:Ready ((A i).move P))
  (hh:2*E<(Δ.filter fun z=> ¬(A i).hit (f z) (label z)).card):
  ∃z∈Δ, ¬(A i).hit (f z) (label z) ∧
   (Flank.line ((A i).move P)).eval (label z)≠0:=by
 by_contra! hn
 have hd:=((A i).move_seed P).trans ((Nat.add_le_add_left hu _).trans he)
 have hl (Q:Polynomial L) (hne:Q≠0) (hq:Q.natDegree≤degreeOf 3 ((A i).move P))
   (hz:∀z∈Δ, ¬(A i).hit (f z) (label z)→Q.eval (label z)=0):False:=by
  refine hh.not_ge ((Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hne
   label.injective.injOn ?_).trans (hq.trans (hd.trans (by omega))))
  intro z hz'
  obtain⟨h₀,h₁⟩:=mem_filter.mp hz'
  exact hz z h₀ h₁
 rcases h.nonempty with hc|hc
 · exact hl _ hc (Apex.face_degree ..) hn
 refine hl _ hc (Apex.face_degree ..) ?_
 intro z hz hm
 have hh:=residual_root h (hf z hz) hm
 rw[hn z hz hm] at hh
 exact(mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hm)
end
/- QuartzAxisActive -/
section
theorem active(hg:GridData A f Γ)(hh:Exact A P q)(hi:Irreducible P)
  (hu:jdeg P=4)(hv:degreeOf 1 P=1)(hb:degreeOf 0 (slope P)=3)
  (he:degreeOf 3 P+4≤E)(hE:2130706434≤E)(hf:Solves f Γ P)
  (ht:d₀+3*(Pressure.ht P-4*d₀)<cnt q 3+cnt q 5+cnt q 4+cnt q 4)
  (hc:204896*1476+2052*min (Pressure.ht P-4*d₀) 268700 <
   cnt q 3*1476+cnt q 4*1452+cnt q 5*1428)
  (hx:cnt q 4≤Pressure.ht P-4*d₀)(hm:Frequent A f Γ q E):
  ∃(z:K) (_:z∈Γ) (W:Root P (label z)),
   W.I₀≠0∧W.flow≠0∧sample (f z) (label z) (tip P)≠0:=by
 obtain⟨Δ,hΔ,hsize,hlarge⟩:=large hg hu.le hv.le hb (show degreeOf 3 P≤E by omega) hE
 obtain⟨i,h₄,hm⟩:=hm Δ hΔ hsize
 have hlim:Pressure.ht P-4*d₀≤305835:=by
  have ht₁:=cnt_le q 3
  have ht₂:=cnt_le q 4
  have ht₃:=cnt_le q 5
  unfold sites d₀ at *
  omega
 have hd:=(pow_dvd_pow _ h₄).trans (hh.vanish i)
 have hr:=Flank.ready hi hu.le hv hd
 obtain⟨z,hz,hmiss,hline⟩:=line_at P hu.le he (fun z hz=>hf z (hΔ hz)) i hr hm
 obtain⟨hcrown,htip⟩:=hlarge z hz
 obtain⟨W⟩:=obtain_root hcrown
 have hflow:W.flow≠0:=fun h0=>htip (W.same hu.le hv.le hlim hd hr h0
  (hg.degree z (hΔ hz)) (hf z (hΔ hz)) hmiss hline)
 refine⟨z,hΔ hz,W,?_,hflow,htip⟩
 intro h0
 have hn:sample 0 (label z) (erase P (negBias P))≠0:=by
  intro hn
  exact hflow (by rw[Root.flow,h0,hn,zero_mul,mul_zero,mul_zero,sub_zero])
 have hk:cnt q 5≤cnt q 4:=
  card_le_card fun i hil=>mem_filter.mpr ⟨mem_univ _,
   (show 4≤5 by decide).trans (mem_filter.mp hil).2⟩
 exact hc.not_ge (bias_cut hk hx ht (W.bias_index hh hg.injective hu hv.le h0 hn))
theorem pressure(hg:GridData A f Γ)(hh:Exact A P q)(hi:Irreducible P)
  (hu:jdeg P=4)(hv:degreeOf 1 P=1)(hb:degreeOf 0 (slope P)=3)
  (he:degreeOf 3 P+4≤E)(hE:2130706434≤E)(hf:Solves f Γ P)
  (hq:∀i,q i≤5)
  (ht:d₀+3*(Pressure.ht P-4*d₀)<cnt q 3+cnt q 5+cnt q 4+cnt q 4)
  (hc:204896*1476+2052*min (Pressure.ht P-4*d₀) 268700 <
   cnt q 3*1476+cnt q 4*1452+cnt q 5*1428)
  (hl:5903≤cnt q 4)(hx:cnt q 4≤Pressure.ht P-4*d₀)
  (hz:∃(z:L)(W:Root P z),W.I₀≠0):
  Γ.card≤391972*E ∨
   2*cnt q 3+cnt q 4+3*cnt q 5≤3*d₀+3*(Pressure.ht P-4*d₀) ∧
   3*cnt q 3+cnt q 4+4*cnt q 5≤4*d₀+5*(Pressure.ht P-4*d₀) ∧
   32000<Pressure.ht P-4*d₀∧Frequent A f Γ q E:=by
 rcases price_or_frequent hg hh hi hu hv (show degreeOf 3 P≤E by omega) hE hq hf hl hx hz
  with hp|⟨ha,hm⟩
 · exact Or.inl hp
 obtain⟨z,hz,W,hW,hf',_⟩:=active hg hh hi hu hv hb he hE hf ht hc hx hm
 have hs:=W.flow_index hh hg.injective hu hv.le hf'
 have hk:cnt q 5≤cnt q 4:=
  card_le_card fun i hil=>mem_filter.mpr ⟨mem_univ _,
   (show 4≤5 by decide).trans (mem_filter.mp hil).2⟩
 exact Or.inr ⟨ha,hs,flow_limit hk hx hc hs,hm⟩
end
end Forced
end Axis
section
open Module
namespace Congruence
variable{P Q F G B R:Panel}{d:Exp}{i:Fin 4}{k n a:ℕ}
/- QuartzCongruence -/
section
def mask(f:ℕ→ Panel):Panel →ₗ[L] Panel:=
 (MvPolynomial.basisMonomials (Fin 4) L).constr L (fun d=>f (d 0)*monomial d 1)
theorem mask_one(f:ℕ→ Panel)(d:Exp):
  mask f (monomial d 1)=f (d 0)*monomial d 1:=by
 simpa only[mask,coe_basisMonomials] using
  (MvPolynomial.basisMonomials (Fin 4) L).constr_basis L
   (fun d=>f (d 0)*monomial d 1) d
theorem mask_mono(f:ℕ→ Panel)(d:Exp)(a:L):
  mask f (monomial d a)=f (d 0)*monomial d a:=by
 have he:monomial d a=a•(monomial d 1:Panel):=by
  rw[smul_monomial,smul_eq_mul,mul_one]
 rw[he,map_smul,mask_one,mul_smul_comm]
theorem mask_sum(f:ℕ→ Panel)(P:Panel):
  mask f P= ∑d∈P.support,f (d 0)*monomial d (P.coeff d):=by
 conv_lhs=>rw[P.as_sum,map_sum]
 exact sum_congr rfl fun d _=>mask_mono ..
theorem mask_mul_mono(f:ℕ→ Panel)(hd:d 0=0)(a:L)(P:Panel):
  mask f (monomial d a*P)=monomial d a*mask f P:=by
 rw[P.as_sum,mul_sum,map_sum,map_sum,mul_sum]
 refine sum_congr rfl fun e _=> ?_
 rw[monomial_mul_monomial,mask_mono,mask_mono,Finsupp.add_apply,hd,zero_add,mul_left_comm,monomial_mul_monomial]
theorem mask_mul(f:ℕ→ Panel)(h:degreeOf 0 G=0)(P:Panel):
  mask f (G*P)=G*mask f P:=by
 rw[G.as_sum,sum_mul,map_sum,sum_mul]
 exact sum_congr rfl fun d hd=>mask_mul_mono f
  (Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 0 hd).trans h.le)) _ _
def changeU(U:Panel):Panel →ₐ[L] Panel:=bind₁ ![U,vVar,xVar,zVar]
theorem change_mono(U:Panel)(d:Exp)(a:L):
  changeU U (monomial d a)=MvPolynomial.C a *
   (U^(d 0)*vVar^(d 1)*xVar^(d 2)*zVar^(d 3)):=by
 exact subst_monomial ![U,vVar,xVar,zVar] d a
theorem change_fixed(U:Panel)(h:degreeOf 0 P=0):changeU U P=P:=by
 rw[P.as_sum,map_sum]
 refine sum_congr rfl fun d hd=> ?_
 have h₀:=Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 0 hd).trans h.le)
 rw[change_mono,monomial4,h₀]
 ring
theorem change_back(h:degreeOf 0 R=0)(P:Panel):
  changeU (uVar-R) (changeU (uVar+R) P)=P:=by
 have hu:changeU (uVar-R) uVar=uVar-R:=bind₁_X_right ..
 have hv:changeU (uVar-R) vVar=vVar:=bind₁_X_right ..
 have hx:changeU (uVar-R) xVar=xVar:=bind₁_X_right ..
 have hz:changeU (uVar-R) zVar=zVar:=bind₁_X_right ..
 rw[P.as_sum,map_sum,map_sum]
 refine sum_congr rfl fun d _=> ?_
 rw[change_mono,map_mul,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,
  map_add,change_fixed _ h,hu,hv,hx,hz,sub_add_cancel,monomial4]
 have hc:changeU (uVar-R) (MvPolynomial.C (P.coeff d)) =
    MvPolynomial.C (P.coeff d):=bind₁_C_right ..
 rw[hc]
end
/- QuartzCongruencePad -/
section
def pad(F:Panel)(k:ℕ):=mask (fun i=>F^(k-i))
def inflate(F:Panel):=changeU (F*uVar)
theorem inflate_mono(F:Panel)(d:Exp)(a:L):
  inflate F (monomial d a)=F^(d 0)*monomial d a:=by
 rw[inflate,change_mono,monomial4,mul_pow]
 ring
theorem pad_mono(F:Panel)(k:ℕ)(d:Exp)(a:L):
  pad F k (monomial d a)=F^(k-d 0)*monomial d a:=mask_mono ..
theorem degree_free(h:degreeOf 0 F=0)(n:ℕ):degreeOf 0 (F^n)=0:=
 Nat.eq_zero_of_le_zero ((degreeOf_pow_le ..).trans (by rw[h,mul_zero]))
theorem inflate_pad(h:degreeOf 0 F=0)(hp:degreeOf 0 P≤k):
  inflate F (pad F k P)=F^k*P:=by
 rw[P.as_sum,map_sum,map_sum,mul_sum]
 refine sum_congr rfl fun d hd=> ?_
 have ha:=degreeOf_le_iff.mp hp d hd
 rw[pad_mono,map_mul,inflate_mono,←mul_assoc,inflate,change_fixed _ (degree_free h _),
  ←pow_add,Nat.sub_add_cancel ha]
theorem pad_inflate(h:degreeOf 0 F=0)(hp:degreeOf 0 P≤k):
  pad F k (inflate F P)=F^k*P:=by
 rw[P.as_sum,map_sum,map_sum,mul_sum]
 refine sum_congr rfl fun d hd=> ?_
 have ha:=degreeOf_le_iff.mp hp d hd
 rw[inflate_mono,pad,mask_mul _ (degree_free h _),mask_mono,
  ←mul_assoc,←pow_add,Nat.add_sub_of_le ha]
theorem inflate_ne(h:degreeOf 0 F=0)(hf:F≠0)(hp:P≠0):
  inflate F P≠0:=by
 intro he
 have hh:=pad_inflate h (P:=P) le_rfl
 rw[he,map_zero] at hh
 exact mul_ne_zero (pow_ne_zero _ hf) hp hh.symm
theorem pad_ne(h:degreeOf 0 F=0)(hf:F≠0)(hp:P≠0)
  (hk:degreeOf 0 P≤k):pad F k P≠0:=by
 intro he
 have hh:=inflate_pad h hk
 rw[he,map_zero] at hh
 exact mul_ne_zero (pow_ne_zero _ hf) hp hh.symm
theorem monomial_degree(i:Fin 4)(d:Exp)(a:L):degreeOf i (monomial d a)≤d i:=by
 refine degreeOf_le_iff.mpr fun e he=> ?_
 rw[support_monomial] at he
 split at he
 · exact(notMem_empty _ he).elim
 · rw[mem_singleton.mp he]
theorem degree_pad(h:degreeOf i F=0)(P:Panel)(k:ℕ):
  degreeOf i (pad F k P)≤degreeOf i P:=by
 rw[pad,mask_sum]
 refine(degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr ?_)
 intro d hd
 refine(degreeOf_mul_le ..).trans (Nat.add_le_add (degreeOf_pow_le ..)
  (monomial_degree ..) |>.trans ?_)
 rw[h,mul_zero,zero_add]
 exact le_degreeOf_of_mem_support i hd
theorem degree_change(hr:degreeOf i R=0)(P:Panel):
  degreeOf i (changeU (uVar+R) P)≤degreeOf i P:=by
 rw[←weightedTotalDegree_piSingle,←weightedTotalDegree_piSingle]
 apply wt_subst
 intro d hd
 have hu:weightedTotalDegree (Pi.single i 1) (uVar+R) ≤
   (Pi.single i 1:Fin 4→ℕ) 0:=by
  refine(wt_add ..).trans ?_
  rw[weightedTotalDegree_piSingle,weightedTotalDegree_piSingle,hr,max_eq_left (Nat.zero_le _),
   ←weightedTotalDegree_piSingle,wt_var]
 refine(Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
  (Nat.mul_le_mul_left _ hu)
  (Nat.mul_le_mul_left _ (le_of_eq (wt_var _ 1))))
  (Nat.mul_le_mul_left _ (le_of_eq (wt_var _ 2))))
  (Nat.mul_le_mul_left _ (le_of_eq (wt_var _ 3)))).trans ?_
 rw[←exp_weight]
 exact Finset.le_sup hd
end
/- QuartzCongruenceCatch -/
section
def transform(B R:Panel)(k:ℕ):Panel →ₗ[L] Panel:=
 (changeU (uVar+R)).toLinearMap.comp (pad B k)
theorem degree_transform(hb:degreeOf i B=0)(hr:degreeOf i R=0)
  (k:ℕ)(P:Panel):degreeOf i (transform B R k P)≤degreeOf i P:=
 (degree_change hr _).trans (degree_pad hb P k)
theorem catch_common{J:Panel}(hf:F≠0)(h₀:degreeOf 0 F=0)
  (hb:degreeOf 0 B=0)(hr:degreeOf 0 R=0)
  (hu:degreeOf 0 P≤k)
  (hc:IsRelPrime F B)(hp:IsRelPrime F P)(hj:J∣F^n)
  (hd:J∣inflate F (transform B R k P)):
  J∣F^k:=by
 have hj':degreeOf 0 J=0:=Nat.eq_zero_of_le_zero ((deg_dvd 0 hj
  (pow_ne_zero n hf)).trans (degree_free h₀ n).le)
 have hh:J∣F^k*transform B R k P:=by
  rw[←pad_inflate h₀ ((degree_transform hb hr k P).trans hu)]
  obtain⟨Q,hQ⟩:=hd
  rw[hQ,pad,mask_mul _ hj']
  exact dvd_mul_right ..
 have ht:=map_dvd (changeU (uVar-R)) hh
 change changeU (uVar-R) J∣changeU (uVar-R)
  (F^k*changeU (uVar+R) (pad B k P)) at ht
 rw[change_fixed _ hj',map_mul,map_pow,change_fixed _ h₀,change_back hr] at ht
 have ha:=map_dvd (inflate B) ht
 rw[map_mul,map_pow,inflate_pad hb hu] at ha
 unfold inflate at ha
 rw[change_fixed _ hj',change_fixed _ h₀] at ha
 have he:IsRelPrime (F^n) (B^k*P):=(hc.pow_right.mul_right hp).pow_left
 exact(he.of_dvd_left hj).dvd_of_dvd_mul_right ha
theorem catch_product(hf:F≠0)(h₀:degreeOf 0 F=0)
  (hb:degreeOf 0 B=0)(hr:degreeOf 0 R=0)(hu:degreeOf 0 P≤k)
  (hc:IsRelPrime F B)(hp:IsRelPrime F P)(hk:k≤n)
  (hd:F^n∣inflate F (transform B R k P*Q)):
  F^(n-k)∣inflate F Q:=by
 rw[map_mul] at hd
 obtain⟨J,M,hj,hm,he⟩:=exists_dvd_and_dvd_of_dvd_mul hd
 have hh:J∣F^n:=by rw[he];exact dvd_mul_right ..
 have hd':=mul_dvd_mul (catch_common hf h₀ hb hr hu hc hp hh hj) hm
 apply(mul_dvd_mul_iff_left (pow_ne_zero k hf)).mp
 rw[←pow_add,Nat.add_sub_of_le hk,he]
 exact hd'
theorem prime_slope(hi:Irreducible P)(hv:degreeOf 1 P=1)
  (hf:F≠0)(hl:degreeOf 1 F=0):IsRelPrime F P:=by
 apply IsRelPrime.symm
 apply hi.isRelPrime_iff_not_dvd.mpr
 intro hd
 have hdeg:=deg_dvd 1 hd hf
 omega
end
end Congruence
end
end Pressure
end Quartz72
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzCongruenceSpace -/
noncomputable section
namespace Quartz72
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
namespace Pressure
open Module
namespace Congruence
variable{P Q F G B R:Panel}{d:Exp}{i:Fin 4}{k n a u w b S l:ℕ}{f:ℕ→ℕ}
section
abbrev Index(u w S:ℕ) (f:ℕ→ℕ):=
 (i:Fin u)×Fin w×Fin (f i)×Fin S
def expo(j:Index u w S f):Exp:=vector j.1 j.2.1 j.2.2.1 j.2.2.2
theorem expo_inj:Function.Injective (expo (u:=u) (w:=w) (S:=S) (f:=f)):=by
 rintro ⟨i,j,x,z⟩ ⟨i',j',x',z'⟩ he
 have hi:i=i':=Fin.ext (DFunLike.congr_fun he 0)
 subst i'
 have hj:j=j':=Fin.ext (DFunLike.congr_fun he 1)
 have hx:x=x':=Fin.ext (DFunLike.congr_fun he 2)
 have hz:z=z':=Fin.ext (DFunLike.congr_fun he 3)
 rw[hj,hx,hz]
def shelf(u w S:ℕ)(f:ℕ→ℕ):Submodule L Panel:=
 restrictSupport L (Set.range (expo:Index u w S f→Exp))
def shelfBasis(u w S:ℕ)(f:ℕ→ℕ):Basis (Index u w S f) L (shelf u w S f):=
 (basisRestrictSupport L (Set.range (expo:Index u w S f→Exp))).reindex
  (Equiv.ofInjective _ expo_inj).symm
instance (u w S:ℕ) (f:ℕ→ℕ):Module.Finite L (shelf u w S f):=
 .of_basis (shelfBasis ..)
theorem shelf_rank(u w S:ℕ)(f:ℕ→ℕ):
  finrank L (shelf u w S f)=w*S*∑i∈range u,f i:=by
 rw[finrank_eq_card_basis (shelfBasis u w S f)]
 simp only[Index,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
 rw[←Fin.sum_univ_eq_sum_range,mul_sum]
 exact sum_congr rfl fun _ _=>by ring
theorem shelf_mem:P∈shelf u w S f↔
  ∀d∈P.support,d 0<u∧d 1<w∧d 2<f (d 0)∧d 3<S:=by
 rw[shelf,mem_restrictSupport_iff]
 constructor
 · intro h d hd
   obtain⟨j,rfl⟩:=h hd
   exact⟨j.1.isLt,j.2.1.isLt,j.2.2.1.isLt,j.2.2.2.isLt⟩
 · intro h d hd
   obtain⟨hu,hw,hf,hs⟩:=h d hd
   refine⟨⟨⟨d 0,hu⟩,⟨d 1,hw⟩,⟨d 2,hf⟩,⟨d 3,hs⟩⟩,?_⟩
   exact(vector_repr d).symm
abbrev plane(u w S l:ℕ):=shelf u w S (fun _=>l)
abbrev cone(u w S a:ℕ):=shelf u w S (fun i=>a*(u-i))
abbrev reverse(u w S l a:ℕ):=shelf u w S (fun i=>l-a*(u-i))
def tri(u:ℕ):= ∑i∈range u,(u-i)
theorem plane_rank(u w S l:ℕ):finrank L (plane u w S l)=w*S*(u*l):=by
 rw[plane,shelf_rank,sum_const,smul_eq_mul,card_range]
theorem cone_rank(u w S a:ℕ):finrank L (cone u w S a)=w*S*(a*tri u):=by
 rw[cone,shelf_rank,tri,←mul_sum]
theorem reverse_rank(u w S l a:ℕ)(hl:a*u≤l):
  finrank L (reverse u w S l a)+w*S*(a*tri u)=w*S*(u*l):=by
 rw[reverse,shelf_rank,←Nat.left_distrib,tri,mul_sum,←sum_add_distrib]
 have he:(∑i∈range u,(l-a*(u-i)+a*(u-i)))=u*l:=by
  rw[sum_congr rfl (g:=fun _=>l) (fun i _=>
   Nat.sub_add_cancel ((Nat.mul_le_mul_left a (Nat.sub_le _ i)).trans hl)),
   sum_const,smul_eq_mul,card_range]
 rw[he]
end
/- QuartzCongruenceCone -/
section
theorem degree_lt(hn:P≠0)(h:∀d∈P.support,d i<k):
  degreeOf i P<k:=by
 obtain⟨d,hd⟩:=support_nonempty.mpr hn
 exact(degreeOf_lt_iff (Nat.zero_lt_of_lt (h d hd))).mpr h
theorem degree_power(hf:F≠0)(n:ℕ):
  degreeOf i (F^n)=degreeOf i F*n:=by
 induction n with
 | zero=>rw[pow_zero,degreeOf_one,mul_zero]
 | succ n ih=>
  rw[pow_succ,degreeOf_mul_eq (pow_ne_zero _ hf) hf,ih,Nat.mul_succ]
theorem cone_caps(hp:P∈cone u w S a)(hn:P≠0):
  degreeOf 0 P<u∧degreeOf 1 P<w∧degreeOf 2 P<a*u∧degreeOf 3 P<S:=by
 have h:=shelf_mem.mp hp
 refine⟨degree_lt hn (fun d hd=>(h d hd).1),degree_lt hn (fun d hd=>(h d hd).2.1),
  degree_lt hn ?_,degree_lt hn (fun d hd=>(h d hd).2.2.2)⟩
 exact fun d hd=>(h d hd).2.2.1.trans_le (Nat.mul_le_mul_left _ (Nat.sub_le ..))
theorem mono_cap(d:Exp)(a:L)(F:Panel)(n:ℕ)(i:Fin 4):
  degreeOf i (F^n*monomial d a)≤n*degreeOf i F+d i:=
 (degreeOf_mul_le ..).trans (Nat.add_le_add (degreeOf_pow_le ..) (monomial_degree ..))
theorem cone_inflate(hp:P∈cone u w S a)(hn:inflate F P≠0)
  (hf:degreeOf 2 F=a):
  degreeOf 2 (inflate F P)<a*u:=by
 refine degree_lt hn fun d hd=> ?_
 rw[P.as_sum,map_sum] at hd
 obtain⟨e,he,hde⟩:=mem_biUnion.mp (support_sum hd)
 rw[inflate_mono] at hde
 refine(le_degreeOf_of_mem_support _ hde).trans_lt ((mono_cap ..).trans_lt ?_)
 obtain⟨hu,_,hx,_⟩:=shelf_mem.mp hp e he
 rw[hf,Nat.mul_comm (e 0)]
 rw[Nat.mul_sub] at hx
 omega
theorem cone_zero(hp:P∈cone u w S a)(h:F^u∣inflate F P)
  (hf:F≠0)(h₀:degreeOf 0 F=0)(ha:degreeOf 2 F=a):P=0:=by
 by_contra hn
 have hs:=inflate_ne h₀ hf hn
 have hx:=deg_dvd 2 h hs
 rw[degree_power hf,ha] at hx
 exact(cone_inflate hp hs ha).not_ge hx
theorem pad_reverse(hp:P∈reverse u w (S-u) l a)(h₀:degreeOf 0 F=0)
  (h₁:degreeOf 1 F=0)(ha:degreeOf 2 F=a)(hz:degreeOf 3 F≤1):
  pad F u P∈plane u w S l:=by
 rw[pad,mask_sum]
 apply Submodule.sum_mem
 intro d hd
 obtain⟨hu,hw,hx,hs⟩:=shelf_mem.mp hp d hd
 refine shelf_mem.mpr fun e he=> ?_
 have ht (i:Fin 4):=(le_degreeOf_of_mem_support i he).trans
  (mono_cap d (P.coeff d) F (u-d 0) i)
 have hi:=ht 0
 have hj:=ht 1
 have hk:=ht 2
 have hr:=(ht 3).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hz) _)
 rw[h₀,mul_zero] at hi
 rw[h₁,mul_zero] at hj
 rw[ha,Nat.mul_comm] at hk
 rw[mul_one] at hr
 clear * - hu hw hx hs hi hj hk hr; omega
end
/- QuartzCongruenceReport -/
section
def ideal(F:Panel)(u:ℕ):Submodule L Panel:=
 (Ideal.span ({F^u}:Set Panel)).restrictScalars L
def cut(F:Panel)(u:ℕ):Panel →ₗ[L] Panel ⧸ ideal F u:=
 (ideal F u).mkQ.comp (inflate F).toLinearMap
theorem cut_zero:cut F u P=0↔F^u∣inflate F P:=
 (Submodule.Quotient.mk_eq_zero _).trans Ideal.mem_span_singleton
def truncate(u:ℕ):Panel →ₗ[L] Panel:=mask (fun i=>if i<u then 1 else 0)
theorem cut_truncate(F:Panel)(u:ℕ)(P:Panel):
  cut F u (truncate u P)=cut F u P:=by
 rw[P.as_sum,map_sum,map_sum,map_sum]
 refine sum_congr rfl fun d _=> ?_
 rw[truncate,mask_mono]
 split
 · rw[one_mul]
 · rename_i h
   rw[zero_mul,map_zero,eq_comm,cut_zero,inflate_mono]
   exact dvd_mul_of_dvd_left (pow_dvd_pow _ (le_of_not_gt h)) _
theorem truncate_mem(h₁:degreeOf 1 P<w)(h₂:degreeOf 2 P<l)
  (h₃:degreeOf 3 P<S)(u:ℕ):truncate u P∈plane u w S l:=by
 rw[truncate,mask_sum]
 apply Submodule.sum_mem
 intro d hd
 split
 · rename_i hu
   rw[one_mul]
   refine shelf_mem.mpr fun e he=> ?_
   have hh (i:Fin 4):=(le_degreeOf_of_mem_support i he).trans
    (monomial_degree i d (P.coeff d))
   have ht (i:Fin 4):=(hh i).trans (le_degreeOf_of_mem_support i hd)
   exact⟨(hh 0).trans_lt hu,(ht 1).trans_lt h₁,(ht 2).trans_lt h₂,(ht 3).trans_lt h₃⟩
 · rw[zero_mul]
   exact Submodule.zero_mem _
def restrictCut(F:Panel)(u w S l:ℕ):=
 (cut F u).comp (plane u w S l).subtype
abbrev report(F:Panel) (u w S l:ℕ):=LinearMap.range (restrictCut F u w S l)
theorem cut_mem(h₁:degreeOf 1 P<w)(h₂:degreeOf 2 P<l)
  (h₃:degreeOf 3 P<S)(F:Panel)(u:ℕ):
  cut F u P∈report F u w S l:=
 ⟨⟨_,truncate_mem h₁ h₂ h₃ u⟩,cut_truncate F u P⟩
theorem reverse_U(hp:P∈reverse u w S l a):degreeOf 0 P≤u:=
 degreeOf_le_iff.mpr fun d hd=>(shelf_mem.mp hp d hd).1.le
theorem reverse_lower(hf:F≠0)(h₀:degreeOf 0 F=0)
  (h₁:degreeOf 1 F=0)(ha:degreeOf 2 F=a)(hz:degreeOf 3 F≤1):
  finrank L (reverse u w (S-u) l a)≤finrank L (LinearMap.ker (restrictCut F u w S l)):=by
 let j:=((pad F u).comp (reverse u w (S-u) l a).subtype).codRestrict
  (plane u w S l) (fun p=>pad_reverse p.property h₀ h₁ ha hz)
 let g:=j.codRestrict (LinearMap.ker (restrictCut F u w S l)) (fun p=>by
  apply LinearMap.mem_ker.mpr
  change cut F u (pad F u p.val)=0
  rw[cut_zero,inflate_pad h₀ (reverse_U p.property)]
  exact dvd_mul_right ..)
 refine LinearMap.finrank_le_finrank_of_injective (f:=g) ?_
 refine(injective_iff_map_eq_zero g).mpr fun p hp=> ?_
 apply Subtype.ext
 by_contra hn
 exact pad_ne h₀ hf hn (reverse_U p.property) (congrArg
  (fun z:LinearMap.ker (restrictCut F u w S l)=>z.val.val) hp)
theorem report_rank(hf:F≠0)(h₀:degreeOf 0 F=0)
  (h₁:degreeOf 1 F=0)(ha:degreeOf 2 F=a)(hz:degreeOf 3 F≤1)
  (hu:u≤S)(hl:a*u≤l):
  finrank L (report F u w S l)≤w*S*(a*tri u)+w*u*(u*l):=by
 have hk:=reverse_lower (u:=u) (w:=w) (S:=S) (l:=l) hf h₀ h₁ ha hz
 have hr:=reverse_rank u w (S-u) l a hl
 have ht:=LinearMap.finrank_range_add_finrank_ker (restrictCut F u w S l)
 rw[plane_rank] at ht
 have hq:w*(S-u)*(a*tri u)≤w*S*(a*tri u):=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le ..))
 have he:w*(S-u)*(u*l)+w*u*(u*l)=w*S*(u*l):=by
  rw[←add_mul,←mul_add,Nat.sub_add_cancel hu]
 unfold report
 clear * - hk hr ht hq he; omega
end
/- QuartzCongruenceLayout -/
section
theorem degree_X(P:Panel):degreeOf 2 P≤ht P:=
 degreeOf_le_iff.mpr fun _ hd=>(Nat.le_add_left ..).trans (height_index hd)
theorem change_mono_lift(hi:i=2∨i=3)(hr:degreeOf i R≤n)
  (d:Exp)(a:L):
  degreeOf i (changeU (uVar+R) (monomial d a))≤d 0*n+d i:=by
 have hu:degreeOf i (uVar+R)≤n:=by
  refine(degreeOf_add_le ..).trans (max_le ?_ hr)
  rw[uVar,degreeOf_X_of_ne (by rcases hi with rfl|rfl<;>decide)]
  exact Nat.zero_le _
 rw[change_mono]
 refine(degreeOf_mul_le ..).trans ?_
 rw[degreeOf_C,zero_add]
 refine(degreeOf_mul_le ..).trans ((Nat.add_le_add ((degreeOf_mul_le ..).trans
  (Nat.add_le_add ((degreeOf_mul_le ..).trans
   (Nat.add_le_add ((degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ hu))
    (degreeOf_pow_le ..))) (degreeOf_pow_le ..))) (degreeOf_pow_le ..)).trans ?_)
 rcases hi with rfl|rfl<;>simp[vVar,xVar,zVar,degreeOf_X]
theorem transform_lift(hi:i=2∨i=3)
  (hb:degreeOf i B≤n)(h₀:degreeOf 0 B=0)(hr:degreeOf i R≤n)
  (hu:degreeOf 0 P≤k):
  degreeOf i (transform B R k P)≤k*n+degreeOf i P:=by
 conv_lhs=>rw[P.as_sum,map_sum]
 refine(degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr ?_)
 intro d hd
 have h:=degreeOf_le_iff.mp hu d hd
 change degreeOf i (changeU _ (pad B k _))≤_
 rw[pad_mono,map_mul,change_fixed _ (degree_free h₀ _)]
 refine(degreeOf_mul_le ..).trans ((Nat.add_le_add
  ((degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ hb))
  (change_mono_lift hi hr d (P.coeff d))).trans ?_)
 rw[←add_assoc,←add_mul,Nat.sub_add_cancel h]
 exact Nat.add_le_add_left (le_degreeOf_of_mem_support i hd) _
structure Layout(J:Switch) (a:ℕ):Prop extends J.Base where
 bound:a≤21100
 degree:degreeOf 2 J.F=a
 bX:degreeOf 2 J.B≤21100
 gX:degreeOf 2 J.G≤21100
 bZ:degreeOf 3 J.B=0
 fZ:degreeOf 3 J.F≤1
 gZ:degreeOf 3 J.G≤1
 coprime:IsRelPrime J.F J.B
namespace Layout
variable{J:Switch}(h:Layout J a)
include h
theorem bU:degreeOf 0 J.B=0:=Nat.eq_zero_of_le_zero ((degree0 _).trans h.b.le)
theorem fU:degreeOf 0 J.F=0:=Nat.eq_zero_of_le_zero ((degree0 _).trans h.f.le)
theorem gU:degreeOf 0 J.G=0:=Nat.eq_zero_of_le_zero ((degree0 _).trans h.g.le)
theorem transform_cap(hu:jdeg P≤k):
  degreeOf 1 (transform J.B J.G k P)≤degreeOf 1 P ∧
  degreeOf 2 (transform J.B J.G k P)≤k*21100+ht P ∧
  degreeOf 3 (transform J.B J.G k P)≤k+degreeOf 3 P:=by
 have hh:=(degree0 P).trans hu
 refine⟨degree_transform (Switch.base_slope h.b) (Switch.base_slope h.g) _ _,
  (transform_lift (Or.inl rfl) h.bX h.bU h.gX hh).trans
   (Nat.add_le_add_left (degree_X P) _),?_⟩
 simpa only[mul_one] using transform_lift (Or.inr rfl)
  (show degreeOf 3 J.B≤1 by rw[h.bZ];decide) h.bU h.gZ hh
theorem report_upper(hu:u≤S)(hu':u≤448):
  finrank L (report J.F u w S 100000000)≤w*S*(a*tri u)+w*u*(u*100000000):=
 report_rank h.fn h.fU (Switch.base_slope h.f) h.degree h.fZ hu
  ((Nat.mul_le_mul h.bound hu').trans (by decide))
end Layout
end
section
variable{J:Switch}{h:ℕ}{M:Panel}
/- QuartzCongruenceGate -/
section
theorem Layout.cut_box(hJ:Layout J a)(hb:b≤448)(hh:h≤80000000)
  (hq:Q∈box b w S h)(u:ℕ):
  cut J.F u (transform J.B J.G b Q)∈report J.F u (w+1) (S+b) 100000000:=by
 by_cases hn:Q=0
 · rw[hn,map_zero,map_zero]
   exact Submodule.zero_mem _
 obtain⟨h₀,h₁,h₃,h₂⟩:=box_caps hq hn
 obtain⟨hv,hx,hz⟩:=hJ.transform_cap h₀
 exact cut_mem (by omega) (by omega) (by omega) _ _
theorem Layout.cut_cone(hJ:Layout J a)(hb:4≤b)(hu:u≤448)
  (hj:jdeg P≤4)(hv:degreeOf 1 P≤1)(hx:ht P≤900000)
  (hm:M∈cone (u-4) w (S-degreeOf 3 P) a):
  cut J.F u (transform J.B J.G 4 P*M)∈report J.F u (w+1) (S+b) 100000000:=by
 by_cases hn:M=0
 · rw[hn,mul_zero,map_zero]
   exact Submodule.zero_mem _
 obtain⟨_,h₁,h₂,h₃⟩:=cone_caps hm hn
 obtain⟨hv',hx',hz⟩:=hJ.transform_cap hj
 have ha:=Nat.mul_le_mul hJ.bound (show u-4≤448 by omega)
 apply cut_mem<;>exact(degreeOf_mul_le ..).trans_lt (by omega)
def adjust(J:Switch)(P:Panel)(a b w u S h:ℕ):
  box b w S h×cone (u-4) w (S-degreeOf 3 P) a →ₗ[L] Panel:=
 (transform J.B J.G b).comp ((box b w S h).subtype.comp (LinearMap.fst L _ _)) -
 (LinearMap.mulLeft L (transform J.B J.G 4 P)).comp
  ((cone (u-4) w (S-degreeOf 3 P) a).subtype.comp (LinearMap.snd L _ _))
def gate(hJ:Layout J a)(hb:4≤b)(hb':b≤448)(hu:u≤448)
  (hj:jdeg P≤4)(hv:degreeOf 1 P≤1)(hx:ht P≤900000)
  (hh:h≤80000000)(w S:ℕ):
  box b w S h×cone (u-4) w (S-degreeOf 3 P) a →ₗ[L]
   report J.F u (w+1) (S+b) 100000000:=
 ((cut J.F u).comp (adjust J P a b w u S h)).codRestrict _ fun y=>by
  change cut J.F u (transform J.B J.G b y.1.val-transform J.B J.G 4 P*y.2.val)∈_
  rw[map_sub]
  exact Submodule.sub_mem _ (hJ.cut_box hb' hh y.1.property u)
   (hJ.cut_cone hb hu hj hv hx y.2.property)
variable{hJ:Layout J a}{hb:4≤b}{hb':b≤448}{hu:u≤448}
  {hj:jdeg P≤4}{hv:degreeOf 1 P≤1}{hx:ht P≤900000}
  {hh:h≤80000000}
theorem gate_zero{Q:box b w S h}{M:cone (u-4) w (S-degreeOf 3 P) a}
  (h₀:gate hJ hb hb' hu hj hv hx hh w S (Q,M)=0):
  J.F^u∣inflate J.F (transform J.B J.G b Q.val-transform J.B J.G 4 P*M.val):=
 cut_zero.mp (congrArg Subtype.val h₀)
theorem gate_test(hi:Irreducible P)(hd:degreeOf 1 P=1)(hk:4≤u)
  {M:cone (u-4) w (S-degreeOf 3 P) a}
  (h₀:gate hJ hb hb' hu hj hv hx hh w S (0,M)=0):M=0:=by
 have he:=gate_zero h₀
 rw[Submodule.coe_zero,map_zero,zero_sub,map_neg,dvd_neg] at he
 have hp:=prime_slope hi hd hJ.fn (Switch.base_slope hJ.f)
 have hh':=catch_product hJ.fn hJ.fU hJ.bU hJ.gU ((degree0 _).trans hj)
  hJ.coprime hp hk he
 exact Subtype.ext (cone_zero M.property hh' hJ.fn hJ.fU hJ.degree)
end
/- QuartzCongruenceFit -/
section
theorem triple_fit{M M' N N' D:Type} [AddCommGroup M][Module L M]
  [Module.Finite L M][AddCommGroup M'][Module L M'][Module.Finite L M']
  [AddCommGroup N][Module L N][Module.Finite L N]
  [AddCommGroup N'][Module L N'][Module.Finite L N']
  [AddCommGroup D][Module L D][Module.Finite L D]
  (T:(box b w S h)×M →ₗ[L] N)(U:(box b w S h)×M' →ₗ[L] N')
  (chk:(box b w S h) →ₗ[L] D)(hn:P≠0)
  (htest:∀f:M,T (0,f)=0→f=0)
  (hu:∀f:M',U (0,f)=0→f=0)
  (hc:(S-degreeOf 3 P)*layers (b-jdeg P) (w-degreeOf 1 P) (h-ht P) +
   finrank L N+finrank L N'+finrank L D <
   S*layers b w h+finrank L M+finrank L M'):
  ∃Q:box b w S h, ∃f:M, ∃g:M',T (Q,f)=0∧U (Q,g)=0 ∧
   chk Q=0∧ ¬P∣Q.val:=by
 let fst:=LinearMap.fst L (box b w S h) (M×M')
 let snd:=LinearMap.snd L (box b w S h) (M×M')
 let V:=(T.comp (fst.prod ((LinearMap.fst L _ _).comp snd))).prod
  ((U.comp (fst.prod ((LinearMap.snd L _ _).comp snd))).prod (chk.comp fst))
 have he (fg:M×M') (hz:V (0,fg)=0):fg=0:=
  Prod.ext (htest _ (congrArg Prod.fst hz))
   (hu _ (congrArg (fun t=>t.2.1) hz))
 have hk:(S-degreeOf 3 P)*layers (b-jdeg P) (w-degreeOf 1 P) (h-ht P) +
   finrank L (N×N'×D)<S*layers b w h+finrank L (M×M'):=by
  rw[finrank_prod,finrank_prod,finrank_prod]
  omega
 obtain⟨Q,fg,hz,hnd⟩:=escape V hn he hk
 exact⟨Q,fg.1,fg.2,congrArg Prod.fst hz,congrArg (fun t=>t.2.1) hz,
  congrArg (fun t=>t.2.2) hz,hnd⟩
def fee(u w S a:ℕ):=(w+1)*S*(a*tri u)+(w+1)*u*(u*100000000)
def rebate(u w S a:ℕ):=w*S*(a*tri (u-4))
variable{p:Scheme}{q:I→ℕ}{A:I→Frame}
def fits(P:Panel)(p:Scheme)(q:I→ℕ)(S h a u extra:ℕ):Prop:=
 (S-degreeOf 3 P)*layers (p.B-4) (p.w-1) (h-ht P) +
  (S+p.B)*p.fullFee+fee u p.w (S+p.B) a+extra <
 S*layers p.B p.w h+(S-degreeOf 3 P-p.B)*p.subFee q +
  rebate u p.w (S-degreeOf 3 P) a
theorem rank_fit(hJ:Layout J a)(hj:jdeg P=4)(hv:degreeOf 1 P=1)
  (hu:u≤448)(hs:u≤S+p.B){extra:ℕ}(hc:fits P p q S h a u extra):
  (S-degreeOf 3 P)*layers (p.B-jdeg P) (p.w-degreeOf 1 P) (h-ht P) +
   finrank L (p.Report S)+finrank L (report J.F u (p.w+1) (S+p.B) 100000000)+extra <
   S*layers p.B p.w h+finrank L (p.Extra P q S) +
    finrank L (cone (u-4) p.w (S-degreeOf 3 P) a):=by
 rw[hj,hv,p.extra_rank,cone_rank]
 exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add
  (Nat.add_le_add_left (p.report_rank S) _) (hJ.report_upper hs hu)) _) hc
end
/- QuartzCongruenceTrain -/
section
variable{p:Scheme}{q:I→ℕ}{A:I→Frame}
def residue(J:Switch)(P Q:Panel)(b u:ℕ):Prop:=
 ∃M:Panel,J.F^u∣inflate J.F (transform J.B J.G b Q-transform J.B J.G 4 P*M)
structure Bounds(p:Scheme) (P:Panel) (u S h:ℕ):Prop where
 regular:p.regular
 size:p.B+3*p.w≤448
 min:4≤u
 max:u≤448
 room:u≤S+p.B
 top:ht P≤900000
 height:h≤80000000
theorem joint(hJ:Layout J a)(hi:Irreducible P)(hj:jdeg P=4)
  (hv:degreeOf 1 P=1)(hh:Exact A P q)(hb:Bounds p P u S h)
  {D:Type} [AddCommGroup D][Module L D][Module.Finite L D]
  (chk:box p.B p.w S h →ₗ[L] D)
  (hc:fits P p q S h a u (finrank L D)):
  ∃Q:box p.B p.w S h, ∃f:p.Extra P q S, ∃g:cone (u-4) p.w (S-degreeOf 3 P) a,
   Scheme.gridMap hb.regular hj.le hv.le A q S h (Q,f)=0 ∧
   gate hJ hb.regular.1 ((Nat.le_add_right ..).trans hb.size) hb.max hj.le hv.le
    hb.top hb.height p.w S (Q,g)=0∧chk Q=0∧ ¬P∣Q.val:=by
 have hb':p.B≤448:=(Nat.le_add_right ..).trans hb.size
 exact triple_fit
  (M:=p.Extra P q S) (M':=cone (u-4) p.w (S-degreeOf 3 P) a)
  (N:=p.Report S) (N':=report J.F u (p.w+1) (S+p.B) 100000000)
  (D:=D) (b:=p.B) (w:=p.w) (S:=S) (h:=h)
  (Scheme.gridMap hb.regular hj.le hv.le A q S h)
  (gate hJ hb.regular.1 hb' hb.max hj.le hv.le hb.top hb.height p.w S)
  chk hi.ne_zero
  (Scheme.gate_test hh (hp:=hb.regular) (hu:=hj.le) (hv:=hv.le))
  (fun _ he=>gate_test hi hv hb.min he)
  (rank_fit hJ hj hv hb.max hb.room hc)
theorem train(hJ:Layout J a)(hi:Irreducible P)(hj:jdeg P=4)
  (hv:degreeOf 1 P=1)(hh:Exact A P q)(hb:Bounds p P u S h)
  {D:Type} [AddCommGroup D][Module L D][Module.Finite L D]
  (chk:box p.B p.w S h →ₗ[L] D)
  (hc:fits P p q S h a u (finrank L D)):
  ∃Q:box p.B p.w S h, ¬P∣Q.val∧trained₄ A q p P Q.val ∧
   residue J P Q.val p.B u∧chk Q=0:=by
 obtain⟨Q,f,g,hf,hg,hchk,hnd⟩:=joint hJ hi hj hv hh hb chk hc
 refine⟨Q,hnd,fun i=> ?_,⟨g.val,gate_zero hg⟩,hchk⟩
 have hz:=Scheme.gate_zero hf i
 rw[Scheme.gate_value,trim_zero] at hz
 exact⟨(A i).multiplier₄ P p.B p.w S (p.need i) (q i) (f i),hz⟩
theorem train_plain(hJ:Layout J a)(hi:Irreducible P)(hj:jdeg P=4)
  (hv:degreeOf 1 P=1)(hh:Exact A P q)(hb:Bounds p P u S h)
  (hc:fits P p q S h a u 0):
  ∃Q∈box p.B p.w S h, ¬P∣Q∧trained₄ A q p P Q∧residue J P Q p.B u:=by
 have hh':finrank L (Fin 0→ L)=0:=by rw[finrank_pi L,Fintype.card_fin]
 obtain⟨Q,hnd,ht,hr,_⟩:=train hJ hi hj hv hh hb (D:=Fin 0→ L) 0 (by rwa[hh'])
 exact⟨Q,Q.property,hnd,ht,hr⟩
end
end
end Congruence
end Pressure
end Quartz72
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzCongruenceInsert -/
noncomputable section
namespace Quartz72
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
namespace Pressure
open Module
namespace Congruence
section
variable{P Q F G B R:Panel}{d:Exp}{i:Fin 4}{k n a u w b S l:ℕ}{f:ℕ→ℕ}
variable{J:Switch}{h:ℕ}{M:Panel}
variable{p:Scheme}{q:I→ℕ}{A:I→Frame}
variable{f g:Polynomial L}{z:L}
section
theorem insert_change(f g:Polynomial L)(z:L)(P U:Panel):
  insert f g z (changeU U P)=insert (insert f g z U) g z P:=by
 rw[P.as_sum,map_sum,map_sum,map_sum]
 refine sum_congr rfl fun d _=> ?_
 rw[change_mono,insert_monomial]
 simp only[map_mul,map_pow,insert_C,insert_X,insert_Z,insert_V]
theorem insert_fixed(hp:jdeg P=0)(f g:Polynomial L)(z:L):
  insert f g z P=sample f z P:=by
 rw[P.as_sum,map_sum,map_sum]
 refine sum_congr rfl fun d hd=> ?_
 have h:=(jdeg_index hd).trans hp.le
 rw[sample,insert_monomial,insert_monomial,show d 1=0 by omega]
 simp
theorem insert_pad(hb:jdeg B=0)(hp:degreeOf 0 P≤b)
  (f g:Polynomial L)(z:L):
  insert (sample f z B*f) g z (pad B b P)=sample f z B^b*insert f g z P:=by
 have he:=insert_change f g z (pad B b P) (B*uVar)
 rw[map_mul,insert_fixed hb,insert_U] at he
 rw[←he,←show inflate B (pad B b P)=changeU (B*uVar) (pad B b P) from rfl]
 rw[inflate_pad (Nat.eq_zero_of_le_zero ((degree0 B).trans hb.le)) hp,
  map_mul,map_pow,insert_fixed hb]
theorem insert_transform(hJ:J.Base)(hf:J.Fit g f z)(hp:degreeOf 0 P≤b):
  insert g f.derivative z (inflate J.F (transform J.B J.G b P)) =
   sample g z J.B^b*sample f z P:=by
 change insert g f.derivative z (changeU (J.F*uVar)
  (changeU (uVar+J.G) (pad J.B b P)))=_
 rw[insert_change,insert_change,map_mul,insert_fixed hJ.f,insert_U,
  map_add,insert_U,insert_fixed hJ.g,sample_fixed hJ.g _ g,←hf,
  sample_fixed hJ.b g f,insert_pad hJ.b hp]
 rfl
theorem residue_dvd(hr:residue J P Q b u)(hJ:J.Base)
  (hf:J.Fit g f z)(hc:IsCoprime (sample g z J.F) (sample g z J.B))
  (hp:jdeg P=4)(hq:jdeg Q≤b)(he:sample f z P=0):
  (sample g z J.F)^u∣sample f z Q:=by
 obtain⟨M,hM⟩:=hr
 have hd:=map_dvd (insert g f.derivative z) hM
 rw[map_pow,insert_fixed hJ.f,map_sub,map_mul,map_sub,map_mul,
  insert_transform hJ hf ((degree0 _).trans hq),
  insert_transform hJ hf ((degree0 _).trans hp.le),he,
  mul_zero,zero_mul,sub_zero] at hd
 exact(hc.pow).dvd_of_dvd_mul_left hd
end
/- QuartzCongruenceBase -/
section
theorem xp_bound(b:Polynomial L):degreeOf 2 (xp b)≤b.natDegree:=by
 conv_lhs=>rw[b.as_sum_range_C_mul_X_pow,map_sum]
 refine(degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun d hd=> ?_)
 rw[map_mul,xp_C,map_pow,xp_X]
 refine(degreeOf_mul_le ..).trans ?_
 rw[degreeOf_C,zero_add]
 refine(degreeOf_pow_le ..).trans ?_
 rw[xVar,degreeOf_X_self,mul_one]
 exact Nat.le_of_lt_succ (mem_range.mp hd)
theorem base_bound(h:jdeg P=0)(z:L):
  (sample 0 z P).natDegree≤degreeOf 2 P:=by
 refine(sample_degree (by rw[Polynomial.natDegree_zero];exact Nat.zero_le _) _ _).trans ?_
 apply ht_le.mpr
 intro d hd
 have h₀:=Nat.eq_zero_of_le_zero ((jdeg_index hd).trans h.le)
 rw[grade,h₀,mul_zero,zero_add]
 exact le_degreeOf_of_mem_support _ hd
theorem xp_sample(h₀:degreeOf 0 P=0)(h₁:degreeOf 1 P=0)
  (h₃:degreeOf 3 P=0)(z:L):xp (sample 0 z P)=P:=by
 rw[P.as_sum,map_sum,map_sum]
 refine sum_congr rfl fun d hd=> ?_
 have hu:=Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 0 hd).trans h₀.le)
 have hv:=Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 hd).trans h₁.le)
 have hz:=Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 3 hd).trans h₃.le)
 rw[sample,insert_monomial,monomial4,hu,hv,hz]
 simp
theorem base_coprime(hJ:J.Base)(hz:degreeOf 3 J.B=0)
  (hc:IsCoprime (sample 0 z J.F) (sample 0 z J.B)):
  IsRelPrime J.F J.B:=by
 intro D hf hb
 have h₀:=Nat.eq_zero_of_le_zero ((deg_dvd 0 hb hJ.bn).trans ((degree0 _).trans hJ.b.le))
 have h₁:=Nat.eq_zero_of_le_zero ((deg_dvd 1 hb hJ.bn).trans ((degree1 _).trans hJ.b.le))
 have h₃:=Nat.eq_zero_of_le_zero ((deg_dvd 3 hb hJ.bn).trans hz.le)
 have hu:=hc.isRelPrime (map_dvd (sample 0 z) hf) (map_dvd (sample 0 z) hb)
 rw[←xp_sample h₀ h₁ h₃ z]
 exact hu.map xp
end
end
section
open Sheet
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{f:Decoders}{z:K}{P Q:Panel}{p:Scheme}{q:I→ℕ}{u S h E:ℕ}
/- QuartzCongruenceBank -/
section
theorem affine_height(hh:Input r g t B V F a w):
  (F 0).natDegree≤a∧(F 1-F 0).natDegree≤a:=by
 obtain⟨z,hz,hne⟩:=exists_mem_ne (lt_of_lt_of_le (by decide) hh.large) w
 have he:F z-F w=Polynomial.C (z-w)*(F 1-F 0):=by
  rw[hh.affine z,hh.affine w,map_sub]
  ring
 have he':F 1-F 0=Polynomial.C (z-w)⁻¹*(F z-F w):=by
  rw[he,←mul_assoc,←map_mul,inv_mul_cancel₀ (sub_ne_zero.mpr hne),map_one,one_mul]
 have hm:(F 1-F 0).natDegree≤a:=by
  rw[he']
  exact(Polynomial.natDegree_C_mul_le ..).trans
   ((Polynomial.natDegree_sub_le ..).trans
    (max_le (hh.height z hz).le (hh.height w hh.anchor).le))
 refine⟨?_,hm⟩
 have hw:F 0=F w-Polynomial.C w*(F 1-F 0):=
  (eq_sub_iff_add_eq.mpr (hh.affine w).symm)
 conv_lhs=>rw[hw]
 exact(Polynomial.natDegree_sub_le ..).trans
  (max_le (hh.height w hh.anchor).le ((Polynomial.natDegree_C_mul_le ..).trans hm))
theorem bank_degree(hh:Input r g t B V F a w)(ho:Output B V F g f w t):
  degreeOf 2 (bank B V F w).F=a:=by
 apply le_antisymm
 · obtain⟨h₀,h₁⟩:=affine_height hh
   dsimp only[bank]
   refine(degreeOf_add_le ..).trans (max_le ((xp_bound _).trans ?_)
    ((degreeOf_mul_le ..).trans ?_))
   · rwa[lift_degree]
   · rw[zVar,degreeOf_X_of_ne (by decide),zero_add]
     exact(xp_bound _).trans (by rwa[lift_degree])
 · have hl:=base_bound (bank_transfer hh ho).f (label w)
   rw[bank_value hh,lift_degree,hh.height w hh.anchor] at hl
   exact hl
theorem bank_coprime(hh:Input r g t B V F a w)(hz:z∈t)(u:Polynomial L):
  IsCoprime (sample u (label z) (bank B V F w).F) (sample u (label z) (bank B V F w).B):=by
 rw[bank_value hh]
 dsimp only[bank]
 rw[sample_xp]
 exact(hh.clean z hz).symm.map Sheet.lift
theorem layout(hh:Input r g t B V F a w)(ho:Output B V F g f w t):
  Layout (bank B V F w) a:=by
 have ht:=bank_transfer hh ho
 have hl:=hh.lower
 have hb:=hh.cap
 refine⟨ht.toBase,by omega,bank_degree hh ho,?_,?_,ht.degreeB,ht.degreeF,ht.degreeG,
  base_coprime ht.toBase ht.degreeB (bank_coprime hh hh.anchor 0)⟩
 · exact(xp_bound _).trans (by rw[lift_degree];exact hb)
 · dsimp only[bank]
   have hz:degreeOf 2 (zVar-MvPolynomial.C (label w))=0:=by
    refine Nat.eq_zero_of_le_zero ((degreeOf_sub_le ..).trans ?_)
    rw[degreeOf_C,zVar,degreeOf_X_of_ne (by decide),max_self]
   refine(degreeOf_mul_le ..).trans ?_
   rw[hz,zero_add]
   have hm:=Polynomial.natDegree_mod_lt V (show B.natDegree≠0 by omega)
   exact(xp_bound _).trans (by rw[lift_degree];omega)
end
/- QuartzCongruenceFloor -/
section
theorem floor_degree{d:Polynomial L}{A:I→Frame}{p₀:Polynomial L}{y:L}
  (ha:Function.Injective fun i=>(A i).α)(hf:p₀.natDegree≤d₀)
  (hn:sample p₀ y Q≠0)(hd:d^u∣sample p₀ y Q)
  (hs:∀i,d.eval (A i).α≠0)(m:I→ℕ)
  (hm:∀i,(Polynomial.X-Polynomial.C (A i).α)^(m i)∣sample p₀ y Q):
  (∑i,m i)+u*d.natDegree≤ht Q:=by
 let b (i:I):=(Polynomial.X-Polynomial.C (A i).α)^m i
 have hg:(∏i,b i)∣sample p₀ y Q:=
  Fintype.prod_dvd_of_coprime (fun i j hij=>
   (Polynomial.pairwise_coprime_X_sub_C ha hij).pow) hm
 have hp:IsCoprime (∏i,b i) (d^u):=by
  refine IsCoprime.prod_left fun i _=> ?_
  exact((Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
   fun h=>hs i (Polynomial.dvd_iff_isRoot.mp h)).pow
 have hk:=hp.mul_dvd hg hd
 have hh:=(Polynomial.natDegree_le_of_dvd hk hn).trans (sample_degree hf _ _)
 rw[Polynomial.natDegree_mul (ne_zero_of_dvd_ne_zero hn hg) (ne_zero_of_dvd_ne_zero hn hd),
  Polynomial.natDegree_prod_of_monic _ _ (fun i _=>(Polynomial.monic_X_sub_C _).pow _)] at hh
 simpa only[b,Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one] using hh
theorem fixed_credit(hh:Input r g t B V F a w)(ho:Output B V F g f w t)
  (ha:Function.Injective fun i=>(frame r B V F w i).α)
  (hz:z∈t)(hp:jdeg P=4)(hq:jdeg Q≤p.B)
  (he:sample (raw f z) (label z) P=0)
  (ht:trained₄ (frame r B V F w) q p P Q)
  (hr:residue (bank B V F w) P Q p.B u)
  (hx:Pressure.ht Q<p.credit (frame r B V F w) (raw f z) (label z)+u*a):
  sample (raw f z) (label z) Q=0:=by
 by_contra hn
 have hd:=residue_dvd hr (bank_transfer hh ho).toBase (bank_fit hh ho hz)
  (bank_coprime hh hz _) hp hq he
 rw[bank_value hh] at hd
 apply hx.not_ge
 conv_lhs=>rhs;rhs;rw[←hh.height z hz,←lift_degree]
 apply floor_degree ha (ho.degree hh hz) hn hd (lift_clean (hh.safe z hz))
 intro i
 split
 · rename_i hhit
   obtain⟨M,hM⟩:=ht i
   have he':=(frame r B V F w i).contact_at hhit hM
   rwa[map_sub,map_mul,he,zero_mul,sub_zero] at he'
 · rw[pow_zero];exact one_dvd _
end
end
end Congruence
namespace Miss
open Congruence Axis.Flank Germ Sheet
variable{P Q:Panel}{D J f:Polynomial L}{b w m u n k S h E:ℕ}
 {A:Frame}{z:L}
/- QuartzMissPlant -/
section
def zp:Polynomial L →+* Panel:=Polynomial.eval₂RingHom MvPolynomial.C zVar
@[simp] theorem zp_C (a:L):zp (Polynomial.C a)=MvPolynomial.C a:=
 Polynomial.eval₂_C _ _
@[simp] theorem zp_X:zp Polynomial.X=zVar:=Polynomial.eval₂_X ..
theorem zp_wt(v:Fin 4→ℕ)(hv:v 3=0)(d:Polynomial L):
  weightedTotalDegree v (zp d)=0:=by
 induction d using Polynomial.induction_on' with
 | add P Q hP hQ=>
  rw[map_add]
  exact Nat.eq_zero_of_le_zero ((wt_add ..).trans (by rw[hP,hQ,max_self]))
 | monomial n a=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,zp_C,zp_X]
  exact Nat.eq_zero_of_le_zero ((weightedTotalDegree_mul_le ..).trans
   ((Nat.add_le_add_left (weightedTotalDegree_pow_le ..) _).trans
    (by rw[weightedTotalDegree_C,wt_var,hv,mul_zero,zero_add])))
theorem zp_jdeg(d:Polynomial L):jdeg (zp d)=0:=zp_wt _ (by decide) _
theorem zp_degree(d:Polynomial L):degreeOf 3 (zp d)≤d.natDegree:=by
 conv_lhs=>rw[d.as_sum_range_C_mul_X_pow,map_sum]
 refine(degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun i hi=> ?_)
 rw[map_mul,zp_C,map_pow,zp_X]
 refine(degreeOf_mul_le ..).trans ?_
 rw[degreeOf_C,zero_add]
 refine(degreeOf_pow_le ..).trans ?_
 rw[zVar,degreeOf_X_self,mul_one]
 exact Nat.le_of_lt_succ (mem_range.mp hi)
theorem insert_zp(f g:Polynomial L)(z:L)(d:Polynomial L):
  insert f g z (zp d)=Polynomial.C (d.eval z):=by
 induction d using Polynomial.induction_on' with
 | add P Q hP hQ=>rw[map_add,map_add,hP,hQ,Polynomial.eval_add,map_add]
 | monomial n a=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,zp_C,zp_X,
   map_mul,map_pow,insert_C,insert_Z,Polynomial.eval_mul,Polynomial.eval_C,
   Polynomial.eval_pow,Polynomial.eval_X,map_mul,map_pow]
def liftAt(D J:Polynomial L)(b:ℕ):Panel →ₗ[L] Panel:=
 (changeU (zp D*uVar+zp J)).toLinearMap.comp (pad (zp D) b)
theorem insert_liftAt(hu:degreeOf 0 Q≤b)(f:Polynomial L)(z:L)
  (d j:Polynomial L):
  sample f z (liftAt d j b Q) =
  Polynomial.C (d.eval z)^b*insert (f+Polynomial.C (j.eval z/d.eval z))
   f.derivative z Q∨d.eval z=0:=by
 by_cases hn:d.eval z=0
 · exact Or.inr hn
 left
 change insert f f.derivative z (changeU _ (pad (zp d) b Q))=_
 rw[insert_change,map_add,map_mul,insert_zp,insert_U,insert_zp]
 have he:Polynomial.C (d.eval z)*f+Polynomial.C (j.eval z) =
   sample (f+Polynomial.C (j.eval z/d.eval z)) z (zp d) *
    (f+Polynomial.C (j.eval z/d.eval z)):=by
  rw[sample,insert_zp,mul_add,←map_mul,mul_div_cancel₀ _ hn]
 rw[he,insert_pad (zp_jdeg _) hu,sample,insert_zp]
end
/- QuartzMissRoom -/
section
theorem mono_change(v:Fin 4→ℕ)(hu:weightedTotalDegree v Q≤n+v 0)
  (d:Exp)(a:L):
  weightedTotalDegree v (changeU Q (monomial d a))≤d 0*n+Finsupp.weight v d:=by
 apply wt_subst
 intro e he
 rw[support_monomial] at he
 split at he
 · exact(notMem_empty _ he).elim
 rw[mem_singleton.mp he]
 refine(Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
  (Nat.mul_le_mul_left _ hu)
  (Nat.mul_le_mul_left _ (le_of_eq (wt_var _ 1))))
  (Nat.mul_le_mul_left _ (le_of_eq (wt_var _ 2))))
  (Nat.mul_le_mul_left _ (le_of_eq (wt_var _ 3)))).trans ?_
 rw[exp_weight,mul_add]
 omega
theorem lift_wt(v:Fin 4→ℕ)(hd:weightedTotalDegree v (zp D)≤n)
  (hj:weightedTotalDegree v (zp J)≤n)(hu:degreeOf 0 Q≤b):
  weightedTotalDegree v (liftAt D J b Q)≤b*n+weightedTotalDegree v Q:=by
 have h₀:=Nat.eq_zero_of_le_zero ((degree0 _).trans (zp_jdeg D).le)
 have hl:weightedTotalDegree v (zp D*uVar+zp J)≤n+v 0:=by
  refine(wt_add ..).trans (max_le ((weightedTotalDegree_mul_le ..).trans ?_)
   (hj.trans (Nat.le_add_right ..)))
  exact Nat.add_le_add hd (le_of_eq (wt_var _ _))
 conv_lhs=>rw[Q.as_sum,map_sum]
 apply wt_sum
 intro d h
 have hh:=degreeOf_le_iff.mp hu d h
 change weightedTotalDegree v (changeU _ (pad _ b _))≤_
 rw[pad_mono,map_mul,change_fixed _ (degree_free h₀ _)]
 refine(weightedTotalDegree_mul_le ..).trans ((Nat.add_le_add
  ((weightedTotalDegree_pow_le ..).trans (Nat.mul_le_mul_left _ hd))
  (mono_change v hl d (Q.coeff d))).trans ?_)
 rw[←add_assoc,←add_mul,Nat.sub_add_cancel hh]
 exact Nat.add_le_add_left (Finset.le_sup h) _
theorem lift_strip(hd:D.natDegree≤E)(hj:J.natDegree≤E)
  (hq:Q∈strip b w S):liftAt D J b Q∈strip b w (S+b*E):=by
 by_cases hn:Q=0
 · rw[hn,map_zero]
   exact Submodule.zero_mem _
 obtain⟨hu,hv,hz⟩:=strip_caps hq hn
 have h₀:=(degree0 Q).trans hu
 refine strip_of ?_ ?_ ?_
 · refine(lift_wt _ (zp_jdeg D).le (zp_jdeg J).le h₀).trans ?_
   rwa[mul_zero,zero_add]
 · rw[←weightedTotalDegree_piSingle]
   refine(lift_wt _ (zp_wt _ (by simp[Pi.single_apply]) D).le
    (zp_wt _ (by simp[Pi.single_apply]) J).le h₀).trans ?_
   rwa[mul_zero,zero_add,weightedTotalDegree_piSingle]
 · rw[←weightedTotalDegree_piSingle]
   refine(lift_wt _ (D:=D) (J:=J) (n:=E) ?_ ?_ h₀).trans_lt ?_
   · rw[weightedTotalDegree_piSingle]
     exact(zp_degree D).trans hd
   · rw[weightedTotalDegree_piSingle]
     exact(zp_degree J).trans hj
   · rw[weightedTotalDegree_piSingle,add_comm]
     exact Nat.add_lt_add_right hz _
end
end Miss
end Pressure
end Quartz72
end
/- QuartzMissContact -/
noncomputable section
namespace Quartz72
set_option backward.isDefEq.respectTransparency false
set_option profiler true
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
namespace Pressure
open Module
namespace Miss
open Congruence Axis.Flank Germ Sheet
variable{P Q:Panel}{D J f:Polynomial L}{b w m u n k S h E:ℕ}
 {A:Frame}{z:L}
def origin:Frame:=⟨0,0,0⟩
theorem shift_origin(P:Panel):origin.shift P=scale P:=by
 have he:origin.shift=scale:=by
  ext i:1
  fin_cases i<;>simp[origin,Frame.center,Frame.fromHere,uVar,xVar,vVar,zVar]
 rw[he]
theorem origin_contact(hf:f.eval 0=0)(hp:xVar^m∣scale Q)(z:L):
  Polynomial.X^m∣sample f z Q:=by
 have hh:origin.hit f z:=by simp[origin,Frame.hit,Frame.c,hf]
 simpa[origin] using origin.contact_at hh (show xVar^m∣origin.shift Q by rwa[shift_origin])
theorem lift_contact(hu:degreeOf 0 Q≤b)(hd:D.eval z≠0)
  (hf:D.eval z*f.eval 0=J.eval z)
  (hp:xVar^m∣scale (liftAt D J b Q)):
  Polynomial.X^m∣sample f z Q:=by
 let g:=f-Polynomial.C (f.eval 0)
 have hg:g.eval 0=0:=by rw[show g=f-Polynomial.C (f.eval 0) from rfl,Polynomial.eval_sub,Polynomial.eval_C,sub_self]
 have he:=(insert_liftAt hu g z D J).resolve_right hd
 have hz:J.eval z/D.eval z=f.eval 0:=(div_eq_iff hd).mpr
  (hf.symm.trans (mul_comm ..))
 have hv:g.derivative=f.derivative:=by rw[show g=f-Polynomial.C (f.eval 0) from rfl,map_sub,Polynomial.derivative_C,sub_zero]
 rw[hz,show g+Polynomial.C (f.eval 0)=f from sub_add_cancel ..,hv] at he
 have hh:=origin_contact hg hp z
 rw[he] at hh
 have hs:IsUnit (Polynomial.C (D.eval z)^b):=
  ((isUnit_iff_ne_zero.mpr hd).map Polynomial.C).pow _
 exact(hs.dvd_mul_left).mp hh
def targetPoly(A:Frame)(P:Panel)(b:ℕ):Panel →ₗ[L] Panel:=
 (liftAt (top (A.move P)) (line (A.move P)) b).comp A.move.toLinearMap
theorem miss_contact(hu:jdeg Q≤b)(h:Ready (A.move P))(hs:sample f z P=0)
  (hm:¬A.hit f z)(hd:(top (A.move P)).eval z≠0)
  (hp:xVar^m∣scale (targetPoly A P b Q)):
  (Polynomial.X-Polynomial.C A.α)^m∣sample f z Q:=by
 apply remove_taylor
 rw[←moved]
 exact lift_contact (J:=line (A.move P)) (Q:=A.move Q) (f:=delta A f z)
  ((degree0 _).trans ((A.move_jdeg _).trans hu)) hd
  (by rw[delta_zero];exact residual_root h hs hm) hp
theorem target_room(he:degreeOf 3 P+4≤E)(hu:jdeg P≤4)
  (hq:Q∈strip b w S)(A:Frame):
  targetPoly A P b Q∈strip b w (S+b+b*E):=by
 have hz:=(A.move_seed P).trans ((Nat.add_le_add_left hu _).trans he)
 exact lift_strip (D:=top (A.move P)) (J:=line (A.move P))
  ((Apex.face_degree _ 4 0 0).trans hz) ((Apex.face_degree _ 2 1 1).trans hz)
  (A.move_strip hq)
end Miss
end Pressure
end Quartz72
end
/- QuartzMissGate -/
noncomputable section
namespace Quartz72
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
namespace Pressure
open Module
namespace Miss
open Congruence Axis.Flank Germ Sheet
variable{P Q:Panel}{b w m u n k S h E r μ ν:ℕ}
  {A:I→Frame}{z:L}{q:I→ℕ}
def alt(n t:ℕ):=if n=4 then t else 0
def quartic(q:I→ℕ):=(univ.filter fun i=>q i=4).card
theorem count_four(q:I→ℕ):quartic q+cnt q 5=cnt q 4:=by
 unfold quartic cnt
 rw[Finset.card_filter,Finset.card_filter,Finset.card_filter,←sum_add_distrib]
 refine sum_congr rfl fun i _=> ?_
 split_ifs<;>omega
abbrev Report(q:I→ℕ) (b w S m:ℕ):=(i:I)→hub b w S (alt (q i) m)
instance (q:I→ℕ) (b w S m:ℕ):Module.Finite L (Report q b w S m):=by
 unfold Report
 infer_instance
theorem area_zero(b w:ℕ):area b w 0=0:=
 Nat.eq_zero_of_le_zero ((area_bound ..).trans (by rw[mul_zero,mul_zero]))
theorem report_cap(q:I→ℕ)(b w S m:ℕ):
  finrank L (Report q b w S m)≤S*(quartic q*area b w m):=by
 let _:∀i:I,Module.Free L (hub b w S (alt (q i) m)):=fun i=>inferInstance
 rw[finrank_pi_fintype]
 refine(sum_le_sum (s:=univ) fun i _=>hub_rank b w S (alt (q i) m)).trans ?_
 rw[←mul_sum]
 apply Nat.mul_le_mul_left
 have ht (i:I):area b w (alt (q i) m)=if q i=4 then area b w m else 0:=by
  unfold alt
  split
  · rfl
  · exact area_zero ..
 simp only[ht,←sum_filter,sum_const,smul_eq_mul,quartic,le_refl]
def gate(A:I→Frame)(q:I→ℕ)(he:degreeOf 3 P+4≤E)
  (hu:jdeg P≤4)(b w S h m:ℕ):
  box b w S h →ₗ[L] Report q b w (S+b+b*E) m:=
 LinearMap.pi fun i=>
  ((trim (alt (q i) m)).comp (scale.toLinearMap.comp
   ((targetPoly (A i) P b).comp (box b w S h).subtype))).codRestrict _
   fun Q=>scale_room (target_room he hu (box_strip Q.property) (A i)) _
theorem gate_zero{he:degreeOf 3 P+4≤E}{hu:jdeg P≤4}
  {Q:box b w S h}(hz:gate A q he hu b w S h m Q=0)(i:I):
  xVar^(alt (q i) m)∣scale (targetPoly (A i) P b Q.val):=
 trim_zero.mp (congrArg Subtype.val (congrFun hz i))
end Miss
end Pressure
end Quartz72
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzMissFailure -/
noncomputable section
namespace Quartz72
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
namespace Pressure
open Module
namespace Miss
open Congruence Axis.Flank Germ Sheet
variable{P Q:Panel}{b w m u n k S h E r μ ν:ℕ}
  {A:I→Frame}{z:L}{q:I→ℕ}
section
variable{f:K→ Polynomial L}{Γ:Finset K}
def failure(P:Panel)(A:I→Frame)(q:I→ℕ)(g:Polynomial L)(z:L)
  (i:I):=q i=4∧ ¬(A i).hit g z∧(top ((A i).move P)).eval z=0
def lost(P:Panel)(A:I→Frame)(q:I→ℕ)(g:Polynomial L)(z:L):=
 (univ.filter (failure P A q g z)).card
def bad(ν:ℕ)(P:Panel)(A:I→Frame)(q:I→ℕ)
  (f:K→ Polynomial L)(Γ:Finset K):=
 Γ.filter fun z=>ν<lost P A q (f z) (label z)
theorem failure_bound(hi:Irreducible P)(hu:jdeg P≤4)(hv:degreeOf 1 P=1)
  (he:degreeOf 3 P+4≤E)(hh:Exact A P q)(hf:Solves f Γ P)(i:I):
  (Γ.filter fun z=>failure P A q (f z) (label z) i).card ≤
   if 5≤Axis.Forced.bump q i then E else 0:=by
 by_cases hq:q i=4
 · rw[ite_eq_left (show 5≤Axis.Forced.bump q i by rw[Axis.Forced.bump,hq])]
   have hm:=ready hi hu hv (A:=A i) ((pow_dvd_pow _ hq.ge).trans (hh.vanish i))
   have hd:=((A i).move_seed P).trans ((Nat.add_le_add_left hu _).trans he)
   rcases hm.nonempty with hn|hn
   · refine(Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hn
      label.injective.injOn ?_).trans ((Apex.face_degree ..).trans hd)
     intro z hz
     obtain⟨hz,_,hmiss,hzero⟩:=mem_filter.mp hz
     rw[←residual_root hm (hf z hz) hmiss,hzero,zero_mul]
   · refine(Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hn
      label.injective.injOn ?_).trans ((Apex.face_degree ..).trans hd)
     exact fun _ hz=>(mem_filter.mp hz).2.2.2
 · simp[failure,hq]
theorem bad_price(hi:Irreducible P)(hu:jdeg P≤4)(hv:degreeOf 1 P=1)
  (he:degreeOf 3 P+4≤E)(hh:Exact A P q)(hf:Solves f Γ P)(ν:ℕ):
  (ν+1)*(bad ν P A q f Γ).card≤cnt q 4*E:=by
 rw[←Axis.Forced.bump_eq]
 exact charge_select Γ (Axis.Forced.bump q)
  (fun z=>failure P A q (f z) (label z)) (failure_bound hi hu hv he hh hf)
end
/- QuartzMissCredit -/
section
variable{f:Polynomial L}
def need(n m u r:ℕ):=(m+if 5≤n then u else 0)+alt n r
def plan(q:I→ℕ)(b w m u r:ℕ):Scheme:=
 ⟨b,w,fun i=>need (q i) m u r⟩
def weight(P:Panel)(A:I→Frame)(q:I→ℕ)(f:Polynomial L)(z:L)
  (m u r:ℕ)(i:I):=
 (if (A i).hit f z then (m+if 5≤q i then u else 0) else 0) +
  if failure P A q f z i then 0 else alt (q i) r
theorem balance(P:Panel)(A:I→Frame)(q:I→ℕ)(f:Polynomial L)(z:L)
  (b w m u r:ℕ):
  (boost q b w m u).credit A f z+r*quartic q =
   (∑i,weight P A q f z m u r i)+r*lost P A q f z:=by
 unfold Scheme.credit quartic lost
 rw[Finset.card_filter,Finset.card_filter,mul_sum,mul_sum,
  ←sum_add_distrib,←sum_add_distrib]
 refine sum_congr rfl fun i _=> ?_
 by_cases h:failure P A q f z i
 · simp[weight,boost,h,h.1]
 · by_cases he:q i=4<;>simp[weight,boost,h,alt,he]
theorem credit(hs:target≤ score A f z)(hl:lost₄ A f z q≤μ)
  (hr:lost P A q f z≤ν)(m u r:ℕ):
  m*target+u*(cnt q 5-μ)+r*(quartic q-ν) ≤
   ∑i,weight P A q f z m u r i:=by
 rw[Nat.mul_sub r]
 apply gain_arith (balance P A q f z 0 0 m u r) (gain_floor hs hl 0 0 m u)
  (Nat.mul_le_mul_left r hr)
 exact Nat.mul_le_mul_left _ (card_le_card fun i hi=>
  mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1⟩)
theorem order(hi:Irreducible P)(hu:jdeg P≤4)(hv:degreeOf 1 P=1)
  (hh:Exact A P q)(he:sample f z P=0)(hq:jdeg Q≤b)
  (ht:trained₄ A q (plan q b w m u r) P Q)
  (hg:∀i,xVar^(alt (q i) r)∣scale (targetPoly (A i) P b Q))(i:I):
  (Polynomial.X-Polynomial.C (A i).α)^(weight P A q f z m u r i)∣sample f z Q:=by
 by_cases hm:(A i).hit f z
 · obtain⟨M,hM⟩:=ht i
   have hx:=(A i).contact_at hm hM
   rw[map_sub,map_mul,he,zero_mul,sub_zero] at hx
   rw[weight,ite_eq_left hm,ite_eq_right (show ¬failure P A q f z i from
    fun h=>h.2.1 hm)]
   exact hx
 · by_cases h₄:q i=4
   · by_cases hd:(top ((A i).move P)).eval z=0
     · rw[weight,ite_eq_right hm,ite_eq_left (show failure P A q f z i from ⟨h₄,hm,hd⟩),
        zero_add,pow_zero]
       exact one_dvd _
     · rw[weight,ite_eq_right hm,ite_eq_right (show ¬failure P A q f z i from
        fun h=>hd h.2.2),zero_add]
       exact miss_contact hq (ready hi hu hv ((pow_dvd_pow _ h₄.ge).trans (hh.vanish i)))
        he hm hd (hg i)
   · simp[weight,hm,alt,h₄]
end
end Miss
end Pressure
end Quartz72
end
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
namespace Miss
open Congruence Axis.Flank Germ Sheet
variable{P Q:Panel}{D J f:Polynomial L}{b w m u n k S h E:ℕ}
namespace Fibre
/-- Pad by total degree in the two jet coordinates. -/
def padBoth(F:Panel)(b:ℕ):Panel →ₗ[L] Panel:=
 (MvPolynomial.basisMonomials (Fin 4) L).constr L
  (fun d=>F^(b-(d 0+d 1))*monomial d 1)
theorem padBoth_mono(F:Panel)(b:ℕ)(d:Exp)(a:L):
  padBoth F b (monomial d a)=F^(b-(d 0+d 1))*monomial d a:=by
 have ho:padBoth F b (monomial d 1)=F^(b-(d 0+d 1))*monomial d 1:=by
  simpa only[padBoth,coe_basisMonomials] using
   (MvPolynomial.basisMonomials (Fin 4) L).constr_basis L
    (fun d=>F^(b-(d 0+d 1))*monomial d 1) d
 have he:monomial d a=a•(monomial d 1:Panel):=by
  rw[smul_monomial,smul_eq_mul,mul_one]
 rw[he,map_smul,ho,mul_smul_comm]
def lower(D J:Polynomial L)(b:ℕ):Panel →ₗ[L] Panel:=
 (changeU (uVar+zp J)).toLinearMap.comp (padBoth (zp D) b)
def stretch(D:Polynomial L):Panel →ₐ[L] Panel:=
 bind₁ ![zp D*uVar,zp D*vVar,xVar,zVar]
@[simp] theorem stretch_C (D:Polynomial L) (a:L):
  stretch D (MvPolynomial.C a)=MvPolynomial.C a:=bind₁_C_right ..
@[simp] theorem stretch_X (D:Polynomial L) (i:Fin 4):
  stretch D (MvPolynomial.X i)= ![zp D*uVar,zp D*vVar,xVar,zVar] i:=bind₁_X_right ..
@[simp] theorem stretch_u (D:Polynomial L):stretch D uVar=zp D*uVar:=stretch_X ..
@[simp] theorem stretch_v (D:Polynomial L):stretch D vVar=zp D*vVar:=stretch_X ..
@[simp] theorem stretch_x (D:Polynomial L):stretch D xVar=xVar:=stretch_X ..
@[simp] theorem stretch_z (D:Polynomial L):stretch D zVar=zVar:=stretch_X ..
@[simp] theorem stretch_zp (D J:Polynomial L):stretch D (zp J)=zp J:=by
 induction J using Polynomial.induction_on' with
 | add P Q hP hQ=>rw[map_add,map_add,hP,hQ]
 | monomial n a=>rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,zp_X,zp_C,
   map_mul,map_pow,stretch_z,stretch_C]
@[simp] theorem scale_zp (D:Polynomial L):scale (zp D)=zp D:=by
 induction D using Polynomial.induction_on' with
 | add P Q hP hQ=>rw[map_add,map_add,hP,hQ]
 | monomial n a=>rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,zp_X,zp_C,
   map_mul,map_pow,scale_z,scale_C]
theorem commutes(D:Polynomial L)(Q:Panel):
  stretch D (scale Q)=scale (stretch D Q):=by
 suffices (stretch D).comp scale=scale.comp (stretch D) by
  exact DFunLike.congr_fun this Q
 ext i:1
 fin_cases i<;>simp[uVar,vVar,xVar,zVar]<;>ring
theorem restores(hu:jdeg Q≤b):
  stretch D (lower D J b Q)=liftAt D J b Q:=by
 rw[Q.as_sum,map_sum,map_sum,map_sum]
 refine sum_congr rfl fun d hd=> ?_
 have hm:=jdeg_le.mp hu d hd
 have h₀:=Nat.eq_zero_of_le_zero ((degree0 _).trans (zp_jdeg D).le)
 change stretch D (changeU _ (padBoth _ _ _))=changeU _ (pad _ _ _)
 rw[padBoth_mono,pad_mono,map_mul (changeU _),map_mul (changeU _),
  change_fixed _ (degree_free h₀ _),change_fixed _ (degree_free h₀ _),
  change_mono,change_mono]
 simp only[map_mul,map_pow,map_add,stretch_zp,stretch_u,stretch_v,stretch_x,stretch_z,stretch_C,
  mul_pow]
 have he:b-d 0=b-(d 0+d 1)+d 1:=by omega
 rw[he,pow_add]
 ring
def cost(E:ℕ):Fin 4→ℕ:= ![E,E,0,1]
theorem zp_cost(D:Polynomial L)(E:ℕ):
  weightedTotalDegree (cost E) (zp D)≤D.natDegree:=by
 conv_lhs=>rw[D.as_sum_range_C_mul_X_pow,map_sum]
 apply wt_sum
 intro i hi
 rw[map_mul,zp_C,map_pow,zp_X]
 refine(weightedTotalDegree_mul_le ..).trans
  ((Nat.add_le_add_left (weightedTotalDegree_pow_le ..) _).trans ?_)
 rw[weightedTotalDegree_C,wt_var,show cost E 3=1 by rfl,mul_one,zero_add]
 exact Nat.le_of_lt_succ (mem_range.mp hi)
theorem lower_wt(v:Fin 4→ℕ)(hd:weightedTotalDegree v (zp D)≤n)
  (hj:weightedTotalDegree v (zp J)≤v 0)
  (hw:∀d∈Q.support,(b-(d 0+d 1))*n+Finsupp.weight v d≤ m):
  weightedTotalDegree v (lower D J b Q)≤ m:=by
 have h₀:=Nat.eq_zero_of_le_zero ((degree0 _).trans (zp_jdeg D).le)
 have hl:weightedTotalDegree v (uVar+zp J)≤0+v 0:=by
  rw[zero_add]
  exact(wt_add ..).trans (max_le (wt_var _ _).le hj)
 conv_lhs=>rw[Q.as_sum,map_sum]
 apply wt_sum
 intro d he
 change weightedTotalDegree v (changeU _ (padBoth _ _ _))≤_
 rw[padBoth_mono,map_mul,change_fixed _ (degree_free h₀ _)]
 refine(weightedTotalDegree_mul_le ..).trans ((Nat.add_le_add
  ((weightedTotalDegree_pow_le ..).trans (Nat.mul_le_mul_left _ hd))
  (mono_change v hl d (Q.coeff d))).trans ?_)
 rw[mul_zero,zero_add]
 exact hw d he
theorem lower_caps(hd:D.natDegree≤E)(hj:J.natDegree≤E)
  (hq:Q∈strip b w S):
  ∀d∈(lower D J b Q).support,d 0+d 1≤b∧d 1≤w ∧
   d 3<S+(b-(d 0+d 1))*E:=by
 have h₀:jdeg (lower D J b Q)≤b:=by
  refine lower_wt _ (zp_jdeg D).le ((zp_jdeg J).le.trans (Nat.zero_le _)) ?_
  intro d h
  rw[mul_zero,zero_add,exp_weight]
  simpa using (mem_strip.mp hq d h).1
 have h₁:degreeOf 1 (lower D J b Q)≤w:=by
  rw[←weightedTotalDegree_piSingle]
  refine lower_wt _ (zp_wt _ (by simp[Pi.single_apply]) D).le
   ((zp_wt _ (by simp[Pi.single_apply]) J).le.trans (Nat.zero_le _)) ?_
  intro d h
  rw[mul_zero,zero_add,exp_weight]
  simpa[Pi.single_apply] using (mem_strip.mp hq d h).2.1
 have h₃:weightedTotalDegree (cost E) (lower D J b Q)≤S+b*E-1:=by
  refine lower_wt _ ((zp_cost D E).trans hd) ((zp_cost J E).trans hj) ?_
  intro d h
  obtain⟨hu,_,hz⟩:=mem_strip.mp hq d h
  have ha:=congrArg (· * E) (Nat.sub_add_cancel hu)
  rw[exp_weight]
  simp[cost]
  rw[Nat.add_mul (b-(d 0+d 1)),Nat.add_mul] at ha
  clear * - hz ha; omega
 intro d h
 have hl:=jdeg_le.mp h₀ d h
 refine⟨hl,degreeOf_le_iff.mp h₁ d h,?_⟩
 have ht:=(show Finsupp.weight (cost E) d≤_ from Finset.le_sup h).trans h₃
 rw[exp_weight] at ht
 have he:=congrArg (· * E) (Nat.sub_add_cancel hl)
 rw[Nat.add_mul (b-(d 0+d 1)),Nat.add_mul] at he
 have hs:0<S:=by
  by_contra! he'
  have hn:Q=0:=by
   by_contra hne
   obtain⟨e,he⟩:=support_nonempty.mpr hne
   exact(mem_strip.mp hq e he).2.2.not_ge (by omega)
  simp[hn] at h
 simp[cost] at ht
 clear * - he hs ht; omega
/-- Each total degree uses a different number of coefficient slots. -/
abbrev Slots(b w S E m:ℕ):=
 (l:Fin (b+1))×(j:Fin (min l.val w+1)) ×
  Fin (spanAt w m l j)×Fin (S+(b-l.val)*E)
def space(b w S E m:ℕ):Submodule L (Panel ⧸ curtain m):=
 LinearMap.range (mix fun i:Slots b w S E m=>
  trim m (wave i.1 (min i.1 w) i.2.1 i.2.2.1 i.2.2.2))
instance (b w S E m:ℕ):Module.Finite L (space b w S E m):=by
 unfold space
 infer_instance
def saving(b w m:ℕ):= ∑l∈range (b+1),
 ∑j∈range (min l w+1),l*spanAt w m l j
theorem card(b w S E m:ℕ):
  Fintype.card (Slots b w S E m)+E*saving b w m=(S+b*E)*area b w m:=by
 simp only[Slots,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
 rw[saving,area,mul_sum,mul_sum,←Fin.sum_univ_eq_sum_range,←Fin.sum_univ_eq_sum_range,
  ←sum_add_distrib]
 refine sum_congr rfl fun l _=> ?_
 rw[mul_sum,mul_sum,←Fin.sum_univ_eq_sum_range,←Fin.sum_univ_eq_sum_range,←sum_add_distrib]
 refine sum_congr rfl fun j _=> ?_
 have h:=Nat.le_of_lt_succ l.isLt
 change spanAt w m l j*(S+(b-l.val)*E)+E*(l.val*spanAt w m l j) =
  (S+b*E)*spanAt w m l j
 rw[show S+b*E=S+(b-l.val)*E+l.val*E by
  rw[add_assoc,←add_mul,Nat.sub_add_cancel h]]
 ring
theorem rank(b w S E m:ℕ):
  finrank L (space b w S E m)+E*saving b w m≤(S+b*E)*area b w m:=by
 rw[←card]
 exact Nat.add_le_add_right ((LinearMap.finrank_range_le _).trans (finrank_pi L).le) _
variable{l j r:ℕ}
theorem wave_mem(hl:l≤b)(hj:j≤ min l w)(hk:k<S+(b-l)*E)(a:ℕ):
  trim m (wave l (min l w) j a k)∈space b w S E m:=by
 by_cases ha:a<spanAt w m l j
 · exact in_mix _ (⟨⟨l,Nat.lt_succ_of_le hl⟩,⟨j,Nat.lt_succ_of_le hj⟩,
    ⟨a,ha⟩,⟨k,hk⟩⟩:Slots b w S E m)
 · have hx:m≤a+(l-min l w)+2*j:=by unfold spanAt at ha;clear * - ha; omega
   have he:xVar^m∣wave l (min l w) j a k:=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
     (dvd_mul_of_dvd_left (pow_dvd_pow _ hx) _) _) _) _
   rw[trim_zero.mpr he]
   exact Submodule.zero_mem _
theorem wave_space(hl:l≤b)(hj:j≤r)(hr:r≤ min l w)
  (hk:k<S+(b-l)*E)(a:ℕ):
  trim m (wave l r j a k)∈space b w S E m:=by
 obtain⟨n,hn⟩:=Nat.exists_eq_add_of_le hr
 clear hr
 induction n generalizing j r a with
 | zero=>
  simp only[add_zero] at hn
  subst r
  exact wave_mem hl hj hk a
 | succ n ih=>
  have hb:r<l:=by omega
  rw[wave_step hj hb,map_sub]
  exact Submodule.sub_mem _ (ih (by omega:j≤r+1) _ (by omega))
   (ih (by omega:j+1≤r+1) _ (by omega))
theorem scaled(hd:D.natDegree≤E)(hj:J.natDegree≤E)
  (hq:Q∈strip b w S)(m:ℕ):
  trim m (scale (lower D J b Q))∈space b w S E m:=by
 rw[(lower D J b Q).as_sum,map_sum,map_sum]
 refine Submodule.sum_mem _ fun d h=> ?_
 obtain⟨hu,hv,hz⟩:=lower_caps hd hj hq d h
 rw[scale_unit,map_smul]
 exact Submodule.smul_mem _ _
  (wave_space hu (Nat.zero_le _) (le_min (Nat.le_add_left ..) hv) hz _)
abbrev Data(q:I→ℕ) (b w S E m:ℕ):=
 (i:I)→space b w (S+b) E (alt (q i) m)
instance (q:I→ℕ) (b w S E m:ℕ):Module.Finite L (Data q b w S E m):=by
 unfold Data
 infer_instance
def charge(q:I→ℕ)(b w S E m:ℕ):=
 (S+b+b*E)*(quartic q*area b w m)-E*(quartic q*saving b w m)
theorem total(q:I→ℕ)(b w S E m:ℕ):
  finrank L (Data q b w S E m)≤charge q b w S E m:=by
 let _:∀i:I,Module.Free L (space b w (S+b) E (alt (q i) m)):=fun i=>inferInstance
 have ha (i:I):area b w (alt (q i) m)=if q i=4 then area b w m else 0:=by
  unfold alt
  split
  · rfl
  · exact area_zero ..
 have hs (i:I):saving b w (alt (q i) m)=if q i=4 then saving b w m else 0:=by
  unfold alt
  split
  · rfl
  · have hz (l j:ℕ):spanAt w 0 l j=0:=by unfold spanAt;omega
    simp[saving,hz]
 have hx:=sum_le_sum (s:=univ) (fun (i:I) _=>rank b w (S+b) E (alt (q i) m))
 rw[sum_add_distrib,←mul_sum,←mul_sum] at hx
 simp only[ha,hs,←sum_filter,sum_const,smul_eq_mul,quartic] at hx
 rw[finrank_pi_fintype,charge]
 exact Nat.le_sub_of_add_le hx
def projection(A:Frame)(P:Panel)(b:ℕ):Panel →ₗ[L] Panel:=
 (lower (top (A.move P)) (line (A.move P)) b).comp A.move.toLinearMap
theorem room(he:degreeOf 3 P+4≤E)(hu:jdeg P≤4)
  (hq:Q∈strip b w S)(A:Frame)(m:ℕ):
  trim m (scale (projection A P b Q))∈space b w (S+b) E m:=by
 have hz:=(A.move_seed P).trans ((Nat.add_le_add_left hu _).trans he)
 exact scaled ((Apex.face_degree _ 4 0 0).trans hz) ((Apex.face_degree _ 2 1 1).trans hz)
  (A.move_strip hq) _
def panel(A:I→Frame)(q:I→ℕ)(he:degreeOf 3 P+4≤E)
  (hu:jdeg P≤4)(b w S h m:ℕ):
  box b w S h →ₗ[L] Data q b w S E m:=
 LinearMap.pi fun i=>
  ((trim (alt (q i) m)).comp (scale.toLinearMap.comp
   ((projection (A i) P b).comp (box b w S h).subtype))).codRestrict _
   fun Q=>room he hu (box_strip Q.property) (A i) _
theorem restore_target(A:Frame)(hb:jdeg Q≤b):
  stretch (top (A.move P)) (scale (projection A P b Q))=scale (targetPoly A P b Q):=by
 rw[commutes]
 exact congrArg (fun R:Panel=>scale R) (restores (Q:=A.move Q) (b:=b)
  (D:=top (A.move P)) (J:=line (A.move P)) ((A.move_jdeg Q).trans hb))
theorem panel_zero{A:I→Frame}{q:I→ℕ}
  {he:degreeOf 3 P+4≤E}{hu:jdeg P≤4}
  {Q:box b w S h}(hz:panel A q he hu b w S h m Q=0)(i:I):
  xVar^(alt (q i) m)∣scale (targetPoly (A i) P b Q.val):=by
 have hg:xVar^(alt (q i) m)∣scale (projection (A i) P b Q.val):=
  trim_zero.mp (congrArg Subtype.val (congrFun hz i))
 have ht:=map_dvd (stretch (top ((A i).move P))) hg
 have hb:jdeg Q.val≤b:=
  jdeg_le.mpr fun d hd=>(mem_box.mp Q.property d hd).1
 rw[map_pow,stretch_x,restore_target (A i) hb] at ht
 exact ht
end Fibre
end Miss
end Pressure
end Quartz72
end
/- QuartzMissTrain -/
noncomputable section
namespace Quartz72
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
namespace Pressure
open Module
namespace Miss
open Congruence Axis.Flank Germ Sheet
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{f:Decoders}{P Q:Panel}{q:I→ℕ}{z:K}
 {b v m u k l S h E μ ν:ℕ}
def depth(q:I→ℕ)(m u l k a μ ν:ℕ):=
 m*target+u*(cnt q 5-μ)+l*(quartic q-ν)+k*a
def fee(q:I→ℕ)(b v S l E:ℕ):=
 Fibre.charge q b v S E l
theorem train{A:I→Frame}{J:Switch}(hJ:Layout J a)
  (hi:Irreducible P)(hj:jdeg P=4)(hv:degreeOf 1 P=1)
  (he:degreeOf 3 P+4≤E)(hh:Exact A P q)
  (hb:Bounds (plan q b v m u l) P k S h)
  (hc:fits P (plan q b v m u l) q S h a k (fee q b v S l E)):
  ∃Q∈box b v S h, ¬P∣Q∧trained₄ A q (plan q b v m u l) P Q ∧
   residue J P Q b k∧ ∀i,xVar^(alt (q i) l)∣scale (targetPoly (A i) P b Q):=by
 have hd:=Fibre.total q b v S E l
 obtain⟨Q,hnd,ht,hr,hg⟩:= @Congruence.train P a k S J h (plan q b v m u l) q A hJ hi hj hv hh hb
  (Fibre.Data q b v S E l) inferInstance inferInstance inferInstance
  (Fibre.panel A q he hj.le b v S h l) (lt_of_le_of_lt (Nat.add_le_add_left hd _) hc)
 exact⟨Q,Q.property,hnd,ht,hr,Fibre.panel_zero hg⟩
theorem fixed(hh:Input r g t B V F a w)(ho:Output B V F g f w t)
  (ha:Function.Injective fun i=>(frame r B V F w i).α)
  (hz:z∈t)(hi:Irreducible P)(hj:jdeg P=4)(hv:degreeOf 1 P=1)
  (hex:Exact (frame r B V F w) P q)
  (he:sample (raw f z) (label z) P=0)(hq:jdeg Q≤b)
  (ht:trained₄ (frame r B V F w) q (plan q b v m u l) P Q)
  (hr:residue (bank B V F w) P Q b k)
  (hg:∀i,xVar^(alt (q i) l)∣scale (targetPoly (frame r B V F w i) P b Q))
  (hl:lost₄ (frame r B V F w) (raw f z) (label z) q≤μ)
  (hm:lost P (frame r B V F w) q (raw f z) (label z)≤ν)
  (hx:Pressure.ht Q<depth q m u l k a μ ν):sample (raw f z) (label z) Q=0:=by
 by_contra hn
 have hd:=residue_dvd hr (bank_transfer hh ho).toBase (bank_fit hh ho hz)
  (bank_coprime hh hz _) hj hq he
 rw[bank_value hh] at hd
 have hy:=floor_degree ha (ho.degree hh hz) hn hd (lift_clean (hh.safe z hz))
  _ (order hi hj.le hv hex he hq ht hg)
 rw[lift_degree,hh.height z hz] at hy
 exact hx.not_ge ((Nat.add_le_add_right (credit (ho.hits hh hz) hl hm _ _ _) _).trans hy)
end Miss
end Pressure
end Quartz72
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzMissReach -/
noncomputable section
namespace Quartz72
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
namespace Pressure
section
open Module
namespace Miss
open Congruence Axis.Flank Germ Sheet
section
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{f:Decoders}{P Q:Panel}{q:I→ℕ}{z:K}
 {b v m u k l S h E μ ν:ℕ}
theorem reach(hh:Input r g t B V F a w)(ho:Output B V F g f w t)
  (hΓ:Γ⊆t)(hg:GridData (frame r B V F w) (raw f) Γ)
  (hi:Irreducible P)(hu:jdeg P=4)(hv:degreeOf 1 P=1)
  (hprofile:Exact (frame r B V F w) P q)(hz:Solves (raw f) Γ P)
  (he:degreeOf 3 P+4≤E)(hb:Bounds (plan q b v m u l) P k S h)
  (hd:h≤depth q m u l k a μ ν)
  (hl:∀z∈Γ,lost₄ (frame r B V F w) (raw f z) (label z) q≤μ)
  (hm:∀z∈Γ,lost P (frame r B V F w) q (raw f z) (label z)≤ν)
  (hc:fits P (plan q b v m u l) q S h a k (fee q b v S l E)):
  let n:=b+3*v
  let c:=S+v*E+n
  10000*Γ.card≤10000*n+10000*c+89000*(n-1)*c:=by
 obtain⟨Q,hQ,hnd,hq,hr,ht⟩:=train (layout hh ho) hi hu hv he hprofile hb hc
 have hne:Q≠0:=fun hz=>hnd (hz ▸ dvd_zero _)
 obtain⟨h₀,h₁,hz',hx⟩:=box_caps hQ hne
 have he':=(cancel_seed P h₁).trans
  (Nat.add_le_add hz'.le (Nat.mul_le_mul_left _ (show degreeOf 3 P≤E by omega)))
 have hn:2≤b+3*v:=by have:4≤b:=hb.regular.1;omega
 refine hg.values (Subset.refl _) (cancel_ne hi hv h₁ hnd) (cancel_low hv.le _ _)
  (cancel_degree₄ hu.le h₀ h₁) he' hn hb.size ?_
 intro z hz₀
 exact cancel_zero h₁ (hz z hz₀)
  (fixed hh ho hg.injective (hΓ hz₀) hi hu hv hprofile (hz z hz₀) h₀ hq hr ht
   (hl z hz₀) (hm z hz₀) (hx.trans_le hd))
end
section
open Axis
/- QuartzMissLayer -/
section
theorem layer_floor(b w h:ℕ):
  cols b w*h≤layers b w h+d₀*weights b w:=by
 rw[layers,cols,weights,mul_sum,sum_mul,←sum_add_distrib]
 refine sum_le_sum fun i _=> ?_
 rw[←Nat.mul_assoc d₀,Nat.mul_comm (d₀*i),←Nat.left_distrib]
 exact Nat.mul_le_mul_left _ (by omega)
theorem column_exact{i h H:ℕ}(w:ℕ)(hh:d₀*i+H≤h):
  (min i w+1)*(h-H-d₀*i)+d₀*(i*(min i w+1))+(min i w+1)*H =
   (min i w+1)*h:=by
 rw[←Nat.mul_assoc d₀,Nat.mul_comm (d₀*i),←Nat.left_distrib,←Nat.left_distrib]
 congr 1
 omega
theorem column_top(b w h H:ℕ):
  (min b w+1)*(h-H-d₀*b)+d₀*(b*(min b w+1))+(min b w+1)*H ≤
   (min b w+1)*h+(w+1)*(d₀*b+H-h):=by
 rw[←Nat.mul_assoc d₀,Nat.mul_comm (d₀*b),←Nat.left_distrib,←Nat.left_distrib]
 have he:h-H-d₀*b+d₀*b+H=h+(d₀*b+H-h):=by omega
 rw[he,mul_add]
 exact Nat.add_le_add_left
  (Nat.mul_le_mul_right _ (Nat.add_le_add_right (min_le_right b w) _)) _
theorem layer_ceiling_one{b w h H:ℕ}(hh:d₀*b+H≤h+d₀):
  layers b w (h-H)+d₀*weights b w+cols b w*H ≤
   cols b w*h+(w+1)*(d₀*b+H-h):=by
 rw[layers,cols,weights,mul_sum,sum_mul,sum_mul,
  ←sum_add_distrib,←sum_add_distrib,sum_range_succ,sum_range_succ]
 conv_rhs=>rw[add_assoc]
 refine Nat.add_le_add (le_of_eq (sum_congr rfl fun i hi=>column_exact w ?_))
  (column_top ..)
 have hi':=Nat.mul_le_mul_left d₀ (mem_range.mp hi)
 rw[Nat.mul_succ] at hi'
 omega
/-- A second terminal column can be short when the requested height is small.
Its exact deficit is the excess of the first deficit over one degree step. -/
theorem layer_ceiling{b w h H:ℕ}(hh:d₀*b+H≤h+d₀+d₀):
  layers b w (h-H)+d₀*weights b w+cols b w*H ≤
   cols b w*h+(w+1)*((d₀*b+H-h)+(d₀*b+H-h-d₀)):=by
 cases b with
 | zero=>
  have ht:=column_top 0 w h H
  have ha:=Nat.zero_le ((w+1)*(d₀*0+H-h-d₀))
  simp only[layers,cols,weights,sum_range_succ,sum_range_zero,zero_add]
  linarith only[ht,ha]
 | succ b=>
  have hc:d₀*b+H≤h+d₀:=by
   rw[Nat.mul_succ] at hh
   omega
  have hl:=layer_ceiling_one (w:=w) hc
  have ht:=column_top (b+1) w h H
  have hs:d₀*(b+1)+H-h-d₀=d₀*b+H-h:=by
   rw[Nat.mul_succ]
   omega
  rw[hs]
  simp only[layers,cols,weights,sum_range_succ] at hl ⊢
  linarith only[hl,ht]
theorem layers_cut{b w h x H:ℕ}(hb:4≤b)(hw:1≤w)
  (hh:d₀*b+x≤h+d₀+d₀)(hx:4*d₀+x≤H):
  layers (b-4) (w-1) (h-H)+d₀*weights (b-4) (w-1) +
   cols (b-4) (w-1)*(4*d₀+x) ≤
    cols (b-4) (w-1)*h+w*((d₀*b+x-h)+(d₀*b+x-h-d₀)):=by
 have he:d₀*(b-4)+(4*d₀+x)=d₀*b+x:=by
  rw[←add_assoc,Nat.mul_comm 4,←Nat.mul_add,Nat.sub_add_cancel hb]
 have hl:=layer_ceiling (w:=w-1) (show d₀*(b-4)+(4*d₀+x)≤h+d₀+d₀ by rwa[he])
 rw[Nat.sub_add_cancel hw,he] at hl
 exact(Nat.add_le_add_right (Nat.add_le_add_right
  (layers_mono (Nat.sub_le_sub_left hx _)) _) _).trans hl
end
/- QuartzMissStage -/
section
structure Stage extends Plate where
 l:ℕ
 k:ℕ
 ν:ℕ
 f₄:ℕ
 p₄:ℕ
 miss:ℕ
 upper:ℕ
 lower:ℕ
 saved:ℕ
namespace Stage
variable(d:Stage)
def scheme(q:I→ℕ):=Miss.plan q d.B d.w d.m d.u d.l
def altitude(q:I→ℕ)(a:ℕ):=Miss.depth q d.m d.u d.l d.k a d.μ d.ν
/-- The moving case bounds the number of fourth contacts by the
height excess, at most 131073 plus the number of fifth contacts. -/
def fourthCap:=min sites (131073+d.hi)
def omitted:=(d.fourthCap+d.ν)/(d.ν+1)
def allFees(j n:ℕ):=d.total j+n*d.f₄
def subFees(j n:ℕ):=d.small j+n*d.p₄
structure Safe:Prop where
 base:d.toPlate.Safe
 short:d.l≤4
 low:4≤d.k
 high:d.k≤128
 width:d.w≤64
 miss:d.miss≤100000
 upper:d.upper≤1000000
 depth:d.m*target+(d.u+d.l)*sites+d.k*21100≤80000000
 rate:(10000+89000*(d.jet-1))*(d.s+d.w)+10000*(d.dropped+d.omitted)≤10000*391970
structure Match:Prop where
 base:d.toPlate.Match
 full:area d.B d.w (d.m+d.l)=d.f+d.f₄
 small:area (d.B-4) (d.w-1) (d.m+d.l-4)+d.v+d.y=d.F+d.p₄
 rank:area d.B d.w d.l=d.miss
 upper:(d.w+1)*tri d.k=d.upper
 lower:d.w*tri (d.k-4)=d.lower
 saved:Fibre.saving d.B d.w d.l=d.saved
def Budget(r a m b j n x h:ℕ):Prop:=
 d.s*(d.allFees j n+d₀*d.H+a*d.upper)+(d.s+d.B)*(n*d.miss) +
  r*(d.c*h+d.w*((d₀*d.B+x-h)+(d₀*d.B+x-h-d₀))+m*d.v+b*d.y)+1000000 ≤
 d.s*(d.C*h)+r*(d.subFees j n+d₀*d.t+d.c*(4*d₀+x)+a*d.lower)+n*d.saved
def Accounts(a m b j n x h:ℕ):Prop:=
 d₀*d.B+x≤h+d₀+d₀∧d.Budget d.s a m b j n x h∧d.Budget (d.s-1) a m b j n x h
theorem full_at(hm:d.Match)(i:ℕ):
  area d.B d.w (need i d.m d.u d.l) =
   d.f+(if 5≤ i then d.e else 0)+if i=4 then d.f₄ else 0:=by
 by_cases hi:i=4
 · simpa[hi,need,alt] using hm.full
 · simpa[hi,need,alt] using d.toPlate.fee_at hm.base i
theorem sub_at(hm:d.Match){i:ℕ}(hi:i≤5):
  d.F+(if 5≤ i then d.p else 0)+(if i=4 then d.p₄ else 0) ≤
  area (d.B-4) (d.w-1) (need i d.m d.u d.l-i) +
   (if 3≤ i then d.v else 0)+(if 4≤ i then d.y else 0):=by
 by_cases he:i=4
 · simpa[he,need,alt] using hm.small.ge
 · simpa[he,need,alt] using d.toPlate.sub_at hm.base hi
theorem max_at(hs:d.Safe)(hm:d.Match){i:ℕ}(hi:i≤5):
  area d.B d.w (need i d.m d.u d.l) +
  area (d.B-4) (d.w-1) (need i d.m d.u d.l-i)≤10000000:=by
 by_cases he:i=4
 · have hu:=hs.base.2.2.2.2.1
   have hl:=hs.short
   have hh:need i d.m d.u d.l=d.m+d.l:=by simp[need,he,alt]
   rw[hh]
   refine(Nat.add_le_add (Plan.area_mono (Nat.add_le_add_left (show d.l≤d.u by omega) d.m))
    (Plan.area_mono (show d.m+d.l-i≤d.m+d.u-5 by omega))).trans ?_
   exact d.toPlate.max_at hs.base hm.base (i:=5) le_rfl
 · simpa[he,need,alt] using d.toPlate.max_at hs.base hm.base hi
end Stage
end
namespace Stage
variable(d:Stage)
/- QuartzMissFee -/
section
theorem full(hm:d.Match)(q:I→ℕ):
  (d.scheme q).fullFee=d.allFees (cnt q 5) (quartic q):=by
 simp only[Scheme.fullFee,scheme,Miss.plan,d.full_at hm,sum_add_distrib,
  ←sum_filter,sum_const,smul_eq_mul,card_univ,IRSProfile.card_index]
 rfl
theorem sum_generic{ι:Type} [Fintype ι](hi:Fintype.card ι=262144)
  (hs:d.Safe)(hm:d.Match){q:ι→ℕ}(hq:∀i,q i≤5):
  (∑i,area d.B d.w (need (q i) d.m d.u d.l)) +
  (∑i,area (d.B-4) (d.w-1) (need (q i) d.m d.u d.l-q i)) ≤
   262144*10000000:=by
 rw[←hi]
 exact Plate.sum_abstract _ _ (fun i=>d.max_at hs hm (hq i))
theorem sum_bound(hs:d.Safe)(hm:d.Match){q:I→ℕ}(hq:∀i,q i≤5):
  (d.scheme q).fullFee+(d.scheme q).subFee q≤262144*10000000:=by
 simp only[Scheme.fullFee,Scheme.subFee,scheme,Miss.plan]
 exact d.sum_generic (by rw[IRSProfile.card_index]) hs hm hq
theorem sub_generic{ι:Type} [Fintype ι](hi:Fintype.card ι=sites)(hm:d.Match)
  {q:ι→ℕ}(hq:∀i,q i≤5):
  sites*d.F+(univ.filter fun i=>5≤q i).card*d.p +
   (univ.filter fun i=>q i=4).card*d.p₄ ≤
   (∑i,area (d.B-4) (d.w-1) (need (q i) d.m d.u d.l-q i)) +
   (univ.filter fun i=>3≤q i).card*d.v +
   (univ.filter fun i=>4≤q i).card*d.y:=by
 have hh:=sum_le_sum (s:=univ) fun i _=>d.sub_at hm (hq i)
 simp only[sum_add_distrib,←sum_filter,sum_const,smul_eq_mul,card_univ] at hh
 rw[hi] at hh
 exact hh
theorem small(hm:d.Match){q:I→ℕ}(hq:∀i,q i≤5):
  d.subFees (cnt q 5) (quartic q)≤(d.scheme q).subFee q+cnt q 3*d.v+cnt q 4*d.y:=by
 simp only[subFees,Plate.small,cnt,quartic,Scheme.subFee,scheme,Miss.plan]
 exact d.sub_generic (by rw[IRSProfile.card_index]) hm hq
theorem interior(hs:d.Safe)(hm:d.Match)
  {q:I→ℕ}(hq:∀i,q i≤5){a H x h r:ℕ}
  (hd:d₀*d.B+x≤h+d₀+d₀)(hh:4*d₀+x≤H)
  (hb:d.Budget r a (cnt q 3) (cnt q 4) (cnt q 5) (quartic q) x h):
  d.s*((d.scheme q).fullFee+a*d.upper)+(d.s+d.B)*(quartic q*d.miss) +
   r*layers (d.B-4) (d.w-1) (h-H)+1000000 ≤
  d.s*layers d.B d.w h+r*((d.scheme q).subFee q+a*d.lower)+quartic q*d.saved:=by
 have hc:=layers_cut hs.base.1 hs.base.2.2.1 hd hh
 rw[hm.base.2.2.1,hm.base.2.2.2.1] at hc
 have hl:=layer_floor d.B d.w h
 rw[hm.base.1,hm.base.2.1] at hl
 have hm':=d.small hm hq
 rw[d.full hm]
 unfold Budget at hb
 linarith only[hb,Nat.mul_le_mul_left r hc,Nat.mul_le_mul_left r hm',
  Nat.mul_le_mul_left d.s hl]
end
/- QuartzMissCheck -/
section
theorem error_bound{q:I→ℕ}(hs:d.Safe)(hm:d.Match)
  (hq:∀i,q i≤5){a E:ℕ}(ha:a≤21100)(hE:2130706434≤E):
  d.B*((d.scheme q).fullFee+(d.scheme q).subFee q+a*d.upper+quartic q*d.miss)
   + (d.w+1)*d.k*(d.k*100000000)<1000000*E:=by
 have hn:quartic q≤262144:=by
  have hh:=count_four q
  have hl:=cnt_le q 4
  unfold sites at *
  omega
 have hx:=Nat.mul_le_mul hs.base.2.1 (Nat.add_le_add
  (Nat.add_le_add (d.sum_bound hs hm hq) (Nat.mul_le_mul ha hs.upper))
  (Nat.mul_le_mul hn hs.miss))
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
theorem fee_eq(hm:d.Match)(S a:ℕ):
  Congruence.fee d.k d.w S a=S*(a*d.upper)+(d.w+1)*d.k*(d.k*100000000):=by
 rw[Congruence.fee,←hm.upper]
 ring
theorem rebate_eq(hm:d.Match)(S a:ℕ):
  Congruence.rebate d.k d.w S a=S*(a*d.lower):=by
 rw[Congruence.rebate,←hm.lower]
 ring
theorem budget(hs:d.Safe)(hm:d.Match){q:I→ℕ}
  (hq:∀i,q i≤5){a E h:ℕ}{P:Panel}
  (ha:a≤21100)(hE:2130706434≤E)(he:degreeOf 3 P≤E)
  (hH:4*d₀≤ht P)
  (hc:d.Accounts a (cnt q 3) (cnt q 4) (cnt q 5) (quartic q) (ht P-4*d₀) h):
  fits P (d.scheme q) q (d.s*E) h a d.k (Miss.fee q d.B d.w (d.s*E) d.l E):=by
 have hh:4*d₀+(ht P-4*d₀)≤ht P:=by omega
 change (d.s*E-degreeOf 3 P)*layers (d.B-4) (d.w-1) (h-ht P) +
  (d.s*E+d.B)*(d.scheme q).fullFee+Congruence.fee d.k d.w (d.s*E+d.B) a +
  Miss.fee q d.B d.w (d.s*E) d.l E <
  d.s*E*layers d.B d.w h+(d.s*E-degreeOf 3 P-d.B)*(d.scheme q).subFee q +
  Congruence.rebate d.k d.w (d.s*E-degreeOf 3 P) a
 rw[d.fee_eq hm,d.rebate_eq hm,Miss.fee,Fibre.charge,hm.rank,hm.saved]
 have hg:=Fibre.card d.B d.w 0 1 d.l
 rw[hm.rank,hm.saved,one_mul,zero_add,mul_one] at hg
 have hcost:quartic q*d.saved≤d.B*(quartic q*d.miss):=by
  rw[mul_left_comm d.B]
  exact Nat.mul_le_mul_left _ (by omega)
 exact combine hs.base.2.2.2.1 he (d.error_bound hs hm hq ha hE) hcost
  (d.interior hs hm hq hc.1 hh hc.2.1) (d.interior hs hm hq hc.1 hh hc.2.2)
end
/- QuartzMissPrice -/
section
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{f:Decoders}{P Q:Panel}{q:I→ℕ}{z:K}
 {b v m u k l S h E μ ν:ℕ}
theorem gap:d.fourthCap≤(d.ν+1)*d.omitted:=by
 have hh:=Nat.div_add_mod (d.fourthCap+d.ν) (d.ν+1)
 have ht:(d.fourthCap+d.ν)%(d.ν+1)<d.ν+1:=Nat.mod_lt _ (Nat.succ_pos d.ν)
 unfold omitted
 omega
theorem discard{A:I→Frame}{g:K→ Polynomial L}(hh:Exact A P q)
  (hi:Irreducible P)(hu:jdeg P≤4)(hv:degreeOf 1 P=1)
  (he:degreeOf 3 P+4≤E)(hf:Solves g Γ P)(hn:cnt q 4≤d.fourthCap):
  (bad d.ν P A q g Γ).card≤d.omitted*E:=by
 apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos d.ν)
 rw[←Nat.mul_assoc]
 exact(bad_price hi hu hv he hh hf d.ν).trans
  (Nat.mul_le_mul_right _ (hn.trans d.gap))
theorem retain{A:I→Frame}{g:K→ Polynomial L}(hh:Exact A P q)
  (hi:Irreducible P)(hu:jdeg P≤4)(hv:degreeOf 1 P=1)
  (he:degreeOf 3 P+4≤E)(hf:Solves g Γ P)(hk:cnt q 5≤d.hi)(hn:cnt q 4≤d.fourthCap):
  ∃Δ⊆Γ,Γ.card-Δ.card≤(d.dropped+d.omitted)*E ∧
   (∀z∈Δ,lost₄ A (g z) (label z) q≤d.μ) ∧
   (∀z∈Δ,lost P A q (g z) (label z)≤d.ν):=by
 let Λ:=Γ.filter fun z=> ¬d.μ<lost₄ A (g z) (label z) q
 let Δ:=Λ.filter fun z=> ¬d.ν<lost P A q (g z) (label z)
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
 clear * - h₁ h₂ ht hs; omega
theorem bounds(hs:d.Safe)(ha:a≤21100)(hE:2130706434≤E)
  (hx:ht P≤900000)(q:I→ℕ):
  Bounds (d.scheme q) P d.k (d.s*E) (d.altitude q a):=by
 have hg:d.k≤d.s*E:=hs.high.trans ((show 128≤E by omega).trans
  (Nat.le_mul_of_pos_left _ hs.base.2.2.2.1))
 refine⟨⟨hs.base.1,hs.base.2.2.1⟩,hs.base.2.2.2.2.2.1,hs.low,hs.high.trans
  Dp,hg.trans (Nat.le_add_right ..),hx,?_⟩
 have hn:quartic q≤ sites:=by have:=count_four q;have:=cnt_le q 4;omega
 have he:=hs.depth
 rw[add_mul,←add_assoc] at he
 exact(Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left
  (Nat.mul_le_mul_left d.u ((Nat.sub_le ..).trans (cnt_le q 5))) _)
  (Nat.mul_le_mul_left d.l ((Nat.sub_le ..).trans hn))) (Nat.mul_le_mul_left d.k ha)).trans he
theorem price(hs:d.Safe)(hm:d.Match)
  (hh:Input r g t B V F a w)(ho:Output B V F g f w t)
  (hΓ:Γ⊆t)(hg:GridData (frame r B V F w) (raw f) Γ)
  (hi:Irreducible P)(hu:jdeg P=4)(hv:degreeOf 1 P=1)
  (hprofile:Exact (frame r B V F w) P q)(hz:Solves (raw f) Γ P)
  (he:degreeOf 3 P+4≤E)(hE:2130706434≤E)
  (hq:∀i,q i≤5)(hk:cnt q 5≤d.hi)(hx:ht P≤900000)
  (hfour:cnt q 4≤d.fourthCap)
  (hc:d.Accounts a (cnt q 3) (cnt q 4) (cnt q 5) (quartic q)
   (ht P-4*d₀) (d.altitude q a)):Γ.card≤391972*E:=by
 obtain⟨Δ,hΔ,hcost,hl,hr⟩:=d.retain hprofile hi hu.le hv he hz hk hfour
 have ha:a≤21100:=by have:=hh.lower;have:=hh.cap;omega
 have hd:=d.budget hs hm hq ha hE (show degreeOf 3 P≤E by omega) (quartic_ht hu) hc
 have ht:=reach hh ho (hΔ.trans hΓ) (hg.mono hΔ) hi hu hv hprofile
  (fun z hz'=>hz z (hΔ hz')) he (d.bounds hs ha hE hx q) le_rfl hl hr hd
 exact(show Γ.card≤Γ.card-Δ.card+Δ.card by omega).trans
  (Plate.rate hE hs.base.2.2.2.2.2.1 hs.rate hcost ht)
end
/- QuartzMissMotion -/
section
def Motion(a m n j x:ℕ):Prop:=
 m≤ sites∧n≤x∧x≤131073+j∧x≤n+5547+2*a ∧
  m+j+n≤d₀+5547+2*a+2*x
def Valid:Prop:=
 ∀(a m n j t x h:ℕ),
  d.lo≤j→j≤d.hi→a≤21100→Motion a m n j x→t+j=n →
  d.m*target+d.u*j+d.l*t+d.k*a≤h+d.u*d.μ+d.l*d.ν →
  d.Accounts a m n j t x h
theorem lower_bound(q:I→ℕ)(a:ℕ):
  d.m*target+d.u*cnt q 5+d.l*quartic q+d.k*a≤d.altitude q a+d.u*d.μ+d.l*d.ν:=by
 rw[altitude,Miss.depth,Nat.mul_sub,Nat.mul_sub]
 omega
theorem motion{a m n j x b:ℕ}(hm:m≤ sites)(hn:n≤x)
  (ho:d₀+3*x< m+j+n+n)
  (hb:b≤a+5547)(hr:m+j+n≤d₀+b+a+2*x):
  Motion a m n j x:=by
 unfold Motion
 unfold sites d₀ at *
 omega
theorem cap{m n j H:ℕ}(hm:m≤ sites)(hn:n≤ sites)(hj:j≤ sites)
  (ho:d₀+3*(H-4*d₀)< m+j+n+n):H≤900000:=by
 unfold sites d₀ at *
 omega
end
/- QuartzMissOne -/
section
end
/- QuartzMissBridge -/
section
def motionBridge:Stage:=⟨⟨83,23,60,210,266,0,175,700,1740,81640,1587,70909,31684,356476,28474,1081,1058,323311⟩,2,26,50,2399,2139,49,8424,5819,576⟩
theorem motionBridge_safe:motionBridge.Safe:=by
 exact⟨by unfold Plate.Safe;decide+kernel,by decide,by decide,by decide,by decide,
  by decide,by decide,by decide,by decide⟩
theorem motionBridge_match:motionBridge.Match:=by
 exact⟨by unfold Plate.Match;decide+kernel,by decide+kernel,by decide+kernel,
  by decide+kernel,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem motionBridge_valid:motionBridge.Valid:=by
 simp only[Valid,Motion,Accounts,Budget,allFees,subFees,Plate.total,Plate.small,sites,
  d₀,target,motionBridge]
 intro a m n j t x h hlo hhi ha hv ht hh
 clear * - hlo hhi ha hv ht hh; omega
end
/- QuartzMissTwo -/
section
def motionTwo:Stage:=⟨⟨69,18,49,170,336,0,700,5000,1159,44916,1035,37794,17005,191900,14898,693,675,170166⟩,2,26,60,1577,1368,39,6669,4554,361⟩
theorem motionTwo_safe:motionTwo.Safe:=by
 exact⟨by unfold Plate.Safe;decide+kernel,by decide,by decide,by decide,by decide,
  by decide,by decide,by decide,by decide⟩
theorem motionTwo_match:motionTwo.Match:=by
 exact⟨by unfold Plate.Match;decide+kernel,by decide+kernel,by decide+kernel,
  by decide+kernel,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem motionTwo_valid:motionTwo.Valid:=by
 simp only[Valid,Motion,Accounts,Budget,allFees,subFees,Plate.total,Plate.small,sites,
  d₀,target,motionTwo]
 intro a m n j t x h hlo hhi ha hv ht hh
 clear * - hlo hhi ha hv ht hh; omega
end
/- QuartzMissThree -/
section
def motionThree:Stage:=⟨⟨57,17,35,239,389,80,5000,262144,891,28938,782,23647,7770,207426,6545,425,408,180999⟩,2,26,180,1008,833,37,6318,4301,324⟩
theorem motionThree_safe:motionThree.Safe:=by
 exact⟨by unfold Plate.Safe;decide+kernel,by decide,by decide,by decide,by decide,
  by decide,by decide,by decide,by decide⟩
theorem motionThree_match:motionThree.Match:=by
 exact⟨by unfold Plate.Match;decide+kernel,by decide+kernel,by decide+kernel,
  by decide+kernel,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem motionThree_valid:motionThree.Valid:=by
 simp only[Valid,Motion,Accounts,Budget,allFees,subFees,Plate.total,Plate.small,sites,
  d₀,target,motionThree]
 intro a m n j t x h hlo hhi ha hv ht hh
 clear * - hlo hhi ha hv ht hh; omega
end
/- QuartzMissMoving -/
section
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{f:Decoders}{P Q:Panel}{q:I→ℕ}{z:K}
 {b v m u k l S h E μ ν:ℕ}
theorem schedules(j:ℕ)(hj:j≤ sites)(hs:¬ j≤175):
  ∃d:Stage,d.Safe∧d.Match∧d.Valid∧d.lo≤j∧j≤d.hi:=by
 by_cases h₀:j≤700
 · exact⟨motionBridge,motionBridge_safe,motionBridge_match,motionBridge_valid,
    (lt_of_not_ge hs).le,h₀⟩
 by_cases h₂:j≤5000
 · exact⟨motionTwo,motionTwo_safe,motionTwo_match,motionTwo_valid,
    (lt_of_not_ge h₀).le,h₂⟩
 exact⟨motionThree,motionThree_safe,motionThree_match,motionThree_valid,
  (lt_of_not_ge h₂).le,hj⟩
theorem moving(hj0:¬ cnt q 5≤175)(hh:Input r g t B V F a w)(ho:Output B V F g f w t)
  (hΓ:Γ⊆t)(hg:GridData (frame r B V F w) (raw f) Γ)
  (hi:Irreducible P)(hu:jdeg P=4)(hv:degreeOf 1 P=1)
  (hprofile:Exact (frame r B V F w) P q)(hz:Solves (raw f) Γ P)
  (he:degreeOf 3 P+4≤E)(hE:2130706434≤E)(hq:∀i,q i≤5)
  (hord:d₀+3*(ht P-4*d₀)<cnt q 3+cnt q 5+cnt q 4+cnt q 4)
  (hn:cnt q 4≤ht P-4*d₀)
  (hr:cnt q 3+cnt q 5+cnt q 4≤d₀+B.natDegree+a+2*(ht P-4*d₀)):
  Γ.card≤391972*E:=by
 obtain⟨e,hs,hm,hv',hl,hj⟩:=schedules (cnt q 5) (cnt_le q 5) hj0
 have ha:a≤21100:=by have:=hh.lower;have:=hh.cap;omega
 have hc:=motion (cnt_le q 3) hn hord (show B.natDegree≤a+5547 by have:=hh.upper;omega) hr
 have hx:=cap (cnt_le q 3) (cnt_le q 4) (cnt_le q 5) hord
 have hn':cnt q 4≤e.fourthCap:=by
  exact le_min (cnt_le q 4) ((hc.2.1.trans hc.2.2.1).trans (Nat.add_le_add_left hj _))
 exact e.price hs hm hh ho hΓ hg hi hu hv hprofile hz he hE hq hj hx hn'
  (hv' _ _ _ _ _ _ _ hl hj ha hc (count_four q) (e.lower_bound q a))
end
end Stage
end
end Miss
end
namespace Axis
open Sheet
namespace Shared
section
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{P:Panel}{q:I→ℕ}{z y:K}{E:ℕ}
/- QuartzShared -/
section
abbrev Poly:=Polynomial L
structure Standard(P:Panel) where
 Q:Poly
 N:L→ Poly
 nonzero:Q≠0
 degQ:Q.natDegree≤2*(ht P-4*d₀)
 primitive:∀d:Poly,d∣Q→d∣N 0→d∣N 1→IsUnit d
 affine:∀z,N z=N 0+Polynomial.C z*(N 1-N 0)
 identity:∀z,Q*sample 0 z (tip P)=N z*sample 0 z (crown P)
theorem standard(C:Centered P):Nonempty (Standard P):=by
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
  (show Q∣C.D by rw[hq];exact dvd_mul_left ..) C.nonzero).trans C.degD,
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
theorem get_root(h:D.regular z):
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
  exact(sample_degree (f:=0) (by simp) _ _).trans (crown_ht P)
 have hu:R.natDegree+(D.N (label z)).natDegree≤d₀+(ht P-4*d₀):=by
  by_cases he:D.N (label z)=0
  · rw[he,Polynomial.natDegree_zero]
    omega
  rw[←Polynomial.natDegree_mul hr he,hn]
  exact(sample_degree (f:=0) (by simp) _ _).trans
   ((tip_ht P).trans (by unfold d₀;omega))
 exact⟨⟨D.Q,D.N (label z),R,D.nonzero,hr,h.1,hl,hn,hq,hu⟩,rfl,rfl⟩
end Standard
end
/- QuartzSharedLink -/
section
structure Link(P:Panel) (z y:K) where
 W:Root P (label z)
 Y₀:Root P (label y)
 same:Y₀.Q=W.Q
 b:Poly
 f:Poly
 g:Poly
 d:Poly
 bn:b≠0
 gluing:b*(f*W.N-g*Y₀.N)=W.Q*d
namespace Link
variable{U:Root P (label z)}{T:Root P (label y)}
def join(h:Input r g t B V F a w)(hs:T.Q=U.Q)
  (hw:wedge B V F w P z y=0):Link P z y where
 W:=U
 Y₀:=T
 same:=hs
 b:=Sheet.lift B
 f:=Sheet.lift (F y)
 g:=Sheet.lift (F z)
 d:=Sheet.lift (F z)*datum B V w y-Sheet.lift (F y)*datum B V w z
 bn:=(map_ne_zero_iff _ lift_inj).mpr h.nonzero
 gluing:=by
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero U.r_ne T.r_ne) U.q_ne)
  unfold wedge rawTip rawLead at hw
  rw[←U.low,←T.low,←U.lead,←T.lead,hs] at hw
  linear_combination hw
variable(J:Link P z y)
def drift(u v:Poly):=J.d+J.b*(J.f*u-J.g*v)
def up(u:Poly):=J.f*J.W.adjust u
def down(v:Poly):=J.g*J.Y₀.adjust v
theorem agree(u v:Poly):J.b*(J.up u-J.down v)=J.W.Q*J.drift u v:=by
 unfold drift up down Root.adjust
 rw[J.same]
 linear_combination J.gluing
def near(A:Frame)(z:K):Poly:=Polynomial.C (A.c (label z))
def At(A:Frame):Prop:=
 Polynomial.X-Polynomial.C A.α∣J.drift (near A z) (near A y)
theorem at_join(h:Input r g t B V F a w)(hs:T.Q=U.Q)
  (hw:wedge B V F w P z y=0)(i:I):
  (join h hs hw).At (frame r B V F w i):=by
 unfold At drift near
 dsimp only[join]
 have hh:=dvd_sub (dvd_mul_of_dvd_right (touching h y i) (Sheet.lift (F z)))
  (dvd_mul_of_dvd_right (touching h z i) (Sheet.lift (F y)))
 convert hh using 1
 ring
theorem base_at(h:Input r g t B V F a w)(hs:T.Q=U.Q)
  (hw:wedge B V F w P z y=0)(i:I):
  IsCoprime (Polynomial.X-Polynomial.C (frame r B V F w i).α) (join h hs hw).b:=
 (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
  fun hd=>lift_clean h.sites i (Polynomial.dvd_iff_isRoot.mp hd)
structure Size(a b:ℕ):Prop where
 base:J.b.natDegree=b
 up:J.f.natDegree≤a
 down:J.g.natDegree≤a
 bias:J.d.natDegree≤b+a
theorem join_size(h:Input r g t B V F a w)(hs:T.Q=U.Q)
  (hw:wedge B V F w P z y=0)(hz:z∈t)(hy:y∈t):
  (join h hs hw).Size a B.natDegree:=by
 have hd (z:K):(datum B V w z).natDegree≤B.natDegree:=by
  refine(Polynomial.natDegree_C_mul_le ..).trans ?_
  rw[lift_degree]
  exact(Polynomial.natDegree_mod_lt V (Nat.ne_of_gt h.width)).le
 have hf (z:K) (ht:z∈t):(Sheet.lift (F z)).natDegree≤a:=by
  rw[lift_degree,h.height z ht]
 refine⟨lift_degree _,hf y hy,hf z hz,?_⟩
 rw[add_comm]
 exact(Polynomial.natDegree_sub_le ..).trans (max_le
  (Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hf z hz) (hd y)))
  (Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hf y hy) (hd z))))
end Link
end
end
namespace Link
variable{P:Panel}{z y:K}(J:Link P z y){a b:ℕ}
/- QuartzSharedForm -/
section
def blend(u v:Poly):=
 (J.W.R*J.up u)*(J.Y₀.R*J.up u)+(J.W.R*J.up u)*(J.Y₀.R*J.down v) +
  (J.W.R*J.down v)*(J.Y₀.R*J.down v)
def form(u v:Poly):=
 6*J.b*(J.f^3*(J.Y₀.R*J.Y₀.Q)*sample u (label z) (slope P) -
  J.g^3*(J.W.R*J.W.Q)*sample v (label y) (slope P)) -
 6*J.b*(J.f^2*(J.Y₀.R*J.up u)*sample u (label z) (mixed P) -
  J.g^2*(J.W.R*J.down v)*sample v (label y) (mixed P)) +
 2*J.drift u v*J.blend u v
def phase:=J.b*(J.f^3*J.Y₀.R*J.W.I₀-J.g^3*J.W.R*J.Y₀.I₀)
theorem compare(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)(u v:Poly):
  J.W.Q*J.form u v=J.phase:=by
 unfold form phase blend
 rw[J.W.identity hu hv u,J.Y₀.identity hu hv v,J.same]
 have he:=J.agree u v
 have h:=congrArg (fun t=>2*J.W.R*J.Y₀.R*(J.up u^2+J.up u*J.down v+J.down v^2)*t) he
 dsimp only[up,down] at h ⊢
 linear_combination -h
theorem offset (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (u v : Poly) :
    J.form 0 0 = J.form u v := by
  apply mul_left_cancel₀ J.W.q_ne
  rw [J.compare hu hv,J.compare hu hv]
theorem phase_of_form(hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (h:J.form 0 0=0):
  J.f^3*J.Y₀.R*J.W.I₀=J.g^3*J.W.R*J.Y₀.I₀:=by
 apply sub_eq_zero.mp
 apply(mul_eq_zero.mp (show J.phase=0 by rw[←J.compare hu hv 0 0,h,mul_zero])).resolve_left J.bn
end
/- QuartzSharedTerms -/
section
theorem up_zero:J.up 0=J.f*J.W.N:=by rw[up,Root.adjust,mul_zero,add_zero]
theorem down_zero:J.down 0=J.g*J.Y₀.N:=by rw[down,Root.adjust,mul_zero,add_zero]
theorem drift_zero:J.drift 0 0=J.d:=by rw[drift,mul_zero,mul_zero,sub_zero,mul_zero,add_zero]
variable{J}
theorem deg_mul{A B:Poly}{n m:ℕ}(ha:A.natDegree≤n)
  (hb:B.natDegree≤ m):(A*B).natDegree≤n+m:=
 Polynomial.natDegree_mul_le.trans (Nat.add_le_add ha hb)
theorem deg_both{A B:Poly}{n:ℕ}(ha:A.natDegree≤n)
  (hb:B.natDegree≤n):(A-B).natDegree≤n:=
 (Polynomial.natDegree_sub_le ..).trans (max_le ha hb)
theorem deg_more{A B:Poly}{n:ℕ}(ha:A.natDegree≤n)
  (hb:B.natDegree≤n):(A+B).natDegree≤n:=
 Polynomial.natDegree_add_le_of_degree_le ha hb
theorem deg_pow{A:Poly}{n:ℕ}(ha:A.natDegree≤n)
  (m:ℕ):(A^m).natDegree≤ m*n:=by
 rw[Polynomial.natDegree_pow]
 exact Nat.mul_le_mul_left _ ha
theorem deg_cross{M N R:Poly}(h:J.Size a b)
  (hm:(R*J.W.Q).natDegree≤ht P-4*d₀)
  (hn:(R*N).natDegree≤a+(d₀+(ht P-4*d₀)))
  (he:J.b*(M-N)=J.W.Q*J.d∨J.b*(N-M)=J.W.Q*J.d):
  (R*M).natDegree≤a+(d₀+(ht P-4*d₀)):=by
 by_cases h₀:R*M=0
 · rw[h₀,Polynomial.natDegree_zero]
   exact Nat.zero_le _
 have hh:(J.b*(R*M)).natDegree≤b+(a+(d₀+(ht P-4*d₀))):=by
  have hd:=(deg_mul hm h.bias).trans
   (show ht P-4*d₀+(b+a)≤b+(a+(d₀+(ht P-4*d₀))) by omega)
  have hs:=deg_mul h.base.le hn
  rcases he with he|he
  · rw[show J.b*(R*M)=J.b*(R*N)+(R*J.W.Q)*J.d by linear_combination R*he]
    exact deg_more hs hd
  · rw[show J.b*(R*M)=J.b*(R*N)-(R*J.W.Q)*J.d by linear_combination -R*he]
    exact deg_both hs hd
 rw[Polynomial.natDegree_mul J.bn h₀,h.base] at hh
 omega
theorem terms(h:J.Size a b):
  let n:=a+(d₀+(ht P-4*d₀))
  (J.W.R*J.up 0).natDegree≤n∧(J.Y₀.R*J.down 0).natDegree≤n ∧
   (J.Y₀.R*J.up 0).natDegree≤n∧(J.W.R*J.down 0).natDegree≤n:=by
 have h₁:(J.W.R*J.up 0).natDegree≤a+(d₀+(ht P-4*d₀)):=by
  rw[J.up_zero,mul_left_comm]
  exact deg_mul h.up (Polynomial.natDegree_mul_le.trans J.W.degN)
 have h₂:(J.Y₀.R*J.down 0).natDegree≤a+(d₀+(ht P-4*d₀)):=by
  rw[J.down_zero,mul_left_comm]
  exact deg_mul h.down (Polynomial.natDegree_mul_le.trans J.Y₀.degN)
 have he:=J.agree 0 0
 rw[J.drift_zero] at he
 have had:(J.Y₀.R*J.W.Q).natDegree≤ht P-4*d₀:=by
  rw[←J.same]
  exact Polynomial.natDegree_mul_le.trans J.Y₀.degQ
 exact⟨h₁,h₂,deg_cross h had h₂ (Or.inl he),
  deg_cross h (Polynomial.natDegree_mul_le.trans J.W.degQ) h₁ (Or.inr he)⟩
end
/- QuartzSharedHeight -/
section
variable{J}
theorem coeff_slope(h:4*d₀≤ht P)(z:L):
  (sample 0 z (slope P)).natDegree≤3*d₀+(ht P-4*d₀):=
 (sample_degree (f:=0) (by simp) _ _).trans
  ((ht_partial 1 (Or.inr rfl) P).trans (by omega))
theorem coeff_mixed(h:4*d₀≤ht P)(z:L):
  (sample 0 z (mixed P)).natDegree≤2*d₀+(ht P-4*d₀):=
 (sample_degree (f:=0) (by simp) _ _).trans ((mixed_ht P).trans (by omega))
theorem form_degree(h:J.Size a b)(hh:4*d₀≤ht P):
  (J.form 0 0).natDegree≤3*d₀+2*(ht P-4*d₀)+3*a+b:=by
 have h₆:((6:Poly)*J.b).natDegree≤b:=
  (deg_mul (show(6:Poly).natDegree≤0 by simp) h.base.le).trans (by omega)
 have h₂:((2:Poly)*J.drift 0 0).natDegree≤b+a:=by
  rw[J.drift_zero]
  exact(deg_mul (show(2:Poly).natDegree≤0 by simp) h.bias).trans (by omega)
 obtain⟨h₁,h₃,h₄,h₅⟩:=terms h
 unfold form blend
 apply deg_more
 · apply deg_both
   · exact(deg_mul h₆ (deg_both
      (deg_mul (deg_mul (deg_pow h.up 3) (Polynomial.natDegree_mul_le.trans J.Y₀.degQ))
       (coeff_slope hh (label z)))
      (deg_mul (deg_mul (deg_pow h.down 3) (Polynomial.natDegree_mul_le.trans J.W.degQ))
       (coeff_slope hh (label y))))).trans (by omega)
   · exact(deg_mul h₆ (deg_both
      (deg_mul (deg_mul (deg_pow h.up 2) h₄) (coeff_mixed hh (label z)))
      (deg_mul (deg_mul (deg_pow h.down 2) h₅) (coeff_mixed hh (label y))))).trans (by omega)
 · exact(deg_mul h₂ (deg_more (deg_more (deg_mul h₁ h₄)
    (deg_mul h₁ h₃)) (deg_mul h₅ h₃))).trans (by omega)
end
/- QuartzSharedLocal -/
section
variable{J}{A:Frame}{n s r m:ℕ}
abbrev knot(A:Frame):=Polynomial.X-Polynomial.C A.α
theorem product{d Q R:Poly}(hq:d^n∣Q)(hr:d^r∣R):d^(n+r)∣Q*R:=by
 rw[pow_add]
 exact mul_dvd_mul hq hr
theorem transferred{d R u v:Poly}(hb:IsCoprime d J.b)
  (hu:d^s∣R*J.up u∨d^s∣R*J.down v)
  (hr:d^r∣R)(hd:d∣J.drift u v)(hs:s≤r+1):
  d^s∣R*J.up u∧d^s∣R*J.down v:=by
 have hh:d^s∣R*J.up u-R*J.down v:=by
  apply hb.pow_left.dvd_of_dvd_mul_left
  rw[←mul_sub,mul_left_comm,J.agree,←mul_assoc]
  exact(pow_dvd_pow _ hs).trans (product (dvd_mul_of_dvd_left hr _)
   (show d^1∣ _ by rwa[pow_one]))
 rcases hu with hu|hu
 · exact⟨hu,(dvd_sub_right hu).mp hh⟩
 · exact⟨(dvd_sub_left hu).mp hh,hu⟩
theorem local_terms(hat:J.At A)(hb:IsCoprime (knot A) J.b)
  (hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (ht:xVar^s∣A.shift (tip P))
  (hr:knot A^r∣J.W.R)(hr':knot A^r∣J.Y₀.R)(hs:s≤r+1):
  let u:=near A z
  let v:=near A y
  knot A^s∣J.W.R*J.up u∧knot A^s∣J.Y₀.R*J.down v ∧
   knot A^s∣J.Y₀.R*J.up u∧knot A^s∣J.W.R*J.down v:=by
 have h₁:knot A^s∣J.W.R*J.up (near A z):=by
  rw[up,mul_left_comm]
  exact dvd_mul_of_dvd_right (J.W.cross A hu hv ht) _
 have h₂:knot A^s∣J.Y₀.R*J.down (near A y):=by
  rw[down,mul_left_comm]
  exact dvd_mul_of_dvd_right (J.Y₀.cross A hu hv ht) _
 exact⟨h₁,h₂,(transferred hb (Or.inr h₂) hr' hat hs).1,
  (transferred hb (Or.inl h₁) hr hat hs).2⟩
theorem local_bound(hat:J.At A)(hb:IsCoprime (knot A) J.b)
  (hu:jdeg P≤4)(hv:degreeOf 1 P≤1)
  (hq:xVar^(n+1+1)∣A.shift P)(ht:xVar^s∣A.shift (tip P))
  (hr:knot A^r∣J.W.R)(hr':knot A^r∣J.Y₀.R)(hs:s≤r+1)
  (hm:m≤r+(n+1))(hm':m≤ s+n)(hm'':m≤1+(s+s)):
  knot A^m∣J.form 0 0:=by
 obtain⟨h₁,h₂,h₃,h₄⟩:=local_terms hat hb hu hv ht hr hr' hs
 have h₅ (z:K):knot A^(n+1)∣sample (near A z) (label z) (slope P):=
  A.contact_at Polynomial.eval_C (Root.slope_contact A hq)
 have h₆ (z:K):knot A^n∣sample (near A z) (label z) (mixed P):=
  A.contact_at Polynomial.eval_C (Root.mixed_contact A hv hq)
 rw[J.offset hu hv (near A z) (near A y),form,blend]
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
  (ha:Function.Injective fun i=>(A i).α)(hu:jdeg P=4)(hv:degreeOf 1 P≤1)
  (h:J.Size a b)(hat:∀i,J.At (A i))(hb:∀i,IsCoprime (knot (A i)) J.b)
  (hn:J.form 0 0≠0):
  2*cnt q 3+cnt q 4+2*cnt q 5≤3*d₀+2*(ht P-4*d₀)+3*a+b:=by
 unfold cnt
 rw[←Root.unit_sum]
 refine(divisibility_bound ha hn _ ?_).trans (form_degree h (quartic_ht hu))
 intro i
 have h₀ (h₄:4≤q i):=(pow_dvd_pow _ h₄).trans (hh.vanish i)
 have h₁ (h₄:4≤q i):knot (A i)^1∣J.W.R:=by
  rw[pow_one];exact J.W.trace₄ (A i) hu.le hv (h₀ h₄)
 have h₂ (h₄:4≤q i):knot (A i)^1∣J.Y₀.R:=by
  rw[pow_one];exact J.Y₀.trace₄ (A i) hu.le hv (h₀ h₄)
 by_cases h₅:5≤q i
 · have he:Root.units (q i)=5:=by unfold Root.units;split_ifs<;>omega
   have ht:=(pow_dvd_pow _ h₅).trans (hh.vanish i)
   rw[he]
   exact local_bound (n:=3) (hat i) (hb i) hu.le hv ht ((A i).tip_dvd₅ hv ht)
    (h₁ (by omega)) (h₂ (by omega)) Dp Dp Dp Dp
 by_cases h₄:4≤q i
 · have he:Root.units (q i)=3:=by unfold Root.units;split_ifs<;>omega
   rw[he]
   exact local_bound (n:=2) (hat i) (hb i) hu.le hv (h₀ h₄)
    ((A i).tip_dvd₃ hv ((pow_dvd_pow _ (by decide:3≤4)).trans (h₀ h₄)))
    (h₁ h₄) (h₂ h₄) Dp Dp Dp Dp
 by_cases h₃:3≤q i
 · have he:Root.units (q i)=2:=by unfold Root.units;split_ifs<;>omega
   have ht:=(pow_dvd_pow _ h₃).trans (hh.vanish i)
   rw[he]
   exact local_bound (n:=1) (r:=0) (hat i) (hb i) hu.le hv ht
    ((A i).tip_dvd₃ hv ht) (by rw[pow_zero];exact one_dvd _)
    (by rw[pow_zero];exact one_dvd _) Dp Dp Dp Dp
 · have he:Root.units (q i)=0:=by unfold Root.units;split_ifs<;>omega
   rw[he,pow_zero]
   exact one_dvd _
end
end Link
end Shared
end Axis
/- QuartzSharedPlan -/
section
open Module
namespace Miss
open Congruence Axis.Flank Germ Sheet
open Axis
namespace Stage
variable(d:Stage)
def motionShared:Stage:=⟨⟨100,24,73,86,230,80,0,262144,2225,123950,2052,109720,50525,179300,46072,1428,1404,163048⟩,2,30,175,3125,2832,51,11625,8424,625⟩
theorem motionShared_safe:motionShared.Safe:=by
 exact⟨by unfold Plate.Safe;decide+kernel,by decide,by decide,by decide,by decide,
  by decide,by decide,by decide,by decide⟩
theorem motionShared_match:motionShared.Match:=by
 exact⟨by unfold Plate.Match;decide+kernel,by decide+kernel,by decide+kernel,
  by decide+kernel,by decide+kernel,by decide+kernel,by decide+kernel⟩
theorem motionShared_valid{a b m n j t x h:ℕ}(ha:a≤21100)
  (hb:a+953≤b)(hb':b≤a+5547)
  (hm:m≤ sites)(hn:n≤ sites)(hj:j≤n)(ht:t+j=n)(hx:n+b≤x)
  (ho:d₀+3*x< m+j+n+n)(hi:2*m+n+2*j≤3*d₀+2*x+3*a+b)
  (hh:motionShared.m*target+motionShared.u*j+motionShared.l*t+motionShared.k*a ≤
   h+motionShared.u*motionShared.μ+motionShared.l*motionShared.ν):
  motionShared.Accounts a m n j t x h:=by
 simp only[Accounts,Budget,allFees,subFees,Plate.total,Plate.small,sites,
  d₀,target,motionShared] at *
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
end Stage
end Miss
end
/- QuartzSharedPrice -/
section
namespace Axis
open Sheet
namespace Shared
variable{r:I→K}{g F:Decoders}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
variable{P:Panel}{q:I→ℕ}{z y:K}{E:ℕ}
variable{f:Decoders}
open Miss.Stage
theorem price(h:Input r g t B V F a w)(ho:Output B V F g f w t)
  (hΓ:Γ⊆t)(hg:GridData (frame r B V F w) (raw f) Γ)
  (hi:Irreducible P)(hu:jdeg P=4)(hv:degreeOf 1 P=1)
  (hh:Exact (frame r B V F w) P q)(hp:Solves (raw f) Γ P)
  (he:degreeOf 3 P+4≤E)(hE:2130706434≤E)(hq:∀i,q i≤5)
  (ht:d₀+3*(ht P-4*d₀)<cnt q 3+cnt q 5+cnt q 4+cnt q 4)
  (hn:cnt q 4+B.natDegree≤Pressure.ht P-4*d₀)
  (hr:2*cnt q 3+cnt q 4+2*cnt q 5≤3*d₀+2*(Pressure.ht P-4*d₀)+3*a+B.natDegree):
  Γ.card≤391972*E:=by
 have ha:a≤21100:=by have:=h.lower;have:=h.cap;omega
 have hm:=Miss.Stage.cap (cnt_le q 3) (cnt_le q 4) (cnt_le q 5) ht
 have hj:cnt q 5≤cnt q 4:=by have:=Miss.count_four q;omega
 exact motionShared.price motionShared_safe motionShared_match h ho hΓ hg hi hu hv hh hp he hE
  hq (cnt_le q 5) hm (cnt_le q 4) (motionShared_valid ha (show a+953≤B.natDegree by have:=h.lower;omega) (by have:=h.upper;omega) (cnt_le q 3) (cnt_le q 4) hj
   (Miss.count_four q) hn ht hr (motionShared.lower_bound q a))
theorem compatible(h:Input r g t B V F a w)
  (hh:Exact (frame r B V F w) P q)(hg:GridData (frame r B V F w) (raw f) Γ)
  (hu:jdeg P=4)(hv:degreeOf 1 P≤1)
  (hc:¬2*cnt q 3+cnt q 4+2*cnt q 5≤3*d₀+2*(ht P-4*d₀)+3*a+B.natDegree)
  (hw:wedge B V F w P z y=0)(hz:z∈t)(hy:y∈t)
  (U:Root P (label z))(T:Root P (label y))(hs:T.Q=U.Q):
  (Link.join h hs hw).form 0 0=0:=by
 by_contra hn
 exact hc (Link.index hh hg.injective hu hv (Link.join_size h hs hw hz hy)
  (Link.at_join h hs hw) (Link.base_at h hs hw) hn)
end Shared
end Axis
end
end Pressure
end Quartz72
end
end
