import ProximityPrize.SubmissionLower.Tag87
import ProximityPrize.SubmissionLower.Bound86

section MergedWedge89

section MergedGain87
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
namespace Koala6979.Part41.Pivot87
noncomputable section
open Finset MvPolynomial
open K1_13 (Shape InBox)
open Koala6978.Jet4.Subcase2bCore
open Koala6978.Jet4.AlgGeo
open scoped Pointwise
variable {F ι:Type*} [Field F] {D:Surfaces F ι} {J:Columns}

def spare:ℕ:=K1.p-32160
def nop:Axis:=⟨0,0,1⟩
def useN (a:ℕ):Axis:=⟨a,spare,(spare-1)/a+1⟩

def splitN (a:ℕ) (g:Region):ℕ:=(a-2)*g.c/(g.b+g.c)+1
def pair (a:ℕ) (g:Region):Plan:=
  let m:=splitN a g
  ⟨nop,useN m,useN (a-m)⟩
def solo (a:ℕ):Plan:=⟨nop,nop,useN a⟩
def oneBill (a:ℕ) (s:Region):ℕ:=
  s.len*s.a*s.b*((spare-1)/a+1)
def twoBill (a:ℕ) (s:Region):ℕ:=
  let m:=splitN a s
  Nat.max (s.len*s.a*((spare-1)/m+1)*s.c) (s.len*s.a*s.b*((spare-1)/(a-m)+1))

theorem useN_ok {a:ℕ} (h:0<a):(useN a).Good:=by
  refine ⟨Nat.succ_pos _,?_,by change spare+32160 ≤ K1.p;decide⟩
  change spare ≤ a*((spare-1)/a+1)
  have :=Nat.mod_add_div (spare-1) a
  have :=Nat.mod_lt (spare-1) h
  rw [Nat.mul_add,mul_one]
  omega

theorem splitN_ok {a:ℕ} (h:2≤a) (s:Region):0<splitN a s ∧ splitN a s<a:=by
  have hdiv:(a-2)*s.c/(s.b+s.c)≤a-2:=by
    by_cases hz:s.b+s.c=0
    · simp [hz]
    exact (Nat.div_le_div_right (Nat.mul_le_mul_left (a-2) (Nat.le_add_left s.c s.b)) : _ ≤
      (a-2)*(s.b+s.c)/(s.b+s.c)).trans (by rw [Nat.mul_div_cancel _ (by omega:0<s.b+s.c)])
  refine ⟨Nat.succ_pos _,?_⟩
  unfold splitN
  omega

theorem solo_score (a:ℕ) (s:Region):s.score (solo a)=oneBill a s:=by
  simp [Region.score,solo,Axis.width,nop,useN,oneBill,show spare≠0 by decide]
theorem pair_score (a:ℕ) (s:Region):s.score (pair a s)=twoBill a s:=by
  simp [Region.score,pair,Axis.width,nop,useN,twoBill,show spare≠0 by decide]

def sliceDim (x a n t:ℕ):ℕ:=min n (((x+1)*K1.p+t*spare-1)/a)
def cut (r:Shape) (k b j:ℕ):Shape:=
  let a:=mult86 k
  ⟨sliceDim r.b a 32160 b,sliceDim r.j a 13920 j,sliceDim r.t a 4320 0⟩

theorem side_le (x a n t u:ℕ) (h:t≤u):sliceDim x a n t≤sliceDim x a n u:=
  min_le_min le_rfl (Nat.div_le_div_right (Nat.sub_le_sub_right
    (Nat.add_le_add_left (Nat.mul_le_mul_right spare h) _) _))

theorem cut_le {r:Shape} {k b j m n:ℕ} (h:b≤m) (g:j≤n):
    InBox (cut r k b j) (cut r k m n):=⟨side_le _ _ _ _ _ h,side_le _ _ _ _ _ g,le_rfl⟩

theorem cut_zero (r:Shape) (k:ℕ):cut r k 0 0=box86 r k:=by
  simp [cut,sliceDim,box86,side86]

theorem cut_bank (r:Shape) (k b j:ℕ):InBox (cut r k b j) bank:=
  ⟨min_le_left _ _,min_le_left _ _,min_le_left _ _⟩

theorem side_lt (x a n t:ℕ):a*sliceDim x a n t<K1.p*(x+1)+t*spare:=by
  have hp:0<K1.p:=by decide
  have hpos:0<(x+1)*K1.p:=Nat.mul_pos (Nat.succ_pos _) hp
  have h:a*sliceDim x a n t ≤ (x+1)*K1.p+t*spare-1:=by
    apply (Nat.mul_le_mul_left _ (min_le_right _ _)).trans
    rw [mul_comm]
    exact Nat.div_mul_le_self _ _
  rw [mul_comm K1.p]
  omega

theorem mult_ok {k:ℕ} (hs:0<k) (ht:k≤766):2≤mult86 k ∧ 2*K1.p≤k*mult86 k:=by
  have hs':=Nat.mod_lt (2*K1.p) hs
  have hm:=Nat.mod_add_div (2*K1.p) k
  unfold mult86
  rw [Nat.mul_add,mul_one]
  have hlt : 766<2*K1.p := by decide
  have hq : 1≤2*K1.p/k:=(Nat.le_div_iff_mul_le hs).mpr (by rw [one_mul];omega)
  omega

theorem solo_ok {k:ℕ} (r:Shape) (hs:0<k) (ht:k≤766):
    (solo (mult86 k)).Valid 0 k (cut r k 0 3) r:=by
  obtain ⟨hl,ha⟩:=mult_ok hs ht
  have hb:=side_lt r.b (mult86 k) 32160 0
  have hj:=side_lt r.j (mult86 k) 13920 3
  have hh:=side_lt r.t (mult86 k) 4320 0
  have he:(solo (mult86 k)).a=mult86 k:=by simp [Plan.a,solo,nop,useN]
  unfold Plan.Valid
  rw [he]
  refine ⟨ha,min_le_left _ _,(by unfold Axis.Good;decide:nop.Good),(by unfold Axis.Good;decide:nop.Good),useN_ok (by omega:0<mult86 k),?_,?_,?_⟩
  · simp only [cut,nop,solo,useN];omega
  · simpa only [cut,nop,solo,useN,Nat.mul_zero,add_zero,zero_add] using hj
  · simp only [cut,nop,solo,useN];omega

theorem pair_ok {k b:ℕ} (r:Shape) (i:Fin 4) (s:Region) (hs:0<k) (ht:k≤766) (hb:b≤2):
    (pair (mult86 k) s).Valid i k (cut r k b 5) r:=by
  obtain ⟨hl,ha⟩:=mult_ok hs ht
  obtain ⟨hm,hk⟩:=splitN_ok hl s
  have hB:=side_lt r.b (mult86 k) 32160 b
  have hj:=side_lt r.j (mult86 k) 13920 5
  have hh:=side_lt r.t (mult86 k) 4320 0
  have he:(pair (mult86 k) s).a=mult86 k:=by
    simp only [Plan.a,pair,nop,useN,zero_add]
    omega
  unfold Plan.Valid
  rw [he]
  refine ⟨ha,min_le_left _ _,(by unfold Axis.Good;decide:nop.Good),useN_ok hm,
    useN_ok (by omega:0<mult86 k-splitN (mult86 k) s),?_,?_,?_⟩
  · have :=Nat.mul_le_mul_right spare hb
    simp only [cut,nop,pair,useN]
    omega
  · simp only [cut,nop,pair,useN,Nat.mul_zero];omega
  · simp only [cut,nop,pair,useN];omega

end
end Koala6979.Part41.Pivot87

end MergedGain87

section MergedWedge89
/-! Pairwise support counting in tilted bands.
For each fixed third coordinate the two possible remaining axis counts
obey a linear inequality. We sum that inequality before rounding. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2300000
namespace Koala6979.Part41.Pivot87
noncomputable section
open Finset MvPolynomial
open K1_13 (Shape InBox)
open Koala6978.Jet4.Subcase2bCore
open Koala6978.Jet4.AlgGeo
open scoped Pointwise
variable {F ι:Type*} [Field F] {D:Surfaces F ι} {J:Columns}
variable {w:Weight} {V:Submodule F (Jets F)} {h k:ℕ} {x r:Shape} {i:Fin 4}

def slant (n M u d:ℕ):ℕ:=(n*(Nat.max M (u*(n-1))) - u*(n*(n-1)/2))/d

private theorem strips (n M u d:ℕ) (hd:0<d):
    (∑ i:Fin n, (M-u*i.val)/d) ≤ slant n M u d :=by
  rw [Fin.sum_univ_eq_sum_range (fun i=>(M-u*i)/d)]
  unfold slant
  apply (Nat.le_div_iff_mul_le hd).mpr
  rw [Finset.sum_mul,←Finset.sum_range_id,Finset.mul_sum]
  suffices hh: (∑ i∈range n,(M-u*i)/d*d) + (∑i∈range n,u*i) ≤ n*Nat.max M (u*(n-1)) by omega
  rw [←sum_add_distrib]
  calc
    _ ≤ ∑_∈range n,Nat.max M (u*(n-1)):=by
      refine sum_le_sum fun i hi=>?_
      have h1:=Nat.div_mul_le_self (M-u*i) d
      have h2:=Nat.mul_le_mul_left u (show i≤n-1 by have:=mem_range.mp hi;omega)
      unfold Nat.max;omega
    _ = _ :=by simp

theorem Count.tilt {m n o M u d:ℕ} (a b c t:Exp→ℕ)
    (hd:0<d) (bound:∀ e:Peaks V w h,a e<m ∧ b e<n ∧ c e<o ∧ d*(t e+1)+u*c e ≤ M)
    (inj:∀ e f:Peaks V w h,a e=a f→b e=b f→c e=c f→t e=t f→e.val=f.val):
    Count V w h (m*n*slant o M u d):=by
  let L:=Σ j:Fin o, Fin ((M-u*j.val)/d)
  have hc:Fintype.card L ≤ slant o M u d:=by
    simp only [L,Fintype.card_sigma,Fintype.card_fin]
    exact strips _ _ _ _ hd
  have ht (e:Peaks V w h) :t e<(M-u*c e)/d:=by
    apply (Nat.le_div_iff_mul_le hd).mpr
    rw [mul_comm,Nat.succ_eq_add_one]
    have :=(bound e).2.2.2
    omega
  let code (e:Peaks V w h) : Fin m × Fin n × L :=
    (⟨a e,(bound e).1⟩,⟨b e,(bound e).2.1⟩,⟨⟨c e,(bound e).2.2.1⟩,⟨t e,ht e⟩⟩)
  refine ⟨_,inferInstance,?_,code,?_⟩
  · simp only [Fintype.card_prod,Fintype.card_fin,←mul_assoc]
    exact Nat.mul_le_mul_left _ hc
  intro e f hf
  apply Subtype.ext
  exact inj e f (congrArg (fun z=>z.1.val) hf) (congrArg (fun z=>z.2.1.val) hf)
    (congrArg (fun z=>z.2.2.1.val) hf) (congrArg (fun z=>z.2.2.2.val) hf)

def zmax (x:Shape) := Nat.min x.t (x.j/3)+1
def bi (x:Shape) (d:ℕ):= slant (zmax x) (x.j+d) 3 d
def jtwo (x:Shape) (h:ℕ):=slant (zmax x) (2*x.b+zmax x-h) 1 2
def jthree (x:Shape) (h:ℕ):=slant (x.j/2+1) (3*x.b+2-h) 1 3

def c3 (x:Shape):=slant (x.j/2+1) (x.j+1) 2 1
def Bsum (x:Shape) (h:ℕ) (p:Plan):ℕ :=
  Nat.max ((x.b-h)*p.three.width*c3 x) (Nat.max ((x.b-h)*p.low.width*bi x 2) ((x.b-h)*p.two.width*bi x 1))

def Jsum (x:Shape) (h:ℕ) (p:Plan):ℕ :=
  Nat.max ((x.j-h)*p.two.width*jtwo x h) ((x.j-h)*p.three.width*jthree x h)

theorem triB [CharP F K1.p] (hht:∀ i ∈ D.T,(D.P i).height=2) (no:¬Chart85 D r)
    (u:Shape) (h:ℕ) (bound:∀ Q∈V,InBox (shape4 Q) u)
    (supply:Supply D k x V) {p:Plan} (yes:p.Valid 1 k x r) :
    Count V 1 h (Bsum u h p):=by
  have g:=bband_ok u h bound
  have pts (e:Peaks V 1 h) :Finsupp.weight 1 e.val-h-1<u.b-h ∧ e.val 3<zmax u ∧
      e.val 1+2*e.val 2+3*e.val 3≤u.j:=by
    obtain ⟨he,Q,hQ,hp⟩:=e.property
    have :=held hp.mem (bound Q hQ)
    simp only [wb,bw,jw,zmax] at he this ⊢
    unfold Nat.min;omega
  by_cases ha:Slide D k x 1 1 p.low
  · by_cases hb:Slide D k x 1 2 p.two
    · by_cases hh:Slide D k x 1 3 p.three
      · exact (no (Plan.chart hht g.pos yes ha hb hh)).elim
      obtain ⟨van,pin⟩:=supply.pin yes.2.1 yes.2.2.2.2.1 hh h
      by_cases hz:p.three.gain=0
      · exact (Count.null (van hz)).relax (Nat.zero_le _)
      unfold Bsum
      refine Count.relax ?_ (le_max_left _ _)
      refine Count.tilt (fun e=>Finsupp.weight 1 e-h-1) (fun e=>e 3%p.three.span)
        (fun e=>e 2) (fun e=>e 1) (by decide:0<1) ?_ ?_
      · intro e
        have lim:=pts e
        refine ⟨lim.1,?_,by omega,by omega⟩
        rw [Axis.width,show Nat.beq p.three.gain 0=false from Bool.eq_false_iff.mpr (fun h=>hz (Nat.beq_eq.mp h)),cond_false]
        exact Nat.mod_lt _ yes.2.2.2.2.1.1
      · intro e f m a b c
        exact g.complete e f m c b (pin e f (by intro j hj;omega) a)
    obtain ⟨van,pin⟩:=supply.pin yes.2.1 yes.2.2.2.1 hb h
    by_cases hz:p.two.gain=0
    · exact (Count.null (van hz)).relax (Nat.zero_le _)
    unfold Bsum
    refine Count.relax ?_ (le_max_right _ _)
    refine Count.relax ?_ (le_max_right _ _)
    refine Count.tilt (fun e=>Finsupp.weight 1 e-h-1) (fun e=>e 2%p.two.span)
      (fun e=>e 3) (fun e=>e 1) (by decide:0<1) ?_ ?_
    · intro e
      have lim:=pts e
      refine ⟨lim.1,?_,lim.2.1,by omega⟩
      rw [Axis.width,show Nat.beq p.two.gain 0=false from Bool.eq_false_iff.mpr (fun h=>hz (Nat.beq_eq.mp h)),cond_false]
      exact Nat.mod_lt _ yes.2.2.2.1.1
    · intro e f m a b c
      have hi:∀ j>(2:Fin 4),e.val j=f.val j:=by
        intro j hj
        rw [show j=3 by omega]
        exact b
      exact g.complete e f m c (pin e f hi a) b
  obtain ⟨van,pin⟩:=supply.pin yes.2.1 yes.2.2.1 ha h
  by_cases hz:p.low.gain=0
  · exact (Count.null (van hz)).relax (Nat.zero_le _)
  unfold Bsum
  refine Count.relax ?_ (le_max_right _ _)
  refine Count.relax ?_ (le_max_left _ _)
  refine Count.tilt (fun e=>Finsupp.weight 1 e-h-1) (fun e=>e 1%p.low.span)
    (fun e=>e 3) (fun e=>e 2) (by decide:0<2) ?_ ?_
  · intro e
    have lim:=pts e
    refine ⟨lim.1,?_,lim.2.1,by omega⟩
    rw [Axis.width,show Nat.beq p.low.gain 0=false from Bool.eq_false_iff.mpr (fun h=>hz (Nat.beq_eq.mp h)),cond_false]
    exact Nat.mod_lt _ yes.2.2.1.1
  · intro e f m a b c
    exact g.complete e f m (pin e f (g.upper e f m c b) a) c b

theorem triJ [CharP F K1.p] (hht:∀ i ∈ D.T,(D.P i).height=2) (no:¬Chart85 D r)
    (u:Shape) (h:ℕ) (bound:∀ Q∈V,InBox (shape4 Q) u)
    (supply:Supply D k x V) {p:Plan} (yes:p.Valid 0 k x r) (hc:p.low.gain=0) :
    Count V Fin.val h (Jsum u h p):=by
  have g:=jband_ok u h bound
  have pts (e:Peaks V Fin.val h) :
      Finsupp.weight Fin.val e.val-h-1<u.j-h ∧ e.val 3<zmax u ∧ e.val 2<u.j/2+1 ∧
      2*(e.val 0+1)+(zmax u-1-e.val 3)≤2*u.b+zmax u-h ∧
      3*(e.val 0+1)+e.val 2≤3*u.b+2-h:=by
    obtain ⟨he,Q,hQ,hp⟩:=e.property
    have :=held hp.mem (bound Q hQ)
    simp only [wj,bw,jw,zmax] at he this ⊢
    unfold Nat.min;omega
  by_cases ha:Slide D k x Fin.val 0 p.low
  case neg => exact (Count.null ((supply.pin yes.2.1 yes.2.2.1 ha h).1 hc)).relax (Nat.zero_le _)
  by_cases hb:Slide D k x Fin.val 2 p.two
  · by_cases hh:Slide D k x Fin.val 3 p.three
    · exact (no (Plan.chart hht g.pos yes ha hb hh)).elim
    obtain ⟨van,pin⟩:=supply.pin yes.2.1 yes.2.2.2.2.1 hh h
    by_cases hz:p.three.gain=0
    · exact (Count.null (van hz)).relax (Nat.zero_le _)
    unfold Jsum
    refine Count.relax ?_ (le_max_right _ _)
    refine Count.tilt (fun e=>Finsupp.weight Fin.val e-h-1) (fun e=>e 3%p.three.span)
      (fun e=>e 2) (fun e=>e 0) (by decide:0<3) ?_ ?_
    · intro e
      have lim:=pts e
      refine ⟨lim.1,?_,lim.2.2.1,by simpa using lim.2.2.2.2⟩
      rw [Axis.width,show Nat.beq p.three.gain 0=false from Bool.eq_false_iff.mpr (fun h=>hz (Nat.beq_eq.mp h)),cond_false]
      exact Nat.mod_lt _ yes.2.2.2.2.1.1
    · intro e f m a b c
      exact g.complete e f m c b (pin e f (by intro j hj;omega) a)
  obtain ⟨van,pin⟩:=supply.pin yes.2.1 yes.2.2.2.1 hb h
  by_cases hz:p.two.gain=0
  · exact (Count.null (van hz)).relax (Nat.zero_le _)
  unfold Jsum
  refine Count.relax ?_ (le_max_left _ _)
  refine Count.tilt (fun e=>Finsupp.weight Fin.val e-h-1) (fun e=>e 2%p.two.span)
    (fun e=>zmax u-1-e 3) (fun e=>e 0) (by decide:0<2) ?_ ?_
  · intro e
    have lim:=pts e
    refine ⟨lim.1,?_,by omega,by simpa using lim.2.2.2.1⟩
    rw [Axis.width,show Nat.beq p.two.gain 0=false from Bool.eq_false_iff.mpr (fun h=>hz (Nat.beq_eq.mp h)),cond_false]
    exact Nat.mod_lt _ yes.2.2.2.1.1
  · intro e f m a b c
    have ht:e.val 3=f.val 3:=by have:=pts e;have:=pts f;omega
    have hi:∀ j>(2:Fin 4),e.val j=f.val j:=by
      intro j hj
      rw [show j=3 by omega]
      exact ht
    exact g.complete e f m c (pin e f hi a) ht

end
end Koala6979.Part41.Pivot87


end MergedWedge89

end MergedWedge89

section MergedShell87
set_option autoImplicit false
set_option maxRecDepth 18000
set_option Elab.async false
set_option maxHeartbeats 2500000
namespace Koala6979.Part41.Pivot87
noncomputable section
open Finset MvPolynomial
open K1_13 (Shape InBox)
open Koala6978.Jet4.Subcase2bCore
open Koala6978.Jet4.AlgGeo
open scoped Pointwise
variable {F ι:Type*} [Field F] {D:Surfaces F ι} {J:Columns}

variable {V:Submodule F (Jets F)} {x r:Shape} {k:ℕ}

def minus (c x:Shape):Shape:=⟨c.b-x.b,c.j-x.j,c.t-x.t⟩
def within (V:Submodule F (Jets F)) (x c:Shape):Submodule F (Jets F):=
  let y:=minus c x
  V ⊓ Box4Submodule F y.b y.j y.t

structure Frame (D:Surfaces F ι) (k:ℕ) (x:Shape) (V:Submodule F (Jets F)) where
  mul:Jets F
  div:Jets F
  ne:mul≠0
  nz:div≠0
  push:∀ Q∈V,Q≠0 → ∃ W:Jets F,mul*Q=div*W ∧ OnAll D k W ∧
    (shape4 W).b≤(shape4 Q).b+x.b ∧ (shape4 W).j≤(shape4 Q).j+x.j ∧
      (shape4 W).t≤(shape4 Q).t+x.t

theorem band_box (x c:Shape) (Q:Jets F) (h:Q∈within V x c):InBox (shape4 Q) (minus c x):=
  mem_box4Submodule_iff.mp h.2

instance in_finite [Module.Finite F V] (x c:Shape):Module.Finite F (within V x c):=
  Submodule.finiteDimensional_of_le (show within V x c≤V from inf_le_left)

def Frame.atBox (g:Frame D k x V) {c:Shape} (hx:InBox x c):Supply D k c (within V x c) where
  mul:=g.mul
  div:=g.div
  ne:=g.ne
  nz:=g.nz
  ready:=by
    intro Q hQ hn
    obtain ⟨W,hw,ho,hb,hj,ht⟩:=g.push Q hQ.1 hn
    have hu:=band_box x c Q hQ
    refine ⟨W,hw,?_,ho⟩
    simp only [InBox,minus] at hx hu ⊢
    omega

theorem in_trans {x y z:Shape} (hx:InBox x y) (hy:InBox y z):InBox x z:=
  ⟨hx.1.trans hy.1,hx.2.1.trans hy.2.1,hx.2.2.trans hy.2.2⟩

variable [CharP F K1.p]
theorem Frame.core (g:Frame D k x V) (hht:∀ i ∈ D.T,(D.P i).height=2) (no:¬Chart85 D r)
    (hs:0<k) (ht:k≤766) (hx:InBox x (cut r k 0 0)) :
    Module.finrank F (within V x (cut r k 0 0))=0:=by
  suffices hh:within V x (cut r k 0 0)=⊥ by rw [hh,finrank_bot]
  apply eq_bot_iff.mpr
  intro Q hQ
  rw [Submodule.mem_bot]
  by_contra hn
  obtain ⟨W,hw,hb,ho⟩:=(g.atBox hx).ready Q hQ hn
  have hw':W≠0:=by
    intro hz
    rw [hz,mul_zero] at hw
    exact mul_ne_zero g.ne hn hw
  rw [cut_zero] at hb
  exact no (common_block D hht (mult_ok hs ht).2 hw' ho hb |> fun hh=> by
    obtain ⟨G,hG,hg,hp⟩:=hh
    exact ⟨G,hG,in_trans hg (box_ok86 r k).2,hp⟩)

theorem Frame.jstep [Module.Finite F V] (g:Frame D k x V)
    (hht:∀ i ∈ D.T,(D.P i).height=2) (no:¬Chart85 D r)
    {m j l:ℕ} (hx:InBox x (cut r k m j)) {p:Plan}
    (valid:p.Valid 0 k (cut r k m j) r) (hz:p.low.gain=0) :
    Module.finrank F (within V x (cut r k m j)) ≤
      Module.finrank F (within V x (cut r k m l))+
      Jsum (minus (cut r k m j) x) ((cut r k m l).j-x.j) p:=by
  have v:=triJ (k:=k) (x:=cut r k m j) hht no _ ((cut r k m l).j-x.j) (band_box (V:=V) x (cut r k m j))
  refine Count.le ?_ (v (g.atBox hx) valid hz)
  intro Q hQ h
  have u:=band_box x _ Q hQ
  refine ⟨hQ.1,mem_box4Submodule_iff.mpr ?_⟩
  simp only [InBox,minus,cut] at u h ⊢
  exact ⟨u.1,h,u.2.2⟩

theorem Frame.bstep [Module.Finite F V] (g:Frame D k x V)
    (hht:∀ i ∈ D.T,(D.P i).height=2) (no:¬Chart85 D r)
    {b j l:ℕ} (hx:InBox x (cut r k b j)) {p:Plan}
    (valid:p.Valid 1 k (cut r k b j) r) :
    Module.finrank F (within V x (cut r k b j)) ≤
      Module.finrank F (within V x (cut r k l j))+
      Bsum (minus (cut r k b j) x) ((cut r k l j).b-x.b) p:=by
  have v:=triB (k:=k) (x:=cut r k b j) hht no _ ((cut r k l j).b-x.b) (band_box (V:=V) x (cut r k b j))
  refine Count.le ?_ (v (g.atBox hx) valid)
  intro Q hQ h
  have u:=band_box x _ Q hQ
  refine ⟨hQ.1,mem_box4Submodule_iff.mpr ?_⟩
  simp only [InBox,minus,cut,shape4_b_eq] at u h ⊢
  exact ⟨h,u.2.1,u.2.2⟩

def solo1 (a:ℕ):Plan:=⟨useN a,nop,nop⟩
def solo2 (a:ℕ):Plan:=⟨nop,useN a,nop⟩
def pair13 (a:ℕ) (g:Region):Plan:=
  let m:=splitN a ⟨g.len,g.c,g.a,g.b⟩
  ⟨useN m,nop,useN (a-m)⟩

private theorem solo1_valid {k:ℕ} (r:Shape) (hs:0<k) (ht:k≤766):
    (solo1 (mult86 k)).Valid 1 k (cut r k 1 1) r:=by
  obtain ⟨hl,ha⟩:=mult_ok hs ht
  have hb:=side_lt r.b (mult86 k) 32160 1
  have hj:=side_lt r.j (mult86 k) 13920 1
  have hh:=side_lt r.t (mult86 k) 4320 0
  have he:(solo1 (mult86 k)).a=mult86 k:=by
    simp only [Plan.a,solo1,nop,useN];omega
  unfold Plan.Valid
  rw [he]
  refine ⟨ha,min_le_left _ _,useN_ok (by omega:0<mult86 k),(by unfold Axis.Good;decide:nop.Good),(by unfold Axis.Good;decide:nop.Good),?_,?_,?_⟩
  · simpa only [cut,nop,solo1,useN,Fin.val_one,one_mul,zero_mul,add_zero] using hb
  · simpa only [cut,nop,solo1,useN,Fin.val_one,one_mul,zero_mul,add_zero,mul_zero] using hj
  · simpa only [cut,nop,solo1,useN,Fin.val_one,one_mul,zero_mul,add_zero] using hh

private theorem solo2_valid {k:ℕ} (r:Shape) (hs:0<k) (ht:k≤766):
    (solo2 (mult86 k)).Valid 0 k (cut r k 1 2) r:=by
  obtain ⟨hl,ha⟩:=mult_ok hs ht
  have hb:=side_lt r.b (mult86 k) 32160 1
  have hj:=side_lt r.j (mult86 k) 13920 2
  have hh:=side_lt r.t (mult86 k) 4320 0
  have he:(solo2 (mult86 k)).a=mult86 k:=by
    simp only [Plan.a,solo2,nop,useN];omega
  unfold Plan.Valid
  rw [he]
  refine ⟨ha,min_le_left _ _,(by unfold Axis.Good;decide:nop.Good),useN_ok (by omega:0<mult86 k),(by unfold Axis.Good;decide:nop.Good),?_,?_,?_⟩
  all_goals simp only [cut,nop,solo2,useN,Fin.val_one,Fin.val_zero] <;> omega

private theorem solo3_valid {k:ℕ} (r:Shape) (hs:0<k) (ht:k≤766):
    (solo (mult86 k)).Valid 0 k (cut r k 1 3) r:=by
  obtain ⟨hl,ha⟩:=mult_ok hs ht
  have hb:=side_lt r.b (mult86 k) 32160 1
  have hj:=side_lt r.j (mult86 k) 13920 3
  have hh:=side_lt r.t (mult86 k) 4320 0
  have he:(solo (mult86 k)).a=mult86 k:=by
    simp only [Plan.a,solo,nop,useN];omega
  unfold Plan.Valid
  rw [he]
  refine ⟨ha,min_le_left _ _,(by unfold Axis.Good;decide:nop.Good),(by unfold Axis.Good;decide:nop.Good),useN_ok (by omega:0<mult86 k),?_,?_,?_⟩
  all_goals simp only [cut,nop,solo,useN,Fin.val_one,Fin.val_zero] <;> omega

private theorem pair13_valid {k:ℕ} (r:Shape) (s:Region) (hs:0<k) (ht:k≤766):
    (pair13 (mult86 k) s).Valid 1 k (cut r k 2 4) r:=by
  obtain ⟨hl,ha⟩:=mult_ok hs ht
  obtain ⟨hm,hk⟩:=splitN_ok hl ⟨s.len,s.c,s.a,s.b⟩
  have hb:=side_lt r.b (mult86 k) 32160 2
  have hj:=side_lt r.j (mult86 k) 13920 4
  have hh:=side_lt r.t (mult86 k) 4320 0
  have he:(pair13 (mult86 k) s).a=mult86 k:=by
    simp only [Plan.a,pair13,nop,useN];omega
  unfold Plan.Valid
  rw [he]
  refine ⟨ha,min_le_left _ _,useN_ok hm,(by unfold Axis.Good;decide:nop.Good),useN_ok (by omega:0<mult86 k-splitN (mult86 k) ⟨s.len,s.c,s.a,s.b⟩),?_,?_,?_⟩
  all_goals simp only [cut,nop,pair13,useN,Fin.val_one,Fin.val_zero] <;> omega

def bp89 (u:Shape):Region:=⟨1,c3 u,bi u 2,0⟩
def jp89 (u:Shape) (h:ℕ):Region:=⟨1,0,jthree u h,jtwo u h⟩

def useHalf89 (a:ℕ):Axis:=⟨a,(spare+1)/2,((spare+1)/2-1)/a+1⟩
theorem useHalf_ok {a:ℕ} (h:0<a):(useHalf89 a).Good:=by
  refine ⟨Nat.succ_pos _,?_,by change (spare+1)/2+32160 ≤ K1.p;decide⟩
  let e:=(spare+1)/2
  change e ≤ a*((e-1)/a+1)
  have :=Nat.mod_add_div (e-1) a
  have :=Nat.mod_lt (e-1) h
  rw [Nat.mul_add,mul_one]
  omega

def half2 (n:ℕ):Plan:=⟨nop,useHalf89 n,nop⟩
def doubled89 (s:Region):Region:=⟨0,0,2*s.b,s.c⟩
def half23 (n:ℕ) (s:Region):Plan:=
  let m:=splitN n (doubled89 s)
  ⟨nop,useHalf89 m,useN (n-m)⟩
def tp89 (u:Shape):Region:=⟨0,bi u 2,bi u 1,c3 u⟩
def first89 (n:ℕ) (s:Region):ℕ:=(n-3)*s.a/(s.a+s.b+s.c)+1
def second89 (n:ℕ) (s:Region):ℕ:=(n-3)*s.b/(s.a+s.b+s.c)+1
def triple89 (n:ℕ) (s:Region):Plan:=
  ⟨useN (first89 n s),useN (second89 n s),useN (n-first89 n s-second89 n s)⟩
theorem triple_ok89 {n:ℕ} (s:Region) (h:3≤n):first89 n s+second89 n s<n:=by
  let z:=s.a+s.b+s.c
  let x:=(n-3)*s.a
  let y:=(n-3)*s.b
  have bound:x/z+y/z≤n-3:=by
    by_cases hz:z=0
    · simp [hz]
    apply (Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hz))
    rw [mul_add,mul_comm z (n-3)]
    refine (Nat.add_le_add (Nat.mul_div_le x z) (Nat.mul_div_le y z)).trans ?_
    unfold x y z
    rw [←Nat.mul_add]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  change x/z+1+(y/z+1)<n
  omega

private theorem half2_valid {k:ℕ} (r:Shape) (hs:0<k) (ht:k≤766):
    (half2 (mult86 k)).Valid 0 k (cut r k 0 1) r:=by
  obtain ⟨hl,ha⟩:=mult_ok hs ht
  have hb:=side_lt r.b (mult86 k) 32160 0
  have hj:=side_lt r.j (mult86 k) 13920 1
  have hh:=side_lt r.t (mult86 k) 4320 0
  have he:(half2 (mult86 k)).a=mult86 k:=by
    simp only [Plan.a,half2,nop,useHalf89];omega
  unfold Plan.Valid
  rw [he]
  refine ⟨ha,min_le_left _ _,(by unfold Axis.Good;decide:nop.Good),useHalf_ok (by omega:0<mult86 k),(by unfold Axis.Good;decide:nop.Good),?_,?_,?_⟩
  all_goals simp only [cut,nop,half2,useHalf89,Fin.val_one,Fin.val_zero] <;> omega
private theorem half23_valid {k:ℕ} (r:Shape) (s:Region) (hs:0<k) (ht:k≤766):
    (half23 (mult86 k) s).Valid 0 k (cut r k 1 4) r:=by
  obtain ⟨hl,ha⟩:=mult_ok hs ht
  obtain ⟨hm,hk⟩:=splitN_ok hl (doubled89 s)
  have hb:=side_lt r.b (mult86 k) 32160 1
  have hj:=side_lt r.j (mult86 k) 13920 4
  have hh:=side_lt r.t (mult86 k) 4320 0
  have he:(half23 (mult86 k) s).a=mult86 k:=by
    simp only [Plan.a,half23,nop,useHalf89,useN];omega
  unfold Plan.Valid
  rw [he]
  refine ⟨ha,min_le_left _ _,(by unfold Axis.Good;decide:nop.Good),useHalf_ok hm,useN_ok (by omega:0<mult86 k-splitN (mult86 k) (doubled89 s)),?_,?_,?_⟩
  all_goals simp only [cut,nop,half23,useHalf89,useN,Fin.val_one,Fin.val_zero] <;> omega

private theorem triple_valid {k:ℕ} (r:Shape) (s:Region) (hs:0<k) (ht:k≤766):
    (triple89 (mult86 k) s).Valid 1 k (cut r k 3 5) r:=by
  obtain ⟨hl,ha⟩:=mult_ok hs ht
  have hp:3≤mult86 k:=by
    have hh:2≤2*K1.p/k:=(Nat.le_div_iff_mul_le hs).mpr (by have : 1532<2*K1.p:=(by decide);omega)
    unfold mult86;omega
  have tr:=triple_ok89 s hp
  have hb:=side_lt r.b (mult86 k) 32160 3
  have hj:=side_lt r.j (mult86 k) 13920 5
  have hh:=side_lt r.t (mult86 k) 4320 0
  have he:(triple89 (mult86 k) s).a=mult86 k:=by
    simp only [Plan.a,triple89,useN];omega
  unfold Plan.Valid
  rw [he]
  have h1:0<first89 (mult86 k) s:=Nat.succ_pos _
  have h2:0<second89 (mult86 k) s:=Nat.succ_pos _
  have h3:0<mult86 k-first89 (mult86 k) s-second89 (mult86 k) s:=by omega
  refine ⟨ha,min_le_left _ _,useN_ok h1,useN_ok h2,useN_ok h3,?_,?_,?_⟩
  all_goals simp only [cut,triple89,useN,Fin.val_one,Fin.val_zero] <;> omega

def bill (r:Shape) (k:ℕ) (x:Shape):ℕ:=
  let m:=mult86 k
  let z0:=cut r k 0 0
  let z1:=cut r k 0 1
  let z2:=cut r k 1 1
  let z3:=cut r k 1 2
  let z4:=cut r k 1 3
  let z5:=cut r k 1 4
  let z6:=cut r k 2 4
  let z7:=cut r k 2 5
  let z8:=cut r k 3 5
  Jsum (minus z1 x) (z0.j-x.j) (half2 m) +
  Bsum (minus z2 x) (z1.b-x.b) (solo1 m) +
  Jsum (minus z3 x) (z2.j-x.j) (solo2 m) +
  Jsum (minus z4 x) (z3.j-x.j) (solo m) +
  Jsum (minus z5 x) (z4.j-x.j) (half23 m (jp89 (minus z5 x) (z4.j-x.j))) +
  Bsum (minus z6 x) (z5.b-x.b) (pair13 m (bp89 (minus z6 x))) +
  Jsum (minus z7 x) (z6.j-x.j) (pair m (jp89 (minus z7 x) (z6.j-x.j))) +
  Bsum (minus z8 x) (z7.b-x.b) (triple89 m (tp89 (minus z8 x)))

theorem Frame.shell [Module.Finite F V] (g:Frame D k x V)
    (hht:∀ i ∈ D.T,(D.P i).height=2) (no:¬Chart85 D r)
    (hs:0<k) (ht:k≤766) (hx:InBox x (cut r k 0 0)) :
    Module.finrank F (within V x (cut r k 3 5))≤bill r k x:=by
  have h0:=g.core hht no hs ht hx
  have h1:=g.jstep hht no (l:=0) (in_trans hx (cut_le (by decide:0≤0) (by decide:0≤1))) (half2_valid _ hs ht) rfl
  have h2:=g.bstep hht no (l:=0) (in_trans hx (cut_le (by decide:0≤1) (by decide:0≤1))) (solo1_valid _ hs ht)
  have h3:=g.jstep hht no (l:=1) (in_trans hx (cut_le (by decide:0≤1) (by decide:0≤2))) (solo2_valid _ hs ht) rfl
  have h4:=g.jstep hht no (l:=2) (in_trans hx (cut_le (by decide:0≤1) (by decide:0≤3))) (solo3_valid _ hs ht) rfl
  have h5:=g.jstep hht no (l:=3) (in_trans hx (cut_le (by decide:0≤1) (by decide:0≤4))) (half23_valid _ (jp89 (minus (cut r k 1 4) x) ((cut r k 1 3).j-x.j)) hs ht) rfl
  have h6:=g.bstep hht no (l:=1) (in_trans hx (cut_le (by decide:0≤2) (by decide:0≤4))) (pair13_valid _ (bp89 (minus (cut r k 2 4) x)) hs ht)
  have h7:=g.jstep hht no (l:=4) (in_trans hx (cut_le (by decide:0≤2) (by decide:0≤5))) (pair_ok _ _ (jp89 (minus (cut r k 2 5) x) ((cut r k 2 4).j-x.j)) hs ht (by decide)) rfl
  have h8:=g.bstep hht no (l:=2) (in_trans hx (cut_le (by decide:0≤3) (by decide:0≤5))) (triple_valid _ (tp89 (minus (cut r k 3 5) x)) hs ht)
  rw [h0,zero_add] at h1
  have h2:=h2.trans (Nat.add_le_add_right h1 _)
  have h3:=h3.trans (Nat.add_le_add_right h2 _)
  have h4:=h4.trans (Nat.add_le_add_right h3 _)
  have h5:=h5.trans (Nat.add_le_add_right h4 _)
  have h6:=h6.trans (Nat.add_le_add_right h5 _)
  have h7:=h7.trans (Nat.add_le_add_right h6 _)
  have h8:=h8.trans (Nat.add_le_add_right h7 _)
  exact h8
end
end Koala6979.Part41.Pivot87

end MergedShell87
